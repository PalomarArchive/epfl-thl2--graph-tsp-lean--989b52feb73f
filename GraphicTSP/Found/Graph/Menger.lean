module

public import GraphicTSP.Found.Spec
public import GraphicTSP.Found.ListGraph.Reach
public import CslibFrontier.Algorithms.Lean.MaxFlow.Menger

/-!
# Menger's theorem for edge lists, and paths of multigraphs

The mathematical half of the disjoint-paths algorithm (`Found/Graph/Paths.lean`): Menger's
theorem for the simple graphs `gr Γ W F` of `Found/ListGraph/Defs.lean` (the edges of the list
`Γ` inside the vertex list `W`, without the edges listed in `F`), with paths and separators as
lists of vertices, obtained from cslib-frontier's set-to-set Menger theorem
(`Cslib.Algorithms.Lean.MaxFlow.exists_disjoint_walk_iff_forall_isSeparator`) on the vertex type
`{x // x ∈ W}`; and the translation to the paths and separators of a multigraph
(`MGraph.PathFrom`, `MGraph.Separates`, `Found/Spec.lean`).

* `IsLPath H W S T p`: `p` is a path of the simple graph `H` on `ℕ` from `S` to `T` with all its
  vertices in `W`.
* `Good k Γ W F S T`: no list of fewer than `k` vertices separates `S` from `T` in `gr Γ W F`:
  after deleting the vertices of such a list, some vertex of `S` still reaches some vertex of `T`.
  It is monotone in the edges (`Good.mono`).
* **Menger**: `Good k Γ W F S T` holds exactly when `gr Γ W F` has `k` pairwise disjoint paths
  from `S` to `T` (`good_of_paths`, `exists_paths_of_good`). The easy direction is counting
  (`length_le_of_forall_exists`); the other one is cslib-frontier's theorem, through the
  conversions between list paths and walks on `{x // x ∈ W}`.
* **Multigraphs**: on a well-formed multigraph `G`, adjacency is the adjacency of
  `toGraph G.edges` (`adj_iff_toGraph`); a path of `gr G.edges W F` from `S` to `T` is a path of
  `G` (`IsLPath.pathFrom`); and a list `Y` such that no vertex of `S` reaches `T` in
  `gr G.edges (delVerts W Y) []` separates `S` from `T` in `G`, when `W` contains the vertices of
  `G` and `S` (`separates_of_not_reach`).
-/

@[expose] public section

namespace GraphicTSP.Paths

open ListGraph

/-! ### List paths in simple graphs on `ℕ` -/

/-- The simple graph `H − F` of the vertex list `W` and the edge list `Γ`, with the deleted edges
given as a list. -/
abbrev gr (Γ : EdgeList) (W : List ℕ) (F : EdgeList) : SimpleGraph ℕ := hg Γ W (edgeSetOf F)

/-- `p` is a path of the simple graph `H` from `S` to `T` with its vertices in `W`: nonempty, no
repeated vertex, consecutive entries adjacent, first entry in `S`, last entry in `T`. -/
def IsLPath (H : SimpleGraph ℕ) (W S T : List ℕ) (p : List ℕ) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain H.Adj ∧ (∀ x ∈ p, x ∈ W) ∧ (∀ a ∈ p.head?, a ∈ S) ∧
    ∀ b ∈ p.getLast?, b ∈ T

/-- A chain of a relation, under an implication between its entries. -/
theorem isChain_of_mem_imp {R R' : ℕ → ℕ → Prop} {l : List ℕ} (h : l.IsChain R)
    (himp : ∀ a ∈ l, ∀ b ∈ l, R a b → R' a b) : l.IsChain R' := by
  induction h with
  | nil => exact .nil
  | singleton a => exact .singleton a
  | cons_cons hr _ ih =>
    refine .cons_cons (himp _ (by simp) _ (by simp) hr) (ih fun a ha b hb ↦ himp a ?_ b ?_)
    · exact List.mem_cons_of_mem _ ha
    · exact List.mem_cons_of_mem _ hb

/-- Any two entries of a chain of adjacencies are reachable from each other. -/
theorem reachable_of_isChain {H : SimpleGraph ℕ} {l : List ℕ} (h : l.IsChain H.Adj) :
    ∀ a ∈ l, ∀ b ∈ l, H.Reachable a b := by
  induction h with
  | nil => simp
  | singleton a => simp
  | @cons_cons x y l hr _ ih =>
    have hx : ∀ b ∈ y :: l, H.Reachable x b := fun b hb ↦
      hr.reachable.trans (ih y (by simp) b hb)
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact .refl _
    · exact hx b hb'
    · exact (hx a ha').symm
    · exact ih a ha' b hb'

/-- A property that does not change along the steps of a chain is the same at all its entries. -/
theorem iff_of_isChain {R : ℕ → ℕ → Prop} {P : ℕ → Prop} {l : List ℕ} (h : l.IsChain R)
    (hP : ∀ a b, R a b → (P a ↔ P b)) : ∀ a ∈ l, ∀ b ∈ l, (P a ↔ P b) := by
  induction h with
  | nil => simp
  | singleton a => simp
  | @cons_cons x y l hr _ ih =>
    have hx : ∀ b ∈ y :: l, (P x ↔ P b) := fun b hb ↦ (hP x y hr).trans (ih y (by simp) b hb)
    intro a ha b hb
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact Iff.rfl
    · exact hx b hb'
    · exact (hx a ha').symm
    · exact ih a ha' b hb'

/-- In a chain whose steps join members of `W`, every entry is in `W`, unless the chain is that
single entry. -/
theorem mem_or_eq_singleton_of_isChain {R : ℕ → ℕ → Prop} {P : ℕ → Prop} {l : List ℕ}
    (h : l.IsChain R) (hP : ∀ a b, R a b → P a ∧ P b) : ∀ x ∈ l, P x ∨ l = [x] := by
  induction h with
  | nil => simp
  | singleton a => simp
  | @cons_cons x y l hr _ ih =>
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact Or.inl (hP _ _ hr).1
    · rcases ih z hz with h | h
      · exact Or.inl h
      · obtain ⟨rfl, rfl⟩ : y = z ∧ l = [] := by simpa using h
        exact Or.inl (hP _ _ hr).2

/-- A reachable vertex is joined by a list path: no repeated vertex, consecutive entries
adjacent. -/
theorem exists_isChain_of_reachable {H : SimpleGraph ℕ} {a b : ℕ} (h : H.Reachable a b) :
    ∃ l : List ℕ, l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup ∧ l.IsChain H.Adj := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  refine ⟨p.support, ?_, ?_, hp.support_nodup, p.isChain_adj_support⟩
  · rw [← p.cons_tail_support]
    rfl
  · rw [List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]

/-! ### Counting disjoint lists -/

/-- **Counting.** If each list of a pairwise disjoint family is related to an entry of `Y`, and no
entry is related to two lists that are disjoint, then the family is no longer than `Y`. -/
theorem length_le_of_forall_exists {β : Type} {R : List ℕ → β → Prop} :
    ∀ (ps : List (List ℕ)) (Y : List β), ps.Pairwise List.Disjoint →
      (∀ p ∈ ps, ∃ y ∈ Y, R p y) →
      (∀ p q y, R p y → R q y → ¬ List.Disjoint p q) → ps.length ≤ Y.length
  | [], _, _, _, _ => by simp
  | p :: ps, Y, hd, hR, huniq => by
    classical
    obtain ⟨hp, hd⟩ := List.pairwise_cons.1 hd
    obtain ⟨y, hy, hpy⟩ := hR p (by simp)
    have key := length_le_of_forall_exists ps (Y.erase y) hd (fun q hq ↦ by
      obtain ⟨y', hy', hqy'⟩ := hR q (List.mem_cons_of_mem _ hq)
      refine ⟨y', (List.mem_erase_of_ne fun h ↦ ?_).2 hy', hqy'⟩
      subst h
      exact huniq p q y' hpy hqy' (hp q hq)) huniq
    rw [List.length_erase_of_mem hy] at key
    have := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega

/-- Two lists of a pairwise disjoint family of nonempty lists that share an entry are equal. -/
theorem eq_of_mem_of_mem {ps : List (List ℕ)} (hd : ps.Pairwise List.Disjoint) {p q : List ℕ}
    (hp : p ∈ ps) (hq : q ∈ ps) {x : ℕ} (hxp : x ∈ p) (hxq : x ∈ q) : p = q := by
  induction ps with
  | nil => simp at hp
  | cons r ps ih =>
    obtain ⟨hr, hd⟩ := List.pairwise_cons.1 hd
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · rfl
    · exact absurd hxq (hr q hq' hxp)
    · exact absurd hxp (hr p hp' hxq)
    · exact ih hd hp' hq'

/-! ### Separation by few vertices -/

/-- No list of fewer than `k` vertices separates `S` from `T` in `gr Γ W F`: after deleting its
vertices, some vertex of `S` still reaches some vertex of `T`. -/
def Good (k : ℕ) (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (S T : List ℕ) : Prop :=
  ∀ Y : List ℕ, Y.length < k →
    ∃ s ∈ S, s ∈ delVerts W Y ∧ ∃ t ∈ T, (gr Γ (delVerts W Y) F).Reachable s t

/-- `Good` is monotone in the edges: deleting fewer edges keeps it. -/
theorem Good.mono {k : ℕ} {Γ : EdgeList} {W : List ℕ} {F F' : EdgeList} {S T : List ℕ}
    (h : Good k Γ W F S T) (hF : edgeSetOf F' ⊆ edgeSetOf F) : Good k Γ W F' S T := by
  intro Y hY
  obtain ⟨s, hs, hsW, t, ht, hr⟩ := h Y hY
  exact ⟨s, hs, hsW, t, ht, hr.mono (hg_mono (fun _ hx ↦ hx) hF)⟩

/-- `Good` depends on the deleted edges only through the set they form. -/
theorem good_congr {k : ℕ} {Γ : EdgeList} {W : List ℕ} {F F' : EdgeList} {S T : List ℕ}
    (hF : edgeSetOf F' = edgeSetOf F) : Good k Γ W F S T ↔ Good k Γ W F' S T :=
  ⟨fun h ↦ h.mono hF.le, fun h ↦ h.mono hF.ge⟩

/-- A reachable vertex of `gr Γ W F` from a vertex of `W` is in `W`. -/
theorem mem_of_reachable {Γ : EdgeList} {W : List ℕ} {F : EdgeList} {s t : ℕ} (hs : s ∈ W)
    (h : (gr Γ W F).Reachable s t) : t ∈ W := by
  by_cases hst : s = t
  · exact hst ▸ hs
  · exact (Reachable.mem_of_ne_restr h hst).2

/-- **Menger, easy direction.** If `gr Γ W F` has `k` pairwise disjoint paths from `S` to `T`,
then no list of fewer than `k` vertices separates `S` from `T`. -/
theorem good_of_paths {k : ℕ} {Γ : EdgeList} {W : List ℕ} {F : EdgeList} {S T : List ℕ}
    (ps : List (List ℕ)) (hk : k ≤ ps.length) (hp : ∀ p ∈ ps, IsLPath (gr Γ W F) W S T p)
    (hd : ps.Pairwise List.Disjoint) : Good k Γ W F S T := by
  intro Y hY
  have hex : ∃ p ∈ ps, ∀ y ∈ Y, y ∉ p := by
    by_contra hno
    push Not at hno
    have := length_le_of_forall_exists (R := fun p y ↦ y ∈ p) ps Y hd hno
      fun p q y hp hq hpq ↦ hpq hp hq
    omega
  obtain ⟨p, hpps, hpY⟩ := hex
  obtain ⟨hne, -, hchain, hW, hS, hT⟩ := hp p hpps
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 hne)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hne)
  have hap : a ∈ p := List.mem_of_mem_head? ha
  have hbp : b ∈ p := List.mem_of_mem_getLast? hb
  have hchain' : p.IsChain (gr Γ (delVerts W Y) F).Adj := isChain_of_mem_imp hchain
    fun x hx y hy hxy ↦ by
      rw [hg_adj] at hxy ⊢
      exact ⟨mem_delVerts.2 ⟨hW x hx, fun h ↦ hpY x h hx⟩,
        mem_delVerts.2 ⟨hW y hy, fun h ↦ hpY y h hy⟩, hxy.2.2⟩
  exact ⟨a, hS a ha, mem_delVerts.2 ⟨hW a hap, fun h ↦ hpY a h hap⟩, b, hT b hb,
    reachable_of_isChain hchain' a hap b hbp⟩

/-- **Menger, hard direction** (cslib-frontier's set-to-set Menger theorem on `{x // x ∈ W}`): if
no list of fewer than `k` vertices separates `S` from `T` in `gr Γ W F`, it has `k` pairwise
disjoint paths from `S` to `T`. -/
theorem exists_paths_of_good {k : ℕ} {Γ : EdgeList} {W : List ℕ} {F : EdgeList} {S T : List ℕ}
    (h : Good k Γ W F S T) : ∃ ps : List (List ℕ), ps.length = k ∧
      (∀ p ∈ ps, IsLPath (gr Γ W F) W S T p) ∧ ps.Pairwise List.Disjoint := by
  classical
  have : Finite {x // x ∈ W} := (List.finite_toSet W).to_subtype
  set Hs : SimpleGraph {x // x ∈ W} := (gr Γ W F).comap Subtype.val with hHs
  set A : Set {x // x ∈ W} := {x | x.val ∈ S} with hA
  set B : Set {x // x ∈ W} := {x | x.val ∈ T} with hB
  have hsep : ∀ Y : Finset {x // x ∈ W}, Hs.IsSeparator A B ↑Y → k ≤ Y.card := by
    intro Y hY
    by_contra hlt
    push Not at hlt
    set Yl : List ℕ := Y.toList.map Subtype.val with hYl
    have hnot : ∀ {z : ℕ} (hz : z ∈ W), z ∉ Yl → (⟨z, hz⟩ : {x // x ∈ W}) ∉ (↑Y : Set _) := by
      intro z hz hzY hmem
      exact hzY (List.mem_map.2 ⟨⟨z, hz⟩, Finset.mem_toList.2 hmem, rfl⟩)
    obtain ⟨s, hs, hsW, t, ht, hr⟩ := h Yl (by simpa [Yl] using hlt)
    have key : ∀ z, (gr Γ (delVerts W Yl) F).Reachable s z →
        ∃ hz : z ∈ W, (⟨z, hz⟩ : {x // x ∈ W}) ∈ Hs.reachAvoiding A ↑Y := by
      intro z hz
      rw [SimpleGraph.reachable_iff_reflTransGen] at hz
      induction hz with
      | refl =>
        have hsW' := mem_delVerts.1 hsW
        exact ⟨hsW'.1, SimpleGraph.mem_reachAvoiding_of_mem hs (hnot hsW'.1 hsW'.2)⟩
      | tail _ hstep ih =>
        obtain ⟨hz, hmem⟩ := ih
        rw [hg_adj] at hstep
        obtain ⟨-, hz', hadj, hF⟩ := hstep
        have hz'' := mem_delVerts.1 hz'
        refine ⟨hz''.1, SimpleGraph.mem_reachAvoiding_of_adj hmem ?_ (hnot hz''.1 hz''.2)⟩
        exact hg_adj.2 ⟨hz, hz''.1, hadj, hF⟩
    obtain ⟨htW, hmem⟩ := key t hr
    exact (SimpleGraph.isSeparator_iff_forall_notMem_reachAvoiding.1 hY) ⟨t, htW⟩ ht hmem
  obtain ⟨a, b, Wk, ha, hb, hpath, hdisj⟩ :=
    (Cslib.Algorithms.Lean.MaxFlow.exists_disjoint_walk_iff_forall_isSeparator Hs A B k).2 hsep
  refine ⟨List.ofFn fun i ↦ (Wk i).support.map Subtype.val, by simp, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    refine ⟨fun h ↦ (Wk i).support_ne_nil (List.map_eq_nil_iff.1 h),
      (hpath i).support_nodup.map Subtype.val_injective,
      List.isChain_map _ |>.2 (Wk i).isChain_adj_support, fun x hx ↦ ?_, fun x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact y.property
    · rw [← (Wk i).cons_tail_support] at hx
      simp only [List.map_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
      exact hx ▸ ha i
    · rw [List.getLast?_map, List.getLast?_eq_some_getLast (Wk i).support_ne_nil,
        (Wk i).getLast_support] at hx
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
      exact hx ▸ hb i
  · refine List.pairwise_ofFn.2 fun i j hij x hxi hxj ↦ ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hxi
    obtain ⟨v, hv, hvu⟩ := List.mem_map.1 hxj
    obtain rfl := Subtype.val_injective hvu
    exact hdisj (Fin.ne_of_lt hij) hu hv

/-! ### Multigraphs -/

variable {G : MGraph}

/-- An adjacency of `toGraph G.edges` is an adjacency of `G`. -/
theorem adj_of_toGraph {x y : ℕ} (h : (toGraph G.edges).Adj x y) : G.Adj x y := by
  obtain ⟨-, h | h⟩ := toGraph_adj.1 h
  · obtain ⟨e, he⟩ := List.mem_iff_get.1 h
    exact ⟨e, Or.inl he⟩
  · obtain ⟨e, he⟩ := List.mem_iff_get.1 h
    exact ⟨e, Or.inr he⟩

/-- On a well-formed multigraph, adjacency is the adjacency of `toGraph G.edges`. -/
theorem adj_iff_toGraph (hG : G.WF) {x y : ℕ} : G.Adj x y ↔ (toGraph G.edges).Adj x y := by
  refine ⟨fun h ↦ ?_, adj_of_toGraph⟩
  obtain ⟨e, he⟩ := h
  refine toGraph_adj.2 ⟨he.ne hG, ?_⟩
  rcases he with he | he
  · exact Or.inl (he ▸ G.ends_mem e)
  · exact Or.inr (he ▸ G.ends_mem e)

/-- A path of `gr G.edges W F` from `S` to `T` is a path of `G` from `S` to `T`. -/
theorem IsLPath.pathFrom {W : List ℕ} {F : EdgeList} {S T p : List ℕ}
    (h : IsLPath (gr G.edges W F) W S T p) : G.PathFrom S T p := by
  obtain ⟨hne, hnd, hchain, -, hS, hT⟩ := h
  exact ⟨⟨hne, hnd, hchain.imp fun x y hxy ↦ adj_of_toGraph (hg_adj.1 hxy).2.2.1⟩, hS, hT⟩

/-- If no vertex of `S` reaches `T` in `gr G.edges (delVerts W Y) []`, where `W` contains the
vertices of a well-formed multigraph `G` and `S`, then `Y` separates `S` from `T` in `G`. -/
theorem separates_of_not_reach (hG : G.WF) {W S T Y : List ℕ} (hV : ∀ v ∈ G.verts, v ∈ W)
    (hSW : ∀ s ∈ S, s ∈ W)
    (h : ¬ ∃ s ∈ S, s ∈ delVerts W Y ∧ ∃ t ∈ T, (gr G.edges (delVerts W Y) []).Reachable s t) :
    G.Separates Y S T := by
  intro p hp
  by_contra hno
  push Not at hno
  obtain ⟨⟨hne, hnd, hchain⟩, hS, hT⟩ := hp
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 hne)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 hne)
  have hap : a ∈ p := List.mem_of_mem_head? ha
  have hbp : b ∈ p := List.mem_of_mem_getLast? hb
  have hW : ∀ x ∈ p, x ∈ delVerts W Y := by
    intro x hx
    refine mem_delVerts.2 ⟨?_, fun hy ↦ hno x hy hx⟩
    rcases mem_or_eq_singleton_of_isChain hchain
      (fun u v huv ↦ ⟨huv.mem_left hG, huv.mem_right hG⟩) x hx with h | h
    · exact hV x h
    · subst h
      obtain rfl : x = a := by simpa using ha
      exact hSW x (hS x ha)
  have hchain' : p.IsChain (gr G.edges (delVerts W Y) []).Adj :=
    isChain_of_mem_imp hchain fun x hx y hy hxy ↦ by
      rw [hg_adj]
      exact ⟨hW x hx, hW y hy, (adj_iff_toGraph hG).1 hxy, by simp⟩
  exact h ⟨a, hS a ha, hW a hap, b, hT b hb, reachable_of_isChain hchain' a hap b hbp⟩

end GraphicTSP.Paths
