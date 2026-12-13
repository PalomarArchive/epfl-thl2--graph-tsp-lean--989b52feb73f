module

public import GraphicTSP.Parity.Decomp.Trees

/-!
# The shortening and the packing of `Z` (Lemmas 9.5, 9.6 and 9.8(d))

* **One step** (`shortenStep_spec`, Lemma 9.5): from a violation `(x, y, i, j)` in a tree `S`
  spanning `Z` (`SInv`), the step deletes the run `p[i..j]` of `a = j - i` edges of the tree path
  `p` from `x` to `y`, joins the two sides by the part `Q*[x', y']` of a shortest path of `G`, and
  takes `span` again. The result is again a tree spanning `Z` with all leaves in `Z`, with at most
  `|E(S)| - a + d` edges and at most `d` edges outside `E(S)`, `d = d(x, y) < a/2`. The proof: the
  inner vertices of the run have degree two, so deleting the run leaves the side of `x` and the side
  of `y` (`side_cases`), which are not linked since `S` is acyclic (`not_reachable_sides`); the
  inner vertices of `Q*[x', y']` are on neither side, so they have no edge left, and adding the path
  keeps the graph acyclic (`isAcyclic_append_path`).
* **The loop** (`shorten_spec`, Lemma 9.6): with fuel above `|E(S)|`, the shortening ends with no
  violation (`RunFree`, which gives the segment inequality by `segment_bound`), keeps `SInv`, and
  keeps the bookkeeping `|X \ E(S)| + 2 |E(S)| ≤ 2 |X|` for any edge set `X` (with `X = E(T)` and
  `S₀ = span T Z ⊆ T` this is `|E(T) \ E(S)| ≤ 2 (|E(T)| - |E(S)|)`, used for Lemma 9.8(e)).
* **`Z`** (`greedyZ_spec`, `greedyZ_packing`, Lemma 9.8(d)): the greedy `Z` is a set of vertices of
  `T` at pairwise tree distance `> ρ`, every vertex of `T` is within `ρ` of it, and if `|Z| ≥ 2`
  then `|Z| ρ < 2 |V(T)|` (disjoint tree balls of radius `⌊ρ/2⌋` with `⌊ρ/2⌋ + 1` vertices each).
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Reachability after deleting edges -/

/-- **Deleting edges**: a vertex reachable from `u` stays reachable from `u` or from an end of a
deleted edge. -/
theorem reachable_after_delete {H H' : SimpleGraph ℕ} {u w : ℕ}
    (h : H.Reachable u w) :
    H'.Reachable u w ∨ ∃ a b, H.Adj a b ∧ ¬ H'.Adj a b ∧ H'.Reachable b w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @tail b c _ hab ih =>
    by_cases h' : H'.Adj b c
    · rcases ih with ih | ⟨a, a', h1, h2, h3⟩
      · exact Or.inl (ih.trans h'.reachable)
      · exact Or.inr ⟨a, a', h1, h2, h3.trans h'.reachable⟩
    · exact Or.inr ⟨b, c, hab, h', SimpleGraph.Reachable.refl _⟩

/-- A vertex without edges reaches only itself. -/
theorem eq_of_reachable_isolated {H : SimpleGraph ℕ} {u w : ℕ} (hw : ∀ x, ¬ H.Adj w x)
    (h : H.Reachable w u) : u = w := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · exact h.symm
  · exact absurd hc (hw c)

/-- Adding one pair to an edge list adds one edge. -/
theorem toGraph_append_pair {E : EdgeList} {a b : ℕ} (hab : a ≠ b) :
    toGraph (E ++ [(a, b)]) = toGraph E ⊔ SimpleGraph.edge a b := by
  ext x y
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, toGraph_adj, List.mem_append,
    List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, (h | ⟨rfl, rfl⟩) | (h | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨hne, Or.inl h⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩
    · exact Or.inl ⟨hne, Or.inr h⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hne⟩
  · rintro (⟨hne, h | h⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hne⟩)
    · exact ⟨hne, Or.inl (Or.inl h)⟩
    · exact ⟨hne, Or.inr (Or.inl h)⟩
    · exact ⟨hne, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨hne, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **Adding a path through new vertices** between two vertices that are not linked keeps an
edge list acyclic. -/
theorem isAcyclic_append_path :
    ∀ (l : List ℕ) (E : EdgeList), (toGraph E).IsAcyclic → l.Nodup → 2 ≤ l.length →
      ¬ (toGraph E).Reachable (l.headD 0) (l.getLastD 0) →
      (∀ v, IsInner l v → ∀ w, ¬ (toGraph E).Adj v w) →
      (toGraph (E ++ pathEdges l)).IsAcyclic
  | [], _, _, _, h, _, _ => by simp at h
  | [_], _, _, _, h, _, _ => by simp at h
  | a :: b :: rest, E, hac, hn, _, hnr, hiso => by
    have hab : a ≠ b := by
      rw [List.nodup_cons] at hn
      exact fun h ↦ hn.1 (h ▸ List.mem_cons_self)
    have hE' : (toGraph (E ++ [(a, b)])).IsAcyclic := by
      rw [toGraph_append_pair hab]
      refine hac.sup_edge_of_not_reachable fun hr ↦ ?_
      cases rest with
      | nil => exact hnr (by simpa using hr)
      | cons c rest =>
        -- `b` is inner, so isolated
        have hb : IsInner (a :: b :: c :: rest) b := by
          refine ⟨by simp, by simpa using hab, ?_⟩
          intro h
          rw [List.nodup_cons, List.nodup_cons] at hn
          have : b ∈ c :: rest := by
            have := List.mem_of_getLast? h
            simp only [List.getLast?_cons_cons] at h
            exact List.mem_of_getLast? h
          exact hn.2.1 this
        exact hab (eq_of_reachable_isolated (hiso b hb) hr.symm)
    have heq : E ++ pathEdges (a :: b :: rest) = (E ++ [(a, b)]) ++ pathEdges (b :: rest) := by
      simp
    rw [heq]
    cases rest with
    | nil => simpa using hE'
    | cons c rest =>
      refine isAcyclic_append_path (b :: c :: rest) _ hE' (List.nodup_cons.1 hn).2
        (by simp) ?_ ?_
      · -- `b` does not reach the end
        intro hr
        have hle : toGraph E ≤ toGraph (E ++ [(a, b)]) :=
          toGraph_mono fun p hp ↦ List.mem_append_left _ hp
        simp only [List.headD_cons] at hr
        have hb : IsInner (a :: b :: c :: rest) b := by
          refine ⟨by simp, by simpa using hab, ?_⟩
          intro h
          rw [List.nodup_cons, List.nodup_cons] at hn
          simp only [List.getLast?_cons_cons] at h
          exact hn.2.1 (List.mem_of_getLast? h)
        rcases reachable_after_delete hr with h | ⟨u, v, huv, hnuv, hv⟩
        · have := eq_of_reachable_isolated (hiso b hb) h
          rw [List.nodup_cons, List.nodup_cons] at hn
          have hmem : (b :: c :: rest).getLastD 0 ∈ c :: rest := by
            simp only [List.getLastD_cons]
            exact List.getLastD_mem_cons
          exact hn.2.1 (this ▸ hmem)
        · -- the deleted edge is `ab`
          rw [toGraph_append_pair hab, SimpleGraph.sup_adj] at huv
          rcases huv with huv | huv
          · exact hnuv huv
          rw [SimpleGraph.edge_adj] at huv
          rcases huv.1 with ⟨-, h2⟩ | ⟨-, h2⟩
          · -- from `b`
            rw [h2] at hv
            have := eq_of_reachable_isolated (hiso _ hb) hv
            rw [List.nodup_cons, List.nodup_cons] at hn
            have hmem : (b :: c :: rest).getLastD 0 ∈ c :: rest := by
              simp only [List.getLastD_cons]
              exact List.getLastD_mem_cons
            exact hn.2.1 (this ▸ hmem)
          · -- from `a`
            rw [h2] at hv
            exact hnr (by simpa using hv)
      · -- inner vertices stay isolated
        intro v hv w hw
        have hv' : IsInner (a :: b :: c :: rest) v := by
          obtain ⟨hm, hh, hl⟩ := hv
          refine ⟨List.mem_cons_of_mem _ hm, ?_, by simpa using hl⟩
          rw [List.nodup_cons] at hn
          simp only [List.head?_cons, ne_eq, Option.some.injEq]
          rintro rfl
          exact hn.1 hm
        have hva : v ≠ a := by
          rintro rfl
          simp [IsInner] at hv'
        have hvb : v ≠ b := by
          rintro rfl
          simp [IsInner] at hv
        rw [toGraph_append_pair hab, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hw
        rcases hw with hw | ⟨⟨h1, -⟩ | ⟨h1, -⟩, -⟩
        · exact hiso v hv' w hw
        · exact hva h1
        · exact hvb h1

/-! ### Edge lists with some edges removed, and edges of paths -/

theorem any_sameE_iff {F : EdgeList} {a b : ℕ} :
    F.any (sameE (a, b)) = true ↔ (a, b) ∈ F ∨ (b, a) ∈ F := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨f1, f2⟩, hf, h⟩
    rw [sameE_iff] at h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hf
    · exact Or.inr hf
  · rintro (h | h)
    · exact ⟨_, h, sameE_iff.2 rfl⟩
    · exact ⟨_, h, sameE_iff.2 Sym2.eq_swap⟩

theorem mem_filter_any {E F : EdgeList} {a b : ℕ} :
    (a, b) ∈ E.filter (fun e ↦ !F.any (sameE e)) ↔ (a, b) ∈ E ∧ ¬ ((a, b) ∈ F ∨ (b, a) ∈ F) := by
  rw [List.mem_filter, ← any_sameE_iff]
  simp

/-- Adjacency after removing the edges of `F` (in either orientation). -/
theorem adj_filter_not_any {E F : EdgeList} {u v : ℕ} :
    (toGraph (E.filter fun e ↦ !F.any (sameE e))).Adj u v ↔
      (toGraph E).Adj u v ∧ s(u, v) ∉ eset F := by
  rw [mk_mem_eset, toGraph_adj, toGraph_adj, toGraph_adj, mem_filter_any, mem_filter_any]
  tauto

theorem eset_filter_not_any (E F : EdgeList) :
    eset (E.filter fun e ↦ !F.any (sameE e)) = eset E \ eset F := by
  ext e
  refine Sym2.ind (fun a b ↦ ?_) e
  rw [Finset.mem_sdiff, mk_mem_eset, mk_mem_eset, adj_filter_not_any]

theorem eset_cons_pair {a b : ℕ} (hab : a ≠ b) (E : EdgeList) :
    eset ((a, b) :: E) = insert s(a, b) (eset E) := by
  simp [eset, hab]

/-- A duplicate-free list of `k + 1` vertices has `k` distinct edges. -/
theorem card_eset_pathEdges {l : List ℕ} (hl : l.Nodup) :
    (eset (pathEdges l)).card = l.length - 1 := by
  induction l with
  | nil => simp [eset, pathEdges]
  | cons a l ih =>
    cases l with
    | nil => simp [eset, pathEdges]
    | cons b l =>
      rw [List.nodup_cons] at hl
      have hab : a ≠ b := fun h ↦ hl.1 (h ▸ List.mem_cons_self)
      rw [pathEdges_cons_cons, eset_cons_pair hab, Finset.card_insert_of_notMem, ih hl.2]
      · simp
      · rw [mk_mem_eset, toGraph_adj]
        rintro ⟨-, h | h⟩
        · exact hl.1 (mem_of_mem_pathEdges h).1
        · exact hl.1 (mem_of_mem_pathEdges h).2

/-- In a duplicate-free list, an edge sits at one position only. -/
theorem pos_eq_of_sym2_eq {l : List ℕ} (hl : l.Nodup) {s t a b c d : ℕ} (ha : l[s]? = some a)
    (hb : l[s + 1]? = some b) (hc : l[t]? = some c) (hd : l[t + 1]? = some d)
    (h : s(a, b) = s(c, d)) : s = t := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · exact eq_of_getElem?_eq hl ha hc
  · have h1 := eq_of_getElem?_eq hl ha hd
    have h2 := eq_of_getElem?_eq hl hb hc
    omega

/-- The edges of `seg l i j`, by positions of `l`. -/
theorem mem_eset_seg {l : List ℕ} {i j : ℕ} {e : Sym2 ℕ}
    (h : e ∈ eset (pathEdges (seg l i j))) :
    ∃ t a b, i ≤ t ∧ t < j ∧ l[t]? = some a ∧ l[t + 1]? = some b ∧ a ≠ b ∧ e = s(a, b) := by
  obtain ⟨t, a, b, ha, hb, hne, rfl⟩ := mem_eset_pathEdges.1 h
  have hlen := (List.getElem?_eq_some_iff.1 hb).1
  have := length_seg_le l i j
  rw [seg_getElem? l i j t (by omega)] at ha
  rw [seg_getElem? l i j (t + 1) (by omega)] at hb
  exact ⟨i + t, a, b, by omega, by omega, ha, by rwa [Nat.add_assoc], hne, rfl⟩

theorem mem_eset_seg_of {l : List ℕ} {i j t a b : ℕ} (hit : i ≤ t) (htj : t < j)
    (ha : l[t]? = some a) (hb : l[t + 1]? = some b) (hne : a ≠ b) :
    s(a, b) ∈ eset (pathEdges (seg l i j)) := by
  refine mem_eset_pathEdges.2 ⟨t - i, a, b, ?_, ?_, hne, rfl⟩
  · rw [seg_getElem? l i j _ (by omega)]
    have : i + (t - i) = t := by omega
    rwa [this]
  · rw [seg_getElem? l i j _ (by omega)]
    have : i + (t - i + 1) = t + 1 := by omega
    rwa [this]

/-- Consecutive entries of a chain are related. -/
theorem chain_getElem? {R : ℕ → ℕ → Prop} {l : List ℕ} (h : l.IsChain R) {t a b : ℕ}
    (ha : l[t]? = some a) (hb : l[t + 1]? = some b) : R a b :=
  chain_rel h (p := (a, b)) (mem_pathEdges_iff.2 ⟨t, ha, hb⟩)

/-- **Walking along positions**: if the steps between positions `s` and `u` of a list are edges
of `H`, its entries there are linked in `H`. -/
theorem reachable_of_pos {H : SimpleGraph ℕ} {l : List ℕ} {s a : ℕ} (ha : l[s]? = some a) :
    ∀ u b, s ≤ u → l[u]? = some b →
      (∀ t c d, s ≤ t → t < u → l[t]? = some c → l[t + 1]? = some d → H.Adj c d) →
      H.Reachable a b
  | 0, b, hsu, hb, _ => by
    obtain rfl : s = 0 := by omega
    rw [ha, Option.some.injEq] at hb
    rw [hb]
  | u + 1, b, hsu, hb, h => by
    rcases Nat.eq_or_lt_of_le hsu with rfl | hlt
    · rw [ha, Option.some.injEq] at hb
      rw [hb]
    · have hu : u < l.length := by have := (List.getElem?_eq_some_iff.1 hb).1; omega
      have hc : l[u]? = some l[u] := List.getElem?_eq_getElem hu
      exact (reachable_of_pos ha u _ (by omega) hc fun t c d h1 h2 ↦ h t c d h1 (by omega)).trans
        (h u _ b (by omega) (by omega) hc hb).reachable

theorem three_le_length {l : List ℕ} {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ l.length := by
  have e₁ := List.length_erase_of_mem ha
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have hc' : c ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hac)).2 hc
  have := two_le_length_of_ne hb' hc' hbc
  omega

/-- A vertex of degree at most two with two known neighbors has no other. -/
theorem eq_or_eq_of_degIn_le_two {Γ : EdgeList} {W : List ℕ} {x u v w : ℕ}
    (h : degIn Γ W x ≤ 2) (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W) (hxu : (toGraph Γ).Adj x u)
    (hxv : (toGraph Γ).Adj x v) (hxw : (toGraph Γ).Adj x w) (huv : u ≠ v) : w = u ∨ w = v := by
  by_contra hne
  rw [not_or] at hne
  have := three_le_length (mem_nbrsIn.2 ⟨hu, hxu⟩) (mem_nbrsIn.2 ⟨hv, hxv⟩)
    (mem_nbrsIn.2 ⟨hw, hxw⟩) huv (Ne.symm hne.1) (Ne.symm hne.2)
  unfold degIn at h
  omega

/-- The entries at the two ends of a list, by positions. -/
theorem getElem?_zero_of_head? {l : List ℕ} {x : ℕ} (h : l.head? = some x) : l[0]? = some x := by
  rwa [List.head?_eq_getElem?] at h

theorem getElem?_last_of_getLast? {l : List ℕ} {y : ℕ} (h : l.getLast? = some y) :
    l[l.length - 1]? = some y := by
  rwa [List.getLast?_eq_getElem?] at h

/-- The last position with a property. -/
theorem le_getLastD_of_pairwise :
    ∀ (L : List ℕ) (d : ℕ), L.Pairwise (· < ·) → ∀ t ∈ L, t ≤ L.getLastD d
  | [], _, _, t, ht => by simp at ht
  | a :: L, d, hL, t, ht => by
    rw [List.pairwise_cons] at hL
    rw [List.getLastD_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · rcases List.mem_cons.1 (List.getLastD_mem_cons (l := L) (a := t)) with h | h
      · rw [h]
      · exact (hL.1 _ h).le
    · exact le_getLastD_of_pairwise L a hL.2 t ht

theorem getLastD_mem_of_ne_nil : ∀ {L : List ℕ} (d : ℕ), L ≠ [] → L.getLastD d ∈ L
  | [], _, h => absurd rfl h
  | a :: L, _, _ => by
    rw [List.getLastD_cons]
    exact List.getLastD_mem_cons

theorem lastIdx_spec {P : ℕ → Bool} {l : List ℕ} {t₀ : ℕ} (ht₀ : t₀ < l.length)
    (hP : P (l.getD t₀ 0) = true) :
    lastIdx P l < l.length ∧ P (l.getD (lastIdx P l) 0) = true ∧
      ∀ t, lastIdx P l < t → t < l.length → P (l.getD t 0) = false := by
  set L := (List.range l.length).filter fun t ↦ P (l.getD t 0) with hL
  have hmem : ∀ t, t ∈ L ↔ t < l.length ∧ P (l.getD t 0) = true := by
    intro t
    simp [hL, List.mem_filter]
  have hne : L ≠ [] := List.ne_nil_of_mem ((hmem t₀).2 ⟨ht₀, hP⟩)
  have hlast := (hmem _).1 (getLastD_mem_of_ne_nil 0 hne)
  have e : lastIdx P l = L.getLastD 0 := rfl
  rw [e]
  refine ⟨hlast.1, hlast.2, fun t ht htl ↦ ?_⟩
  by_contra hPt
  have := le_getLastD_of_pairwise L 0 (List.pairwise_lt_range.filter _) t
    ((hmem t).2 ⟨htl, by simpa using hPt⟩)
  omega

theorem firstIdxAfter_spec {P : ℕ → Bool} {l : List ℕ} {i t₀ : ℕ} (ht₀ : t₀ < l.length)
    (hit₀ : i < t₀) (hP : P (l.getD t₀ 0) = true) :
    firstIdxAfter P l i < l.length ∧ i < firstIdxAfter P l i ∧
      P (l.getD (firstIdxAfter P l i) 0) = true ∧
      ∀ t, i < t → t < firstIdxAfter P l i → P (l.getD t 0) = false := by
  unfold firstIdxAfter
  cases hf : (List.range l.length).find? (fun t ↦ decide (i < t) && P (l.getD t 0)) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp only [hit₀, decide_true, Bool.true_and, hP])
      (hf t₀ (List.mem_range.2 ht₀))
  | some b =>
    rw [List.find?_eq_some_iff_getElem] at hf
    obtain ⟨hb, k, hk, hkb, hbefore⟩ := hf
    simp only [List.getElem_range] at hkb
    subst hkb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [Option.getD_some]
    refine ⟨by simpa using hk, hb.1, hb.2, fun t ht htk ↦ ?_⟩
    have := hbefore t htk
    simp only [List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at this
    rcases this with h | h
    · exact absurd ht h
    · exact h

/-! ### One shortening step (Lemma 9.5) -/

/-- **The invariant of the shortening**: `S` is a tree of `G` containing `Z ≠ []`, and its
leaves are in `Z`. -/
structure SInv (G : MGraph) (Z : List ℕ) (S : Tr) : Prop where
  tree : IsTr G S
  zsub : ∀ z ∈ Z, z ∈ S.V
  zne : Z ≠ []
  leaves : ∀ v ∈ S.V, v ∉ Z → 2 ≤ deg G S.E v

/-- **A violation** `(x, y, i, j)` in `S`, unpacked: on the tree path `p` from `x`
to `y`, the run `p[i..j]` has unmarked inner vertices and more than `2 d(x, y)` edges. -/
structure StepHyp (G : MGraph) (Z : List ℕ) (S : Tr) (x y i j : ℕ) : Prop where
  wf : G.WF
  conn : G.IsConnected
  inv : SInv G Z S
  hx : x ∈ S.V
  hy : y ∈ S.V
  hij : i < j
  hj : j < (tpath G S.E x y).length
  long : 2 * gdist G x y < j - i
  run : ∀ t, i < t → t < j → mkd G Z S.E ((tpath G S.E x y).getD t 0) = false

theorem stepHyp_of_viol {G : MGraph} {Z : List ℕ} {S : Tr} {c : ℕ × ℕ × ℕ × ℕ} (hG : G.WF)
    (hc : G.IsConnected) (hS : SInv G Z S) (hmem : c ∈ candidates G S)
    (hv : isViol G Z S c = true) : StepHyp G Z S c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  obtain ⟨x, y, i, j⟩ := c
  simp only [candidates, List.mem_flatMap, List.mem_map] at hmem
  obtain ⟨x', hx', y', hy', i', -, j', -, he⟩ := hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  simp only [isViol, runOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hv
  obtain ⟨⟨hij, hj, hlong⟩, hrun⟩ := hv
  dsimp only
  refine ⟨hG, hc, hS, hx', hy', hij, hj, hlong, fun t hit htj ↦ ?_⟩
  simpa [hit, htj] using hrun t (by omega)

/-- Adjacency in `stEm`: the edges of `S` off the run. -/
theorem stEm_adj {G : MGraph} {S : Tr} {x y i j u v : ℕ} :
    (toGraph (stEm G S (x, y, i, j))).Adj u v ↔
      (toGraph S.E).Adj u v ∧ s(u, v) ∉ eset (pathEdges (seg (tpath G S.E x y) i j)) :=
  adj_filter_not_any

theorem stEm_sub {G : MGraph} {S : Tr} {c : ℕ × ℕ × ℕ × ℕ} :
    ∀ e ∈ stEm G S c, e ∈ S.E := fun _ he ↦ (List.mem_filter.1 he).1

namespace StepHyp

variable {G : MGraph} {Z : List ℕ} {S : Tr} {x y i j : ℕ}

/-- An inner vertex of the run has only its two neighbors on the path. -/
theorem inner_nbr (h : StepHyp G Z S x y i j) {t v w : ℕ} (hit : i < t) (htj : t < j)
    (hv : (tpath G S.E x y)[t]? = some v) (hw : (toGraph S.E).Adj v w) :
    (tpath G S.E x y)[t - 1]? = some w ∨ (tpath G S.E x y)[t + 1]? = some w := by
  obtain ⟨-, -, hch, -, hsub, hnd⟩ := h.inv.tree.tpath_spec h.hx h.hy
  have hlen := h.hj
  have hu1 : (tpath G S.E x y)[t - 1]? = some (tpath G S.E x y)[t - 1] :=
    List.getElem?_eq_getElem (by omega)
  have hu2 : (tpath G S.E x y)[t + 1]? = some (tpath G S.E x y)[t + 1] :=
    List.getElem?_eq_getElem (by omega)
  have hvS : v ∈ S.V := hsub v (List.mem_of_getElem? hv)
  have hm := h.run t hit htj
  rw [List.getD_eq_getElem?_getD, hv, Option.getD_some] at hm
  simp only [mkd, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le] at hm
  have hvZ : v ∉ Z := by simpa using hm.1
  have h2 := h.inv.leaves v hvS hvZ
  have hadj1 : (toGraph S.E).Adj (tpath G S.E x y)[t - 1] v :=
    chain_getElem? hch hu1 (by rwa [show t - 1 + 1 = t by omega])
  have hadj2 : (toGraph S.E).Adj v (tpath G S.E x y)[t + 1] := chain_getElem? hch hv hu2
  have hne : (tpath G S.E x y)[t - 1] ≠ (tpath G S.E x y)[t + 1] := fun he ↦ by
    have := eq_of_getElem?_eq hnd hu1 (he ▸ hu2)
    omega
  have hG : ∀ u ∈ S.V, u ∈ G.verts := h.inv.tree.sub
  have hwS : w ∈ S.V := mem_of_reachable h.inv.tree.ein hvS hw.reachable
  rcases eq_or_eq_of_degIn_le_two (Γ := S.E) (W := G.verts) (by unfold deg at hm; omega)
    (hG _ (hsub _ (List.mem_of_getElem? hu1))) (hG _ (hsub _ (List.mem_of_getElem? hu2)))
    (hG _ hwS) hadj1.symm hadj2 hw hne with he | he
  · left
    rw [he]
    exact hu1
  · right
    rw [he]
    exact hu2

/-- An inner vertex of the run has no edge left. -/
theorem inner_iso (h : StepHyp G Z S x y i j) {t v : ℕ} (hit : i < t) (htj : t < j)
    (hv : (tpath G S.E x y)[t]? = some v) (w : ℕ) :
    ¬ (toGraph (stEm G S (x, y, i, j))).Adj v w := by
  intro hw
  rw [stEm_adj] at hw
  rcases h.inner_nbr hit htj hv hw.1 with h1 | h1
  · apply hw.2
    rw [Sym2.eq_swap]
    exact mem_eset_seg_of (by omega) (by omega) h1 (by rwa [show t - 1 + 1 = t by omega])
      hw.1.ne.symm
  · exact hw.2 (mem_eset_seg_of (by omega) htj hv h1 hw.1.ne)

/-- The steps of the path off the run are kept. -/
theorem em_adj_pos (h : StepHyp G Z S x y i j) {t c d : ℕ} (ht : t < i ∨ j ≤ t)
    (hc : (tpath G S.E x y)[t]? = some c) (hd : (tpath G S.E x y)[t + 1]? = some d) :
    (toGraph (stEm G S (x, y, i, j))).Adj c d := by
  obtain ⟨-, -, hch, -, -, hnd⟩ := h.inv.tree.tpath_spec h.hx h.hy
  rw [stEm_adj]
  refine ⟨chain_getElem? hch hc hd, fun hm ↦ ?_⟩
  obtain ⟨t', a, b, h1, h2, ha, hb, -, he⟩ := mem_eset_seg hm
  have := pos_eq_of_sym2_eq hnd hc hd ha hb he
  omega

theorem em_ein (h : StepHyp G Z S x y i j) : EIn (stEm G S (x, y, i, j)) S.V :=
  fun e he ↦ h.inv.tree.ein e (stEm_sub e he)

theorem em_ein' (h : StepHyp G Z S x y i j) : EIn (stEm G S (x, y, i, j)) G.verts :=
  h.em_ein.mono h.inv.tree.sub

theorem mem_of_em_adj (h : StepHyp G Z S x y i j) {v w : ℕ}
    (hw : (toGraph (stEm G S (x, y, i, j))).Adj v w) : v ∈ S.V := by
  obtain ⟨-, hm | hm⟩ := toGraph_adj.1 hw
  · exact (h.em_ein _ hm).1
  · exact (h.em_ein _ hm).2

theorem reach_x (h : StepHyp G Z S x y i j) {a : ℕ} (ha : (tpath G S.E x y)[i]? = some a) :
    (toGraph (stEm G S (x, y, i, j))).Reachable x a := by
  obtain ⟨h0, -, -, -, -, -⟩ := h.inv.tree.tpath_spec h.hx h.hy
  exact reachable_of_pos (getElem?_zero_of_head? h0) i a (Nat.zero_le _) ha
    fun _ _ _ _ ht hc hd ↦ h.em_adj_pos (Or.inl ht) hc hd

theorem reach_y (h : StepHyp G Z S x y i j) {b : ℕ} (hb : (tpath G S.E x y)[j]? = some b) :
    (toGraph (stEm G S (x, y, i, j))).Reachable b y := by
  obtain ⟨-, hl, -, -, -, -⟩ := h.inv.tree.tpath_spec h.hx h.hy
  have := h.hj
  exact reachable_of_pos hb _ y (by omega) (getElem?_last_of_getLast? hl)
    fun _ _ _ ht _ hc hd ↦ h.em_adj_pos (Or.inr ht) hc hd

/-- **The two sides are not linked**: the first edge of the run is a bridge of `S`. -/
theorem not_reach (h : StepHyp G Z S x y i j) :
    ¬ (toGraph (stEm G S (x, y, i, j))).Reachable x y := by
  intro hr
  obtain ⟨h0, hl, hch, -, -, hnd⟩ := h.inv.tree.tpath_spec h.hx h.hy
  have hj := h.hj
  have hij := h.hij
  have ha : (tpath G S.E x y)[i]? = some (tpath G S.E x y)[i] :=
    List.getElem?_eq_getElem (by omega)
  have hb : (tpath G S.E x y)[i + 1]? = some (tpath G S.E x y)[i + 1] :=
    List.getElem?_eq_getElem (by omega)
  have hab := chain_getElem? hch ha hb
  have hpos : ∀ t c d, t ≠ i → (tpath G S.E x y)[t]? = some c →
      (tpath G S.E x y)[t + 1]? = some d →
      ((toGraph S.E).deleteEdges {s((tpath G S.E x y)[i], (tpath G S.E x y)[i + 1])}).Adj c d := by
    intro t c d hti hc hd
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨chain_getElem? hch hc hd, fun he ↦ hti (pos_eq_of_sym2_eq hnd hc hd ha hb he)⟩
  have h1 := reachable_of_pos (getElem?_zero_of_head? h0) i _ (Nat.zero_le _) ha
    fun t c d _ ht hc hd ↦ hpos t c d (by omega) hc hd
  have h2 := reachable_of_pos hb _ y (by omega) (getElem?_last_of_getLast? hl)
    fun t c d ht _ hc hd ↦ hpos t c d (by omega) hc hd
  have hle : toGraph (stEm G S (x, y, i, j)) ≤
      (toGraph S.E).deleteEdges {s((tpath G S.E x y)[i], (tpath G S.E x y)[i + 1])} := by
    intro u v huv
    rw [stEm_adj] at huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨huv.1, fun he ↦ huv.2 ?_⟩
    rw [he]
    exact mem_eset_seg_of le_rfl hij ha hb hab.ne
  exact SimpleGraph.isBridge_iff.1
    (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 h.inv.tree.acyc hab)
    ((h1.symm.trans (hr.mono hle)).trans h2.symm)

/-- **The sides cover `S`**: every vertex of `S` is on the side of `x`, on the side of `y`, or an
inner vertex of the run. -/
theorem cover (h : StepHyp G Z S x y i j) {w : ℕ} (hw : w ∈ S.V) :
    (toGraph (stEm G S (x, y, i, j))).Reachable x w ∨
      (toGraph (stEm G S (x, y, i, j))).Reachable y w ∨
      ∃ t, i < t ∧ t < j ∧ (tpath G S.E x y)[t]? = some w := by
  rcases reachable_after_delete (H' := toGraph (stEm G S (x, y, i, j)))
    (h.inv.tree.conn x h.hx w hw) with hr | ⟨u, v, huv, hnuv, hv⟩
  · exact Or.inl hr
  · have hm : s(u, v) ∈ eset (pathEdges (seg (tpath G S.E x y) i j)) := by
      by_contra hm
      exact hnuv (stEm_adj.2 ⟨huv, hm⟩)
    obtain ⟨t, c, d, hit, htj, hc, hd, -, he⟩ := mem_eset_seg hm
    have hvpos : ∃ t', i ≤ t' ∧ t' ≤ j ∧ (tpath G S.E x y)[t']? = some v := by
      rcases Sym2.eq_iff.1 he with ⟨-, hvd⟩ | ⟨-, hvc⟩
      · exact ⟨t + 1, by omega, by omega, hvd ▸ hd⟩
      · exact ⟨t, hit, by omega, hvc ▸ hc⟩
    obtain ⟨t', h1, h2, hv'⟩ := hvpos
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1
    · subst h1
      exact Or.inl ((h.reach_x hv').trans hv)
    rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · subst h2
      exact Or.inr (Or.inl ((h.reach_y hv').symm.trans hv))
    · right
      right
      have := eq_of_reachable_isolated (h.inner_iso h1 h2 hv') hv
      exact ⟨t', h1, h2, this ▸ hv'⟩

theorem mem_C1 (h : StepHyp G Z S x y i j) {w : ℕ} :
    w ∈ stC1 G S (x, y, i, j) ↔ (toGraph (stEm G S (x, y, i, j))).Reachable x w := by
  have e : hg (stEm G S (x, y, i, j)) G.verts (edgeSetOf []) = toGraph (stEm G S (x, y, i, j)) :=
    gr_eq h.em_ein'
  have hxG := h.inv.tree.sub x h.hx
  change w ∈ reach (stEm G S (x, y, i, j)) G.verts [] [x] ↔ _
  rw [mem_reach, e]
  constructor
  · rintro ⟨-, s, hs, -, hr⟩
    rw [List.mem_singleton] at hs
    exact hs ▸ hr
  · intro hr
    exact ⟨mem_of_reachable h.em_ein' hxG hr, x, List.mem_singleton_self x, hxG, hr⟩

theorem mem_C2 (h : StepHyp G Z S x y i j) {w : ℕ} :
    w ∈ stC2 G S (x, y, i, j) ↔ (toGraph (stEm G S (x, y, i, j))).Reachable y w := by
  have e : hg (stEm G S (x, y, i, j)) G.verts (edgeSetOf []) = toGraph (stEm G S (x, y, i, j)) :=
    gr_eq h.em_ein'
  have hyG := h.inv.tree.sub y h.hy
  change w ∈ reach (stEm G S (x, y, i, j)) G.verts [] [y] ↔ _
  rw [mem_reach, e]
  constructor
  · rintro ⟨-, s, hs, -, hr⟩
    rw [List.mem_singleton] at hs
    exact hs ▸ hr
  · intro hr
    exact ⟨mem_of_reachable h.em_ein' hyG hr, y, List.mem_singleton_self y, hyG, hr⟩

end StepHyp

/-- The part `Q*[x', y']` of the shortest path that the step adds. -/
def stSeg (G : MGraph) (S : Tr) (c : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  seg (stQ G c) (stIx G S c) (stIy G S c)

theorem headD_mem_of_ne_nil : ∀ {L : List ℕ} (d : ℕ), L ≠ [] → L.headD d ∈ L
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => List.mem_cons_self

theorem mem_of_mem_seg {l : List ℕ} {i j v : ℕ} (h : v ∈ seg l i j) : v ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

namespace StepHyp

variable {G : MGraph} {Z : List ℕ} {S : Tr} {x y i j : ℕ}

/-- **The positions `x'` and `y'`** on `Q*`: `x'` is the last vertex on the side of `x`, `y'` the
first one after it on the side of `y`, and the vertices strictly between are on neither side. -/
theorem ixy_spec (h : StepHyp G Z S x y i j) :
    stIx G S (x, y, i, j) < stIy G S (x, y, i, j) ∧
      stIy G S (x, y, i, j) < (gpath G x y).length ∧
      (toGraph (stEm G S (x, y, i, j))).Reachable x
        ((gpath G x y).getD (stIx G S (x, y, i, j)) 0) ∧
      (toGraph (stEm G S (x, y, i, j))).Reachable y
        ((gpath G x y).getD (stIy G S (x, y, i, j)) 0) ∧
      ∀ t, stIx G S (x, y, i, j) < t → t < stIy G S (x, y, i, j) →
        ¬ (toGraph (stEm G S (x, y, i, j))).Reachable x ((gpath G x y).getD t 0) ∧
        ¬ (toGraph (stEm G S (x, y, i, j))).Reachable y ((gpath G x y).getD t 0) := by
  have hxG := h.inv.tree.sub x h.hx
  have hyG := h.inv.tree.sub y h.hy
  obtain ⟨hq0, hql, -, -, -, -⟩ := gpath_spec h.wf h.conn hxG hyG
  have hlen : 0 < (gpath G x y).length := List.length_pos_of_mem (List.mem_of_mem_head? hq0)
  have hx0 : (gpath G x y).getD 0 0 = x := by
    rw [List.getD_eq_getElem?_getD, getElem?_zero_of_head? hq0, Option.getD_some]
  have hyl : (gpath G x y).getD ((gpath G x y).length - 1) 0 = y := by
    rw [List.getD_eq_getElem?_getD, getElem?_last_of_getLast? hql, Option.getD_some]
  have hC1 : ∀ w, (stC1 G S (x, y, i, j)).contains w = true ↔
      (toGraph (stEm G S (x, y, i, j))).Reachable x w := fun w ↦ by
    rw [List.contains_iff_mem, h.mem_C1]
  have hC2 : ∀ w, (stC2 G S (x, y, i, j)).contains w = true ↔
      (toGraph (stEm G S (x, y, i, j))).Reachable y w := fun w ↦ by
    rw [List.contains_iff_mem, h.mem_C2]
  have e1 : stIx G S (x, y, i, j) = lastIdx (stC1 G S (x, y, i, j)).contains (gpath G x y) := rfl
  obtain ⟨hix, hixP, hixmax⟩ := lastIdx_spec (P := (stC1 G S (x, y, i, j)).contains) hlen
    (by rw [hx0, hC1])
  rw [← e1] at hix hixP hixmax
  have hix' : stIx G S (x, y, i, j) < (gpath G x y).length - 1 := by
    by_contra hge
    have : stIx G S (x, y, i, j) = (gpath G x y).length - 1 := by omega
    rw [this, hyl, hC1] at hixP
    exact h.not_reach hixP
  have e2 : stIy G S (x, y, i, j) =
      firstIdxAfter (stC2 G S (x, y, i, j)).contains (gpath G x y) (stIx G S (x, y, i, j)) := rfl
  obtain ⟨hiy, hixy, hiyP, hiymin⟩ := firstIdxAfter_spec (P := (stC2 G S (x, y, i, j)).contains)
    (l := gpath G x y) (by omega) hix' (by rw [hyl, hC2])
  rw [← e2] at hiy hixy hiyP hiymin
  refine ⟨hixy, hiy, (hC1 _).1 hixP, (hC2 _).1 hiyP, fun t ht1 ht2 ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩
  · have := hixmax t ht1 (by omega)
    rw [← Bool.not_eq_true, hC1] at this
    exact this hr
  · have := hiymin t ht1 ht2
    rw [← Bool.not_eq_true, hC2] at this
    exact this hr

/-- **The added path** `Q*[x', y']`: a duplicate-free chain of `G` with at least two vertices,
from the side of `x` to the side of `y`, whose inner vertices have no edge left. -/
theorem seg_spec (h : StepHyp G Z S x y i j) :
    (stSeg G S (x, y, i, j)).Nodup ∧ 2 ≤ (stSeg G S (x, y, i, j)).length ∧
      (stSeg G S (x, y, i, j)).IsChain (toGraph G.edges).Adj ∧
      (∀ v ∈ stSeg G S (x, y, i, j), v ∈ G.verts) ∧
      (toGraph (stEm G S (x, y, i, j))).Reachable x ((stSeg G S (x, y, i, j)).headD 0) ∧
      (toGraph (stEm G S (x, y, i, j))).Reachable y ((stSeg G S (x, y, i, j)).getLastD 0) ∧
      ∀ v, IsInner (stSeg G S (x, y, i, j)) v → ∀ w,
        ¬ (toGraph (stEm G S (x, y, i, j))).Adj v w := by
  have hxG := h.inv.tree.sub x h.hx
  have hyG := h.inv.tree.sub y h.hy
  obtain ⟨-, -, hqc, -, hqs, hqn⟩ := gpath_spec h.wf h.conn hxG hyG
  obtain ⟨hixy, hiy, hrx, hry, hmid⟩ := h.ixy_spec
  have e : stSeg G S (x, y, i, j) = seg (gpath G x y) (stIx G S (x, y, i, j))
      (stIy G S (x, y, i, j)) := rfl
  have hlen := length_seg (l := gpath G x y) hixy.le hiy
  rw [e]
  refine ⟨seg_nodup hqn _ _, by omega, seg_isChain hqc _ _, fun v hv ↦ hqs v (mem_of_mem_seg hv),
    ?_, ?_, ?_⟩
  · rw [List.headD_eq_head?_getD, seg_head?, ← List.getD_eq_getElem?_getD]
    exact hrx
  · rw [List.getLastD_eq_getLast?, seg_getLast? hixy.le hiy, ← List.getD_eq_getElem?_getD]
    exact hry
  · intro v hv w hw
    obtain ⟨t', ht'⟩ := List.mem_iff_getElem?.1 hv.1
    have ht'len := (List.getElem?_eq_some_iff.1 ht').1
    have h0 : t' ≠ 0 := by
      rintro rfl
      exact hv.2.1 (by rw [List.head?_eq_getElem?]; exact ht')
    have hl : t' ≠ stIy G S (x, y, i, j) - stIx G S (x, y, i, j) := by
      rintro rfl
      apply hv.2.2
      rw [List.getLast?_eq_getElem?, hlen]
      simpa using ht'
    rw [seg_getElem? _ _ _ _ (by omega)] at ht'
    have hvd : (gpath G x y).getD (stIx G S (x, y, i, j) + t') 0 = v := by
      rw [List.getD_eq_getElem?_getD, ht', Option.getD_some]
    obtain ⟨hnx, hny⟩ := hmid (stIx G S (x, y, i, j) + t') (by omega) (by omega)
    rw [hvd] at hnx hny
    rcases h.cover (h.mem_of_em_adj hw) with hr | hr | ⟨t, hit, htj, ht⟩
    · exact hnx hr
    · exact hny hr
    · exact h.inner_iso hit htj ht w hw

/-- **Adding the path keeps the edges acyclic.** -/
theorem acyc (h : StepHyp G Z S x y i j) :
    (toGraph (stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j))).IsAcyclic := by
  obtain ⟨hn, h2, -, -, hrx, hry, hiso⟩ := h.seg_spec
  exact isAcyclic_append_path (stSeg G S (x, y, i, j)) _
    (h.inv.tree.acyc.anti (toGraph_mono stEm_sub)) hn h2
    (fun hr ↦ h.not_reach ((hrx.trans hr).trans hry.symm)) hiso

/-- In the new edge list, every vertex of `Z` is linked to `x`. -/
theorem reach_Z (h : StepHyp G Z S x y i j) {z : ℕ} (hz : z ∈ Z) :
    (toGraph (stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j))).Reachable x z := by
  obtain ⟨hn, h2, hch, -, hrx, hry, -⟩ := h.seg_spec
  have hle1 : toGraph (stEm G S (x, y, i, j)) ≤
      toGraph (stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j)) :=
    toGraph_mono fun _ hp ↦ List.mem_append_left _ hp
  have hchain : (stSeg G S (x, y, i, j)).IsChain
      (toGraph (stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j))).Adj := by
    refine isChain_iff_pathEdges.2 fun f hf ↦ ?_
    exact toGraph_adj_of_mem (List.mem_append_right _ hf) (chain_rel hch hf).ne
  have hne : stSeg G S (x, y, i, j) ≠ [] := by
    intro he
    rw [he] at h2
    simp at h2
  have hxy : (toGraph (stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j))).Reachable x y :=
    ((hrx.mono hle1).trans (chain_reachable hchain _ (headD_mem_of_ne_nil 0 hne) _
      (getLastD_mem_of_ne_nil 0 hne))).trans (hry.mono hle1).symm
  rcases h.cover (h.inv.zsub z hz) with hr | hr | ⟨t, hit, htj, ht⟩
  · exact hr.mono hle1
  · exact hxy.trans (hr.mono hle1)
  · have hm := h.run t hit htj
    rw [List.getD_eq_getElem?_getD, ht, Option.getD_some] at hm
    simp only [mkd, Bool.or_eq_false_iff] at hm
    exact absurd hz (by simpa using hm.1)

end StepHyp

/-- **One shortening step** (Lemma 9.5): from a violation, the step gives again a tree spanning `Z`
with all leaves in `Z` (`SInv`), with `|E(S')| + a ≤ |E(S)| + d` and at most `d` edges outside
`E(S)`, where `a = j - i > 2d` is the length of the run and `d = d(x, y)`. In particular the size
decreases by more than `a / 2`. -/
theorem shortenStep_spec {G : MGraph} {Z : List ℕ} {S : Tr} {x y i j : ℕ}
    (h : StepHyp G Z S x y i j) :
    SInv G Z (shortenStep G Z S (x, y, i, j)) ∧
      (eset (shortenStep G Z S (x, y, i, j)).E).card + (j - i) ≤
        (eset S.E).card + gdist G x y ∧
      (eset (shortenStep G Z S (x, y, i, j)).E \ eset S.E).card ≤ gdist G x y := by
  have hxG := h.inv.tree.sub x h.hx
  have hyG := h.inv.tree.sub y h.hy
  obtain ⟨-, -, hqc, hql, hqs, -⟩ := gpath_spec h.wf h.conn hxG hyG
  obtain ⟨-, -, hch, -, -, hnd⟩ := h.inv.tree.tpath_spec h.hx h.hy
  obtain ⟨-, -, hsc, hss, -, -, -⟩ := h.seg_spec
  have hz0 : Z.headD 0 ∈ Z := headD_mem_of_ne_nil 0 h.inv.zne
  -- the tree
  have hE : EIn (stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j)) G.verts := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact h.em_ein' e he
    · exact ⟨hss _ (mem_of_mem_pathEdges he).1, hss _ (mem_of_mem_pathEdges he).2⟩
  have hg : ∀ e ∈ stEm G S (x, y, i, j) ++ stNew G S (x, y, i, j),
      (toGraph G.edges).Adj e.1 e.2 := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact h.inv.tree.gadj e (stEm_sub e he)
    · exact chain_rel hsc he
  obtain ⟨htree, hZ, hleaves⟩ := span_spec h.wf.1 hE hg h.acyc h.inv.zne
    (fun z hz ↦ h.inv.tree.sub z (h.inv.zsub z hz))
    (fun z hz ↦ (h.reach_Z hz0).symm.trans (h.reach_Z hz))
  refine ⟨⟨htree, hZ, h.inv.zne, hleaves⟩, ?_⟩
  -- the counting
  have hsub' : eset (shortenStep G Z S (x, y, i, j)).E ⊆
      eset (stEm G S (x, y, i, j)) ∪ eset (stNew G S (x, y, i, j)) := by
    rw [← eset_append]
    exact eset_mono fun e he ↦ span_E_sublist.subset he
  have hem : eset (stEm G S (x, y, i, j)) =
      eset S.E \ eset (pathEdges (seg (tpath G S.E x y) i j)) := eset_filter_not_any _ _
  have hrs : eset (pathEdges (seg (tpath G S.E x y) i j)) ⊆ eset S.E := by
    intro e he
    obtain ⟨t, a, b, -, -, ha, hb, -, rfl⟩ := mem_eset_seg he
    exact mk_mem_eset.2 (chain_getElem? hch ha hb)
  have hrc : (eset (pathEdges (seg (tpath G S.E x y) i j))).card = j - i := by
    rw [card_eset_pathEdges (seg_nodup hnd i j), length_seg h.hij.le h.hj]
    omega
  have hnc : (eset (stNew G S (x, y, i, j))).card ≤ gdist G x y := by
    obtain ⟨hixy, hiy, -⟩ := h.ixy_spec
    have := card_eset_seg_le (gpath G x y) (stIx G S (x, y, i, j)) (stIy G S (x, y, i, j))
    have e : stNew G S (x, y, i, j) = pathEdges (seg (gpath G x y) (stIx G S (x, y, i, j))
        (stIy G S (x, y, i, j))) := rfl
    rw [e]
    omega
  refine ⟨?_, ?_⟩
  · have h1 := Finset.card_le_card hsub'
    have h2 := Finset.card_union_le (eset (stEm G S (x, y, i, j))) (eset (stNew G S (x, y, i, j)))
    have h3 := Finset.card_sdiff_of_subset hrs
    have h4 := Finset.card_le_card hrs
    rw [← hem] at h3
    omega
  · refine (Finset.card_le_card fun e he ↦ ?_).trans hnc
    rw [Finset.mem_sdiff] at he
    rcases Finset.mem_union.1 (hsub' he.1) with h1 | h1
    · rw [hem] at h1
      exact absurd (Finset.mem_sdiff.1 h1).1 he.2
    · exact h1

/-! ### The shortening loop (Lemma 9.6) -/

/-- With no violation found, the segment inequality holds in the form `RunFree`. -/
theorem runFree_of_findViol {G : MGraph} {Z : List ℕ} {S : Tr} (h : findViol G Z S = none) :
    RunFree G Z S := by
  intro x hx y hy i j hij hj hrun
  by_contra hlt
  rw [not_le] at hlt
  rw [findViol, List.find?_eq_none] at h
  apply h (x, y, i, j)
  · simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨x, hx, y, hy, i, by omega, j, hj, rfl⟩
  · simp only [isViol, runOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨hij, hj, hlt⟩, fun t _ ↦ ?_⟩
    by_cases hit : i < t ∧ t < j
    · have := hrun t hit.1 hit.2
      rw [List.getD_eq_getElem?_getD] at this
      simp [hit, this]
    · simp [hit]

/-- The bookkeeping `|X \ A| + 2 |A| ≤ 2 |X|` through one step. -/
theorem lost_step {A A' X : Finset (Sym2 ℕ)} {a d : ℕ} (h1 : A'.card + a ≤ A.card + d)
    (h2 : (A' \ A).card ≤ d) (h3 : 2 * d < a)
    (hX : (X \ A).card + 2 * A.card ≤ 2 * X.card) :
    (X \ A').card + 2 * A'.card ≤ 2 * X.card := by
  have e1 : (X \ A').card ≤ (X \ A).card + (A \ A').card := by
    refine (Finset.card_le_card fun e he ↦ ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_sdiff] at he
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    by_cases hA : e ∈ A
    · exact Or.inr ⟨hA, he.2⟩
    · exact Or.inl ⟨he.1, hA⟩
  have e2 := Finset.card_sdiff_add_card_inter A A'
  have e3 := Finset.card_sdiff_add_card_inter A' A
  have e4 : (A' ∩ A).card = (A ∩ A').card := by rw [Finset.inter_comm]
  omega

/-- The bookkeeping `|X \ A| + 2 |A| ≤ 2 |X|` at the start, for a subset. -/
theorem lost_init {A X : Finset (Sym2 ℕ)} (h : A ⊆ X) :
    (X \ A).card + 2 * A.card ≤ 2 * X.card := by
  have := Finset.card_sdiff_of_subset h
  have := Finset.card_le_card h
  omega

/-- **The shortening** (Lemma 9.6): with fuel above `|E(S)|`, `shorten` keeps `SInv`, ends with
no violation (`RunFree`, hence the segment inequality by `segment_bound`), does not grow, and keeps
the bookkeeping `|X \ E(S)| + 2 |E(S)| ≤ 2 |X|` for every edge set `X`. -/
theorem shorten_spec {G : MGraph} {Z : List ℕ} (hG : G.WF) (hc : G.IsConnected) :
    ∀ (k : ℕ) (S : Tr), SInv G Z S → (eset S.E).card < k →
      SInv G Z (shorten G Z k S) ∧ RunFree G Z (shorten G Z k S) ∧
        (eset (shorten G Z k S).E).card ≤ (eset S.E).card ∧
        ∀ X : Finset (Sym2 ℕ), (X \ eset S.E).card + 2 * (eset S.E).card ≤ 2 * X.card →
          (X \ eset (shorten G Z k S).E).card + 2 * (eset (shorten G Z k S).E).card ≤
            2 * X.card
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, S, hS, hk => by
    simp only [shorten]
    cases hf : findViol G Z S with
    | none => exact ⟨hS, runFree_of_findViol hf, le_rfl, fun X hX ↦ hX⟩
    | some c =>
      obtain ⟨x, y, i, j⟩ := c
      dsimp only
      have hstep : StepHyp G Z S x y i j :=
        stepHyp_of_viol hG hc hS (List.mem_of_find?_eq_some hf) (List.find?_some hf)
      obtain ⟨hS', hcard, hnew⟩ := shortenStep_spec hstep
      have hlong := hstep.long
      obtain ⟨h1, h2, h3, h4⟩ := shorten_spec hG hc k _ hS' (by omega)
      exact ⟨h1, h2, by omega, fun X hX ↦ h4 X (lost_step hcard hnew hlong hX)⟩

/-- A tree of `G` has fewer edges than `G` has vertices. -/
theorem IsTr.card_lt {G : MGraph} {T : Tr} (hT : IsTr G T) :
    (eset T.E).card < G.verts.length := by
  have h1 := card_eset_add_one_le hT.ein hT.acyc hT.ne
  have h2 : T.V.toFinset.card ≤ G.verts.toFinset.card :=
    Finset.card_le_card fun v hv ↦ List.mem_toFinset.2 (hT.sub v (List.mem_toFinset.1 hv))
  have h3 := List.toFinset_card_le G.verts
  omega

/-! ### The greedy `Z` and its packing (Lemma 9.8(d)) -/

/-- One step of the greedy choice of `Z`. -/
def gstep (G : MGraph) (E : EdgeList) (ρ : ℕ) (Z : List ℕ) (v : ℕ) : List ℕ :=
  if Z.all fun z ↦ ρ < tdist G E z v then Z ++ [v] else Z

theorem greedyZ_eq (G : MGraph) (T : Tr) (ρ : ℕ) :
    greedyZ G T ρ = T.V.foldl (gstep G T.E ρ) [] := rfl

theorem tdist_self {G : MGraph} {E : EdgeList} {v : ℕ} (hv : v ∈ G.verts) : tdist G E v v = 0 :=
  ldist_self hv

theorem tdist_comm (G : MGraph) (E : EdgeList) (x y : ℕ) : tdist G E x y = tdist G E y x :=
  ldist_comm _ _ _ _

/-- The invariants of the greedy choice. -/
theorem greedy_foldl {G : MGraph} {E : EdgeList} {ρ : ℕ} :
    ∀ (L Z0 : List ℕ), (∀ v ∈ L, v ∈ G.verts) → Z0.Nodup →
      (∀ a ∈ Z0, ∀ b ∈ Z0, a ≠ b → ρ < tdist G E a b) →
      (∀ z ∈ L.foldl (gstep G E ρ) Z0, z ∈ Z0 ∨ z ∈ L) ∧
        (∀ z ∈ Z0, z ∈ L.foldl (gstep G E ρ) Z0) ∧ (L.foldl (gstep G E ρ) Z0).Nodup ∧
        (∀ a ∈ L.foldl (gstep G E ρ) Z0, ∀ b ∈ L.foldl (gstep G E ρ) Z0, a ≠ b →
          ρ < tdist G E a b) ∧
        ∀ v ∈ L, ∃ z ∈ L.foldl (gstep G E ρ) Z0, tdist G E z v ≤ ρ
  | [], Z0, _, hn, hf => by
    simp only [List.foldl_nil, List.not_mem_nil, or_false]
    exact ⟨fun z hz ↦ hz, fun z hz ↦ hz, hn, hf, fun v hv ↦ hv.elim⟩
  | v :: L, Z0, hL, hn, hf => by
    have hv : v ∈ G.verts := hL v List.mem_cons_self
    have hstep : (∀ z ∈ gstep G E ρ Z0 v, z ∈ Z0 ∨ z = v) ∧ (∀ z ∈ Z0, z ∈ gstep G E ρ Z0 v) ∧
        (gstep G E ρ Z0 v).Nodup ∧
        (∀ a ∈ gstep G E ρ Z0 v, ∀ b ∈ gstep G E ρ Z0 v, a ≠ b → ρ < tdist G E a b) ∧
        ∃ z ∈ gstep G E ρ Z0 v, tdist G E z v ≤ ρ := by
      unfold gstep
      split_ifs with hall
      · rw [List.all_eq_true] at hall
        have hall' : ∀ z ∈ Z0, ρ < tdist G E z v := fun z hz ↦ by simpa using hall z hz
        have hvZ : v ∉ Z0 := fun hvZ ↦ by
          have := hall' v hvZ
          rw [tdist_self hv] at this
          omega
        refine ⟨fun z hz ↦ by simpa using hz, fun z hz ↦ List.mem_append_left _ hz, ?_, ?_,
          v, by simp, by rw [tdist_self hv]; omega⟩
        · rw [List.nodup_append]
          exact ⟨hn, List.nodup_singleton v, fun a ha b hb ↦ by
            rw [List.mem_singleton] at hb
            rintro rfl
            exact hvZ (hb ▸ ha)⟩
        · intro a ha b hb hab
          simp only [List.mem_append, List.mem_singleton] at ha hb
          rcases ha with ha | rfl <;> rcases hb with hb | rfl
          · exact hf a ha b hb hab
          · exact hall' a ha
          · rw [tdist_comm]
            exact hall' b hb
          · exact absurd rfl hab
      · refine ⟨fun z hz ↦ Or.inl hz, fun z hz ↦ hz, hn, hf, ?_⟩
        by_contra hno
        push Not at hno
        exact hall (List.all_eq_true.2 fun z hz ↦ by simpa using hno z hz)
    obtain ⟨s1, s2, s3, s4, z, hz, hzv⟩ := hstep
    obtain ⟨i1, i2, i3, i4, i5⟩ :=
      greedy_foldl L (gstep G E ρ Z0 v) (fun w hw ↦ hL w (List.mem_cons_of_mem _ hw)) s3 s4
    rw [List.foldl_cons]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ i2 w (s2 w hw), i3, i4, fun w hw ↦ ?_⟩
    · rcases i1 w hw with h | h
      · rcases s1 w h with h | rfl
        · exact Or.inl h
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨z, i2 z hz, hzv⟩
      · exact i5 w hw

/-- **The greedy `Z`**: vertices of `T`, without repetition, at pairwise tree distance `> ρ`, with
every vertex of `T` within tree distance `ρ` of `Z`. -/
theorem greedyZ_spec {G : MGraph} {T : Tr} (hT : IsTr G T) (ρ : ℕ) :
    (∀ z ∈ greedyZ G T ρ, z ∈ T.V) ∧ (greedyZ G T ρ).Nodup ∧ greedyZ G T ρ ≠ [] ∧
      (∀ a ∈ greedyZ G T ρ, ∀ b ∈ greedyZ G T ρ, a ≠ b → ρ < tdist G T.E a b) ∧
      ∀ v ∈ T.V, ∃ z ∈ greedyZ G T ρ, tdist G T.E z v ≤ ρ := by
  rw [greedyZ_eq]
  obtain ⟨h1, -, h3, h4, h5⟩ := greedy_foldl (G := G) (E := T.E) (ρ := ρ) T.V [] hT.sub
    List.nodup_nil (by simp)
  refine ⟨fun z hz ↦ by simpa using h1 z hz, h3, ?_, h4, h5⟩
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hT.ne
  obtain ⟨z, hz, -⟩ := h5 v hv
  exact List.ne_nil_of_mem hz

/-- Along a chain of a tree from `z`, the entry at position `t` is within tree distance `t`. -/
theorem tdist_chain_le {G : MGraph} {T : Tr} (hT : IsTr G T) {l : List ℕ}
    (hl : l.IsChain (toGraph T.E).Adj) {z : ℕ} (hz : l[0]? = some z) (hzG : z ∈ G.verts) :
    ∀ t w, l[t]? = some w → tdist G T.E z w ≤ t
  | 0, w, hw => by
    rw [hz, Option.some.injEq] at hw
    subst hw
    rw [tdist_self hzG]
  | t + 1, w, hw => by
    have ht : t < l.length := by have := (List.getElem?_eq_some_iff.1 hw).1; omega
    have hu : l[t]? = some l[t] := List.getElem?_eq_getElem ht
    have ih := tdist_chain_le hT hl hz hzG t _ hu
    have hadj := chain_getElem? hl hu hw
    have h1 := ldist_triangle T.E G.verts [z] l[t] w
    have h2 : ldist T.E G.verts [l[t]] w ≤ 1 := by
      apply ldist_le_one_of_adj
      rw [hT.gr_eq]
      exact hadj.symm
    unfold tdist at ih ⊢
    omega

/-- **The packing of `Z`**: with at least two vertices in `Z`, the tree balls of radius `⌊ρ/2⌋`
around the vertices of `Z` are disjoint and have `⌊ρ/2⌋ + 1` vertices each. -/
theorem packing {G : MGraph} {T : Tr} (hT : IsTr G T) {ρ : ℕ} {Z : List ℕ}
    (hZ : ∀ z ∈ Z, z ∈ T.V) (hn : Z.Nodup)
    (hfar : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ρ < tdist G T.E a b) (h2 : 2 ≤ Z.length) :
    Z.length * (ρ / 2 + 1) ≤ T.V.length := by
  have hother : ∀ z ∈ Z, ∃ z' ∈ Z, z' ≠ z := by
    match Z, hn, h2 with
    | a :: b :: rest, hn, _ =>
      have hab : a ≠ b := fun he ↦ (List.nodup_cons.1 hn).1 (he ▸ List.mem_cons_self)
      intro z _
      by_cases hza : z = a
      · exact ⟨b, by simp, hza ▸ hab.symm⟩
      · exact ⟨a, List.mem_cons_self, Ne.symm hza⟩
  have hball : ∀ z ∈ Z, ∃ B : Finset ℕ, B.card = ρ / 2 + 1 ∧ B ⊆ T.V.toFinset ∧
      ∀ w ∈ B, tdist G T.E z w ≤ ρ / 2 := by
    intro z hz
    obtain ⟨z', hz', hne⟩ := hother z hz
    obtain ⟨h0, -, hch, hlen, hsub, hnd⟩ := hT.tpath_spec (hZ z hz) (hZ z' hz')
    have hd := hfar z hz z' hz' hne.symm
    refine ⟨((tpath G T.E z z').take (ρ / 2 + 1)).toFinset, ?_, ?_, ?_⟩
    · rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
      omega
    · intro w hw
      exact List.mem_toFinset.2 (hsub w (List.mem_of_mem_take (List.mem_toFinset.1 hw)))
    · intro w hw
      obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 (List.mem_toFinset.1 hw)
      have htl := (List.getElem?_eq_some_iff.1 ht).1
      rw [List.length_take] at htl
      rw [List.getElem?_take_of_lt (by omega)] at ht
      have := tdist_chain_le hT hch (getElem?_zero_of_head? h0) (hT.sub z (hZ z hz)) t w ht
      omega
  choose! B hB using hball
  have hdisj : (↑Z.toFinset : Set ℕ).PairwiseDisjoint B := by
    intro z1 hz1 z2 hz2 hne
    simp only [Finset.mem_coe, List.mem_toFinset] at hz1 hz2
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (hB z1 hz1).2.2 w hw1
    have h2 := (hB z2 hz2).2.2 w hw2
    have h3 := ldist_triangle T.E G.verts [z1] w z2
    have h4 := hfar z1 hz1 z2 hz2 hne
    rw [tdist_comm] at h2
    unfold tdist at h1 h2 h4
    omega
  have hcard := Finset.card_biUnion hdisj
  rw [Finset.sum_congr rfl fun z hz ↦ (hB z (List.mem_toFinset.1 hz)).1, Finset.sum_const,
    smul_eq_mul, List.toFinset_card_of_nodup hn] at hcard
  have hsub : Z.toFinset.biUnion B ⊆ T.V.toFinset := by
    intro w hw
    obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.1 hw
    exact (hB z (List.mem_toFinset.1 hz)).2.1 hwz
  have := Finset.card_le_card hsub
  have := List.toFinset_card_le T.V
  omega

/-- **The packing of the greedy `Z`** (Lemma 9.8(d)): if `|Z| ≥ 2` then `|Z| ρ < 2 |V(T)|`. -/
theorem greedyZ_packing {G : MGraph} {T : Tr} (hT : IsTr G T) (ρ : ℕ)
    (h2 : 2 ≤ (greedyZ G T ρ).length) :
    (greedyZ G T ρ).length * (ρ / 2 + 1) ≤ T.V.length ∧
      (greedyZ G T ρ).length * ρ < 2 * T.V.length := by
  obtain ⟨h1, hn, -, hfar, -⟩ := greedyZ_spec hT ρ
  have hp := packing hT h1 hn hfar h2
  refine ⟨hp, ?_⟩
  have : ρ < 2 * (ρ / 2 + 1) := by omega
  calc (greedyZ G T ρ).length * ρ < (greedyZ G T ρ).length * (2 * (ρ / 2 + 1)) :=
        Nat.mul_lt_mul_of_pos_left this (by omega)
    _ = 2 * ((greedyZ G T ρ).length * (ρ / 2 + 1)) := by ring
    _ ≤ 2 * T.V.length := by omega

end GraphicTSP.Decomp
