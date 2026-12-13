module

public import GraphicTSP.Reduce.Tests
public import GraphicTSP.Found.Graph.Bfs
public import GraphicTSP.Reduce.Greedy

/-!
# The split test of the reduction (Lemma 3.14(b))

The reduction splits a graph at a connected set `S` of at most five vertices when the components
of `G − S` can be grouped into two sides of at least `K` vertices each. This file computes the
components and finds such a split by enumeration.

* **Components** (`compsIn H`): for every vertex that is its own label under `MGraph.compLabel`
  (the first vertex of its component in the order of `H.verts`), the vertices with that label.
  They partition the vertices (`mem_flatten_compsIn`, `nodup_flatten_compsIn`), each is linked
  (`linked_of_mem_compsIn`) and closed under linkage (`mem_compsIn_of_linked`).
* **Components of `G − S`** (`compsOf G S`): the components of `G.induce (outside G S)`, where
  `outside G S` lists the vertices outside `S`. Linkage in the induced graph is linkage in `G`
  by the edges avoiding `S` (`linked_outside_iff`).
* **The test** `findSeparator K G`: the first sublist `S` of `G.verts` with one to five vertices,
  connected, whose components pass the greedy rule `greedySplit K` (`Reduce/Greedy.lean`);
  the sides are the concatenations of the two groups. `findSeparator_some` gives a split
  (`IsSplit`) with the bounds of the split step; `findSeparator_none` gives `NoSplit K G` when `G`
  has at least `3K + 3` vertices (the greedy rule is exact there, `greedy_exact`).
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

/-! ### Components of a graph -/

/-- The components of `H`, each listed once (keyed by its first vertex in `H.verts`). -/
def compsIn (H : MGraph) : List (List ℕ) :=
  (H.verts.filter fun r ↦ H.compLabel H.allSel r == r).map fun r ↦
    H.verts.filter fun u ↦ H.compLabel H.allSel u == r

section CompsIn

variable {H : MGraph}

theorem compLabel_mem (hH : H.WF) {v : ℕ} (hv : v ∈ H.verts) :
    H.compLabel H.allSel v ∈ H.verts := by
  by_cases h : v = H.compLabel H.allSel v
  · exact h ▸ hv
  · exact (Linked.mem_verts hH (linked_compLabel hH hv) h).2

theorem compLabel_compLabel (hH : H.WF) {v : ℕ} (hv : v ∈ H.verts) :
    H.compLabel H.allSel (H.compLabel H.allSel v) = H.compLabel H.allSel v :=
  (compLabel_eq_iff hH (compLabel_mem hH hv) hv).2 (linked_compLabel hH hv).symm

theorem mem_compsIn {c : List ℕ} : c ∈ compsIn H ↔ ∃ r ∈ H.verts, H.compLabel H.allSel r = r ∧
    c = H.verts.filter fun u ↦ H.compLabel H.allSel u == r := by
  simp only [compsIn, List.mem_map, List.mem_filter, beq_iff_eq, and_assoc]
  exact ⟨fun ⟨r, h1, h2, h3⟩ ↦ ⟨r, h1, h2, h3.symm⟩, fun ⟨r, h1, h2, h3⟩ ↦ ⟨r, h1, h2, h3.symm⟩⟩

theorem mem_flatten_compsIn (hH : H.WF) {v : ℕ} : v ∈ (compsIn H).flatten ↔ v ∈ H.verts := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨c, hc, hv⟩
    obtain ⟨r, -, -, rfl⟩ := mem_compsIn.1 hc
    exact (List.mem_filter.1 hv).1
  · intro hv
    refine ⟨_, mem_compsIn.2 ⟨_, compLabel_mem hH hv, compLabel_compLabel hH hv, rfl⟩, ?_⟩
    simpa using hv

theorem nodup_flatten_compsIn (hH : H.WF) : (compsIn H).flatten.Nodup := by
  refine List.nodup_flatten.2 ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨r, -, -, rfl⟩ := mem_compsIn.1 hc
    exact hH.1.filter _
  · unfold compsIn
    rw [List.pairwise_map]
    refine ((hH.1.filter _).imp fun {r₁ r₂} hne ↦ ?_)
    intro u h₁ h₂
    simp only [List.mem_filter, beq_iff_eq] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

theorem linked_of_mem_compsIn (hH : H.WF) {c : List ℕ} (hc : c ∈ compsIn H) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ c) : H.Linked (H.edgeSet H.allSel) u v := by
  obtain ⟨r, -, -, rfl⟩ := mem_compsIn.1 hc
  simp only [List.mem_filter, beq_iff_eq] at hu hv
  exact (compLabel_eq_iff hH hu.1 hv.1).1 (hu.2.trans hv.2.symm)

theorem mem_compsIn_of_linked (hH : H.WF) {c : List ℕ} (hc : c ∈ compsIn H) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ H.verts) (h : H.Linked (H.edgeSet H.allSel) u v) : v ∈ c := by
  obtain ⟨r, -, -, rfl⟩ := mem_compsIn.1 hc
  simp only [List.mem_filter, beq_iff_eq] at hu ⊢
  exact ⟨hv, ((compLabel_eq_iff hH hu.1 hv).2 h).symm.trans hu.2⟩

end CompsIn

/-! ### Components of `G − S` -/

/-- The vertices of `G` outside `S`. -/
def outside (G : MGraph) (S : List ℕ) : List ℕ := G.verts.filter fun v ↦ v ∉ S

/-- The components of `G − S`. -/
def compsOf (G : MGraph) (S : List ℕ) : List (List ℕ) := compsIn (G.induce (outside G S))

variable {G : MGraph} {S S' : List ℕ}

theorem mem_outside {v : ℕ} : v ∈ outside G S ↔ v ∈ G.verts ∧ v ∉ S := by
  simp [outside]

theorem outside_congr (h : ∀ v, v ∈ S ↔ v ∈ S') : outside G S = outside G S' := by
  unfold outside
  simp only [h]

theorem compsOf_congr (h : ∀ v, v ∈ S ↔ v ∈ S') : compsOf G S = compsOf G S' := by
  rw [compsOf, compsOf, outside_congr h]

theorem mem_induce_outside {v : ℕ} : v ∈ (G.induce (outside G S)).verts ↔ v ∈ G.verts ∧ v ∉ S := by
  rw [MGraph.mem_induce_verts, mem_outside]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Linkage in `G − S` is linkage in `G` by the edges inside the vertices outside `S`. -/
theorem linked_outside_iff {u v : ℕ} :
    (G.induce (outside G S)).Linked ((G.induce (outside G S)).edgeSet
      (G.induce (outside G S)).allSel) u v ↔ G.Linked (G.IsInside (outside G S)) u v := by
  rw [linked_allSel, ← linked_induce_iff (S := G.IsInside (outside G S)) (fun _ h ↦ h)]
  exact linked_congr fun j ↦ iff_of_true trivial (isInside_induceEdge j)

/-- The edges inside the vertices outside `S` avoid `S`. -/
theorem not_mem_of_isInside_outside {e : G.Edge} (he : G.IsInside (outside G S) e) :
    (G.ends e).1 ∉ S ∧ (G.ends e).2 ∉ S :=
  ⟨(mem_outside.1 he.1).2, (mem_outside.1 he.2).2⟩

theorem mem_flatten_compsOf (hG : G.WF) {v : ℕ} :
    v ∈ (compsOf G S).flatten ↔ v ∈ G.verts ∧ v ∉ S := by
  rw [compsOf, mem_flatten_compsIn (hG.induce _), mem_induce_outside]

theorem nodup_flatten_compsOf (hG : G.WF) : (compsOf G S).flatten.Nodup :=
  nodup_flatten_compsIn (hG.induce _)

theorem linked_of_mem_compsOf (hG : G.WF) {c : List ℕ} (hc : c ∈ compsOf G S) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ c) : G.Linked (G.IsInside (outside G S)) u v :=
  linked_outside_iff.1 (linked_of_mem_compsIn (hG.induce _) hc hu hv)

theorem mem_compsOf_of_linked (hG : G.WF) {c : List ℕ} (hc : c ∈ compsOf G S) {u v : ℕ}
    (hu : u ∈ c) (hv : v ∈ G.verts) (hvS : v ∉ S)
    (h : G.Linked (G.IsInside (outside G S)) u v) : v ∈ c :=
  mem_compsIn_of_linked (hG.induce _) hc hu (mem_induce_outside.2 ⟨hv, hvS⟩)
    (linked_outside_iff.2 h)

/-- The components of `G − S` have `|V| − |S|` vertices in all. -/
theorem total_compsOf (hG : G.WF) (hS : S.Nodup) (hSV : S ⊆ G.verts) :
    total (compsOf G S) + S.length = G.card := by
  rw [← length_flatten_eq_total]
  have hp : (compsOf G S).flatten.Perm (outside G S) :=
    (List.perm_ext_iff_of_nodup (nodup_flatten_compsOf hG) (hG.1.filter _)).2 fun v ↦
      (mem_flatten_compsOf hG).trans mem_outside.symm
  rw [hp.length_eq]
  exact length_filter_not_mem hG.1 hS hSV

/-! ### The split test -/

variable (G) in
/-- `S` is a candidate separator: nonempty, connected, and the greedy rule splits its
components. -/
def sepB (K : ℕ) (S : List ℕ) : Bool :=
  !S.isEmpty && MGraph.connSetB (G, S) && (greedySplit K (compsOf G S)).isSome

/-- **The split test**: the first sublist `S` of `G.verts` with at most five vertices passing
`sepB`, with the two sides of the greedy rule. -/
def findSeparator (K : ℕ) (G : MGraph) : Option (List ℕ × List ℕ × List ℕ) :=
  (Search.firstSat (fun S ↦ sepB G K S = true) (Enum.subsetsUpTo G.verts 5)).bind fun S ↦
    (greedySplit K (compsOf G S)).map fun PQ ↦ (S, PQ.1.flatten, PQ.2.flatten)

/-- The two groups of a split of the components give a split of `G`. -/
theorem isSplit_of_groups (hG : G.WF) (hS : S.Nodup) (hSV : S ⊆ G.verts) (hc : G.ConnSet S)
    {P Q : List (List ℕ)} (hPQ : (P ++ Q).Perm (compsOf G S)) (hP : P.flatten ≠ [])
    (hQ : Q.flatten ≠ []) : IsSplit G S P.flatten Q.flatten := by
  have hfl : (P ++ Q).flatten.Perm (compsOf G S).flatten := hPQ.flatten
  have hnd : (P.flatten ++ Q.flatten).Nodup := by
    rw [← List.flatten_append]
    exact hfl.nodup_iff.2 (nodup_flatten_compsOf hG)
  have hmem : ∀ v, v ∈ P.flatten ∨ v ∈ Q.flatten ↔ v ∈ G.verts ∧ v ∉ S := fun v ↦ by
    rw [← List.mem_append, ← List.flatten_append, hfl.mem_iff, mem_flatten_compsOf hG]
  have hinP : ∀ v ∈ P.flatten, v ∈ G.verts ∧ v ∉ S := fun v hv ↦ (hmem v).1 (Or.inl hv)
  have hinQ : ∀ v ∈ Q.flatten, v ∈ G.verts ∧ v ∉ S := fun v hv ↦ (hmem v).1 (Or.inr hv)
  have hdisj : ∀ v ∈ P.flatten, v ∉ Q.flatten := fun v hv hv' ↦
    (List.nodup_append.1 hnd).2.2 v hv v hv' rfl
  -- an edge from a group stays in it
  have hclosed : ∀ (R : List (List ℕ)), (∀ c ∈ R, c ∈ compsOf G S) → ∀ e : G.Edge,
      (G.ends e).1 ∈ R.flatten → (G.ends e).2 ∉ S → (G.ends e).2 ∈ R.flatten := by
    intro R hR e h1 h2
    obtain ⟨c, hcR, h1c⟩ := List.mem_flatten.1 h1
    have h1S : (G.ends e).1 ∉ S := by
      have := (mem_flatten_compsOf hG).1 (List.mem_flatten.2 ⟨c, hR c hcR, h1c⟩)
      exact this.2
    have hin : G.IsInside (outside G S) e :=
      ⟨mem_outside.2 ⟨hG.fst_mem e, h1S⟩, mem_outside.2 ⟨hG.snd_mem e, h2⟩⟩
    exact List.mem_flatten.2 ⟨c, hcR, mem_compsOf_of_linked hG (hR c hcR) h1c (hG.snd_mem e) h2
      (linked_ends hin)⟩
  have hPc : ∀ c ∈ P, c ∈ compsOf G S := fun c hc ↦ hPQ.subset (List.mem_append_left _ hc)
  have hQc : ∀ c ∈ Q, c ∈ compsOf G S := fun c hc ↦ hPQ.subset (List.mem_append_right _ hc)
  exact {
    nodupS := hS
    nodupA := (List.nodup_append.1 hnd).1
    nodupB := (List.nodup_append.1 hnd).2.1
    subS := hSV
    subA := fun v hv ↦ (hinP v hv).1
    subB := fun v hv ↦ (hinQ v hv).1
    connS := hc
    cover := fun v hv ↦ by
      by_cases hvS : v ∈ S
      · exact Or.inl hvS
      · exact Or.inr ((hmem v).2 ⟨hv, hvS⟩)
    disjAS := fun v hv ↦ (hinP v hv).2
    disjBS := fun v hv ↦ (hinQ v hv).2
    disjAB := hdisj
    noEdge := fun e ↦ ⟨fun ⟨h1, h2⟩ ↦ hdisj _ (hclosed P hPc e h1 (hinQ _ h2).2) h2,
      fun ⟨h1, h2⟩ ↦ hdisj _ h2 (hclosed Q hQc e h1 (hinP _ h2).2)⟩
    neA := hP
    neB := hQ }

/-- **A found separator** gives a split with the bounds of the split step. -/
theorem findSeparator_some (hG : G.WF) {K : ℕ} (hK : 1 ≤ K) {A B : List ℕ}
    (h : findSeparator K G = some (S, A, B)) :
    IsSplit G S A B ∧ 1 ≤ S.length ∧ S.length ≤ 5 ∧ K ≤ A.length ∧ K ≤ B.length := by
  obtain ⟨S₀, hS₀, hPQ⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨P, Q⟩, hg, he⟩ := Option.map_eq_some_iff.1 hPQ
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hmem := Search.mem_of_firstSat hS₀
  rw [Enum.mem_subsetsUpTo] at hmem
  obtain ⟨h5, hsub⟩ := hmem
  have hs : sepB G K S₀ = true := Search.sat_of_firstSat (p := fun S ↦ sepB G K S = true) hS₀
  simp only [sepB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    connSetB_iff hG] at hs
  obtain ⟨⟨hne, hc⟩, -⟩ := hs
  obtain ⟨hperm, hKP, hKQ⟩ := greedySplit_spec hg
  have hA : K ≤ P.flatten.length := by rw [length_flatten_eq_total]; exact hKP
  have hB : K ≤ Q.flatten.length := by rw [length_flatten_eq_total]; exact hKQ
  refine ⟨isSplit_of_groups hG (hG.1.sublist hsub) hsub.subset hc hperm ?_ ?_, ?_, h5, hA, hB⟩
  · exact List.ne_nil_of_length_pos (by omega)
  · exact List.ne_nil_of_length_pos (by omega)
  · exact List.length_pos_of_ne_nil hne

/-- **No separator found**: no split at a connected set of at most five vertices with sides of at
least `K` vertices, once `G` has at least `3K + 3` vertices. -/
theorem findSeparator_none (hG : G.WF) {K : ℕ} (hn : 3 * K + 3 ≤ G.card)
    (h : findSeparator K G = none) : NoSplit K G := by
  intro S A B hsplit h5 hA hB
  set S₀ := G.verts.filter fun x ↦ S.contains x
  have hmem := mem_filter_contains hsplit.subS
  have hlen : S₀.length = S.length := length_filter_contains hG.1 hsplit.nodupS hsplit.subS
  have hS₀ : S₀ ∈ Enum.subsetsUpTo G.verts 5 := Enum.filter_mem_subsetsUpTo _ _ (hlen ▸ h5)
  -- the greedy rule splits the components of `G − S`
  have hcomps : compsOf G S₀ = compsOf G S := compsOf_congr hmem
  set C := compsOf G S
  have htot : total C + S.length = G.card := total_compsOf hG hsplit.nodupS hsplit.subS
  set P := C.filter fun c ↦ c.all fun x ↦ A.contains x
  set Q := C.filter fun c ↦ !(c.all fun x ↦ A.contains x)
  have hPQ : (P ++ Q).Perm C := List.filter_append_perm _ _
  have hside : ∀ c ∈ C, ∀ a ∈ c, a ∈ A → ∀ x ∈ c, x ∈ A := fun c hc a ha haA x hx ↦
    hsplit.mem_of_linked hG (fun _ he ↦ not_mem_of_isInside_outside he)
      (linked_of_mem_compsOf hG hc ha hx) haA
  have hcover : ∀ v ∈ A ++ B, ∃ c ∈ C, v ∈ c := fun v hv ↦ by
    have hv' : v ∈ G.verts ∧ v ∉ S := by
      rcases List.mem_append.1 hv with hv | hv
      · exact ⟨hsplit.subA hv, hsplit.disjAS v hv⟩
      · exact ⟨hsplit.subB hv, hsplit.disjBS v hv⟩
    exact List.mem_flatten.1 ((mem_flatten_compsOf hG).2 hv')
  have hAP : A ⊆ P.flatten := fun a ha ↦ by
    obtain ⟨c, hc, hac⟩ := hcover a (List.mem_append_left _ ha)
    refine List.mem_flatten.2 ⟨c, List.mem_filter.2 ⟨hc, ?_⟩, hac⟩
    simp only [List.all_eq_true, List.contains_iff_mem]
    exact hside c hc a hac ha
  have hBQ : B ⊆ Q.flatten := fun b hb ↦ by
    obtain ⟨c, hc, hbc⟩ := hcover b (List.mem_append_right _ hb)
    refine List.mem_flatten.2 ⟨c, List.mem_filter.2 ⟨hc, ?_⟩, hbc⟩
    cases hall : c.all fun x ↦ A.contains x
    · rfl
    · simp only [List.all_eq_true, List.contains_iff_mem] at hall
      exact absurd hb (hsplit.disjAB b (hall b hbc))
  have hndPQ : (P.flatten ++ Q.flatten).Nodup := by
    rw [← List.flatten_append]
    exact hPQ.flatten.nodup_iff.2 (nodup_flatten_compsOf hG)
  have hKP : K ≤ total P := by
    rw [← length_flatten_eq_total]
    exact hA.trans (length_le_of_subset hsplit.nodupA hAP)
  have hKQ : K ≤ total Q := by
    rw [← length_flatten_eq_total]
    exact hB.trans (length_le_of_subset hsplit.nodupB hBQ)
  have hsome : (greedySplit K C).isSome :=
    (greedy_exact (by omega)).2 ⟨P, Q, hPQ, hKP, hKQ⟩
  -- so `S₀` passes the test
  have hsep : sepB G K S₀ = true := by
    simp only [sepB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      connSetB_iff hG, hcomps]
    refine ⟨⟨?_, (connSet_congr hmem).2 hsplit.connS⟩, hsome⟩
    exact List.ne_nil_of_length_pos (by rw [hlen]; exact List.length_pos_of_ne_nil hsplit.connS.1)
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 (Search.isSome_firstSat.2 ⟨S₀, hS₀, hsep⟩ :
    (Search.firstSat (fun S ↦ sepB G K S = true) (Enum.subsetsUpTo G.verts 5)).isSome)
  have hTs : sepB G K T = true := Search.sat_of_firstSat (p := fun S ↦ sepB G K S = true) hT
  simp only [sepB, Bool.and_eq_true] at hTs
  obtain ⟨PQ, hPQ'⟩ := Option.isSome_iff_exists.1 hTs.2
  have : findSeparator K G = some (T, PQ.1.flatten, PQ.2.flatten) := by
    rw [findSeparator, hT, Option.bind_some, hPQ', Option.map_some]
  rw [h] at this
  cases this

end GraphicTSP.Reduce
