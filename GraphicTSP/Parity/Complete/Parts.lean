module

public import GraphicTSP.Parity.Complete.Defs

/-!
# The completion: parts, core edges and part edges (Lemma 9.14)

Structural facts about a valid decomposition `P` of `G` (`PDec.Valid`, Definition 9.3) used by
every step of the completion.

* Membership: `mem_J0`, `mem_B`, `mem_R`; boundary vertices lie in `R` (`mem_R_of_mem_B`) and
  parts are disjoint (`not_mem_I_of_ne`).
* Edges: `IsCoreE` (both ends in `R`) and `IsPartE p` (an end in the interior of `p`), with their
  list forms `coreIdx` and `partEdges`. A part edge has both ends in its part
  (`IsPartE.ends_mem_I`); every edge is a core edge or a part edge of exactly one part
  (`isCoreE_or_isPartE`, `not_isPartE_of_isCoreE`, `IsPartE.unique`); every edge at a vertex of
  `R` off the boundary is a core edge (`isCoreE_of_incident`).
* Restrictions `resCore` and `resPE` split every multiset (`eq_resCore_add_sum`).
* Counting: `two_mul_length_parts_le` (each part has two nonempty boundary sides).
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### Membership -/

theorem pt_eq {j : ℕ} (hj : j < P.parts.length) : pt P j = P.parts[j] := by
  simp [pt, List.getElem?_eq_getElem hj]

theorem pt_mem {j : ℕ} (hj : j < P.parts.length) : pt P j ∈ P.parts := by
  rw [pt_eq hj]; exact List.getElem_mem hj

theorem mem_interior {p : Part} {v : ℕ} : v ∈ interior p ↔ v ∈ p.I ∧ v ∉ p.Bm ∧ v ∉ p.Bp := by
  simp [interior]

theorem mem_J0 {v : ℕ} : v ∈ P.J0 ↔ ∃ j < P.parts.length, v ∈ interior (pt P j) := by
  unfold PDec.J0
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, hj, by rw [pt_eq hj]; exact hv⟩
  · rintro ⟨j, hj, hv⟩
    exact ⟨pt P j, pt_mem hj, hv⟩

theorem mem_B {v : ℕ} : v ∈ P.B ↔ ∃ j < P.parts.length, v ∈ (pt P j).Bm ∨ v ∈ (pt P j).Bp := by
  unfold PDec.B
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hv⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨j, hj, by rw [pt_eq hj]; exact List.mem_append.1 hv⟩
  · rintro ⟨j, hj, hv⟩
    exact ⟨pt P j, pt_mem hj, List.mem_append.2 hv⟩

theorem mem_R {v : ℕ} : v ∈ P.R G ↔ v ∈ G.verts ∧ v ∉ P.J0 := by
  simp [PDec.R]

variable (hP : P.Valid G q C)
include hP

/-- Distinct parts are disjoint. -/
theorem not_mem_I_of_ne {j j' : ℕ} (hj : j < P.parts.length) (hj' : j' < P.parts.length)
    (hne : j ≠ j') {v : ℕ} (hv : v ∈ (pt P j).I) : v ∉ (pt P j').I := by
  have hd := List.pairwise_iff_getElem.1 hP.disj
  rw [pt_eq hj] at hv
  rw [pt_eq hj']
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact fun hv' ↦ List.disjoint_left.1 (hd j j' hj hj' h) hv hv'
  · exact fun hv' ↦ List.disjoint_left.1 (hd j' j hj' hj h) hv' hv

theorem part_props {j : ℕ} (hj : j < P.parts.length) :
    (pt P j).I.Nodup ∧ (pt P j).I ⊆ G.verts ∧ (pt P j).I.length ≤ C ∧ (pt P j).Bm ⊆ (pt P j).I ∧
      (pt P j).Bp ⊆ (pt P j).I ∧ (pt P j).Bm.Disjoint (pt P j).Bp ∧ (pt P j).Bm ≠ [] ∧
      (pt P j).Bp ≠ [] :=
  hP.part _ (pt_mem hj)

theorem mem_I_of_mem_Bm {j : ℕ} (hj : j < P.parts.length) {v : ℕ} (hv : v ∈ (pt P j).Bm) :
    v ∈ (pt P j).I := (part_props hP hj).2.2.2.1 hv

theorem mem_I_of_mem_Bp {j : ℕ} (hj : j < P.parts.length) {v : ℕ} (hv : v ∈ (pt P j).Bp) :
    v ∈ (pt P j).I := (part_props hP hj).2.2.2.2.1 hv

theorem mem_verts_of_mem_I {j : ℕ} (hj : j < P.parts.length) {v : ℕ} (hv : v ∈ (pt P j).I) :
    v ∈ G.verts := (part_props hP hj).2.1 hv

/-- A boundary vertex is in no interior. -/
theorem not_mem_J0_of_mem_B {v : ℕ} (hv : v ∈ P.B) : v ∉ P.J0 := by
  rw [mem_B] at hv
  obtain ⟨j, hj, hvj⟩ := hv
  rw [mem_J0]
  rintro ⟨j', hj', hv'⟩
  rw [mem_interior] at hv'
  have hvI : v ∈ (pt P j).I := hvj.elim (mem_I_of_mem_Bm hP hj) (mem_I_of_mem_Bp hP hj)
  by_cases hjj : j = j'
  · subst hjj
    rcases hvj with h | h
    · exact hv'.2.1 h
    · exact hv'.2.2 h
  · exact not_mem_I_of_ne hP hj hj' hjj hvI hv'.1

/-- Boundary vertices are in `R`. -/
theorem mem_R_of_mem_B {v : ℕ} (hv : v ∈ P.B) : v ∈ P.R G := by
  rw [mem_R]
  refine ⟨?_, not_mem_J0_of_mem_B hP hv⟩
  obtain ⟨j, hj, hvj⟩ := mem_B.1 hv
  exact mem_verts_of_mem_I hP hj (hvj.elim (mem_I_of_mem_Bm hP hj) (mem_I_of_mem_Bp hP hj))

omit hP in
/-- A vertex of a part in `R` is a boundary vertex of that part. -/
theorem mem_bdry_of_mem_I {j : ℕ} (hj : j < P.parts.length) {v : ℕ} (hv : v ∈ (pt P j).I)
    (hR : v ∉ P.J0) : v ∈ (pt P j).Bm ∨ v ∈ (pt P j).Bp := by
  by_contra h
  push Not at h
  exact hR (mem_J0.2 ⟨j, hj, mem_interior.2 ⟨hv, h.1, h.2⟩⟩)

/-- Interior vertices are vertices. -/
theorem mem_verts_of_mem_interior {j : ℕ} (hj : j < P.parts.length) {v : ℕ}
    (hv : v ∈ interior (pt P j)) : v ∈ G.verts :=
  mem_verts_of_mem_I hP hj (mem_interior.1 hv).1

/-- A neighbor of an interior vertex is in its part (`sealed`). -/
theorem mem_I_of_adj {j : ℕ} (hj : j < P.parts.length) {v w : ℕ} (hv : v ∈ interior (pt P j))
    (hvw : G.Adj v w) : w ∈ (pt P j).I := by
  rw [mem_interior] at hv
  exact hP.sealed _ (pt_mem hj) v hv.1 hv.2.1 hv.2.2 w hvw

omit hP in
/-- The number of parts is at most half the number of boundary entries. -/
theorem two_mul_length_parts_le (hP : P.Valid G q C) : 2 * P.parts.length ≤ P.B.length := by
  unfold PDec.B
  have key : ∀ l : List Part, (∀ p ∈ l, 2 ≤ (p.Bm ++ p.Bp).length) →
      2 * l.length ≤ (l.flatMap fun p ↦ p.Bm ++ p.Bp).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      have h1 := hl p List.mem_cons_self
      have h2 := ih fun p' hp' ↦ hl p' (List.mem_cons_of_mem _ hp')
      simp only [List.length_cons, List.flatMap_cons, List.length_append] at h1 ⊢
      omega
  refine key _ fun p hp ↦ ?_
  obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hP.part p hp
  rw [List.length_append]
  have := List.length_pos_iff.2 h1
  have := List.length_pos_iff.2 h2
  omega

/-! ### Core edges and part edges -/

omit hP

variable (G P) in
/-- Both ends of the edge are in `R`. -/
def IsCoreE (e : G.Edge) : Prop := (G.ends e).1 ∈ P.R G ∧ (G.ends e).2 ∈ P.R G

variable (G) in
/-- The edge has an end in the interior of `p`. -/
def IsPartE (p : Part) (e : G.Edge) : Prop :=
  (G.ends e).1 ∈ interior p ∨ (G.ends e).2 ∈ interior p

instance (e : G.Edge) : Decidable (IsCoreE G P e) := by unfold IsCoreE; infer_instance

instance (p : Part) (e : G.Edge) : Decidable (IsPartE G p e) := by unfold IsPartE; infer_instance

theorem mem_partEdges {p : Part} (e : G.Edge) : e.val ∈ partEdges G p ↔ IsPartE G p e := by
  simp [partEdges, IsPartE, ends_eq_getD, e.isLt]

theorem mem_coreIdx (e : G.Edge) : e.val ∈ coreIdx G P ↔ IsCoreE G P e := by
  simp [coreIdx, insideIdx, IsCoreE, ends_eq_getD, e.isLt]

theorem lt_of_mem_partEdges {p : Part} {i : ℕ} (hi : i ∈ partEdges G p) : i < G.edges.length :=
  List.mem_range.1 (List.mem_filter.1 hi).1

theorem lt_of_mem_coreIdx {i : ℕ} (hi : i ∈ coreIdx G P) : i < G.edges.length :=
  List.mem_range.1 (List.mem_filter.1 hi).1

theorem nodup_partEdges (p : Part) : (partEdges G p).Nodup := List.nodup_range.filter _

theorem nodup_coreIdx : (coreIdx G P).Nodup := List.nodup_range.filter _

include hP

/-- **A part edge has both ends in its part.** -/
theorem IsPartE.ends_mem_I {j : ℕ} (hj : j < P.parts.length) {e : G.Edge}
    (he : IsPartE G (pt P j) e) : (G.ends e).1 ∈ (pt P j).I ∧ (G.ends e).2 ∈ (pt P j).I := by
  have hadj : G.Adj (G.ends e).1 (G.ends e).2 := ⟨e, Or.inl rfl⟩
  rcases he with h | h
  · exact ⟨(mem_interior.1 h).1, mem_I_of_adj hP hj h hadj⟩
  · exact ⟨mem_I_of_adj hP hj h hadj.symm, (mem_interior.1 h).1⟩

omit hP in
/-- A core edge is no part edge. -/
theorem not_isPartE_of_isCoreE {e : G.Edge} (he : IsCoreE G P e) {j : ℕ}
    (hj : j < P.parts.length) : ¬ IsPartE G (pt P j) e := by
  rintro (h | h)
  · exact (mem_R.1 he.1).2 (mem_J0.2 ⟨j, hj, h⟩)
  · exact (mem_R.1 he.2).2 (mem_J0.2 ⟨j, hj, h⟩)

omit hP in
/-- An edge of a well-formed graph that is not a core edge is a part edge. -/
theorem isCoreE_or_isPartE (hG : G.WF) (e : G.Edge) :
    IsCoreE G P e ∨ ∃ j < P.parts.length, IsPartE G (pt P j) e := by
  by_cases h1 : (G.ends e).1 ∈ P.J0
  · obtain ⟨j, hj, h⟩ := mem_J0.1 h1
    exact Or.inr ⟨j, hj, Or.inl h⟩
  by_cases h2 : (G.ends e).2 ∈ P.J0
  · obtain ⟨j, hj, h⟩ := mem_J0.1 h2
    exact Or.inr ⟨j, hj, Or.inr h⟩
  exact Or.inl ⟨mem_R.2 ⟨hG.fst_mem e, h1⟩, mem_R.2 ⟨hG.snd_mem e, h2⟩⟩

/-- An edge is a part edge of at most one part. -/
theorem IsPartE.unique {j j' : ℕ} (hj : j < P.parts.length)
    (hj' : j' < P.parts.length) {e : G.Edge} (he : IsPartE G (pt P j) e)
    (he' : IsPartE G (pt P j') e) : j = j' := by
  by_contra hne
  have h1 := he.ends_mem_I hP hj
  have h2 := he'.ends_mem_I hP hj'
  exact not_mem_I_of_ne hP hj hj' hne h1.1 h2.1

/-- **Edges at a vertex of `R` off the boundary are core edges.** -/
theorem isCoreE_of_incident (hG : G.WF) {e : G.Edge} {x : ℕ} (hx : x ∈ P.R G) (hxB : x ∉ P.B)
    (hinc : G.Incident e x) : IsCoreE G P e := by
  rcases isCoreE_or_isPartE hG e with h | ⟨j, hj, h⟩
  · exact h
  · exfalso
    have hI := h.ends_mem_I hP hj
    have hxI : x ∈ (pt P j).I := by rcases hinc with h' | h' <;> simp_all
    exact hxB (mem_B.2 ⟨j, hj, mem_bdry_of_mem_I hj hxI (mem_R.1 hx).2⟩)

omit hP in
/-- An interior vertex of a part is only incident with edges of that part. -/
theorem isPartE_of_incident {j : ℕ} {e : G.Edge} {x : ℕ} (hx : x ∈ interior (pt P j))
    (hinc : G.Incident e x) : IsPartE G (pt P j) e := by
  rcases hinc with h | h
  · exact Or.inl (h ▸ hx)
  · exact Or.inr (h ▸ hx)

/-! ### Restrictions -/

omit hP

variable (G P) in
/-- The restriction of a multiset to the core edges. -/
def resCore (m : G.Edge → ℕ) : G.Edge → ℕ := fun e ↦ if IsCoreE G P e then m e else 0

variable (G) in
/-- The restriction of a multiset to the edges of the part `p`. -/
def resPE (p : Part) (m : G.Edge → ℕ) : G.Edge → ℕ := fun e ↦ if IsPartE G p e then m e else 0

theorem resCore_le (m : G.Edge → ℕ) : resCore G P m ≤ m := fun e ↦ by
  simp only [resCore]; split_ifs <;> simp

theorem resPE_le (p : Part) (m : G.Edge → ℕ) : resPE G p m ≤ m := fun e ↦ by
  simp only [resPE]; split_ifs <;> simp

include hP

/-- **Every multiset splits** into its core part and its part restrictions. -/
theorem eq_resCore_add_sum (hG : G.WF) (m : G.Edge → ℕ) (e : G.Edge) :
    m e = resCore G P m e + ∑ j ∈ Finset.range P.parts.length, resPE G (pt P j) m e := by
  unfold resCore resPE
  rcases isCoreE_or_isPartE (P := P) hG e with h | ⟨j, hj, h⟩
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hn := not_isPartE_of_isCoreE h (Finset.mem_range.1 hj)
      simp only [hn, ↓reduceIte]]
    simp only [h, ↓reduceIte, add_zero]
  · have hnc : ¬ IsCoreE G P e := fun hc ↦ not_isPartE_of_isCoreE hc hj h
    rw [Finset.sum_eq_single j (fun j' hj' hne ↦ by
      have hn : ¬ IsPartE G (pt P j') e := fun h' ↦
        hne (IsPartE.unique hP (Finset.mem_range.1 hj') hj h' h)
      simp only [hn, ↓reduceIte])
      (fun h' ↦ absurd (Finset.mem_range.2 hj) h')]
    simp only [h, hnc, ↓reduceIte, zero_add]

end GraphicTSP.Parity
