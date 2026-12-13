module

public import GraphicTSP.Parity.Complete.Bits

/-!
# The completion: assembly (the multiset `U` of Lemma 9.20)

`assemble` adds to the core multiset `Fc` the chosen witness `Fⱼ` of every part. For a core
multiset and part multisets that are feasible on their parts (`PFeas`), the sum `U = Fc + Σⱼ Fⱼ`

* has at an interior vertex of part `j` the degree of `Fⱼ` (even), and at a vertex of `R` off the
  boundary the degree of `Fc` (`degOf_assembled_interior`, `degOf_assembled_of_not_mem_B`), so
  its odd vertices are in `R`, and off the boundary they are odd for `Fc`;
* links every interior vertex to a boundary vertex, so it has at most as many components as the
  support of `Fc` has classes on `R` (`numComponents_assembled_le`);
* has the node parity of the bits of the witnesses (`node_parity`).

`wit_spec` reads the witnesses of the chosen bits from the table (Lemmas 9.16 and 9.18).
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### The assembled multiset -/

theorem mult_assemble (tbl : List (Option (List ℕ) × Option (List ℕ))) (bits : List Bool)
    (uc : List ℕ) :
    G.mult (assemble G P tbl bits uc) =
      G.mult uc + ∑ j ∈ Finset.range P.parts.length, G.mult (wit tbl bits j) := by
  unfold assemble
  rw [mult_range_map]
  funext e
  simp only [Pi.add_apply, Finset.sum_apply, MGraph.mult]
  rw [sum_range_map]

theorem length_assemble (tbl : List (Option (List ℕ) × Option (List ℕ))) (bits : List Bool)
    (uc : List ℕ) : (assemble G P tbl bits uc).length = G.edges.length := by
  simp [assemble]

/-- A multiset without edges at `v` has degree zero there. -/
theorem degOf_eq_zero_of_forall {m : G.Edge → ℕ} {v : ℕ}
    (h : ∀ e, 0 < m e → ¬ G.Incident e v) : G.degOf m v = 0 := by
  unfold degOf
  refine Finset.sum_eq_zero fun e _ ↦ ?_
  split_ifs with hi
  · by_contra hne
    exact h e (Nat.pos_of_ne_zero hne) hi
  · rfl

/-- The witnesses of the chosen bits. -/
theorem wit_spec (hG : G.WF) (hP : P.Valid G q C) {J : JoinQuery → Option (List Bool)}
    (hav : BitsAvail P (partTable G P (C * C)) (chosen G P (partTable G P (C * C)) J))
    {j : ℕ} (hj : j < P.parts.length) :
    (∀ e, G.mult (wit (partTable G P (C * C)) (chooseBits G P (partTable G P (C * C)) J) j) e
        ≤ 2) ∧
      PFeas G (pt P j)
        (G.mult (wit (partTable G P (C * C)) (chooseBits G P (partTable G P (C * C)) J) j)) ∧
      bitOf G (pt P j)
          (G.mult (wit (partTable G P (C * C)) (chooseBits G P (partTable G P (C * C)) J) j)) =
        chosen G P (partTable G P (C * C)) J j ∧
      G.size (G.mult (wit (partTable G P (C * C)) (chooseBits G P (partTable G P (C * C)) J) j))
        = bcost ((partTable G P (C * C)).getD j (none, none))
            (chosen G P (partTable G P (C * C)) J j) := by
  have hpp := part_props hP hj
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (hav j hj)
  have hwit : wit (partTable G P (C * C)) (chooseBits G P (partTable G P (C * C)) J) j = m := by
    unfold wit
    change (entry _ j (chosen G P (partTable G P (C * C)) J j)).getD [] = m
    rw [hm]
    rfl
  have hb : bestPart G (C * C) (pt P j) (chosen G P (partTable G P (C * C)) J j) = some m := by
    rw [← entry_partTable hj]
    exact hm
  obtain ⟨hlen, h2, hf, hbit⟩ := bestPart_spec hG hpp.2.1 hpp.2.2.2.1 hpp.2.2.2.2.1 hb
  rw [hwit]
  refine ⟨h2, hf, hbit, ?_⟩
  rw [size_mult_eq_sum G hlen, bcost, ← entry_eq, hm]
  rfl

/-! ### Sums of a core multiset and feasible part multisets -/

section Sum

variable (hP : P.Valid G q C) {Fc : G.Edge → ℕ} (hFc : ∀ e, 0 < Fc e → IsCoreE G P e)
  {Fp : ℕ → G.Edge → ℕ} (hFp : ∀ j < P.parts.length, PFeas G (pt P j) (Fp j))
include hP hFc hFp

/-- At an interior vertex of part `j`, the sum has the degree of the witness of `j`. -/
theorem degOf_assembled_interior {j : ℕ} (hj : j < P.parts.length) {v : ℕ}
    (hv : v ∈ interior (pt P j)) :
    G.degOf (Fc + ∑ i ∈ Finset.range P.parts.length, Fp i) v = G.degOf (Fp j) v := by
  rw [degOf_add, degOf_sum]
  have hvJ : v ∈ P.J0 := mem_J0.2 ⟨j, hj, hv⟩
  have hc : G.degOf Fc v = 0 := degOf_eq_zero_of_forall fun e he hinc ↦ by
    have h := hFc e he
    rcases hinc with h' | h'
    · exact (mem_R.1 (h' ▸ h.1)).2 hvJ
    · exact (mem_R.1 (h' ▸ h.2)).2 hvJ
  rw [hc, zero_add, Finset.sum_eq_single j]
  · intro i hi hne
    refine degOf_eq_zero_of_forall fun e he hinc ↦ ?_
    have hI := ((hFp i (Finset.mem_range.1 hi)).1 e he).ends_mem_I hP (Finset.mem_range.1 hi)
    have hvI : v ∈ (pt P i).I := by rcases hinc with h' | h' <;> simp_all
    exact not_mem_I_of_ne hP hj (Finset.mem_range.1 hi) (Ne.symm hne) (mem_interior.1 hv).1 hvI
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

omit hFc in
/-- At a vertex of `R` off the boundary, the sum has the degree of the core multiset. -/
theorem degOf_assembled_of_not_mem_B {v : ℕ} (hv : v ∈ P.R G) (hvB : v ∉ P.B) :
    G.degOf (Fc + ∑ i ∈ Finset.range P.parts.length, Fp i) v = G.degOf Fc v := by
  rw [degOf_add, degOf_sum, Finset.sum_eq_zero, add_zero]
  intro i hi
  have hi' := Finset.mem_range.1 hi
  refine degOf_eq_zero_of_forall fun e he hinc ↦ ?_
  have hI := ((hFp i hi').1 e he).ends_mem_I hP hi'
  have hvI : v ∈ (pt P i).I := by rcases hinc with h' | h' <;> simp_all
  exact hvB (mem_B.2 ⟨i, hi', mem_bdry_of_mem_I hi' hvI (mem_R.1 hv).2⟩)

/-- The odd vertices of the sum are in `R`. -/
theorem mem_R_of_odd_assembled {v : ℕ} (hv : v ∈ G.verts)
    (hodd : G.degOf (Fc + ∑ i ∈ Finset.range P.parts.length, Fp i) v % 2 = 1) : v ∈ P.R G := by
  refine mem_R.2 ⟨hv, fun hJ ↦ ?_⟩
  obtain ⟨j, hj, hvj⟩ := mem_J0.1 hJ
  rw [degOf_assembled_interior hP hFc hFp hj hvj] at hodd
  have := (hFp j hj).2.1 v hvj
  rw [Nat.even_iff] at this
  omega

omit hFc in
/-- **Components of the assembled multiset**: at most the classes of the core support on `R`. -/
theorem numComponents_assembled_le :
    G.numComponents (fun e ↦ 0 < (Fc + ∑ i ∈ Finset.range P.parts.length, Fp i) e) ≤
      ncls G (fun e ↦ 0 < Fc e) (P.R G).toFinset := by
  classical
  have hle : ∀ e, 0 < Fc e → 0 < (Fc + ∑ i ∈ Finset.range P.parts.length, Fp i) e :=
    fun e he ↦ by simp only [Pi.add_apply]; omega
  rw [numComponents_eq_ncls]
  refine le_trans (ncls_le_of_forall_linked fun v hv ↦ ?_)
    (ncls_antitone hle fun v hv ↦ (mem_R.1 (List.mem_toFinset.1 hv)).1)
  have hv' := List.mem_toFinset.1 hv
  by_cases hJ : v ∈ P.J0
  · obtain ⟨j, hj, hvj⟩ := mem_J0.1 hJ
    obtain ⟨w, hw, hlink⟩ := (hFp j hj).2.2 v hvj
    refine ⟨w, List.mem_toFinset.2 (mem_R_of_mem_B hP (mem_B.2 ⟨j, hj, hw⟩)), ?_⟩
    refine hlink.mono fun e he ↦ ?_
    have : Fp j e ≤ (∑ i ∈ Finset.range P.parts.length, Fp i) e := by
      rw [Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i ↦ Fp i e) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.2 hj)
    simp only [Pi.add_apply]
    omega
  · exact ⟨v, List.mem_toFinset.2 (mem_R.2 ⟨hv', hJ⟩), Linked.refl _ _⟩

/-- The odd vertices of the sum are odd vertices of the core multiset off the boundary, or
boundary vertices. -/
theorem card_odd_assembled_le :
    (G.verts.toFinset.filter fun v ↦
        G.degOf (Fc + ∑ i ∈ Finset.range P.parts.length, Fp i) v % 2 = 1).card ≤
      ((P.R G).toFinset.filter fun v ↦ v ∉ P.B ∧ G.degOf Fc v % 2 = 1).card + P.B.length := by
  classical
  refine le_trans (Finset.card_le_card (t := ((P.R G).toFinset.filter fun v ↦
      v ∉ P.B ∧ G.degOf Fc v % 2 = 1) ∪ P.B.toFinset) fun v hv ↦ ?_)
    (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (List.toFinset_card_le _) _))
  simp only [Finset.mem_filter, List.mem_toFinset] at hv
  have hR := mem_R_of_odd_assembled hP hFc hFp hv.1 hv.2
  simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
  by_cases hB : v ∈ P.B
  · exact Or.inr hB
  · refine Or.inl ⟨hR, hB, ?_⟩
    rw [← degOf_assembled_of_not_mem_B hP hFp hR hB]
    exact hv.2

end Sum

end GraphicTSP.Parity
