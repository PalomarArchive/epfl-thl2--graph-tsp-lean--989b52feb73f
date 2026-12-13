module

public import GraphicTSP.Covers.Weighted.Core
public import GraphicTSP.Covers.Weighted.Cut

/-!
# Moves and the total gain (proof of Proposition 4.4)

In a final state (`exists_final`) with a maximal pairing `P` extending the reserved pairs
(`exists_maxPairs`), every colored object lies in at most two pairs (one per end). The cutting
lemma `exists_cut` labels the colored objects with classes of at most `s` objects and at most
`2|K|/s` separated pairs. The move of class `i` (`part`) switches the objects of the class except
the *dropped* ones: the blue objects of separated pairs (`dropped`). Its present set contains no
pair of `P` (`part_closed`), so it lifts to a triangle-free 2-matching (`good_of_closed`). The
moves have disjoint supports inside `F ∆ O` and at most `3s` edges each; together with the dropped
objects (gain at most `2M` each) they cover `F ∆ O`. Since `|K| ≤ |F ∆ O| ≤ 2n`, this gives
`exists_moves`, inequality (4.1) of Proposition 4.4:

`s · (w(O) − w(F)) ≤ s · Σᵢ (w(F ∆ Bᵢ) − w(F)) + 8Mn`.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

variable {Γ : Ctx} {S : St}

/-! ### Pairs at an object -/

/-- An object lies in at most two pairs of a valid pairing (one per end). -/
theorem PairsOK.card_incP_le {K : Finset Obj} {P : Finset (End × End)} (h : PairsOK Γ K P)
    (o : Obj) : (incP P (fun p ↦ p.1.1) (fun p ↦ p.2.1) o).card ≤ 2 := by
  classical
  have key : ∀ x : End, x.1 = o → x ∈ ({(o, false), (o, true)} : Finset End) := by
    rintro ⟨a, b⟩ rfl
    cases b <;> simp
  have e1 : ∀ r : End × End, (if r.1.1 = o then r.1 else r.2) = r.1 ∨
      (if r.1.1 = o then r.1 else r.2) = r.2 := fun r ↦ by
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  calc (incP P (fun p ↦ p.1.1) (fun p ↦ p.2.1) o).card
      ≤ ({(o, false), (o, true)} : Finset End).card := by
        refine card_le_card_of_injOn (fun p ↦ if p.1.1 = o then p.1 else p.2) (fun p hp ↦ ?_)
          (fun p hp q hq hpq ↦ ?_)
        · have hp' := (mem_filter.1 (mem_coe.1 hp)).2
          refine mem_coe.2 ?_
          dsimp only
          split_ifs with h1
          · exact key _ h1
          · exact key _ (hp'.resolve_left h1)
        · have hpq' : (if p.1.1 = o then p.1 else p.2) = (if q.1.1 = o then q.1 else q.2) := hpq
          refine h.2 p (mem_filter.1 (mem_coe.1 hp)).1 q (mem_filter.1 (mem_coe.1 hq)).1 _ (e1 p)
            ?_
          rw [hpq']
          exact e1 q
    _ ≤ 2 := card_le_two

/-! ### Dropped objects and parts -/

/-- The blue object of a pair. -/
def blueOf (Γ : Ctx) (p : End × End) : Obj := if col Γ p.1.1 = true then p.1.1 else p.2.1

theorem blueOf_of_true {p : End × End} (h : col Γ p.1.1 = true) : blueOf Γ p = p.1.1 := by
  simp [blueOf, h]

theorem blueOf_of_false {p : End × End} (h : col Γ p.1.1 = false) : blueOf Γ p = p.2.1 := by
  simp [blueOf, h]

theorem col_blueOf {p : End × End} (hc : col Γ p.1.1 ≠ col Γ p.2.1) :
    col Γ (blueOf Γ p) = true := by
  cases h : col Γ p.1.1
  · rw [blueOf_of_false h]
    rw [h] at hc
    cases h' : col Γ p.2.1 <;> simp_all
  · rw [blueOf_of_true h, h]

/-- The pairs separated by the labeling `lab`. -/
abbrev cutOf (K : Finset Obj) (P : Finset (End × End)) (lab : Obj → ℕ) : Finset (End × End) :=
  cutP P (fun p ↦ p.1.1) (fun p ↦ p.2.1) K lab

/-- The dropped objects: the blue objects of the separated pairs. -/
def dropped (Γ : Ctx) (K : Finset Obj) (P : Finset (End × End)) (lab : Obj → ℕ) : Finset Obj :=
  (cutOf K P lab).image (blueOf Γ)

/-- The move of class `i`: its objects except the dropped ones. -/
def part (Γ : Ctx) (K : Finset Obj) (P : Finset (End × End)) (lab : Obj → ℕ) (i : ℕ) :
    Finset Obj :=
  (K.filter fun o ↦ o ∉ dropped Γ K P lab).filter fun o ↦ lab o = i

theorem col_of_mem_dropped {K : Finset Obj} {P : Finset (End × End)} (hP : PairsOK Γ K P)
    {lab : Obj → ℕ} {o : Obj} (ho : o ∈ dropped Γ K P lab) : col Γ o = true := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 ho
  exact col_blueOf (hP.1 p (mem_filter.1 hp).1).2.2.1

theorem part_subset (K : Finset Obj) (P : Finset (End × End)) (lab : Obj → ℕ) (i : ℕ) :
    part Γ K P lab i ⊆ K :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem card_part_le {K : Finset Obj} {P : Finset (End × End)} {lab : Obj → ℕ} {s : ℕ}
    (hlab : ∀ i, (K.filter fun o ↦ lab o = i).card ≤ s) (i : ℕ) :
    (part Γ K P lab i).card ≤ s := by
  refine (card_le_card fun o ho ↦ ?_).trans (hlab i)
  simp only [part, mem_filter] at ho ⊢
  exact ⟨ho.1.1, ho.2⟩

theorem mem_presSet_of_K (hd : Disjoint S.C S.K) {σ : Finset Obj} {o : Obj} (ho : o ∈ S.K) :
    o ∈ presSet Γ S σ ↔ (col Γ o = true ↔ o ∈ σ) := by
  have : o ∉ S.C := fun h ↦ disjoint_left.1 hd h ho
  simp [mem_presSet, this, ho]

/-- The present set of a move contains no pair. -/
theorem part_closed (hI : Inv Γ S) {P : Finset (End × End)} (hP : PairsOK Γ S.K P)
    (lab : Obj → ℕ) (i : ℕ) :
    ∀ p ∈ P, ¬ (p.1.1 ∈ presSet Γ S (part Γ S.K P lab i) ∧
      p.2.1 ∈ presSet Γ S (part Γ S.K P lab i)) := by
  intro p hp ⟨h1, h2⟩
  obtain ⟨k1, k2, hc, -⟩ := hP.1 p hp
  rw [mem_presSet_of_K hI.disj k1] at h1
  rw [mem_presSet_of_K hI.disj k2] at h2
  have hcut : lab p.1.1 ≠ lab p.2.1 → blueOf Γ p ∈ dropped Γ S.K P lab := fun hne ↦
    mem_image_of_mem _ (mem_filter.2 ⟨hp, k1, k2, hne⟩)
  have hnd : ∀ o, col Γ o = false → o ∉ dropped Γ S.K P lab := fun o ho hd ↦ by
    rw [col_of_mem_dropped hP hd] at ho
    exact Bool.noConfusion ho
  cases e1 : col Γ p.1.1 <;> cases e2 : col Γ p.2.1
  · exact hc (e1.trans e2.symm)
  · rw [e1] at h1
    rw [e2] at h2
    simp only [Bool.false_eq_true, false_iff, true_iff, part, mem_filter] at h1 h2
    rw [blueOf_of_false e1] at hcut
    exact h2.1.2 (hcut fun h ↦ h1 ⟨⟨k1, hnd _ e1⟩, h.trans h2.2⟩)
  · rw [e1] at h1
    rw [e2] at h2
    simp only [Bool.false_eq_true, false_iff, true_iff, part, mem_filter] at h1 h2
    rw [blueOf_of_true e1] at hcut
    exact h1.1.2 (hcut fun h ↦ h2 ⟨⟨k2, hnd _ e2⟩, h.symm.trans h1.2⟩)
  · exact hc (e1.trans e2.symm)

/-! ### Weights of moves -/

/-- The weight change of a configuration is the sum of the gains of its bundles. -/
theorem wsum_lift (hI : Inv Γ S) {σ : Finset Obj} (hσ : σ ⊆ S.K) :
    (wsum Γ.w (lift Γ S σ) : ℤ) = wsum Γ.w Γ.F + ∑ o ∈ σ, gain Γ (S.bun o) := by
  rw [lift, wsum_symmDiff, sum_biUnion (hI.bun.2.2.1.subset (coe_subset.2 hσ))]
  rfl

/-- The total gain of the bundles is `w(O) − w(F)`. -/
theorem sum_gain_K (hI : Inv Γ S) :
    ∑ o ∈ S.K, gain Γ (S.bun o) = (wsum Γ.w Γ.O : ℤ) - wsum Γ.w Γ.F := by
  rw [← sum_gainE_symmDiff, ← hI.bun.2.2.2.1, sum_biUnion hI.bun.2.2.1]
  rfl

theorem card_biUnion_bun_le (hI : Inv Γ S) {σ : Finset Obj} (hσ : σ ⊆ S.K) :
    (σ.biUnion S.bun).card ≤ 3 * σ.card := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 3 fun o ho ↦ ?_).trans ?_)
  · exact (hI.bun.2.1 o (hσ ho)).1
  · rw [smul_eq_mul, mul_comm]

theorem biUnion_bun_subset (hI : Inv Γ S) {σ : Finset Obj} (hσ : σ ⊆ S.K) :
    σ.biUnion S.bun ⊆ symmDiff Γ.F Γ.O := by
  rw [← hI.bun.2.2.2.1]
  exact biUnion_subset_biUnion_of_subset_left _ hσ

theorem card_K_le (hI : Inv Γ S) : S.K.card ≤ 2 * Γ.V.length := by
  have h1 := hI.bun.2.2.2.2
  have h2 : (symmDiff Γ.F Γ.O).card ≤ (Γ.F ∪ Γ.O).card := card_le_card symmDiff_le_sup
  have h3 := card_union_le Γ.F Γ.O
  have h4 := card_le_length_of_tf2m Γ.hF
  have h5 := card_le_length_of_tf2m Γ.hO
  omega

/-- The total gain splits into the gains of the moves and the gains of the dropped objects. -/
theorem gain_split (hI : Inv Γ S) (P : Finset (End × End)) (lab : Obj → ℕ) :
    (wsum Γ.w Γ.O : ℤ) - wsum Γ.w Γ.F =
      ∑ i ∈ (S.K.filter fun o ↦ o ∉ dropped Γ S.K P lab).image lab,
        ∑ o ∈ part Γ S.K P lab i, gain Γ (S.bun o) +
      ∑ o ∈ S.K.filter (· ∈ dropped Γ S.K P lab), gain Γ (S.bun o) := by
  rw [← sum_gain_K hI, ← sum_filter_add_sum_filter_not S.K (· ∈ dropped Γ S.K P lab), add_comm]
  congr 1
  exact (sum_fiberwise_of_maps_to (fun o ho ↦ mem_image_of_mem lab ho) _).symm

theorem gain_dropped_le (hI : Inv Γ S) (P : Finset (End × End)) (lab : Obj → ℕ) :
    ∑ o ∈ S.K.filter (· ∈ dropped Γ S.K P lab), gain Γ (S.bun o) ≤
      (dropped Γ S.K P lab).card * (2 * Γ.M) := by
  refine (sum_le_card_nsmul _ _ _ fun o ho ↦ (hI.bun.2.1 o (mem_filter.1 ho).1).2).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun o ho ↦ (mem_filter.1 ho).2

/-! ### The core of Proposition 4.4 -/

/-- **Proposition 4.4, inequality (4.1)**: there are moves `Bᵢ ⊆ F ∆ O` with disjoint supports,
at most `3s` edges each and triangle-free 2-matchings `F ∆ Bᵢ`, whose gains add up to
`w(O) − w(F)` up to `8Mn/s`. -/
theorem exists_moves (Γ : Ctx) (s : ℕ) (hs : 1 ≤ s) :
    ∃ (I : Finset ℕ) (B : ℕ → Finset (Sym2 ℕ)),
      (∀ i ∈ I, B i ⊆ symmDiff Γ.F Γ.O ∧ (B i).card ≤ 3 * s ∧
        TF2M Γ.V (symmDiff Γ.F (B i))) ∧
      (I : Set ℕ).PairwiseDisjoint B ∧
      (s : ℤ) * ((wsum Γ.w Γ.O : ℤ) - wsum Γ.w Γ.F) ≤
        s * ∑ i ∈ I, ((wsum Γ.w (symmDiff Γ.F (B i)) : ℤ) - wsum Γ.w Γ.F) +
          8 * Γ.M * Γ.V.length := by
  classical
  obtain ⟨S, hI, hL⟩ := exists_final Γ
  obtain ⟨P, hPP, hP, hmax⟩ := exists_maxPairs hI.pairs
  obtain ⟨lab, hlab, hcut⟩ :=
    exists_cut s hs P (fun p ↦ p.1.1) (fun p ↦ p.2.1) hP.card_incP_le S.K
  refine ⟨(S.K.filter fun o ↦ o ∉ dropped Γ S.K P lab).image lab,
    fun i ↦ (part Γ S.K P lab i).biUnion S.bun, fun i _ ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact biUnion_bun_subset hI (part_subset _ _ _ _)
  · exact (card_biUnion_bun_le hI (part_subset _ _ _ _)).trans
      (Nat.mul_le_mul_left 3 (card_part_le hlab i))
  · exact good_of_closed hI hL hPP hP hmax (part_subset _ _ _ _) (part_closed hI hP lab i)
  · intro i _ j _ hij
    change Disjoint ((part Γ S.K P lab i).biUnion S.bun) ((part Γ S.K P lab j).biUnion S.bun)
    rw [disjoint_biUnion_left]
    intro o ho
    rw [disjoint_biUnion_right]
    intro o' ho'
    have hne : o ≠ o' := by
      rintro rfl
      simp only [part, mem_filter] at ho ho'
      exact hij (ho.2.symm.trans ho'.2)
    exact hI.bun.2.2.1 (part_subset _ _ _ _ ho) (part_subset _ _ _ _ ho') hne
  · have hmove : ∀ i, ((wsum Γ.w (symmDiff Γ.F ((part Γ S.K P lab i).biUnion S.bun)) : ℤ) -
        wsum Γ.w Γ.F) = ∑ o ∈ part Γ S.K P lab i, gain Γ (S.bun o) := fun i ↦ by
      have := wsum_lift hI (part_subset (Γ := Γ) S.K P lab i)
      rw [lift] at this
      omega
    simp only [hmove]
    rw [gain_split hI P lab]
    have hD := gain_dropped_le hI P lab
    have hN : s * (dropped Γ S.K P lab).card ≤ 4 * Γ.V.length := by
      have h1 : (dropped Γ S.K P lab).card ≤
          (cutP P (fun p ↦ p.1.1) (fun p ↦ p.2.1) S.K lab).card := card_image_le
      have h2 := card_K_le hI
      have h3 := Nat.mul_le_mul_left s h1
      omega
    have hN' : ((s : ℤ) * (dropped Γ S.K P lab).card) ≤ 4 * Γ.V.length := by exact_mod_cast hN
    have e1 := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℤ) s)
    have e2 := mul_le_mul_of_nonneg_right hN' (by positivity : (0 : ℤ) ≤ 2 * Γ.M)
    nlinarith [e1, e2]

end GraphicTSP.Weighted
