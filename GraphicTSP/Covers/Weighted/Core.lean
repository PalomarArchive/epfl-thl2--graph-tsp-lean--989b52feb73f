module

public import GraphicTSP.Covers.Weighted.Rule3
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators

/-!
# Termination and completion of the reduction (Lemma 4.8)

* `exists_final`: the rules, applied while the list is nonempty (`step`), reach a state with
  `Inv` and no listed triangle (strong induction on the size of the list).
* `exists_maxPairs`: every valid pairing extends to a maximal one, in which no two unused ends of
  different colors meet at a vertex.
* `deg_le_two_of_closed`: a set of present objects containing no pair of a maximal pairing has all
  degrees at most two. At each vertex all ends of one color `c` are used; each present end of
  color `c` is paired with an absent end of color `!c` at the same vertex, so the present degree is
  at most the degree of the side of color `!c`. Loops have both ends at their vertex.
* `good_of_closed`: in a final state, a configuration whose present objects contain no pair of a
  maximal pairing lifts to a triangle-free 2-matching.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

variable {Γ : Ctx} {S : St}

/-! ### Termination -/

/-- The reduction reaches a state with `Inv` and an empty list. -/
theorem exists_final (Γ : Ctx) : ∃ S : St, Inv Γ S ∧ S.L = ∅ := by
  suffices h : ∀ k, ∀ S : St, Inv Γ S → S.L.card ≤ k → ∃ S' : St, Inv Γ S' ∧ S'.L = ∅ from
    h _ (init Γ) (inv_init Γ) le_rfl
  intro k
  induction k with
  | zero => exact fun S hI hk ↦ ⟨S, hI, card_eq_zero.1 (Nat.le_zero.1 hk)⟩
  | succ k ih =>
    intro S hI hk
    rcases S.L.eq_empty_or_nonempty with h | h
    · exact ⟨S, hI, h⟩
    · obtain ⟨S', hI', hlt⟩ := step hI h
      exact ih S' hI' (by omega)

/-! ### Ends and degrees -/

/-- The ends at `v` of the objects of `Q`. -/
def endsAt (Q : Finset Obj) (v : ℕ) : Finset End := (Q ×ˢ univ).filter fun x ↦ endV x = v

theorem mem_endsAt {Q : Finset Obj} {v : ℕ} {x : End} : x ∈ endsAt Q v ↔ x.1 ∈ Q ∧ endV x = v := by
  simp [endsAt]

/-- The degree counts the ends at the vertex. -/
theorem deg_eq_card_endsAt (Q : Finset Obj) (v : ℕ) : deg Q v = (endsAt Q v).card := by
  rw [endsAt, card_filter, sum_product, deg]
  refine sum_congr rfl fun o _ ↦ ?_
  rw [Fintype.sum_bool, cnt, add_comm]

/-! ### Maximal pairings -/

/-- A pairing is maximal: no two unused ends of different colors meet at a vertex. -/
def MaxPairs (Γ : Ctx) (K : Finset Obj) (P : Finset (End × End)) : Prop :=
  ∀ x y : End, x.1 ∈ K → y.1 ∈ K → col Γ x.1 ≠ col Γ y.1 → endV x = endV y → Used P x ∨ Used P y

theorem PairsOK.subset_ends {K : Finset Obj} {P : Finset (End × End)} (h : PairsOK Γ K P) :
    P ⊆ (K ×ˢ univ) ×ˢ (K ×ˢ univ) := fun p hp ↦ by
  obtain ⟨h1, h2, -⟩ := h.1 p hp
  simp [mem_product, h1, h2]

/-- Every valid pairing extends to a maximal valid pairing. -/
theorem exists_maxPairs {K : Finset Obj} {P : Finset (End × End)} (hP : PairsOK Γ K P) :
    ∃ P' : Finset (End × End), P ⊆ P' ∧ PairsOK Γ K P' ∧ MaxPairs Γ K P' := by
  classical
  set cands := ((K ×ˢ univ) ×ˢ (K ×ˢ univ)).powerset.filter fun P' ↦ P ⊆ P' ∧ PairsOK Γ K P'
    with hcands
  have hmem : ∀ {P'}, P' ∈ cands ↔ P ⊆ P' ∧ PairsOK Γ K P' := fun {P'} ↦ by
    rw [hcands, mem_filter, mem_powerset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.subset_ends, h⟩⟩
  obtain ⟨P', hP'm, hmax⟩ := exists_max_image cands card ⟨P, hmem.2 ⟨subset_refl _, hP⟩⟩
  obtain ⟨hPP', hP'ok⟩ := hmem.1 hP'm
  refine ⟨P', hPP', hP'ok, fun x y hx hy hc hv ↦ ?_⟩
  by_contra hu
  rw [not_or] at hu
  have hins := hP'ok.insert (p := (x, y)) hx hy hc hv hu.1 hu.2
  have hnot : (x, y) ∉ P' := fun h ↦ hu.1 ⟨(x, y), h, Or.inl rfl⟩
  have := hmax _ (hmem.2 ⟨hPP'.trans (subset_insert _ _), hins⟩)
  rw [card_insert_of_notMem hnot] at this
  omega

/-! ### Closed configurations -/

/-- If all ends of color `c` at `v` are used, a closed present set has degree at most two
at `v`. -/
theorem deg_le_two_of_used (hI : Inv Γ S) {P' : Finset (End × End)} (hP' : PairsOK Γ S.K P')
    {Q : Finset Obj} (hQ : Q ⊆ S.C ∪ S.K) (hcl : ∀ p ∈ P', ¬ (p.1.1 ∈ Q ∧ p.2.1 ∈ Q)) {v : ℕ}
    (c : Bool) (hc : ∀ x : End, x.1 ∈ S.K → col Γ x.1 = c → endV x = v → Used P' x) :
    deg Q v ≤ 2 := by
  classical
  set T := sideSet Γ S (!c) with hT
  set Q₂ := Q.filter fun o ↦ o ∈ S.K ∧ col Γ o = c with hQ₂
  have hsplit : deg Q v = deg Q₂ v + deg (Q.filter fun o ↦ ¬ (o ∈ S.K ∧ col Γ o = c)) v :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have h1 : deg (Q.filter fun o ↦ ¬ (o ∈ S.K ∧ col Γ o = c)) v ≤ deg (T.filter (· ∈ Q)) v := by
    refine deg_mono (fun o ho ↦ ?_) v
    rw [mem_filter] at ho ⊢
    refine ⟨?_, ho.1⟩
    rw [hT, mem_sideSet]
    rcases mem_union.1 (hQ ho.1) with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have : col Γ o ≠ c := fun h' ↦ ho.2 ⟨h, h'⟩
      cases c <;> simpa using this
  have h2 : deg Q₂ v ≤ deg (T.filter (· ∉ Q)) v := by
    rw [deg_eq_card_endsAt, deg_eq_card_endsAt]
    refine card_le_card_of_forall_subsingleton
      (fun x y ↦ ∃ p ∈ P', (p.1 = x ∧ p.2 = y) ∨ (p.2 = x ∧ p.1 = y)) (fun x hx ↦ ?_)
      (fun y _ x₁ hx₁ x₂ hx₂ ↦ ?_)
    · obtain ⟨hxQ, hxv⟩ := mem_endsAt.1 hx
      obtain ⟨hxQ', hxK, hxc⟩ := by simpa only [hQ₂, mem_filter] using hxQ
      obtain ⟨p, hp, hxp⟩ := hc x hxK hxc hxv
      obtain ⟨hp1, hp2, hpc, hpv⟩ := hP'.1 p hp
      have hcl' := hcl p hp
      rcases hxp with rfl | rfl
      · refine ⟨p.2, ?_, p, hp, Or.inl ⟨rfl, rfl⟩⟩
        refine mem_endsAt.2 ⟨mem_filter.2 ⟨?_, fun h ↦ hcl' ⟨hxQ', h⟩⟩, hpv ▸ hxv⟩
        rw [hT, mem_sideSet]
        refine Or.inr ⟨hp2, ?_⟩
        rw [← hxc]
        cases h : col Γ p.1.1 <;> cases h' : col Γ p.2.1 <;> simp_all
      · refine ⟨p.1, ?_, p, hp, Or.inr ⟨rfl, rfl⟩⟩
        refine mem_endsAt.2 ⟨mem_filter.2 ⟨?_, fun h ↦ hcl' ⟨h, hxQ'⟩⟩, hpv.symm ▸ hxv⟩
        rw [hT, mem_sideSet]
        refine Or.inr ⟨hp1, ?_⟩
        rw [← hxc]
        cases h : col Γ p.1.1 <;> cases h' : col Γ p.2.1 <;> simp_all
    · obtain ⟨-, p, hp, hp'⟩ := hx₁
      obtain ⟨-, q, hq, hq'⟩ := hx₂
      have hpq : p = q := hP'.2 p hp q hq y (by rcases hp' with h | h <;> simp [h.2])
        (by rcases hq' with h | h <;> simp [h.2])
      subst hpq
      rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq' with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [← h1, ← h3]
      · rw [← h1, h4, ← h2, h3]
      · rw [← h1, h4, ← h2, h3]
      · rw [← h1, ← h3]
  have hT2 : deg (T.filter (· ∈ Q)) v + deg (T.filter (· ∉ Q)) v = deg T v :=
    sum_filter_add_sum_filter_not _ _ _
  have h3 : deg T v ≤ 2 := (hI.side (!c)).1 v
  omega

/-- A present set containing no pair of a maximal pairing has all degrees at most two. -/
theorem deg_le_two_of_closed (hI : Inv Γ S) {P' : Finset (End × End)} (hP' : PairsOK Γ S.K P')
    (hmax : MaxPairs Γ S.K P') {Q : Finset Obj} (hQ : Q ⊆ S.C ∪ S.K)
    (hcl : ∀ p ∈ P', ¬ (p.1.1 ∈ Q ∧ p.2.1 ∈ Q)) (v : ℕ) : deg Q v ≤ 2 := by
  by_cases h : ∀ x : End, x.1 ∈ S.K → col Γ x.1 = true → endV x = v → Used P' x
  · exact deg_le_two_of_used hI hP' hQ hcl true h
  · push Not at h
    obtain ⟨x, hxK, hxc, hxv, hxu⟩ := h
    refine deg_le_two_of_used hI hP' hQ hcl false fun y hyK hyc hyv ↦ ?_
    refine (hmax x y hxK hyK (by rw [hxc, hyc]; decide) (hxv.trans hyv.symm)).resolve_left hxu

/-- In a final state, a configuration whose present objects contain no pair of a maximal
pairing extending the reserved pairs lifts to a triangle-free 2-matching. -/
theorem good_of_closed (hI : Inv Γ S) (hL : S.L = ∅) {P' : Finset (End × End)}
    (hPP' : S.P ⊆ P') (hP' : PairsOK Γ S.K P') (hmax : MaxPairs Γ S.K P') {σ : Finset Obj}
    (hσ : σ ⊆ S.K) (hcl : ∀ p ∈ P', ¬ (p.1.1 ∈ presSet Γ S σ ∧ p.2.1 ∈ presSet Γ S σ)) :
    TF2M Γ.V (lift Γ S σ) :=
  hI.good σ hσ ⟨deg_le_two_of_closed hI hP' hmax (presSet_subset Γ S σ) hcl,
    fun t ht ↦ by simp [hL] at ht, fun p hp ↦ hcl p (hPP' hp)⟩

end GraphicTSP.Weighted
