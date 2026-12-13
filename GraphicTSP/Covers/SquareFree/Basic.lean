module

public import GraphicTSP.Covers.SquareFree.Defs

/-!
# Square-free 2-matchings: degrees, sizes and balls

Tools for the local-search argument of Proposition 4.14.

* **Degrees** in sets of unordered pairs: adding or removing one pair (`edeg_insert`,
  `edeg_erase`), changes that avoid a vertex (`edeg_symmDiff_of_forall`), and the handshake
  identity `∑ v ∈ V, edeg X v = 2 |X|` (`sum_edeg`).
* **Sizes** under symmetric differences: `card_symmDiff_add` and the additivity of the size change
  over disjoint change sets (`card_symmDiff_symmDiff`).
* **Distances**: `Near H r u v`, `v` is within distance `r` of `u` in the graph with edge set `H`
  (reflexive, symmetric, and additive along paths: `Near.symm`, `Near.trans`); the balls
  `ball V H u r` contain the vertices of `V` near `u` (`mem_ball`) and have at most `5 ^ r`
  vertices when every degree in `H` is at most four (`card_ball_le`).
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

/-! ### Degrees -/

theorem edeg_insert (X : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (v : ℕ) :
    edeg (insert e X) v = edeg X v + if v ∈ e ∧ e ∉ X then 1 else 0 := by
  unfold edeg
  rw [filter_insert]
  by_cases hv : v ∈ e
  · by_cases he : e ∈ X
    · rw [ite_eq_left hv, insert_eq_of_mem (mem_filter.2 ⟨he, hv⟩), ite_eq_right (fun h ↦ h.2 he)]
      rfl
    · rw [ite_eq_left hv, card_insert_of_notMem (fun h ↦ he (mem_filter.1 h).1),
        ite_eq_left ⟨hv, he⟩]
  · rw [ite_eq_right hv, ite_eq_right (fun h ↦ hv h.1)]
    rfl

theorem edeg_erase (X : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (v : ℕ) :
    edeg (X.erase e) v + (if v ∈ e ∧ e ∈ X then 1 else 0) = edeg X v := by
  unfold edeg
  rw [filter_erase]
  by_cases h : v ∈ e ∧ e ∈ X
  · have hm : e ∈ X.filter (v ∈ ·) := mem_filter.2 ⟨h.2, h.1⟩
    rw [ite_eq_left h, card_erase_add_one hm]
  · have hn : e ∉ X.filter (v ∈ ·) := fun hm ↦ h ⟨(mem_filter.1 hm).2, (mem_filter.1 hm).1⟩
    rw [ite_eq_right h, erase_eq_of_notMem hn]
    rfl

theorem edeg_insert_le (X : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (v : ℕ) :
    edeg (insert e X) v ≤ edeg X v + if v ∈ e then 1 else 0 := by
  rw [edeg_insert]
  by_cases hv : v ∈ e
  · simp only [hv, true_and, ite_true]
    split_ifs <;> omega
  · simp [hv]

theorem edeg_erase_le (X : Finset (Sym2 ℕ)) (e : Sym2 ℕ) (v : ℕ) :
    edeg (X.erase e) v ≤ edeg X v :=
  edeg_mono (erase_subset e X) v

theorem edeg_insert_of_notMem {X : Finset (Sym2 ℕ)} {e : Sym2 ℕ} {v : ℕ} (hv : v ∉ e) :
    edeg (insert e X) v = edeg X v := by
  rw [edeg_insert, ite_eq_right (fun h ↦ hv h.1), add_zero]

theorem edeg_erase_of_notMem {X : Finset (Sym2 ℕ)} {e : Sym2 ℕ} {v : ℕ} (hv : v ∉ e) :
    edeg (X.erase e) v = edeg X v := by
  have := edeg_erase X e v
  rw [ite_eq_right (fun h ↦ hv h.1), add_zero] at this
  exact this

/-- Changing pairs away from `v` does not change the pairs at `v`. -/
theorem filter_symmDiff_of_forall {Y B : Finset (Sym2 ℕ)} {v : ℕ} (hB : ∀ e ∈ B, v ∉ e) :
    (symmDiff Y B).filter (v ∈ ·) = Y.filter (v ∈ ·) := by
  ext e
  simp only [mem_filter, mem_symmDiff]
  constructor
  · rintro ⟨h | h, hv⟩
    · exact ⟨h.1, hv⟩
    · exact absurd hv (hB e h.1)
  · rintro ⟨h, hv⟩
    exact ⟨Or.inl ⟨h, fun hb ↦ hB e hb hv⟩, hv⟩

theorem edeg_symmDiff_of_forall {Y B : Finset (Sym2 ℕ)} {v : ℕ} (hB : ∀ e ∈ B, v ∉ e) :
    edeg (symmDiff Y B) v = edeg Y v := by
  unfold edeg
  rw [filter_symmDiff_of_forall hB]

/-- The number of members of `V` in the pair `e`, when `e` is not diagonal and its members are in
`V`. -/
theorem card_filter_mem_sym2 {V : Finset ℕ} {e : Sym2 ℕ} (hd : ¬ e.IsDiag)
    (hV : ∀ x ∈ e, x ∈ V) : (V.filter (· ∈ e)).card = 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h ↦ hd (Sym2.mk_isDiag_iff.2 h)
    have : V.filter (· ∈ s(a, b)) = {a, b} := by
      ext x
      simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨hV _ (Sym2.mem_mk_left _ _), Or.inl rfl⟩
        · exact ⟨hV _ (Sym2.mem_mk_right _ _), Or.inr rfl⟩
    rw [this, card_pair hab]

/-- **Handshake identity.** -/
theorem sum_edeg {V : Finset ℕ} {X : Finset (Sym2 ℕ)}
    (hX : ∀ e ∈ X, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ V) : ∑ v ∈ V, edeg X v = 2 * X.card := by
  unfold edeg
  simp_rw [card_filter]
  rw [sum_comm, card_eq_sum_ones, mul_sum]
  refine sum_congr rfl fun e he ↦ ?_
  rw [← card_filter, card_filter_mem_sym2 (hX e he).1 (hX e he).2, mul_one]

/-! ### Sizes of symmetric differences -/

theorem card_symmDiff_add {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card + 2 * (A ∩ B).card = A.card + B.card := by
  rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter A B
  have h2 := card_sdiff_add_card_inter B A
  rw [inter_comm] at h2
  omega

theorem card_symmDiff_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    (symmDiff A B).card ≤ A.card + B.card := by
  have := card_symmDiff_add A B
  omega

/-- Two disjoint change sets change the size additively. -/
theorem card_symmDiff_symmDiff {α : Type*} [DecidableEq α] {A B : Finset α} (Z : Finset α)
    (h : Disjoint A B) :
    (symmDiff (symmDiff Z A) B).card + Z.card =
      (symmDiff Z A).card + (symmDiff Z B).card := by
  rw [symmDiff_assoc, h.symmDiff_eq_sup]
  have h1 := card_symmDiff_add Z (A ∪ B)
  have h2 := card_symmDiff_add Z A
  have h3 := card_symmDiff_add Z B
  have h4 := card_union_of_disjoint h
  have h5 : (Z ∩ (A ∪ B)).card = (Z ∩ A).card + (Z ∩ B).card := by
    rw [inter_union_distrib_left]
    exact card_union_of_disjoint
      (disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right h))
  omega

/-! ### Distances -/

/-- `Near H r u v`: `v` is within distance `r` of `u` in the graph with edge set `H`. -/
def Near (H : Finset (Sym2 ℕ)) : ℕ → ℕ → ℕ → Prop
  | 0, u, v => u = v
  | r + 1, u, v => Near H r u v ∨ ∃ x, Near H r u x ∧ s(x, v) ∈ H

variable {H : Finset (Sym2 ℕ)}

theorem near_zero {u v : ℕ} : Near H 0 u v ↔ u = v := Iff.rfl

theorem near_succ {r u v : ℕ} :
    Near H (r + 1) u v ↔ Near H r u v ∨ ∃ x, Near H r u x ∧ s(x, v) ∈ H := Iff.rfl

theorem Near.refl (r u : ℕ) : Near H r u u := by
  induction r with
  | zero => exact rfl
  | succ r ih => exact Or.inl ih

theorem Near.succ {r u v : ℕ} (h : Near H r u v) : Near H (r + 1) u v := Or.inl h

theorem Near.mono {r r' u v : ℕ} (h : Near H r u v) (hr : r ≤ r') : Near H r' u v := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem Near.step {r u x v : ℕ} (h : Near H r u x) (hx : s(x, v) ∈ H) : Near H (r + 1) u v :=
  Or.inr ⟨x, h, hx⟩

theorem near_one {u v : ℕ} (h : s(u, v) ∈ H) : Near H 1 u v := (Near.refl 0 u).step h

theorem Near.cons {r u x v : ℕ} (hx : s(u, x) ∈ H) (h : Near H r x v) : Near H (r + 1) u v := by
  induction r generalizing v with
  | zero =>
    rw [near_zero] at h
    subst h
    exact near_one hx
  | succ r ih =>
    rcases h with h | ⟨y, hy, hyv⟩
    · exact (ih h).succ
    · exact (ih hy).step hyv

theorem Near.symm {r u v : ℕ} (h : Near H r u v) : Near H r v u := by
  induction r generalizing v with
  | zero => exact (near_zero.1 h).symm
  | succ r ih =>
    rcases h with h | ⟨x, hx, hxv⟩
    · exact (ih h).succ
    · exact Near.cons (by rwa [Sym2.eq_swap]) (ih hx)

theorem Near.trans {a b u x y : ℕ} (h₁ : Near H a u x) (h₂ : Near H b x y) :
    Near H (a + b) u y := by
  induction b generalizing y with
  | zero =>
    rw [near_zero] at h₂
    subst h₂
    exact h₁
  | succ b ih =>
    rcases h₂ with h | ⟨z, hz, hzy⟩
    · exact (ih h).succ
    · exact (ih hz).step hzy

/-! ### Balls -/

/-- The neighbors of `x` in `V` for the edge set `H`. -/
def nbrs (V : Finset ℕ) (H : Finset (Sym2 ℕ)) (x : ℕ) : Finset ℕ :=
  V.filter fun y ↦ s(x, y) ∈ H

/-- The ball of radius `r` around `u`: `u` and the vertices of `V` reached in at most `r` steps
along `H`. -/
def ball (V : Finset ℕ) (H : Finset (Sym2 ℕ)) (u : ℕ) : ℕ → Finset ℕ
  | 0 => {u}
  | r + 1 => ball V H u r ∪ (ball V H u r).biUnion (nbrs V H)

theorem card_nbrs_le (V : Finset ℕ) (H : Finset (Sym2 ℕ)) (x : ℕ) :
    (nbrs V H x).card ≤ edeg H x := by
  unfold edeg nbrs
  refine card_le_card_of_injOn (fun y ↦ s(x, y)) (fun y hy ↦ ?_) (fun y _ z _ h ↦ ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq] at hy
    simp only [coe_filter, Set.mem_ofPred_eq]
    exact ⟨hy.2, Sym2.mem_mk_left _ _⟩
  · exact Sym2.congr_right.1 h

/-- In a graph with maximum degree four, a ball of radius `r` has at most `5 ^ r` vertices. -/
theorem card_ball_le (V : Finset ℕ) (hH : ∀ x, edeg H x ≤ 4) (u r : ℕ) :
    (ball V H u r).card ≤ 5 ^ r := by
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    calc (ball V H u (r + 1)).card
        ≤ (ball V H u r).card + ((ball V H u r).biUnion (nbrs V H)).card := card_union_le _ _
      _ ≤ (ball V H u r).card + (ball V H u r).card * 4 := by
          gcongr
          calc ((ball V H u r).biUnion (nbrs V H)).card
              ≤ ∑ x ∈ ball V H u r, (nbrs V H x).card := card_biUnion_le
            _ ≤ (ball V H u r).card • 4 :=
                sum_le_card_nsmul _ _ _ fun x _ ↦ (card_nbrs_le V H x).trans (hH x)
            _ = (ball V H u r).card * 4 := smul_eq_mul _ _
      _ = 5 * (ball V H u r).card := by ring
      _ ≤ 5 * 5 ^ r := by gcongr
      _ = 5 ^ (r + 1) := by ring

/-- A vertex near `u` is in the ball around `u`, when the members of the pairs of `H` are in
`V`. -/
theorem mem_ball {V : Finset ℕ} (hV : ∀ e ∈ H, ∀ x ∈ e, x ∈ V) {r u v : ℕ}
    (h : Near H r u v) : v ∈ ball V H u r := by
  induction r generalizing v with
  | zero =>
    rw [near_zero] at h
    subst h
    exact mem_singleton_self _
  | succ r ih =>
    rcases h with h | ⟨x, hx, hxv⟩
    · exact mem_union_left _ (ih h)
    · refine mem_union_right _ (mem_biUnion.2 ⟨x, ih hx, ?_⟩)
      exact mem_filter.2 ⟨hV _ hxv _ (Sym2.mem_mk_right _ _), hxv⟩

end SquareFree

end GraphicTSP
