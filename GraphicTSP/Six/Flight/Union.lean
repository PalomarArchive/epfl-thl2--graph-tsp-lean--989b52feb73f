module

public import GraphicTSP.Six.Flight.Decay
public import GraphicTSP.Six.Flight.Comb
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The path lemma: the union bound (Lemma 10.10)

A comb map `φ` is separated at a vertex `v` of the comb (`Sep φ v`) when no two vertices `a, b` of
the comb with `d(a, b) ≥ T` and `d(a, v) ≤ d(a, b)` have the same image. For the walk matrix of a
graph in which small sets expand, the comb maps that are not separated at a given vertex have weight
at most `1/20` once `T` and `K` are large (`sep_fail`, Lemma 10.10):

* `combDist_le`, and the distance formulas of `Comb.lean` (`combDist_inl_inl`, …);
* `card_ball_le`: a ball of radius `j` of the comb has at most `(2j + 1)²` vertices, and
  `sum_pairs_le`: at most `(2j + 1)⁴` pairs `(a, b)` have `d(a, v) ≤ j` and `d(a, b) ≤ j`;
* `card_combV`, `card_combV_le`, `comb_size_le` (for the proof of Lemma 10.3): the comb for
  `m = ⌊L/(8T)⌋ − 1` has at most `L + 1` vertices, and `4T(m + 1) + 3Tm ≤ L`;
* `exists_T` (the choice of `J` in Lemma 10.3): for `0 ≤ ρ < 1` there is `T ≥ 2` with
  `Σ_{j ≥ T} (2j + 1)⁴ ρ^j ≤ 1/25`;
* `sep_fail`.
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset Filter Topology
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The walk matrix of a graph of maximum degree at most `D` is symmetric stochastic. -/
lemma walkP_symStoch (Q : SimpleGraph V) [DecidableRel Q.Adj] {D : ℕ} (hD : MaxDeg Q D) :
    SymStoch (walkP Q D) :=
  ⟨walkP_symm Q, walkP_row Q, walkP_nonneg Q hD⟩

section Comb

variable {T m : ℕ}

/-! ### Distances and balls of the comb -/

lemma CombV.pos_le (a : CombV T m) : a.pos ≤ combLen T m := by
  rcases a with p | ⟨k, s⟩
  · simp only [CombV.pos]; omega
  · exact fork_le k

lemma CombV.dep_le (a : CombV T m) : a.dep ≤ 2 * T := by
  rcases a with p | ⟨k, s⟩
  · simp [CombV.dep]
  · simp only [CombV.dep]; omega

/-- Distances in the comb are bounded. -/
lemma combDist_le (a b : CombV T m) : combDist a b ≤ combLen T m + 4 * T := by
  have := a.pos_le; have := b.pos_le; have := a.dep_le; have := b.dep_le
  unfold combDist Nat.dist
  split_ifs <;> omega

/-- A vertex of the comb is determined by its position on the main path and its depth. -/
lemma CombV.eq_of_pos_dep {a b : CombV T m} (hp : a.pos = b.pos) (hd : a.dep = b.dep) :
    a = b := by
  rcases a with p | ⟨k, s⟩ <;> rcases b with q | ⟨k', s'⟩
  · simp only [CombV.pos] at hp
    exact congrArg Sum.inl (Fin.ext hp)
  · simp [CombV.dep] at hd
  · simp [CombV.dep] at hd
  · simp only [CombV.pos, CombV.dep] at hp hd
    have hT : 0 < T := by have := s.isLt; omega
    have hk : k = k' := Fin.ext (fork_injective hT hp)
    have hs : s = s' := Fin.ext (by omega)
    rw [hk, hs]

/-- A ball of radius `j` in the comb has at most `(2j + 1)²` vertices. -/
lemma card_ball_le (a : CombV T m) (j : ℕ) :
    (univ.filter fun b : CombV T m ↦ combDist a b ≤ j).card ≤ (2 * j + 1) ^ 2 := by
  have key : (univ.filter fun b : CombV T m ↦ combDist a b ≤ j).card ≤
      (range (2 * j + 1) ×ˢ range (2 * j + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun b ↦ (b.pos + j - a.pos,
      if a.pos = b.pos then b.dep + j - a.dep else b.dep)) ?_ ?_
    · intro b hb
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
      unfold combDist Nat.dist at hb
      split_ifs at hb ⊢ <;> omega
    · intro b hb b' hb' h
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hb hb'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      unfold combDist Nat.dist at hb hb'
      have hp : b.pos = b'.pos := by split_ifs at hb hb' <;> omega
      refine CombV.eq_of_pos_dep hp ?_
      rw [← hp] at h2 hb'
      split_ifs at hb hb' h2 <;> omega
  simpa [sq] using key

/-- At most `(2j + 1)⁴` pairs `(a, b)` have `d(a, v) ≤ j` and `d(a, b) ≤ j`. -/
lemma sum_pairs_le (v : CombV T m) (j : ℕ) :
    ∑ a : CombV T m, ∑ b : CombV T m,
      (if combDist a v ≤ j ∧ combDist a b ≤ j then (1 : ℝ) else 0) ≤ ((2 * j + 1) ^ 4 : ℕ) := by
  have h1 : ∀ a : CombV T m, ∑ b : CombV T m,
      (if combDist a v ≤ j ∧ combDist a b ≤ j then (1 : ℝ) else 0) ≤
        if combDist v a ≤ j then (((2 * j + 1) ^ 2 : ℕ) : ℝ) else 0 := by
    intro a
    rw [combDist_comm a v]
    split_ifs with h
    · simp only [h, true_and]
      rw [Finset.sum_boole]
      exact_mod_cast card_ball_le a j
    · simp [h]
  refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have := card_ball_le v j
  have h2 : ((univ.filter fun a : CombV T m ↦ combDist v a ≤ j).card : ℝ) ≤
      (((2 * j + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast this
  calc _ ≤ (((2 * j + 1) ^ 2 : ℕ) : ℝ) * (((2 * j + 1) ^ 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by push_cast; ring

omit [DecidableEq V] in
/-- The number of vertices of the comb. -/
lemma card_combV : Fintype.card (CombV T m) = 4 * T * (m + 1) + 1 + m * (2 * T) := by
  change Fintype.card (Fin (combLen T m + 1) ⊕ Fin m × Fin (2 * T)) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    combLen]

omit [DecidableEq V] in
/-- For `m = ⌊L/(8T)⌋ − 1` and `8T ≤ L`, the comb has at most `L + 1` vertices. -/
lemma card_combV_le {L : ℕ} (hT : 0 < T) (hL : 8 * T ≤ L) :
    Fintype.card (CombV T (L / (8 * T) - 1)) ≤ L + 1 := by
  rw [card_combV]
  set q := L / (8 * T) with hq
  have h1 : q * (8 * T) ≤ L := Nat.div_mul_le_self L (8 * T)
  have h2 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h3 : q - 1 + 1 = q := by omega
  rw [h3]
  have h4 : (q - 1) * (2 * T) ≤ q * (2 * T) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- For `m = ⌊L/(8T)⌋ − 1` and `8T ≤ L`: `4T(m + 1) + 3Tm ≤ L`. -/
lemma comb_size_le {L : ℕ} (hT : 0 < T) (hL : 8 * T ≤ L) :
    4 * T * (L / (8 * T) - 1 + 1) + 3 * T * (L / (8 * T) - 1) ≤ L := by
  set q := L / (8 * T) with hq
  have h1 : q * (8 * T) ≤ L := Nat.div_mul_le_self L (8 * T)
  have h2 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have h3 : q - 1 + 1 = q := by omega
  rw [h3]
  have h4 : 3 * T * (q - 1) ≤ 3 * T * q := Nat.mul_le_mul_left _ (by omega)
  nlinarith

end Comb

/-! ### The choice of `T` (the `J` of Lemma 10.3) -/

lemma pow_four_le (j : ℕ) : (2 * j + 1) ^ 4 ≤ 81 * j ^ 4 + 1 := by
  rcases j with _ | j
  · simp
  · have : (2 * (j + 1) + 1) ^ 4 ≤ (3 * (j + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    rw [mul_pow] at this
    omega

/-- **The choice of `T`.** For `0 ≤ ρ < 1` there is `T ≥ 2` with
`Σ_{T ≤ j < N} (2j + 1)⁴ ρ^j ≤ 1/25` for all `N`. -/
theorem exists_T {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    ∃ T : ℕ, 2 ≤ T ∧ ∀ N : ℕ, ∑ j ∈ Ico T N, (((2 * j + 1) ^ 4 : ℕ) : ℝ) * ρ ^ j ≤ 1 / 25 := by
  set f : ℕ → ℝ := fun j ↦ (((2 * j + 1) ^ 4 : ℕ) : ℝ) * ρ ^ j with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j ↦ by positivity
  have hs : Summable f := by
    have hr : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
    refine Summable.of_nonneg_of_le hf0 (fun j ↦ ?_)
      (((summable_pow_mul_geometric_of_norm_lt_one 4 hr).mul_left 81).add
        (summable_geometric_of_lt_one h0 h1))
    have : (((2 * j + 1) ^ 4 : ℕ) : ℝ) ≤ 81 * (j : ℝ) ^ 4 + 1 := by
      exact_mod_cast pow_four_le j
    have hp : 0 ≤ ρ ^ j := pow_nonneg h0 j
    simp only [hf]
    nlinarith
  have ht := (tendsto_sum_nat_add f).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 25))
  obtain ⟨T, hT, h2⟩ := (ht.and (eventually_ge_atTop 2)).exists
  refine ⟨T, h2, fun N ↦ ?_⟩
  rw [Finset.sum_Ico_eq_sum_range]
  refine le_trans ?_ hT.le
  have := ((summable_nat_add_iff T).2 hs).sum_le_tsum (range (N - T)) (fun i _ ↦ hf0 _)
  exact (Finset.sum_congr rfl fun k _ ↦ by simp only [hf, add_comm k T]).trans_le this

/-! ### Separation fails with small weight (Lemma 10.10) -/

/-- The return probability of the walk averaged over the start. -/
lemma avg_return_le (Q : SimpleGraph V) [DecidableRel Q.Adj] {D : ℕ} (hD : MaxDeg Q D)
    (hD1 : 1 ≤ D) {K : ℕ} (hK : 0 < K) {d : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hexp : Expands Q K d) (j : ℕ) :
    (Fintype.card V : ℝ)⁻¹ * ∑ u, (walkP Q D ^ j) u u ≤
      √(1 - d ^ 2 / (4 * D ^ 2)) ^ j + √(2 / K) := by
  have hpos : 0 ≤ √(1 - d ^ 2 / (4 * D ^ 2)) ^ j + √(2 / K) := by positivity
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · rw [h, Nat.cast_zero, inv_zero, zero_mul]
    exact hpos
  · have hc : (0 : ℝ) < Fintype.card V := by exact_mod_cast h
    rw [inv_mul_le_iff₀ hc]
    calc ∑ u, (walkP Q D ^ j) u u ≤ ∑ _u : V, (√(1 - d ^ 2 / (4 * D ^ 2)) ^ j + √(2 / K)) :=
          Finset.sum_le_sum fun u _ ↦ decay Q hD hD1 hK hd hdD hexp j u
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] in
/-- If `2 · 10⁴ n⁴ ≤ K` then `n² √(2/K) ≤ 1/100`. -/
lemma sq_mul_sqrt_le {n K : ℕ} (hn : 0 < n) (hK : 2 * 10 ^ 4 * n ^ 4 ≤ K) :
    (n : ℝ) ^ 2 * √(2 / K) ≤ 1 / 100 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK' : (2 * 10 ^ 4 * (n : ℝ) ^ 4) ≤ K := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK'
  have h1 : 2 / (K : ℝ) ≤ (1 / (100 * n ^ 2)) ^ 2 := by
    rw [div_le_iff₀ hKpos]
    have : (1 / (100 * (n : ℝ) ^ 2)) ^ 2 * K ≥ (1 / (100 * (n : ℝ) ^ 2)) ^ 2 *
        (2 * 10 ^ 4 * (n : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hK' (by positivity)
    have e : (1 / (100 * (n : ℝ) ^ 2)) ^ 2 * (2 * 10 ^ 4 * (n : ℝ) ^ 4) = 2 := by
      field_simp; ring
    linarith
  have h2 : √(2 / K) ≤ 1 / (100 * n ^ 2) := by
    calc √(2 / K) ≤ √((1 / (100 * n ^ 2)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 1 / (100 * n ^ 2) := Real.sqrt_sq (by positivity)
  calc (n : ℝ) ^ 2 * √(2 / K) ≤ (n : ℝ) ^ 2 * (1 / (100 * n ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 1 / 100 := by field_simp

/-- **Lemma 10.10.** For the walk matrix of a graph in which small sets expand, with `T` from
`exists_T` and `K` large compared with the comb, the comb maps not separated at a vertex `v` have
weight at most `1/20`. -/
theorem sep_fail (Q : SimpleGraph V) [DecidableRel Q.Adj] {D : ℕ} (hD : MaxDeg Q D)
    (hD1 : 1 ≤ D) {K : ℕ} (hK : 0 < K) {d : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hexp : Expands Q K d) {T m : ℕ}
    (hT : ∀ N : ℕ, ∑ j ∈ Ico T N,
      (((2 * j + 1) ^ 4 : ℕ) : ℝ) * √(1 - d ^ 2 / (4 * D ^ 2)) ^ j ≤ 1 / 25)
    (hKc : 2 * 10 ^ 4 * Fintype.card (CombV T m) ^ 4 ≤ K) (v : CombV T m) :
    ∑ φ : CombV T m → V, combWt (walkP Q D) φ * (if Sep φ v then 0 else 1) ≤ 1 / 20 := by
  set P := walkP Q D with hPdef
  have hP : SymStoch P := walkP_symStoch Q hD
  set ρ := √(1 - d ^ 2 / (4 * D ^ 2)) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  set ε := √(2 / (K : ℝ)) with hε
  have hε0 : 0 ≤ ε := Real.sqrt_nonneg _
  set c : CombV T m → CombV T m → Prop := fun a b ↦ T ≤ combDist a b ∧
    combDist a v ≤ combDist a b with hc
  -- Step 1: the union bound.
  have h1 : ∀ φ : CombV T m → V, (if Sep φ v then (0 : ℝ) else 1) ≤
      ∑ a, ∑ b, (if c a b then (1 : ℝ) else 0) * (if φ a = φ b then 1 else 0) := by
    intro φ
    have hnn : ∀ a b, 0 ≤ (if c a b then (1 : ℝ) else 0) * (if φ a = φ b then 1 else 0) :=
      fun a b ↦ by split_ifs <;> norm_num
    split_ifs with hs
    · exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b
    · simp only [Sep, not_forall, not_not, exists_prop] at hs
      obtain ⟨a, b, hab1, hab2, hab3⟩ := hs
      calc (1 : ℝ) = (if c a b then (1 : ℝ) else 0) * (if φ a = φ b then 1 else 0) := by
            simp [hc, hab1, hab2, hab3]
        _ ≤ ∑ b', (if c a b' then (1 : ℝ) else 0) * (if φ a = φ b' then 1 else 0) :=
            Finset.single_le_sum (fun b' _ ↦ hnn a b') (Finset.mem_univ b)
        _ ≤ ∑ a', ∑ b', (if c a' b' then (1 : ℝ) else 0) * (if φ a' = φ b' then 1 else 0) :=
            Finset.single_le_sum (f := fun a' ↦ ∑ b', (if c a' b' then (1 : ℝ) else 0) *
              (if φ a' = φ b' then 1 else 0))
              (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ hnn a' b') (Finset.mem_univ a)
  have h2 : ∑ φ : CombV T m → V, combWt P φ * (if Sep φ v then 0 else 1) ≤
      ∑ a, ∑ b, (if c a b then (1 : ℝ) else 0) * (ρ ^ combDist a b + ε) := by
    calc ∑ φ : CombV T m → V, combWt P φ * (if Sep φ v then 0 else 1)
        ≤ ∑ φ : CombV T m → V, combWt P φ *
            ∑ a, ∑ b, (if c a b then (1 : ℝ) else 0) * (if φ a = φ b then 1 else 0) :=
          Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left (h1 φ) (combWt_nonneg hP φ)
      _ = ∑ a, ∑ b, (if c a b then (1 : ℝ) else 0) *
            ∑ φ : CombV T m → V, combWt P φ * (if φ a = φ b then 1 else 0) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          refine Finset.sum_congr rfl fun φ _ ↦ ?_
          ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
          rw [sum_combWt_eq hP]
          exact avg_return_le Q hD hD1 hK hd hdD hexp _
  -- Step 2: the error terms.
  set n := Fintype.card (CombV T m) with hn
  have hn0 : 0 < n := Fintype.card_pos
  have h3 : ∑ a : CombV T m, ∑ b : CombV T m, (if c a b then (1 : ℝ) else 0) * ε ≤ 1 / 100 := by
    calc ∑ a : CombV T m, ∑ b : CombV T m, (if c a b then (1 : ℝ) else 0) * ε
        ≤ ∑ _a : CombV T m, ∑ _b : CombV T m, ε :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            split_ifs <;> simp [hε0]
      _ = (n : ℝ) ^ 2 * ε := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]; ring
      _ ≤ 1 / 100 := sq_mul_sqrt_le hn0 hKc
  -- Step 3: the main terms, grouped by distance.
  set N := combLen T m + 4 * T + 1 with hN
  have h4 : ∀ a b : CombV T m, (if c a b then (1 : ℝ) else 0) * ρ ^ combDist a b =
      ∑ j ∈ Ico T N, if j = combDist a b then
        (if combDist a v ≤ j then ρ ^ j else 0) else 0 := by
    intro a b
    rw [Finset.sum_ite_eq']
    have := combDist_le a b
    by_cases h : T ≤ combDist a b
    · have hm : combDist a b ∈ Ico T N := Finset.mem_Ico.2 ⟨h, by omega⟩
      simp only [hm, ite_true, hc, h, true_and]
      split_ifs <;> simp
    · have hm : combDist a b ∉ Ico T N := fun hm ↦ h (Finset.mem_Ico.1 hm).1
      simp [hm, hc, h]
  have h5 : ∀ j, ∑ a : CombV T m, ∑ b : CombV T m, (if j = combDist a b then
      (if combDist a v ≤ j then ρ ^ j else 0) else 0) ≤ (((2 * j + 1) ^ 4 : ℕ) : ℝ) * ρ ^ j := by
    intro j
    calc ∑ a : CombV T m, ∑ b : CombV T m, (if j = combDist a b then
          (if combDist a v ≤ j then ρ ^ j else 0) else 0)
        ≤ ∑ a : CombV T m, ∑ b : CombV T m,
            (if combDist a v ≤ j ∧ combDist a b ≤ j then (1 : ℝ) else 0) * ρ ^ j := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          have hp := pow_nonneg hρ0 j
          have hq : ∀ q : Prop, [Decidable q] → 0 ≤ (if q then (1 : ℝ) else 0) * ρ ^ j :=
            fun q _ ↦ mul_nonneg (by split_ifs <;> norm_num) hp
          by_cases h6 : j = combDist a b
          · subst h6
            by_cases h7 : combDist a v ≤ combDist a b
            · simp [h7]
            · simp only [h7, ite_true, ite_false]; exact hq _
          · simp only [h6, ite_false]; exact hq _
      _ = (∑ a : CombV T m, ∑ b : CombV T m,
            (if combDist a v ≤ j ∧ combDist a b ≤ j then (1 : ℝ) else 0)) * ρ ^ j := by
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_pairs_le v j) (pow_nonneg hρ0 j)
  have h6 : ∑ a : CombV T m, ∑ b : CombV T m, (if c a b then (1 : ℝ) else 0) * ρ ^ combDist a b
      ≤ 1 / 25 := by
    simp_rw [h4]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun j _ ↦ h5 j).trans (hT N)
  calc _ ≤ _ := h2
    _ = ∑ a : CombV T m, ∑ b : CombV T m, (if c a b then (1 : ℝ) else 0) * ρ ^ combDist a b +
        ∑ a : CombV T m, ∑ b : CombV T m, (if c a b then (1 : ℝ) else 0) * ε := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
    _ ≤ 1 / 25 + 1 / 100 := add_le_add h6 h3
    _ = 1 / 20 := by norm_num

end GraphicTSP.Flight
