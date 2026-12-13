module

public import GraphicTSP.Six.Flight.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.MinMax
public import Mathlib.Analysis.Real.Sqrt

/-!
# The path lemma: decay of return probabilities (§10.2)

For the `D`-regularized lazy walk `P = walkP Q D` on a graph of maximum degree at most `D` in which
every nonempty set of at most `K` vertices has more than `d |S|` boundary edges,
`P^j(x, x) ≤ ρ^j + √(2/K)` with `ρ = √(1 − d²/(4D²))` (`decay`, Lemma 10.5), proved with finite sums
only:

* the walk matrix: `walkP_symm`, `walkP_nonneg`, `walkP_row`, `walkP_col`, `walkP_ne_zero`,
  `walkP_mulVec`;
* `norm_mulVec_sq_le` (Lemma 10.4(a)): `‖Pf‖² ≤ ‖f‖² − E(f)/(4D)`, where `E(f) = energy Q f` sums
  `(f x − f y)²` over the ordered pairs of adjacent vertices;
* `coarea` (Lemma 10.4(b)): peeling the minimum, `2d Σ h ≤ Σ |h x − h y|` for `h ≥ 0` with small
  support;
* `energy_ge` (Lemma 10.4(c)): `d² ‖g‖² ≤ D E(g)` for `g ≥ 0` with small support;
* `trunc_*`: the truncation `g = (f − 1/K)₊` of a density `f`;
* `step` (Lemma 10.5(a)): `‖Pf‖² ≤ θ ‖f‖² + 2(1 − θ)/K` for a density `f`, `θ = 1 − d²/(4D²)`;
* `decay` (Lemma 10.5(b)).
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]
variable (Q : SimpleGraph V) [DecidableRel Q.Adj]

/-! ### Sums over adjacent pairs -/

omit [DecidableEq V] in
lemma mem_adjPairs {p : V × V} : p ∈ adjPairs Q ↔ Q.Adj p.1 p.2 := by
  simp [adjPairs]

omit [DecidableEq V] in
lemma sum_adjPairs (F : V → V → ℝ) :
    ∑ p ∈ adjPairs Q, F p.1 p.2 = ∑ x, ∑ y ∈ univ.filter (Q.Adj x), F x y := by
  rw [adjPairs, Finset.sum_filter, Finset.sum_product]
  simp [Finset.sum_filter]

omit [DecidableEq V] in
lemma sum_adjPairs_swap (F : V → V → ℝ) :
    ∑ p ∈ adjPairs Q, F p.2 p.1 = ∑ p ∈ adjPairs Q, F p.1 p.2 := by
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_ <;>
    simp [adjPairs, Q.adj_comm]

omit [DecidableEq V] in
lemma sum_adjPairs_fst (g : V → ℝ) : ∑ p ∈ adjPairs Q, g p.1 = ∑ x, (deg Q x : ℝ) * g x := by
  rw [sum_adjPairs Q (fun x _ ↦ g x)]
  simp [deg, Finset.sum_const, nsmul_eq_mul]

/-- The Dirichlet energy: `(f x − f y)²` summed over the ordered pairs of adjacent vertices. -/
noncomputable def energy (f : V → ℝ) : ℝ := ∑ p ∈ adjPairs Q, (f p.1 - f p.2) ^ 2

omit [DecidableEq V] in
lemma energy_nonneg (f : V → ℝ) : 0 ≤ energy Q f :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### The walk matrix -/

variable {D : ℕ}

lemma walkP_symm (x y : V) : walkP Q D x y = walkP Q D y x := by
  unfold walkP
  by_cases h : x = y
  · subst h; rfl
  · simp [h, Ne.symm h, Q.adj_comm]

omit [DecidableEq V] in
lemma deg_div_le_one (hD : MaxDeg Q D) (x : V) : (deg Q x : ℝ) / (2 * D) ≤ 1 := by
  rcases Nat.eq_zero_or_pos D with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by positivity)]
    have := hD x
    have : (deg Q x : ℝ) ≤ D := by exact_mod_cast this
    have : (0 : ℝ) < D := by exact_mod_cast hpos
    linarith

lemma walkP_nonneg (hD : MaxDeg Q D) (x y : V) : 0 ≤ walkP Q D x y := by
  unfold walkP
  have h1 := deg_div_le_one Q hD x
  have h2 : (0 : ℝ) ≤ 1 / (2 * D) := by positivity
  split_ifs <;> linarith

lemma walkP_row (x : V) : ∑ y, walkP Q D x y = 1 := by
  simp only [walkP, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [deg]
  ring

lemma walkP_col (y : V) : ∑ x, walkP Q D x y = 1 := by
  simp_rw [walkP_symm Q _ y]
  exact walkP_row Q y

lemma walkP_ne_zero {x y : V} (h : walkP Q D x y ≠ 0) : x = y ∨ Q.Adj x y := by
  by_contra hc
  push Not at hc
  apply h
  simp [walkP, hc.1, hc.2]

lemma walkP_mulVec (f : V → ℝ) (x : V) :
    (walkP Q D *ᵥ f) x = f x - (2 * D : ℝ)⁻¹ * ∑ y ∈ univ.filter (Q.Adj x), (f x - f y) := by
  simp only [Matrix.mulVec, dotProduct, walkP, add_mul, Finset.sum_add_distrib, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← deg,
    ← Finset.mul_sum]
  ring

/-! ### `‖Pf‖² ≤ ‖f‖² − E(f)/(4D)` (Lemma 10.4(a)) -/

/-- The graph Laplacian applied to `f`, at `x`. -/
noncomputable def lap (f : V → ℝ) (x : V) : ℝ := ∑ y ∈ univ.filter (Q.Adj x), (f x - f y)

omit [DecidableEq V] in
lemma sum_mul_lap (f : V → ℝ) : ∑ x, f x * lap Q f x = energy Q f / 2 := by
  have h1 : ∑ x, f x * lap Q f x = ∑ p ∈ adjPairs Q, f p.1 * (f p.1 - f p.2) := by
    rw [sum_adjPairs Q (fun a b ↦ f a * (f a - f b))]
    simp only [lap, Finset.mul_sum]
  have h2 := sum_adjPairs_swap Q (fun a b ↦ f a * (f a - f b))
  have h3 : energy Q f = ∑ p ∈ adjPairs Q, f p.1 * (f p.1 - f p.2) +
      ∑ p ∈ adjPairs Q, f p.2 * (f p.2 - f p.1) := by
    rw [energy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1]
  linarith

omit [DecidableEq V] in
lemma sum_lap_sq_le (hD : MaxDeg Q D) (f : V → ℝ) : ∑ x, lap Q f x ^ 2 ≤ D * energy Q f := by
  have hx : ∀ x, lap Q f x ^ 2 ≤ D * ∑ y ∈ univ.filter (Q.Adj x), (f x - f y) ^ 2 := by
    intro x
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ.filter (Q.Adj x)) (fun _ ↦ (1 : ℝ))
      (fun y ↦ f x - f y)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hdeg : ((univ.filter (Q.Adj x)).card : ℝ) ≤ D := by exact_mod_cast hD x
    have hnn : 0 ≤ ∑ y ∈ univ.filter (Q.Adj x), (f x - f y) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc lap Q f x ^ 2 ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right hdeg hnn
  calc ∑ x, lap Q f x ^ 2 ≤ ∑ x, D * ∑ y ∈ univ.filter (Q.Adj x), (f x - f y) ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ hx x
    _ = D * energy Q f := by
        rw [← Finset.mul_sum, energy, sum_adjPairs Q (fun a b ↦ (f a - f b) ^ 2)]

/-- **Lemma 10.4(a).** One step of the walk loses at least `E(f)/(4D)` of the squared norm. -/
theorem norm_mulVec_sq_le (hD : MaxDeg Q D) (hD1 : 1 ≤ D) (f : V → ℝ) :
    ∑ x, (walkP Q D *ᵥ f) x ^ 2 ≤ ∑ x, f x ^ 2 - energy Q f / (4 * D) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  set c : ℝ := (2 * D : ℝ)⁻¹ with hc
  have hP : ∀ x, (walkP Q D *ᵥ f) x = f x - c * lap Q f x := fun x ↦ walkP_mulVec Q f x
  have hexp : ∑ x, (walkP Q D *ᵥ f) x ^ 2 =
      ∑ x, f x ^ 2 - 2 * c * ∑ x, f x * lap Q f x + c ^ 2 * ∑ x, lap Q f x ^ 2 := by
    simp_rw [hP, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, sum_mul_lap]
  have hl := sum_lap_sq_le Q hD f
  have hE := energy_nonneg Q f
  have hc2 : c ^ 2 * (D * energy Q f) = c * energy Q f / 2 := by
    rw [hc]; field_simp
  have hcE : c * energy Q f / 2 = energy Q f / (4 * D) := by
    rw [hc]; field_simp; ring
  have : c ^ 2 * ∑ x, lap Q f x ^ 2 ≤ c ^ 2 * (D * energy Q f) :=
    mul_le_mul_of_nonneg_left hl (sq_nonneg c)
  have hc' : 2 * c * (energy Q f / 2) = c * energy Q f := by ring
  linarith

/-! ### Coarea by peeling the minimum (Lemma 10.4(b)) -/

/-- The support of `h`. -/
noncomputable def supp (h : V → ℝ) : Finset V := univ.filter fun x ↦ h x ≠ 0

lemma bdry_eq (S : Finset V) :
    (bdry Q S : ℝ) = ∑ p ∈ adjPairs Q, if p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, bdry]
  congr 2
  ext p
  simp [adjPairs, and_comm]

/-- **Lemma 10.4(b).** If every nonempty set of at most `K` vertices has at least `d |S|` boundary
edges, then `2d Σ h ≤ Σ |h x − h y|` (over the ordered adjacent pairs) for every `h ≥ 0` whose
support has at most `K` vertices. -/
theorem coarea {K : ℕ} {d : ℝ}
    (hexp : ∀ S : Finset V, S.Nonempty → S.card ≤ K → d * S.card ≤ bdry Q S) :
    ∀ h : V → ℝ, (∀ x, 0 ≤ h x) → (supp h).card ≤ K →
      2 * d * ∑ x, h x ≤ ∑ p ∈ adjPairs Q, |h p.1 - h p.2| := by
  suffices H : ∀ n, ∀ h : V → ℝ, (∀ x, 0 ≤ h x) → (supp h).card = n → n ≤ K →
      2 * d * ∑ x, h x ≤ ∑ p ∈ adjPairs Q, |h p.1 - h p.2| from
    fun h h0 hK ↦ H _ h h0 rfl hK
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro h h0 hn hK
  set S := supp h with hS
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have : ∀ x, h x = 0 := by
      intro x
      by_contra hx
      have : x ∈ S := by simp [hS, supp, hx]
      simp [hSe] at this
    simp only [this, Finset.sum_const_zero, mul_zero, sub_self, abs_zero, le_refl]
  obtain ⟨x₀, hx₀S, hx₀⟩ := S.exists_min_image h hSne
  set c := h x₀ with hc
  have hmemS : ∀ x, x ∈ S ↔ h x ≠ 0 := fun x ↦ by simp [hS, supp]
  have hcpos : 0 < c := lt_of_le_of_ne (h0 x₀) (Ne.symm ((hmemS x₀).1 hx₀S))
  set h' : V → ℝ := fun x ↦ if x ∈ S then h x - c else 0 with hh'
  have h'0 : ∀ x, 0 ≤ h' x := by
    intro x
    simp only [hh']
    split_ifs with hx
    · linarith [hx₀ x hx]
    · exact le_rfl
  have hsupp' : supp h' ⊆ S.erase x₀ := by
    intro x hx
    simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, hh'] at hx
    split_ifs at hx with hxS
    · refine Finset.mem_erase.2 ⟨?_, hxS⟩
      rintro rfl
      exact hx (by simp [hc])
    · exact absurd rfl hx
  have hcard' : (supp h').card < n := by
    rw [← hn]
    calc (supp h').card ≤ (S.erase x₀).card := Finset.card_le_card hsupp'
      _ < S.card := Finset.card_erase_lt_of_mem hx₀S
  have IH := ih _ hcard' h' h'0 rfl (by omega)
  have hsum : ∑ x, h x = ∑ x, h' x + c * S.card := by
    have hpt : ∀ x, h x = h' x + if x ∈ S then c else 0 := by
      intro x
      simp only [hh']
      split_ifs with hx
      · ring
      · have : h x = 0 := by by_contra h'; exact hx ((hmemS x).2 h')
        simp [this]
    have h1 : ∑ x, (if x ∈ S then c else 0) = c * S.card := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← h1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ hpt x
  have hpt : ∀ p : V × V, |h' p.1 - h' p.2| + c * ((if p.1 ∈ S ∧ p.2 ∉ S then (1 : ℝ) else 0) +
      (if p.2 ∈ S ∧ p.1 ∉ S then (1 : ℝ) else 0)) ≤ |h p.1 - h p.2| := by
    rintro ⟨a, b⟩
    have hzero : ∀ x, x ∉ S → h x = 0 := fun x hx ↦ by
      by_contra h'; exact hx ((hmemS x).2 h')
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp only [ha, hb, hh', ite_true, ite_false, not_true, not_false_eq_true, and_true,
        and_false] <;>
      first
      | (simp only [hzero a ha, hzero b hb]; simp)
      | (rw [show h a - c - (h b - c) = h a - h b by ring]; simp)
      | (rw [hzero b hb]
         have := hx₀ a ha
         rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
         linarith)
      | (rw [hzero a ha]
         have := hx₀ b hb
         rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
         linarith)
  have hb1 := bdry_eq Q S
  have hb2 : (bdry Q S : ℝ) = ∑ p ∈ adjPairs Q, if p.2 ∈ S ∧ p.1 ∉ S then (1 : ℝ) else 0 := by
    rw [hb1]
    exact (sum_adjPairs_swap Q (fun a b ↦ if a ∈ S ∧ b ∉ S then (1 : ℝ) else 0)).symm
  have hsumpt := Finset.sum_le_sum fun p (_ : p ∈ adjPairs Q) ↦ hpt p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← hb1, ← hb2]
    at hsumpt
  have hexpS := hexp S hSne (by omega)
  rw [hsum]
  have : 2 * d * (c * S.card) ≤ c * (bdry Q S + bdry Q S) := by
    nlinarith
  nlinarith

/-! ### The Cheeger-type bound (Lemma 10.4(c)) -/

/-- **Lemma 10.4(c).** For `g ≥ 0` whose support has at most `K` vertices, `d² ‖g‖² ≤ D E(g)`. -/
theorem energy_ge (hD : MaxDeg Q D) {K : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hexp : ∀ S : Finset V, S.Nonempty → S.card ≤ K → d * S.card ≤ bdry Q S)
    (g : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hsupp : (supp g).card ≤ K) :
    d ^ 2 * ∑ x, g x ^ 2 ≤ D * energy Q g := by
  have hsupp2 : supp (fun x ↦ g x ^ 2) = supp g := by
    ext x; simp [supp]
  have hco := coarea Q hexp (fun x ↦ g x ^ 2) (fun x ↦ sq_nonneg _)
    (by rw [hsupp2]; exact hsupp)
  have hfac : ∀ p : V × V, |g p.1 ^ 2 - g p.2 ^ 2| = |g p.1 - g p.2| * (g p.1 + g p.2) := by
    intro p
    rw [show g p.1 ^ 2 - g p.2 ^ 2 = (g p.1 - g p.2) * (g p.1 + g p.2) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hg _) (hg _))]
  simp_rw [hfac] at hco
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (adjPairs Q) (fun p ↦ |g p.1 - g p.2|)
    (fun p ↦ g p.1 + g p.2)
  simp only [sq_abs] at hcs
  have hb : ∑ p ∈ adjPairs Q, (g p.1 + g p.2) ^ 2 ≤ 4 * D * ∑ x, g x ^ 2 := by
    have h1 : ∀ p : V × V, (g p.1 + g p.2) ^ 2 ≤ 2 * g p.1 ^ 2 + 2 * g p.2 ^ 2 := fun p ↦ by
      nlinarith [sq_nonneg (g p.1 - g p.2)]
    have h2 := sum_adjPairs_swap Q (fun a _ ↦ g a ^ 2)
    have h3 := sum_adjPairs_fst Q (fun x ↦ g x ^ 2)
    have h4 : ∑ x, (deg Q x : ℝ) * g x ^ 2 ≤ ∑ x, (D : ℝ) * g x ^ 2 :=
      Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hD x)
        (sq_nonneg _)
    calc ∑ p ∈ adjPairs Q, (g p.1 + g p.2) ^ 2
        ≤ ∑ p ∈ adjPairs Q, (2 * g p.1 ^ 2 + 2 * g p.2 ^ 2) := Finset.sum_le_sum fun p _ ↦ h1 p
      _ = 2 * ∑ p ∈ adjPairs Q, g p.1 ^ 2 + 2 * ∑ p ∈ adjPairs Q, g p.2 ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = 4 * ∑ x, (deg Q x : ℝ) * g x ^ 2 := by rw [h2, h3]; ring
      _ ≤ 4 * ∑ x, (D : ℝ) * g x ^ 2 := by linarith
      _ = 4 * D * ∑ x, g x ^ 2 := by rw [← Finset.mul_sum]; ring
  set N := ∑ x, g x ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE0 := energy_nonneg Q g
  have hlhs : 0 ≤ 2 * d * N := by positivity
  have hsq : (2 * d * N) ^ 2 ≤ energy Q g * (4 * D * N) := by
    calc (2 * d * N) ^ 2 ≤ (∑ p ∈ adjPairs Q, |g p.1 - g p.2| * (g p.1 + g p.2)) ^ 2 :=
          pow_le_pow_left₀ hlhs hco 2
      _ ≤ (∑ p ∈ adjPairs Q, (g p.1 - g p.2) ^ 2) * ∑ p ∈ adjPairs Q, (g p.1 + g p.2) ^ 2 := hcs
      _ ≤ energy Q g * (4 * D * N) := mul_le_mul_of_nonneg_left hb hE0
  rcases hN0.eq_or_lt with hN0' | hNpos
  · rw [← hN0']; simp only [mul_zero]; positivity
  · have : 4 * N * (d ^ 2 * N) ≤ 4 * N * (D * energy Q g) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)

/-! ### Truncation -/

section Trunc

variable {K : ℕ} (f : V → ℝ)

/-- The truncation `(f − 1/K)₊`. -/
noncomputable def trunc (K : ℕ) (f : V → ℝ) (x : V) : ℝ := max (f x - 1 / K) 0

omit [Fintype V] [DecidableEq V] in
lemma trunc_nonneg (x : V) : 0 ≤ trunc K f x := le_max_right _ _

omit [DecidableEq V] in
lemma card_supp_trunc (hK : 0 < K) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x, f x = 1) :
    (supp (trunc K f)).card ≤ K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hmem : ∀ x ∈ supp (trunc K f), 1 / (K : ℝ) < f x := by
    intro x hx
    have hx' : trunc K f x ≠ 0 := (Finset.mem_filter.1 hx).2
    simp only [trunc] at hx'
    by_contra h
    push Not at h
    exact hx' (max_eq_right (by linarith))
  have h1 : ((supp (trunc K f)).card : ℝ) * (1 / K) ≤ ∑ x ∈ supp (trunc K f), f x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx ↦ (hmem x hx).le
  have h2 : ∑ x ∈ supp (trunc K f), f x ≤ ∑ x, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hf0 x
  rw [hf1] at h2
  have : ((supp (trunc K f)).card : ℝ) ≤ K := by
    have := h1.trans h2
    rwa [mul_one_div, div_le_one hKr] at this
  exact_mod_cast this

omit [DecidableEq V] in
lemma sum_trunc_sq (hf0 : ∀ x, 0 ≤ f x) :
    ∑ x, f x ^ 2 - 2 / K * ∑ x, f x ≤ ∑ x, trunc K f x ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  simp only [trunc]
  rcases le_total (f x - 1 / K) 0 with h | h
  · rw [max_eq_right h]
    have h0 := hf0 x
    have : 0 ≤ (1 : ℝ) / K := by positivity
    have : f x ≤ 1 / K := by linarith
    have : f x ^ 2 ≤ 2 / K * f x := by
      rw [show 2 / (K : ℝ) = 2 * (1 / K) by ring]; nlinarith
    linarith
  · rw [max_eq_left h]
    rw [show 2 / (K : ℝ) = 2 * (1 / K) by ring]
    nlinarith [sq_nonneg ((1 : ℝ) / K)]

omit [DecidableEq V] in
lemma energy_trunc_le : energy Q (trunc K f) ≤ energy Q f := by
  refine Finset.sum_le_sum fun p _ ↦ ?_
  have := abs_max_sub_max_le_abs (f p.1 - 1 / K) (f p.2 - 1 / K) 0
  rw [show f p.1 - 1 / K - (f p.2 - 1 / K) = f p.1 - f p.2 by ring] at this
  simp only [trunc]
  rw [← sq_abs, ← sq_abs (f p.1 - f p.2)]
  exact pow_le_pow_left₀ (abs_nonneg _) this 2

end Trunc

/-! ### One step, and decay (Lemma 10.5) -/

/-- **Lemma 10.5(a).** One step of the walk from a density `f`: `‖Pf‖² ≤ θ ‖f‖² + 2(1 − θ)/K` with
`θ = 1 − d²/(4D²)`. -/
theorem step (hD : MaxDeg Q D) (hD1 : 1 ≤ D) {K : ℕ} (hK : 0 < K) {d : ℝ} (hd : 0 ≤ d)
    (hexp : Expands Q K d) (f : V → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∑ x, f x = 1) :
    ∑ x, (walkP Q D *ᵥ f) x ^ 2 ≤
      (1 - d ^ 2 / (4 * D ^ 2)) * ∑ x, f x ^ 2 + 2 * (d ^ 2 / (4 * D ^ 2)) / K := by
  have hexp' : ∀ S : Finset V, S.Nonempty → S.card ≤ K → d * S.card ≤ bdry Q S :=
    fun S hS hSK ↦ (hexp S hS hSK).le
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have h1 := norm_mulVec_sq_le Q hD hD1 f
  have h2 := energy_trunc_le Q (K := K) f
  have h3 := energy_ge Q hD hd hexp' (trunc K f) (trunc_nonneg f)
    (card_supp_trunc f hK hf0 hf1)
  have h4 := sum_trunc_sq (K := K) f hf0
  rw [hf1, mul_one] at h4
  set θ' := d ^ 2 / (4 * D ^ 2) with hθ'
  have hθ'0 : 0 ≤ θ' := by positivity
  have h5 : θ' * ∑ x, trunc K f x ^ 2 ≤ energy Q (trunc K f) / (4 * D) := by
    rw [hθ', div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : θ' * (∑ x, f x ^ 2 - 2 / K) ≤ θ' * ∑ x, trunc K f x ^ 2 :=
    mul_le_mul_of_nonneg_left h4 hθ'0
  have h7 : energy Q (trunc K f) / (4 * D) ≤ energy Q f / (4 * D) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have : 2 * θ' / K = θ' * (2 / K) := by ring
  rw [this]
  nlinarith

/-- The powers of the walk matrix are symmetric. -/
lemma walkP_pow_symm (j : ℕ) (x y : V) : (walkP Q D ^ j) x y = (walkP Q D ^ j) y x := by
  have : (walkP Q D)ᵀ = walkP Q D := by
    ext a b; exact walkP_symm Q b a
  have h := congrFun (congrFun (Matrix.transpose_pow (walkP Q D) j) x) y
  rw [this] at h
  simpa [Matrix.transpose_apply] using h.symm

lemma walkP_pow_nonneg (hD : MaxDeg Q D) (j : ℕ) (x y : V) : 0 ≤ (walkP Q D ^ j) x y := by
  induction j generalizing y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih z) (walkP_nonneg Q hD z y)

lemma walkP_pow_row (j : ℕ) (x : V) : ∑ y, (walkP Q D ^ j) x y = 1 := by
  induction j with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, walkP_row, mul_one]
    exact ih

lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt ha
  have := Real.sq_sqrt hb
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, mul_nonneg (Real.sqrt_nonneg a)
    (Real.sqrt_nonneg b)]

/-- **Lemma 10.5(b): decay of return probabilities.** -/
theorem decay (hD : MaxDeg Q D) (hD1 : 1 ≤ D) {K : ℕ} (hK : 0 < K) {d : ℝ} (hd : 0 ≤ d)
    (hdD : d ≤ D) (hexp : Expands Q K d) (j : ℕ) (x : V) :
    (walkP Q D ^ j) x x ≤ √(1 - d ^ 2 / (4 * D ^ 2)) ^ j + √(2 / K) := by
  set θ := 1 - d ^ 2 / (4 * D ^ 2) with hθ
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD1
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  -- the row `x` of `P^i`
  set f : ℕ → V → ℝ := fun i y ↦ (walkP Q D ^ i) x y with hf
  have hstep : ∀ i, f (i + 1) = walkP Q D *ᵥ f i := by
    intro i
    funext y
    simp only [hf, pow_succ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [walkP_symm Q z y, mul_comm]
  have hnorm : ∀ i, ∑ y, f i y ^ 2 ≤ θ ^ i + 2 / K := by
    intro i
    induction i with
    | zero =>
      simp only [hf, pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Ne.symm hy]) (by simp)]
      simp only [ite_true, one_pow]
      have : 0 ≤ 2 / (K : ℝ) := by positivity
      linarith
    | succ i ih =>
      rw [hstep]
      have h := step Q hD hD1 hK hd hexp (f i) (fun y ↦ walkP_pow_nonneg Q hD i x y)
        (walkP_pow_row Q i x)
      have : d ^ 2 / (4 * D ^ 2) = 1 - θ := by rw [hθ]; ring
      rw [this, sub_sub_cancel] at h
      calc ∑ y, (walkP Q D *ᵥ f i) y ^ 2 ≤ θ * ∑ y, f i y ^ 2 + 2 * (1 - θ) / K := h
        _ ≤ θ * (θ ^ i + 2 / K) + 2 * (1 - θ) / K := by
          gcongr
        _ = θ ^ (i + 1) + 2 / K := by ring
  have hxx : (walkP Q D ^ j) x x ≤ √(∑ y, f j y ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    have : f j x ^ 2 ≤ ∑ y, f j y ^ 2 :=
      Finset.single_le_sum (f := fun y ↦ f j y ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
    simpa [hf] using this
  calc (walkP Q D ^ j) x x ≤ √(∑ y, f j y ^ 2) := hxx
    _ ≤ √(θ ^ j + 2 / K) := Real.sqrt_le_sqrt (hnorm j)
    _ ≤ √(θ ^ j) + √(2 / K) := sqrt_add_le_add_sqrt (by positivity) (by positivity)
    _ = √θ ^ j + √(2 / K) := by
      congr 1
      rw [show θ ^ j = (√θ ^ j) ^ 2 by
        rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hθ0]]
      exact Real.sqrt_sq (by positivity)

end GraphicTSP.Flight
