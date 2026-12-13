module

public import GraphicTSP.Reduce.Spec

/-!
# The local invariant of the reduction (Lemma 3.16)

The recursion of the reduction (§3.6) is evaluated by `Tree.evalTree` with one local
specification at every node `H` with `m` vertices: the returned multiset is partial on `H`, has
at most `τ (2m − K)₊` odd vertices, and has size at most `α tsp H + β (2m − K)₊`, where
`β = max(τ, 32/(K − 10))`. This file proves the node inequalities of that invariant as standalone
statements over `ℚ`, one per kind of node, so that the recursion only has to plug in the graph
facts.

* `pot K m = (2m − K)₊` and `beta K τ = max(τ, 32/(K − 10))`, with their elementary bounds.
* `exact_leaf`: a node solved exactly (no odd vertex, size `tsp`).
* `reduced_leaf`: a reduced node (`K ≤ m`) solved by the box solver, after its output is made
  partial at its price (odd count `≤ τm`, size `≤ α tsp + τm`).
* `contract_node`: a contraction (`m' ≤ m`, lift cost `u ≤ 1.31 ℓ ≤ α ℓ`, and
  `tsp H' + ℓ ≤ tsp H`).
* `split_node`: a split along a separator with `s ≤ 5` vertices into sides with `a + s` and
  `b + s` vertices, `a, b ≥ K`, where the optima of the sides add up to at most
  `tsp H + 4(s − 1)`; the overhead `α · 4(s − 1) ≤ 32` is paid by the drop `β (K − 2s)` of the
  potential.
* `final_bound`: the conversion to the constants `2τ` and `2τ + 64/(K − 10)` of `ReduceSpec`
  (proof of Lemma 3.5).
* Measures for the evaluator (Lemma 3.15; `Tree.nodes_le_sq` with `μ = card²`): `contract_sq_lt`
  (`(m − w + 1)² < m²`) and `split_sq_lt` (`(a + s)² + (b + s)² < (a + b + s)²`).
-/

@[expose] public section

namespace GraphicTSP.Reduce

/-! ### The potential and the constant `β` -/

/-- The potential `(2m − K)₊` of a node with `m` vertices. -/
def pot (K m : ℕ) : ℚ := max 0 (2 * (m : ℚ) - K)

/-- The error rate `β = max(τ, 32/(K − 10))` of the reduction. -/
def beta (K : ℕ) (τ : ℚ) : ℚ := max τ (32 / ((K : ℚ) - 10))

theorem pot_nonneg (K m : ℕ) : 0 ≤ pot K m := le_max_left _ _

/-- Above `K/2` vertices the potential is `2m − K`. -/
theorem pot_eq {K m : ℕ} (h : K ≤ 2 * m) : pot K m = 2 * (m : ℚ) - K := by
  have : (K : ℚ) ≤ 2 * m := by exact_mod_cast h
  exact max_eq_right (by linarith)

/-- The potential is monotone in the number of vertices. -/
theorem pot_mono (K : ℕ) {m m' : ℕ} (h : m' ≤ m) : pot K m' ≤ pot K m := by
  have : (m' : ℚ) ≤ m := by exact_mod_cast h
  exact max_le_max le_rfl (by linarith)

/-- The potential is at most `2m`. -/
theorem pot_le (K m : ℕ) : pot K m ≤ 2 * (m : ℚ) := by
  have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have : (0 : ℚ) ≤ K := Nat.cast_nonneg K
  exact max_le (by linarith) (by linarith)

/-- From `K` vertices on, the potential is at least `m`. -/
theorem le_pot {K m : ℕ} (h : K ≤ m) : (m : ℚ) ≤ pot K m := by
  rw [pot_eq (by omega)]
  have : (K : ℚ) ≤ m := by exact_mod_cast h
  linarith

theorem le_beta (K : ℕ) (τ : ℚ) : τ ≤ beta K τ := le_max_left _ _

theorem beta_nonneg (K : ℕ) {τ : ℚ} (hτ : 0 ≤ τ) : 0 ≤ beta K τ := hτ.trans (le_beta K τ)

/-- `β ≤ τ + 32/(K − 10)` for `τ ≥ 0` and `K > 10`. -/
theorem beta_le {K : ℕ} (hK : 10 < K) {τ : ℚ} (hτ : 0 ≤ τ) :
    beta K τ ≤ τ + 32 / ((K : ℚ) - 10) := by
  have hK' : (10 : ℚ) < K := by exact_mod_cast hK
  have : 0 ≤ 32 / ((K : ℚ) - 10) := div_nonneg (by norm_num) (by linarith)
  exact max_le (by linarith) (by linarith)

/-- `β x ≥ 32` once `x ≥ K − 10 > 0`. -/
theorem thirtytwo_le_beta_mul {K : ℕ} (hK : 10 < K) (τ : ℚ) {x : ℚ} (hx : (K : ℚ) - 10 ≤ x) :
    32 ≤ beta K τ * x := by
  have hK' : (0 : ℚ) < (K : ℚ) - 10 := by
    have : (10 : ℚ) < K := by exact_mod_cast hK
    linarith
  have h1 : 32 / ((K : ℚ) - 10) ≤ beta K τ := le_max_right _ _
  have h2 : 32 / ((K : ℚ) - 10) * ((K : ℚ) - 10) = 32 := div_mul_cancel₀ _ hK'.ne'
  have h3 : 0 ≤ 32 / ((K : ℚ) - 10) := div_nonneg (by norm_num) hK'.le
  calc (32 : ℚ) = 32 / ((K : ℚ) - 10) * ((K : ℚ) - 10) := h2.symm
    _ ≤ beta K τ * ((K : ℚ) - 10) := mul_le_mul_of_nonneg_right h1 hK'.le
    _ ≤ beta K τ * x := mul_le_mul_of_nonneg_left hx (h3.trans h1)

/-! ### The node inequalities -/

/-- **Exact leaf**: no odd vertex and size `tsp` satisfy the invariant. -/
theorem exact_leaf {K m : ℕ} {α τ T : ℚ} (hα : 1 ≤ α) (hτ : 0 ≤ τ) (hT : 0 ≤ T) :
    (0 : ℚ) ≤ τ * pot K m ∧ T ≤ α * T + beta K τ * pot K m := by
  have hp := pot_nonneg K m
  have hb := beta_nonneg K hτ
  refine ⟨mul_nonneg hτ hp, ?_⟩
  nlinarith [mul_nonneg hb hp]

/-- **Reduced leaf**: on a node with at least `K` vertices, the box guarantee `(α, τ)` (odd count
`≤ τm`, size `≤ α T + τm` after connecting at the price) implies the invariant. -/
theorem reduced_leaf {K m : ℕ} {α τ T o z : ℚ} (hm : K ≤ m) (hτ : 0 ≤ τ) (ho : o ≤ τ * m)
    (hz : z ≤ α * T + τ * m) : o ≤ τ * pot K m ∧ z ≤ α * T + beta K τ * pot K m := by
  have h1 := le_pot hm
  have h2 : τ * m ≤ τ * pot K m := mul_le_mul_of_nonneg_left h1 hτ
  have h3 : τ * pot K m ≤ beta K τ * pot K m :=
    mul_le_mul_of_nonneg_right (le_beta K τ) (pot_nonneg K m)
  exact ⟨ho.trans h2, by linarith⟩

/-- **Contraction**: the child has `m' ≤ m` vertices and satisfies the invariant; the lift does
not increase the odd count and costs at most `u` with `100u ≤ 131ℓ`; the optimum dropped by at
least `ℓ`. Then the node satisfies the invariant (for `α ≥ 131/100`). -/
theorem contract_node {K m m' : ℕ} {α τ T T' o o' z z' u ℓ : ℚ} (hm : m' ≤ m) (hτ : 0 ≤ τ)
    (hα : 131 / 100 ≤ α) (hℓ : 0 ≤ ℓ) (ho : o ≤ o') (ho' : o' ≤ τ * pot K m')
    (hz : z ≤ z' + u) (hz' : z' ≤ α * T' + beta K τ * pot K m') (hu : 100 * u ≤ 131 * ℓ)
    (hT : T' + ℓ ≤ T) : o ≤ τ * pot K m ∧ z ≤ α * T + beta K τ * pot K m := by
  have hp := pot_mono K hm
  have hb := beta_nonneg K hτ
  have h1 : τ * pot K m' ≤ τ * pot K m := mul_le_mul_of_nonneg_left hp hτ
  have h2 : beta K τ * pot K m' ≤ beta K τ * pot K m := mul_le_mul_of_nonneg_left hp hb
  have h3 : u ≤ α * ℓ := by nlinarith
  have h4 : α * T' + α * ℓ ≤ α * T := by nlinarith
  exact ⟨ho.trans (ho'.trans h1), by linarith⟩

/-- **Split**: a separator with `1 ≤ s ≤ 5` vertices, sides with `a + s` and `b + s` vertices,
`a, b ≥ K > 10`, children satisfying the invariant, odd counts and sizes adding up, and optima
adding up to at most `T + 4(s − 1)`. Then the node, with `a + b + s` vertices, satisfies the
invariant (for `0 ≤ α ≤ 2`). -/
theorem split_node {K a b s : ℕ} {α τ T T₁ T₂ o o₁ o₂ z z₁ z₂ : ℚ} (hK : 10 < K) (ha : K ≤ a)
    (hb : K ≤ b) (hs1 : 1 ≤ s) (hs : s ≤ 5) (hτ : 0 ≤ τ) (hα0 : 0 ≤ α) (hα : α ≤ 2)
    (ho : o ≤ o₁ + o₂) (ho₁ : o₁ ≤ τ * pot K (a + s)) (ho₂ : o₂ ≤ τ * pot K (b + s))
    (hz : z ≤ z₁ + z₂) (hz₁ : z₁ ≤ α * T₁ + beta K τ * pot K (a + s))
    (hz₂ : z₂ ≤ α * T₂ + beta K τ * pot K (b + s)) (hT : T₁ + T₂ ≤ T + 4 * ((s : ℚ) - 1)) :
    o ≤ τ * pot K (a + b + s) ∧ z ≤ α * T + beta K τ * pot K (a + b + s) := by
  have hpa : pot K (a + s) = 2 * ((a + s : ℕ) : ℚ) - K := pot_eq (by omega)
  have hpb : pot K (b + s) = 2 * ((b + s : ℕ) : ℚ) - K := pot_eq (by omega)
  have hpm : pot K (a + b + s) = 2 * ((a + b + s : ℕ) : ℚ) - K := pot_eq (by omega)
  push_cast at hpa hpb hpm
  have hdrop : pot K (a + s) + pot K (b + s) + ((K : ℚ) - 2 * s) = pot K (a + b + s) := by
    rw [hpa, hpb, hpm]; ring
  have hs' : (s : ℚ) ≤ 5 := by exact_mod_cast hs
  have hs1' : (1 : ℚ) ≤ s := by exact_mod_cast hs1
  have hK' : (10 : ℚ) < K := by exact_mod_cast hK
  have h32 : 32 ≤ beta K τ * ((K : ℚ) - 2 * s) := thirtytwo_le_beta_mul hK τ (by linarith)
  have hτK : 0 ≤ τ * ((K : ℚ) - 2 * s) := mul_nonneg hτ (by linarith)
  have hover : α * (4 * ((s : ℚ) - 1)) ≤ 32 := by nlinarith
  constructor
  · rw [← hdrop]; nlinarith
  · rw [← hdrop]; nlinarith

/-- **The final bound** (proof of Lemma 3.5): the invariant implies the box guarantee with the
constants of `ReduceSpec`, `2τ` for the odd count and `2τ + 64/(K − 10)` for the size. -/
theorem final_bound {K m : ℕ} {α τ T o z : ℚ} (hK : 10 < K) (hτ : 0 ≤ τ)
    (ho : o ≤ τ * pot K m) (hz : z ≤ α * T + beta K τ * pot K m) :
    o ≤ (2 * τ + 64 / ((K : ℚ) - 10)) * m ∧ z ≤ α * T + (2 * τ + 64 / ((K : ℚ) - 10)) * m := by
  have hp := pot_le K m
  have hp0 := pot_nonneg K m
  have hm : (0 : ℚ) ≤ m := Nat.cast_nonneg m
  have hK' : (0 : ℚ) < (K : ℚ) - 10 := by
    have : (10 : ℚ) < K := by exact_mod_cast hK
    linarith
  have hc : 0 ≤ 64 / ((K : ℚ) - 10) := div_nonneg (by norm_num) hK'.le
  have hb := beta_le hK hτ
  have hb0 := beta_nonneg K hτ
  have h1 : beta K τ * pot K m ≤ (τ + 32 / ((K : ℚ) - 10)) * (2 * m) :=
    mul_le_mul hb hp hp0 (by linarith)
  have h2 : (τ + 32 / ((K : ℚ) - 10)) * (2 * m) = (2 * τ + 64 / ((K : ℚ) - 10)) * m := by ring
  constructor
  · nlinarith
  · linarith

/-! ### Measures for the evaluator -/

/-- **Contraction measure**: contracting `w ≥ 2` of the `m` vertices to one lowers `m²`. -/
theorem contract_sq_lt {m w : ℕ} (hw : 2 ≤ w) (hwm : w ≤ m) : (m - w + 1) ^ 2 < m ^ 2 :=
  Nat.pow_lt_pow_left (by omega) (by norm_num)

/-- The contracted graph keeps at least one vertex. -/
theorem one_le_contract_sq (m w : ℕ) : 1 ≤ (m - w + 1) ^ 2 :=
  Nat.one_le_pow _ _ (by omega)

/-- **Split measure**: two sides sharing `s ≥ 1` vertices, each with at least `s` vertices of its
own, have squares adding up to less than the square of the whole. -/
theorem split_sq_lt {a b s : ℕ} (hs : 1 ≤ s) (ha : s ≤ a) (hb : s ≤ b) :
    (a + s) ^ 2 + (b + s) ^ 2 < (a + b + s) ^ 2 := by
  have : s * s < 2 * (a * b) := by
    have := Nat.mul_le_mul ha hb
    have : 0 < s * s := Nat.mul_pos hs hs
    omega
  nlinarith

/-- Each side of a split is smaller than the whole. -/
theorem split_side_lt {a b s : ℕ} (hb : 1 ≤ b) : (a + s) ^ 2 < (a + b + s) ^ 2 :=
  Nat.pow_lt_pow_left (by omega) (by norm_num)

end GraphicTSP.Reduce
