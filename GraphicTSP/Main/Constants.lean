module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.Field.Rat

/-!
# The constants of the final combination (§11.1)

The constants of the final combination, all rational, as functions of the constants `t₀, σ` of
Theorem 10.1 (`SixSpec`) and `C` of Theorem 9.2 (`RepairSpec` at `q`), in the order of §11.1:

`t = min(t₀, 1/1000)`, `a = t / 20`, `g = a / 54`, `q = g / 200`,
`δ = g / (4 (84 + 320 C))`, `ν = min(δ / 270, g / 2, σ)`, `α = 4/3 − ν/2`.

* `Chain`: the numeric facts of equation (11.1) that the case analysis of Proposition 11.6 uses,
  for these constants and a pair `η, ζ` with `39 ζ ≤ η` (`chain`).
* `q_pos`, `q_lt`: `0 < q < 1/10`, so that `RepairSpec` applies at `q`.
* `nu_pos`, `one_le_alpha`, `alpha_ge`, `alpha_le`: `ν > 0` and `131/100 ≤ α ≤ 2`, so that
  Lemma 3.5 (`ReduceSpec`) and Theorem 9.1 (`TransferSpec`) apply at `α`.
-/

@[expose] public section

namespace GraphicTSP

namespace Main

/-! ### The constants -/

/-- `t = min(t₀, 1/1000)`. -/
def tC (t₀ : ℚ) : ℚ := min t₀ (1 / 1000)

/-- `a = t / 20`. -/
def aC (t₀ : ℚ) : ℚ := tC t₀ / 20

/-- `g = a / 54`. -/
def gC (t₀ : ℚ) : ℚ := aC t₀ / 54

/-- `q = g / 200`, the parameter of the repair (Theorem 9.2). -/
def qC (t₀ : ℚ) : ℚ := gC t₀ / 200

/-- `δ = g / (4 (84 + 320 C))`. -/
def δC (t₀ : ℚ) (C : ℕ) : ℚ := gC t₀ / (4 * (84 + 320 * C))

/-- `ν = min(δ / 270, g / 2, σ)`. -/
def νC (t₀ σ : ℚ) (C : ℕ) : ℚ := min (min (δC t₀ C / 270) (gC t₀ / 2)) σ

/-- `α = 4/3 − ν/2`, the ratio of the box on reduced graphs. -/
def αC (t₀ σ : ℚ) (C : ℕ) : ℚ := 4 / 3 - νC t₀ σ C / 2

/-! ### The facts used by the case analysis -/

/-- The numeric facts of equation (11.1) that the case analysis of Proposition 11.6 uses. -/
structure Chain (t a g q δ ν α σ η ζ : ℚ) (C : ℕ) : Prop where
  t_pos : 0 < t
  a_pos : 0 < a
  a_le : 19 * a ≤ t
  g_pos : 0 < g
  a_eq : a = 54 * g
  q_pos : 0 < q
  q_le : 35 * q ≤ g / 4
  δ_pos : 0 < δ
  δ_eq : (84 + 320 * (C : ℚ)) * δ = g / 4
  δ_le : δ ≤ t
  ν_pos : 0 < ν
  ν_δ : ν ≤ δ / 270
  ν_g : ν ≤ g / 2
  ν_σ : ν ≤ σ
  α_eq : α = 4 / 3 - ν / 2
  η_pos : 0 < η
  ζ_pos : 0 < ζ
  ζ_le : 39 * ζ ≤ η

variable {t₀ σ : ℚ}

theorem tC_pos (ht₀ : 0 < t₀) : 0 < tC t₀ := lt_min ht₀ (by norm_num)

theorem tC_le (t₀ : ℚ) : tC t₀ ≤ 1 / 1000 := min_le_right _ _

theorem gC_pos (ht₀ : 0 < t₀) : 0 < gC t₀ := by
  have := tC_pos ht₀
  unfold gC aC
  positivity

theorem gC_le (t₀ : ℚ) : gC t₀ ≤ 1 / 1080000 := by
  have := tC_le t₀
  unfold gC aC
  linarith

theorem δC_pos (ht₀ : 0 < t₀) (C : ℕ) : 0 < δC t₀ C := by
  have := gC_pos ht₀
  unfold δC
  positivity

theorem δC_le_gC (ht₀ : 0 < t₀) (C : ℕ) : δC t₀ C ≤ gC t₀ := by
  have hg := gC_pos ht₀
  unfold δC
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℚ) ≤ 4 * (84 + 320 * C) := by
    have : (0 : ℚ) ≤ C := Nat.cast_nonneg C
    linarith
  nlinarith

/-- **`ν > 0`.** -/
theorem nu_pos (ht₀ : 0 < t₀) (hσ : 0 < σ) (C : ℕ) : 0 < νC t₀ σ C := by
  have h1 := δC_pos ht₀ C
  have h2 := gC_pos ht₀
  unfold νC
  exact lt_min (lt_min (by positivity) (by positivity)) hσ

theorem nu_le_g (t₀ σ : ℚ) (C : ℕ) : νC t₀ σ C ≤ gC t₀ / 2 :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- `0 < q`. -/
theorem q_pos (ht₀ : 0 < t₀) : 0 < qC t₀ := by
  have := gC_pos ht₀
  unfold qC
  positivity

/-- `q < 1/10`. -/
theorem q_lt (t₀ : ℚ) : qC t₀ < 1 / 10 := by
  have := gC_le t₀
  unfold qC
  linarith

/-- `131/100 ≤ α`. -/
theorem alpha_ge (t₀ σ : ℚ) (C : ℕ) : 131 / 100 ≤ αC t₀ σ C := by
  have h1 := nu_le_g t₀ σ C
  have h2 := gC_le t₀
  unfold αC
  linarith

/-- `1 ≤ α`. -/
theorem one_le_alpha (t₀ σ : ℚ) (C : ℕ) : 1 ≤ αC t₀ σ C :=
  le_trans (by norm_num) (alpha_ge t₀ σ C)

/-- `α ≤ 2`. -/
theorem alpha_le (ht₀ : 0 < t₀) (hσ : 0 < σ) (C : ℕ) : αC t₀ σ C ≤ 2 := by
  have := nu_pos ht₀ hσ C
  unfold αC
  linarith

/-- **The constants satisfy the facts of equation (11.1)** for every `η > 0`, with `ζ = η / 44`. -/
theorem chain (ht₀ : 0 < t₀) (hσ : 0 < σ) (C : ℕ) {η : ℚ} (hη : 0 < η) :
    Chain (tC t₀) (aC t₀) (gC t₀) (qC t₀) (δC t₀ C) (νC t₀ σ C) (αC t₀ σ C) σ η (η / 44) C := by
  have ht := tC_pos ht₀
  have hg := gC_pos ht₀
  have hδ := δC_pos ht₀ C
  have hδg := δC_le_gC ht₀ C
  have hC : (0 : ℚ) ≤ C := Nat.cast_nonneg C
  refine ⟨ht, (by unfold aC; positivity), (by unfold aC; linarith), hg, (by unfold gC; ring),
    q_pos ht₀, (by unfold qC; linarith), hδ, ?_, ?_, nu_pos ht₀ hσ C,
    (min_le_left _ _).trans (min_le_left _ _), nu_le_g t₀ σ C, min_le_right _ _, rfl, hη,
    (by positivity), (by linarith)⟩
  · unfold δC
    field_simp
  · have : gC t₀ ≤ tC t₀ := by unfold gC aC; linarith
    linarith

end Main

end GraphicTSP
