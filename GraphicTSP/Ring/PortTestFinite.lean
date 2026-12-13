module

public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# The port test: finite checks on the square and the pentagon

The combinatorics of the port test (Lemma 6.16) on the positions
`Fin 4` of a square and `Fin 5` of a pentagon, checked by `decide`.

* `Arc s i j`: every position on the forward arc from `i` to `j` satisfies `s`; along such an arc,
  an equivalence relation containing the steps `t ~ t + 1` between positions in `s` relates `i`
  and `j` (`Arc.rel`).
* `sq_classify`, `pent_classify`: a set of at least two positions of a square meets both color
  classes and is connected by arcs inside it, or it is an opposite pair; a set of at least two
  positions of a pentagon is connected by arcs inside it, or it is a nonadjacent pair or a set
  `{a, a + 1, a + 3}` (the port sets that are not arc-connected, in the proof of Lemma 6.16).
* `sq_color`: an even set of positions of a square with an odd number of positions of the color
  class `{0, 2}` is an adjacent pair; `sq_opp`: an even subset of an opposite pair `{a, a + 2}`
  containing `a` is the whole pair.
* `fin4_facts`, `fin5_facts`: the arithmetic of positions used by the port test.
-/

@[expose] public section

namespace GraphicTSP

namespace RingPort

/-- Every position on the forward arc of the cycle `Fin n` from `i` to `j` satisfies `s`. -/
def Arc {n : ℕ} [NeZero n] (s : Fin n → Bool) (i j : Fin n) : Prop :=
  ∀ k : Fin n, k ≤ j - i → s (i + k) = true

instance {n : ℕ} [NeZero n] (s : Fin n → Bool) (i j : Fin n) : Decidable (Arc s i j) := by
  unfold Arc; infer_instance

/-- An equivalence relation containing the steps `t ~ t + 1` between positions in `s` relates the
two ends of an arc inside `s`. -/
theorem Arc.rel {n : ℕ} [NeZero n] {s : Fin n → Bool} {R : Fin n → Fin n → Prop}
    (hR : Equivalence R) (hstep : ∀ t, s t = true → s (t + 1) = true → R t (t + 1))
    {i j : Fin n} (h : Arc s i j) : R i j := by
  have key : ∀ m : ℕ, ∀ k : Fin n, k.val = m → k ≤ j - i → R i (i + k) := by
    intro m
    induction m with
    | zero =>
      intro k hk _
      have : k = 0 := Fin.ext (by simpa using hk)
      subst this
      simpa using hR.refl i
    | succ m ih =>
      intro k hk hkj
      have hlt : m < n := by have := k.isLt; omega
      have hk' : i + k = i + (⟨m, hlt⟩ : Fin n) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, hk, Fin.val_one']
        rw [← Nat.add_mod, Nat.add_assoc]
      have hle : (⟨m, hlt⟩ : Fin n) ≤ j - i := by
        rw [Fin.le_def] at hkj ⊢
        simp only at hkj ⊢
        omega
      have h1 := ih _ rfl hle
      have h2 := hstep (i + ⟨m, hlt⟩) (h _ hle) (by rw [← hk']; exact h k hkj)
      rw [hk']
      exact hR.trans h1 h2
  simpa using key _ (j - i) rfl le_rfl

/-- **Port sets of a square** (Lemma 6.16): a set of at least two positions of `Fin 4` meets
both color classes `{0, 2}`, `{1, 3}` and is connected by arcs inside it, or it is an opposite
pair. -/
theorem sq_classify : ∀ s : Fin 4 → Bool, 2 ≤ (Finset.univ.filter fun t ↦ s t = true).card →
    ((s 0 = true ∨ s 2 = true) ∧ (s 1 = true ∨ s 3 = true) ∧
      ∀ a b, s a = true → s b = true → Arc s a b ∨ Arc s b a) ∨
    ∃ a : Fin 4, ∀ t, s t = true ↔ (t = a ∨ t = a + 2) := by
  decide

/-- **Port sets of a pentagon** (Lemma 6.16): a set of at least two positions of `Fin 5` is
connected by arcs inside it, or it is a nonadjacent pair `{a, a + 2}`, or a set `{a, a + 1, a + 3}`.
-/
theorem pent_classify : ∀ s : Fin 5 → Bool, 2 ≤ (Finset.univ.filter fun t ↦ s t = true).card →
    (∀ a b, s a = true → s b = true → Arc s a b ∨ Arc s b a) ∨
    (∃ a : Fin 5, ∀ t, s t = true ↔ (t = a ∨ t = a + 2)) ∨
    ∃ a : Fin 5, ∀ t, s t = true ↔ (t = a ∨ t = a + 1 ∨ t = a + 3) := by
  decide

/-- **The color argument on a square**: an even set of positions with an odd number of positions
in `{0, 2}` is an adjacent pair. -/
theorem sq_color : ∀ x : Fin 4 → Bool, (Finset.univ.filter fun t ↦ x t = true).card % 2 = 0 →
    (Finset.univ.filter fun t ↦ x t = true ∧ (t = 0 ∨ t = 2)).card % 2 = 1 →
    ∃ a : Fin 4, ∀ t, x t = true ↔ (t = a ∨ t = a + 1) := by
  decide

/-- An even subset of an opposite pair `{a, a + 2}` of a square with `a` in it is the pair. -/
theorem sq_opp : ∀ a : Fin 4, ∀ x : Fin 4 → Bool, (∀ t, x t = true → t = a ∨ t = a + 2) →
    (Finset.univ.filter fun t ↦ x t = true).card % 2 = 0 →
    (Finset.univ.filter fun t ↦ x t = true ∧ t = a).card % 2 = 1 →
    ∀ t, x t = true ↔ (t = a ∨ t = a + 2) := by
  decide

/-- The arithmetic of positions on a square. -/
theorem fin4_facts : ∀ a : Fin 4,
    a + 1 + 1 = a + 2 ∧ a + 2 + 1 = a + 3 ∧ a + 3 + 1 = a ∧
    a ≠ a + 1 ∧ a ≠ a + 2 ∧ a ≠ a + 3 ∧ a + 1 ≠ a + 2 ∧ a + 1 ≠ a + 3 ∧ a + 2 ≠ a + 3 ∧
    ∀ t : Fin 4, t = a ∨ t = a + 1 ∨ t = a + 2 ∨ t = a + 3 := by
  decide

/-- The arithmetic of positions on a pentagon. -/
theorem fin5_facts : ∀ a : Fin 5,
    a + 1 + 1 = a + 2 ∧ a + 2 + 1 = a + 3 ∧ a + 3 + 1 = a + 4 ∧ a + 4 + 1 = a ∧
    a ≠ a + 1 ∧ a ≠ a + 2 ∧ a ≠ a + 3 ∧ a ≠ a + 4 ∧ a + 1 ≠ a + 2 ∧ a + 1 ≠ a + 3 ∧
    a + 1 ≠ a + 4 ∧ a + 2 ≠ a + 3 ∧ a + 2 ≠ a + 4 ∧ a + 3 ≠ a + 4 ∧
    ∀ t : Fin 5, t = a ∨ t = a + 1 ∨ t = a + 2 ∨ t = a + 3 ∨ t = a + 4 := by
  decide

end RingPort

end GraphicTSP
