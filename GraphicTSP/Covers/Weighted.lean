module

public import GraphicTSP.Covers.Weighted.Moves

/-!
# Weighted triangle-free 2-matchings by local search

Proposition 4.4: on `n` vertices with weights at most `M`, a triangle-free 2-matching `X` that no
change of at most `3s` pairs turns into a heavier triangle-free 2-matching has weight at least
`w(O) − 8Mn/s`, for every triangle-free 2-matching `O` (`tf2m_localOpt_bound`). It follows from
the moves of `exists_moves`: each move is a change of at most `3s` pairs, so local optimality
makes its gain nonpositive.

The files:

* `Weighted/Basic`: triangle-free 2-matchings `TF2M`, weights `wsum`, signed gains, the bound
  `|X| ≤ n`, and the Boolean test `tf2mB` on lists of pairs (`tf2mB_iff`, `wsum_toEdges`).
* `Weighted/Cut`: cutting a multigraph of maximum degree two into classes of at most `s` objects
  with at most `2N/s` separated pairs (`exists_cut`, Lemma 4.9).
* `Weighted/States`: objects (edges and colored loops), ends, degrees, states, present sets,
  lifts, `Good` and the invariant `Inv` (§4.3).
* `Weighted/Init`: the initial state (`inv_init`, Lemma 4.5).
* `Weighted/Rule1`, `Weighted/Rule2`, `Weighted/Rule3`: the three rules and the exhaustion
  `step` (Lemma 4.7).
* `Weighted/Core` (Lemma 4.8): termination (`exists_final`), maximal pairings and closed
  configurations (`good_of_closed`).
* `Weighted/Moves`: the moves and the total gain (`exists_moves`, inequality (4.1)).
* This file: `tf2m_localOpt_bound`.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

/-- **Weighted triangle-free 2-matchings by local search** (Proposition 4.4): on the
vertices `V`, with weights at most `M` on pairs of `V`, a triangle-free 2-matching `X` that no
change of at most `3s` pairs turns into a heavier triangle-free 2-matching satisfies
`w(O) ≤ w(X) + 8Mn/s` for every triangle-free 2-matching `O`, where `n = |V|`. -/
theorem tf2m_localOpt_bound {V : List ℕ} {w : ℕ → ℕ → ℕ} {M : ℕ}
    (hw : ∀ u ∈ V, ∀ v ∈ V, w u v ≤ M) (s : ℕ) (hs : 1 ≤ s) (X : Finset (Sym2 ℕ))
    (hX : TF2M V X)
    (hopt : ∀ Y, TF2M V Y → (symmDiff X Y).card ≤ 3 * s → wsum w Y ≤ wsum w X)
    (O : Finset (Sym2 ℕ)) (hO : TF2M V O) :
    (wsum w O : ℚ) ≤ wsum w X + 8 * M * V.length / s := by
  obtain ⟨I, B, hB, -, hsum⟩ := exists_moves ⟨V, X, O, w, M, hX, hO, hw⟩ s hs
  dsimp only at hsum
  have hle : ∑ i ∈ I, ((wsum w (symmDiff X (B i)) : ℤ) - wsum w X) ≤ 0 := by
    refine sum_nonpos fun i hi ↦ ?_
    obtain ⟨-, hcard, htf⟩ := hB i hi
    have h1 := hopt _ htf (by rw [symmDiff_symmDiff_cancel_left]; exact hcard)
    have h2 : (wsum w (symmDiff X (B i)) : ℤ) ≤ wsum w X := by exact_mod_cast h1
    linarith
  have key : (s : ℤ) * ((wsum w O : ℤ) - wsum w X) ≤ 8 * M * V.length := by
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℤ) s)
    linarith
  have keyQ : (s : ℚ) * ((wsum w O : ℚ) - wsum w X) ≤ 8 * M * V.length := by exact_mod_cast key
  have hs' : (0 : ℚ) < s := by exact_mod_cast hs
  rw [← sub_le_iff_le_add', le_div_iff₀ hs']
  linarith

end GraphicTSP.Weighted
