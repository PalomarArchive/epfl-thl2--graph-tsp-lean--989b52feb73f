module

public import GraphicTSP.Model
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
# Polynomial time in the statement's sense

`RunsInPolyTime` (`Model.lean`) asks for a machine within `c (N + 2)^d` steps and cells. Every
function that cslib-frontier certifies as `Turing.MultiTapeTM.ComputableInPolyTime` (for instance
with its `polytime` tactic) runs in polynomial time in this sense
(`runsInPolyTime_of_computableInPolyTime`), so the algorithm can be built and certified with
cslib-frontier's tools.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM Cslib

private theorem le_pow_mul {c d c' d' N : ℕ} (h : 0 < N + 2) :
    c * (N + 1) ^ d ≤ max c c' * (N + 2) ^ max d d' := by
  calc c * (N + 1) ^ d ≤ max c c' * (N + 2) ^ d :=
        Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left (by omega) _)
    _ ≤ max c c' * (N + 2) ^ max d d' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (le_max_left _ _))

/-- A function computable in polynomial time in cslib-frontier's sense runs in polynomial time in
the sense of the statement. -/
theorem runsInPolyTime_of_computableInPolyTime {α β : Type} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {A : α → β} (h : ComputableInPolyTime A encIn encOut) :
    RunsInPolyTime encIn encOut A := by
  obtain ⟨t, s, ht, hs, hA⟩ := h
  obtain ⟨c, d, hc⟩ := polynomiallyBounded_iff_le.1 ht
  obtain ⟨c', d', hc'⟩ := polynomiallyBounded_iff_le.1 hs
  refine ⟨max c c', max d d', ComputableInTimeAndSpace.mono hA (fun x ↦ ?_) (fun x ↦ ?_)⟩
  · exact (hc _).trans (le_pow_mul (by omega))
  · calc s (encIn x).length ≤ c' * ((encIn x).length + 1) ^ d' := hc' _
      _ ≤ max c' c * ((encIn x).length + 2) ^ max d' d := le_pow_mul (by omega)
      _ = max c c' * ((encIn x).length + 2) ^ max d d' := by rw [max_comm c', max_comm d']

end GraphicTSP
