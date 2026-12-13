module

public import GraphicTSP.Reduce.Spec
public import GraphicTSP.Covers.Spec

/-!
# Rounding a cover (§§7–8, Theorem 7.1)

The contract of `Mass`, used by `Main` (§11). `IsRoundAlg R`: on a reduced graph
and a cover of the walk case (`true`) or of the cycle case (`false`), `R` returns a partial
solution of the graph (artificial edges removed) with at most `16h` odd vertices and size at most
`4L/3 + 37h` minus the saving, `(L − n)/270` in the walk case and `p/54` in the cycle case
(`p` pentagons; pentagon shares `1/54`). Polynomial on every input.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-- **Theorem 7.1** (rounding a cover). -/
def IsRoundAlg (R : Bool × MGraph × Cover → List ℕ) : Prop :=
  ComputableInPolyTime R (encPair encBool (encPair encMGraph encCover)) encSol ∧
    ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      (WalkCaseOK G C →
        G.IsPartial (G.mult (R (true, G, C))) ∧
        G.oddCount (G.mult (R (true, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (R (true, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - ((C.L : ℚ) - G.card) / 270) ∧
      (CycleCaseOK G C →
        G.IsPartial (G.mult (R (false, G, C))) ∧
        G.oddCount (G.mult (R (false, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (R (false, G, C))) : ℚ) ≤ 4 / 3 * C.L + 37 * C.h - C.pent / 54)

/-- The contract of `Mass`. -/
def MassSpec : Prop := ∃ R, IsRoundAlg R

end GraphicTSP
