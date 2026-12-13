module

public import GraphicTSP.Model
public import GraphicTSP.Main
public import GraphicTSP.Found.All
public import GraphicTSP.Reduce.All
public import GraphicTSP.Covers.All
public import GraphicTSP.Mass.All
public import GraphicTSP.Parity.All
public import GraphicTSP.Parity.Decomp.Valid
public import GraphicTSP.Six.All
public import GraphicTSP.Six.Flight.Partition

/-!
# Main result: proof

The statement of `GraphicTSP/Challenge.lean`, proved. The algorithm is `GraphicTSP.finalAlg`
(`GraphicTSP/Main.lean`), and `GraphicTSP.approximation_of_specs` proves the theorem from the
contracts of the parts: the foundations (`foundSpec`), the reductions (`Reduce.spec`), the two
covers (`Covers.spec`), the rounding of the covers (`Mass.spec`, which uses the block rounding
`Block.spec` and the rings `Ring.spec`), the parity transfer (`Parity.spec`) and the six-cycles
(`Six.spec`).
-/

public section

namespace GraphicTSP

/-- **Graphic TSP below `4/3`**: for some constant `ε > 0`, a deterministic polynomial-time
algorithm that, on every connected simple graph `G` with at least two vertices, outputs a tour of
`G` of length at most `(4/3 - ε) tsp G`. -/
theorem approximation :
    ∃ ε : ℝ, 0 < ε ∧ ∃ A : GraphInput → List ℕ, RunsInPolyTime encGraphInput encVertexList A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
        IsTourOutput G (A (graphInput G)) ∧
          ((A (graphInput G)).length : ℝ) ≤ (4 / 3 - ε) * tsp G :=
  approximation_of_specs foundSpec Reduce.spec Covers.spec Mass.spec
    (Parity.spec Decomp.decomp_valid)
    (Six.spec (Parity.spec Decomp.decomp_valid).2 Flight.partitionCor)

end GraphicTSP
