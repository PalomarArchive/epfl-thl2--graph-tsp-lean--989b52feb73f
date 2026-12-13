module

public import GraphicTSP.Found.Matching.Cert

/-!
# The interface of the certifying matching algorithm

`IsCertPMAlg A` is the contract of the weighted blossom algorithm (Edmonds; Schrijver, *A Course
in Combinatorial Optimization*, §5.3) with costs in unary: `A` runs in polynomial time and, on every
well-formed multigraph that has a perfect matching, outputs (the indicator, aligned with the edge
list, of) a perfect matching together with — as a mathematical witness, not as output — a feasible
dual solution of the same objective value (`IsCertFor`). The contract with costs in binary,
`IsCertPMAlgBin` (`Found/Spec.lean`), which the minimum joins use, implies it
(`Found/Matching/Bin.lean`).

Only weak duality is used downstream (`IsCertFor.weight_le`, `IsCertFor.three_mul_weight_le`).
-/

@[expose] public section

namespace GraphicTSP.Matching

/-- A polynomial-time **certifying minimum-weight perfect matching algorithm**: on a well-formed
multigraph `G` that has a perfect matching, with natural costs `c` aligned with `G.edges`,
`A (G, c)` is (the indicator of) a perfect matching of `G` certified by a dual solution. -/
def IsCertPMAlg (A : MGraph × List ℕ → List Bool) : Prop :=
  Turing.MultiTapeTM.ComputableInPolyTime A encWeighted encBoolList ∧
    ∀ (G : MGraph) (c : List ℕ), G.WF → c.length = G.edges.length →
      (∃ M, IsPerfectMatching G M) → ∃ π, IsCertFor G c (G.edgeSet (A (G, c))) π

/-- The output of a certifying algorithm is a minimum-weight perfect matching. -/
theorem IsCertPMAlg.spec {A : MGraph × List ℕ → List Bool} (hA : IsCertPMAlg A) {G : MGraph}
    {c : List ℕ} (hG : G.WF) (hc : c.length = G.edges.length)
    (hpm : ∃ M, IsPerfectMatching G M) :
    IsPerfectMatching G (G.edgeSet (A (G, c))) ∧
      ∀ N, IsPerfectMatching G N → G.weight c (G.edgeSet (A (G, c))) ≤ G.weight c N := by
  obtain ⟨π, hπ⟩ := hA.2 G c hG hc hpm
  exact ⟨hπ.1, fun _ hN ↦ hπ.weight_le hG hN⟩

end GraphicTSP.Matching
