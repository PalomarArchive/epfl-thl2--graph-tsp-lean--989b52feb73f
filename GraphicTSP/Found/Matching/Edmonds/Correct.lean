module

public import GraphicTSP.Found.Matching.Edmonds.Potential
public import GraphicTSP.Found.Matching.Edmonds.Final

/-!
# Correctness of the blossom algorithm

The correctness half of `IsCertPMAlg edmondsAlg`: on a well-formed multigraph with a perfect
matching, the output of `edmondsAlg` is a perfect matching certified by a dual solution.

The internal instance `toInst (G, c)` satisfies `Hyp` (`hyp_toInst`, `Edmonds/Relabel.lean`); the
main loop ends in a perfect state satisfying the invariant (`run_spec`, `Edmonds/Potential.lean`);
its output is certified by `certHalf` for the half costs `I.half` (`isCertFor_output`,
`Edmonds/Final.lean`); and `isCertFor_toInst` transfers the certificate back to `G` and `c`.
-/

@[expose] public section

namespace GraphicTSP.Matching

open Edmonds

set_option linter.unusedVariables false in
/-- **Edmonds' weighted blossom algorithm is correct**: on a well-formed multigraph with a
perfect matching, its output is a perfect matching with a dual certificate of optimality for the
costs `c`. (The alignment `hc` of the costs is not needed: costs of non-edges are never read.) -/
theorem edmondsAlg_spec {G : MGraph} {c : List ℕ} (hG : G.WF) (hc : c.length = G.edges.length)
    (hpm : ∃ M, IsPerfectMatching G M) :
    ∃ π, IsCertFor G c (G.edgeSet (edmondsAlg (G, c))) π := by
  have hI := hyp_toInst c hG hpm
  obtain ⟨hinv, hperf⟩ := run_spec hI
  exact ⟨_, isCertFor_toInst hG (isCertFor_output hI hinv hperf)⟩

end GraphicTSP.Matching
