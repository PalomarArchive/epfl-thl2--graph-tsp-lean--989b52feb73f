module

public import GraphicTSP.Found.Join.MinJoin
public import GraphicTSP.Found.Join.TwoThirds
public import GraphicTSP.Found.Graph.Paths
public import GraphicTSP.Found.Graph.Blocks
public import GraphicTSP.Found.Graph.Bfs
public import GraphicTSP.Found.Sol.Exact

/-!
# The statements of the foundation, proved (§2)

`foundSpec : FoundSpec` collects the foundation's algorithms with their contracts: minimum
`T`-joins (through Edmonds' algorithm with binary costs; Theorem 2.10), the 2/3 theorem
(Theorem 2.13), `k` disjoint paths (Theorem 2.18), blocks (Lemma 2.19), shortest paths and
component labels (Lemma 2.20), and capped exact connected solutions (Lemma 2.21).
-/

@[expose] public section

namespace GraphicTSP

/-- **The foundation.** Every contract of `FoundSpec` has an algorithm. -/
theorem foundSpec : FoundSpec :=
  ⟨exists_isMinJoinAlg, twoThirdsSpec, fun k ↦ ⟨_, Paths.isDisjointPathsAlg_disjointPaths k⟩,
    ⟨_, isBlocksAlg_blocks⟩, ⟨_, isShortestPathAlg_bfsPath⟩, ⟨_, isCompLabelAlg_compLabels⟩,
    fun cap ↦ ⟨_, isExactConnAlg_exactConn cap⟩⟩

end GraphicTSP
