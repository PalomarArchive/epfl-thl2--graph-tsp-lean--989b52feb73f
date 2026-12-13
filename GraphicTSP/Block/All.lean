module

public import GraphicTSP.Block.Growth
public import GraphicTSP.Block.RoundPolyTimeGroups
public import GraphicTSP.Block.TreePolyTime
public import GraphicTSP.Found.Graph.Blocks
public import GraphicTSP.Found.Graph.Paths
public import GraphicTSP.Found.Join.MinJoin

/-!
# The contracts of `Block` (§5)

**`Block.spec : BlockSpec`**, the two conjuncts of `Block/Spec.lean`:

1. **Rounding one block** (Lemma 5.12): `Block.blockAlg P J`, the rounding
   `Round.roundBlock` with the cleaned two-disjoint-paths oracle `safeP P` on inputs passing the
   check `safeIn`, no group otherwise, for `P := Paths.disjointPaths 2` (`Found`) and
   `J := minJoin Matching.edmondsAlg` (not used by the rounding):
   * polynomial time: `RPT.blockAlg_polytime` (with the certificate of `P`);
   * additive growth: `Block.blockAlg_growth`;
   * correctness: `Block.blockAlg_correct`, from `Round.roundBlock_correct` (valid
     inputs pass the check, and the cleaned oracle is a two-disjoint-paths algorithm).
2. **The tree of blocks** (Lemma 5.10): `isBlockTreeAlg_blockTree` with the blocks algorithm of
   `Found`.
-/

@[expose] public section

namespace GraphicTSP.Block

/-- **The contracts of `Block`.** -/
theorem spec : BlockSpec :=
  ⟨⟨blockAlg (Paths.disjointPaths 2) (minJoin Matching.edmondsAlg),
      RPT.blockAlg_polytime (Paths.isDisjointPathsAlg_disjointPaths 2).1 _,
      blockAlg_growth _ _,
      blockAlg_correct (Paths.isDisjointPathsAlg_disjointPaths 2) _⟩,
    ⟨_, isBlockTreeAlg_blockTree isBlocksAlg_blocks⟩⟩

end GraphicTSP.Block
