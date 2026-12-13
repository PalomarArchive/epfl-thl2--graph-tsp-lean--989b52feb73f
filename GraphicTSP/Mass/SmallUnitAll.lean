module

public import GraphicTSP.Mass.SmallUnitStepD0
public import GraphicTSP.Mass.SmallUnitStepD12
public import GraphicTSP.Mass.SmallUnitPolyTime2
public import GraphicTSP.Found.Join.MinJoin
public import GraphicTSP.Mass.PendantPT

/-!
# The small-subtree candidates, assembled

The three properties of the small-subtree candidates that the assembly (`spec_of_parts`,
`Mass/All.lean`) asks for, for `S := smallCands J R (PendU.pCands J X) RB`:

* **`smallOK_of_gap`**: `SmallOK S` (the requirement of Lemma 8.19, with the tree bound),
  from the contracts of `J`, `R`, `RB`, `BT`, the pendant candidates' `RestOK X`, and the
  configurations left open at units with one or two repeated visits (`SuD12Gap`,
  `Mass/SmallUnitStepD12.lean`: the small configurations of §8.5 at `n_v ≤ 5`, and
  pendant case (c) below a small root);
* `smallCands_polytimeR` (`Mass/SmallUnitPolyTime2.lean`): polynomial time;
* `smallSize_smallCandsR` (`Mass/SmallUnitPolyTime2.lean`): the size bound `SmallSize`.

**`small_parts`** packages the three for `J = minJoin Matching.edmondsAlg`, in the shape of the
corresponding conjuncts of `spec_of_parts` (with `SmallSize` unfolded).
-/

@[expose] public section

namespace GraphicTSP.Mass

open Turing.MultiTapeTM

/-- **The contract of `S`** for `smallCands J R (PendU.pCands J X) RB`, given the configurations
left open at units with one or two repeated visits (`SuD12Gap`). -/
theorem smallOK_of_gap {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
    {RB : MGraph × BlockIn → List Group} {BT : MGraph × Cover → BTree}
    {X : MGraph → Cover → BTree → ℕ → List Group → List Res}
    (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hRB : IsRoundBlockAlg RB) (hBT : IsBlockTreeAlg BT)
    (hX : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendU.RestOK X G C (BT (G, C)))
    (hgap : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SuD12Gap J R X walk G C (BT (G, C))) :
    ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SmallOK (smallCands J R (PendU.pCands J X) RB) walk G C (BT (G, C)) := by
  have hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK (PendU.pCands J X) G C (BT (G, C)) :=
    fun K G C hK hRd hC ↦ PendU.pendOK_pCands hJ hRd.simpleConn.1.1 hC
      (hBT.2 K G C hK hRd hC) (hX K G C hK hRd hC)
  refine smallOKK hJ hR hRB hBT hP fun walk K G C hK hRd hcase ↦ ?_
  have hC := hcase.coverOK
  have hG : G.WF := hRd.simpleConn.1.1
  have hT := hBT.2 K G C hK hRd hC
  exact suStepK_of_low hJ hG hcase hT (suStepKLow_of_d12 hJ hG hcase hT
    (hgap walk K G C hK hRd hcase) (suStep_d0 hJ hR hK hRd hcase hT))

/-- **The small-subtree candidates for `spec_of_parts`**: for `J = minJoin
Matching.edmondsAlg` and `S := smallCands J R (PendU.pCands J X) RB`, the contract `SmallOK`,
polynomial time on `encWUIn`, and the size bound (`SmallSize BT S` of `Mass/All.lean`,
unfolded), given the configurations left open (`SuD12Gap`). -/
theorem small_parts {RB : MGraph × BlockIn → List Group} {BT : MGraph × Cover → BTree}
    {R : MGraph × RingIn → List Res} {X : MGraph → Cover → BTree → ℕ → List Group → List Res}
    (hRB : IsRoundBlockAlg RB) (hBT : IsBlockTreeAlg BT) (hR : IsRingAlg R)
    (hX : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendU.RestOK X G C (BT (G, C)))
    (hXp : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      X x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) RPT.encUIn (encList encRes))
    (hgap : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SuD12Gap (minJoin Matching.edmondsAlg) R X walk G C (BT (G, C))) :
    (∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
        CaseOK walk G C → SmallOK (smallCands (minJoin Matching.edmondsAlg) R
          (PendU.pCands (minJoin Matching.edmondsAlg) X) RB) walk G C (BT (G, C))) ∧
      ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
        smallCands (minJoin Matching.edmondsAlg) R (PendU.pCands (minJoin Matching.edmondsAlg) X)
          RB x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes) ∧
      ∃ cS dS : ℕ, ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K →
        ReducedProps K G → CaseOK walk G C → ∀ w < C.units.length, ∀ gs,
        UIn G C (BT (G, C)) w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
        ∀ r ∈ smallCands (minJoin Matching.edmondsAlg) R
          (PendU.pCands (minJoin Matching.edmondsAlg) X) RB walk G C (BT (G, C)) w gs,
          resMu r ≤ grpMu gs + cS * (skelU G C (BT (G, C)) w + 2) ^ dS := by
  have hJ := isMinJoinAlg_minJoin_edmondsAlg
  have hPp := PendU.pCands_polytimeR hJ.1 hXp
  exact ⟨smallOK_of_gap hJ hR hRB hBT hX hgap, smallCands_polytimeR hJ.1 hR.1 hPp hRB.1,
    smallSize_smallCandsR hJ.1 hR.1 hPp hRB.1 BT⟩

end GraphicTSP.Mass
