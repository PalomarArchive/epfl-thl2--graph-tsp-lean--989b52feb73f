module

public import GraphicTSP.Mass.Menu
public import GraphicTSP.Mass.Spec
public import GraphicTSP.Mass.RoundK
public import GraphicTSP.Mass.RoundKPolyTime
public import GraphicTSP.Mass.SizeUnit2
public import GraphicTSP.Mass.DecompPolyTime
public import GraphicTSP.Mass.PendantUnit
public import GraphicTSP.Mass.PendantPT
public import GraphicTSP.Mass.PendantSize
public import GraphicTSP.Covers.UnitsPolyTime.Basic
public import GraphicTSP.Found.Join.MinJoin
public import GraphicTSP.Mass.SmallUnitAll
public import GraphicTSP.Mass.SmallCfg
public import GraphicTSP.Mass.PendCReq
public import GraphicTSP.Mass.PendCPT
public import GraphicTSP.Mass.PendCSize
public import GraphicTSP.Block.All
public import GraphicTSP.Ring.All

/-!
# The contract of `Mass` from its parts

**`spec_of_parts`**: the contract of `Mass` (`MassSpec`, Theorem 7.1 in polynomial time) from the
contracts of `Block` and `Ring`, for the clamped rounding `roundCoverK` (`Mass/SizeDefs.lean`: the
unit results are clamped to an additive size budget, which never triggers on the inputs of the
contract, `Mass/SizeUnit*.lean`; correctness `Mass/RoundK.lean`; certificate
`Mass/RoundKPolyTime.lean`), with the minimum join by Edmonds' algorithm, `CoverUnits.dropArt`,
and the pendant candidates `PendU.pCands J X` (Definition 8.6). What remains as a
hypothesis is, for every block rounding, tree of blocks and ring algorithm meeting their
contracts, the candidate function `X` of the last case of the doubled pendant edge
(`PendU.RestOK`, a certificate, `PendU.SizeShape`) and the small-subtree candidates `S`
(`SmallOK`, a certificate, `SmallSize`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open Turing.MultiTapeTM

/-- The size bound of the small-subtree candidates needed by the clamp (on the inputs of the
contract, with fixed multiplicities at most 2). -/
def SmallSize (BT : MGraph × Cover → BTree)
    (S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res) : Prop :=
  ∃ cS dS : ℕ, ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K →
    ReducedProps K G → CaseOK walk G C → ∀ w < C.units.length, ∀ gs,
    UIn G C (BT (G, C)) w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
    ∀ r ∈ S walk G C (BT (G, C)) w gs,
      resMu r ≤ grpMu gs + cS * (skelU G C (BT (G, C)) w + 2) ^ dS

/-- The `BT` form of the size shape `PendU.SizeShape` of the pendant candidates. -/
theorem sizeShape_BT {BT : MGraph × Cover → BTree} (hBT : IsBlockTreeAlg BT)
    {Q : MGraph → Cover → BTree → ℕ → List Group → List Res} (hQ : PendU.SizeShape Q) :
    ∃ cP dP : ℕ, ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CoverOK G C → ∀ w < C.units.length, ∀ gs, UIn G C (BT (G, C)) w gs →
      (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) → ∀ r ∈ Q G C (BT (G, C)) w gs,
        resMu r ≤ grpMu gs + cP * (skelU G C (BT (G, C)) w + 2) ^ dP := by
  obtain ⟨c, d, h⟩ := hQ
  exact ⟨c, d, fun K G C hK hRd hC w hw gs hin hfix r hr ↦
    h G C (BT (G, C)) hRd.simpleConn.1.1 hC (hBT.2 K G C hK hRd hC) w hw gs hin hfix r hr⟩

/-- **The contract of `Mass` from its parts** (the clamped rounding `roundCoverK` with the
pendant candidates `PendU.pCands J X`): given the contracts of `Block` and `Ring`, and, for every
block rounding, tree of blocks and ring algorithm meeting them, candidates `X` for the last case
of the doubled pendant edge and `S` for the small subtrees with their contracts, certificates and
size bounds. -/
theorem spec_of_parts (hB : BlockSpec) (hRg : RingSpec)
    (hrest : ∀ (RB : MGraph × BlockIn → List Group) (BT : MGraph × Cover → BTree)
      (R : MGraph × RingIn → List Res), IsRoundBlockAlg RB → IsBlockTreeAlg BT → IsRingAlg R →
      ∃ (X : MGraph → Cover → BTree → ℕ → List Group → List Res)
        (S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res),
        (∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
          PendU.RestOK X G C (BT (G, C))) ∧
        ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
          X x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) RPT.encUIn (encList encRes) ∧
        PendU.SizeShape X ∧
        (∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
          CaseOK walk G C → SmallOK S walk G C (BT (G, C))) ∧
        ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
          S x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn (encList encRes) ∧
        SmallSize BT S) :
    MassSpec := by
  obtain ⟨⟨RB, hRB⟩, BT, hBT⟩ := hB
  obtain ⟨⟨R, hR⟩, -⟩ := hRg
  obtain ⟨X, S, hX, hXp, hXs, hS, hSp, hSs⟩ := hrest RB BT R hRB hBT hR
  have hJ := isMinJoinAlg_minJoin_edmondsAlg
  have hDr := Covers.isDropArtAlg_dropArt
  have hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK (PendU.pCands (minJoin Matching.edmondsAlg) X) G C (BT (G, C)) :=
    fun K G C hK hRd hC ↦ PendU.pendOK_pCands hJ hRd.simpleConn.1.1 hC
      (hBT.2 K G C hK hRd hC) (hX K G C hK hRd hC)
  obtain ⟨Kc, Dc, hsz⟩ := resMu_unitResP_le_BT (P := PendU.pCands (minJoin Matching.edmondsAlg) X)
    hBT hR splitD_polytimeD swNet_polytimeD
    (sizeShape_BT hBT (PendU.resMu_pCands_le (minJoin Matching.edmondsAlg) hXs)) hSs
  exact spec_ofK (K := Kc) (D := Dc) hJ hRB hR hBT hDr hP hS (hsz _)
    (roundCoverK_polytime Kc Dc hJ.1 hR.1 (PendU.pCands_polytimeR hJ.1 hXp) hSp splitD_polytimeD
      swNet_polytimeD hRB hBT.1 hDr.1)

/-- **The contract of `Mass`** (Theorem 7.1 in polynomial time): `spec_of_parts` with the
contracts of `Block` and `Ring`, the candidates `PendC.X` for the last case of the doubled pendant
edge, and the small-subtree candidates `smallCands`, whose configurations left open by
`SuD12Gap` are met by the exact menu (`SmallCfg.hsmall_of`) and by `PendC.restReq_gen`. -/
theorem spec : MassSpec := by
  refine spec_of_parts Block.spec Ring.spec fun RB BT R hRB hBT hR ↦ ?_
  have hJ : IsMinJoinAlg (minJoin Matching.edmondsAlg) := isMinJoinAlg_minJoin_edmondsAlg
  have hX : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendU.RestOK (PendC.X (minJoin Matching.edmondsAlg) R) G C (BT (G, C)) :=
    fun K G C hK hRd hC ↦ PendC.restOK hJ hR hBT K G C hK hRd hC
  have hXp := PendC.X_polytime (J := minJoin Matching.edmondsAlg) hJ.1 hR.1
  have hgap : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C →
        SuD12Gap (minJoin Matching.edmondsAlg) R (PendC.X (minJoin Matching.edmondsAlg) R) walk
          G C (BT (G, C)) := by
    intro walk K G C hK hRd hcase
    have hC := hcase.coverOK
    have hT := hBT.2 K G C hK hRd hC
    refine suD12Gap_of hcase hT (SmallCfg.hsmall_of hRd hcase hT) ?_
    intro w hw hs he x hx gs hin hg
    obtain ⟨hk7, -, hP, -, hm⟩ := hg
    have hTk := treeOK_of_OK hT
    have hxn := hTk.lt_of_mem_desc hw x hx
    have hxr : x ≠ (BT (G, C)).root := fun h ↦
      ne_root_of_sroot hs (hTk.eq_root_of_root_mem_desc (h ▸ hx))
    have hex : (unitAt C x).exc = false := by
      unfold subHasExc at he
      rw [List.any_eq_false] at he
      simpa using he x hx
    exact PendC.restReq_gen hJ hR hRd.simpleConn.1.1 hC hT hxn hxr hex hk7 hin hP hm
  obtain ⟨hS, hSp, hSs⟩ := small_parts hRB hBT hR hX hXp hgap
  exact ⟨_, _, hX, hXp, PendC.sizeShape_X hR, hS, hSp, hSs⟩

end GraphicTSP.Mass
