module

public import GraphicTSP.Ring.AlgPolyCands2

/-!
# The ring algorithm in polynomial time: the candidates of a configuration

`ringCandsCf_polytime`: for a given configuration, the candidate generator `ringCandsCf` of the
ring algorithm runs in polynomial time, given polynomial-time oracles for minimum `T`-joins (`A`)
and for the far-row constructor (`F`). The pieces are certified in `Ring/AlgPolyCands1.lean`
(used sites, runtime check, generic candidate, network of a configuration `binNet_polytime`, the
candidate of Lemma 6.12 and the far-row test) and `Ring/AlgPolyCands2.lean` (the connector network
and the candidate of Lemma 6.11).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Mass

namespace Ring

/-- **The candidates of a configuration are computable in polynomial time**, given the oracles
`A` (minimum `T`-joins) and `F` (far-row constructor) in polynomial time. -/
theorem ringCandsCf_polytime {A : JoinQuery → Option (List Bool)}
    {F : MGraph → RingIn → Cfg → List Res}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    (hF : ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ F p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) (encList encRes)) :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ ringCandsCf A F p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) (encList encRes) := by
  unfold ringCandsCf
  have h1 : ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ genC A p.1.1 p.1.2)
      (encPair (encPair encMGraph encRingIn) encCfg) encRes := (CP.genC_polytime hA).comp (fst _ _)
  have h2 := CP.c51_polytime hA
  have h3 := CP.binCand_polytime hA
  have h4 := CP.c52_polytime hA
  polytime

end Ring

end GraphicTSP
