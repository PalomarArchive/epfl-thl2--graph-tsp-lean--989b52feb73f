module

public import GraphicTSP.Mass.L71PolyTime
public import GraphicTSP.Mass.RoundPolyTime

/-!
# The pendant candidates in polynomial time, in the form of the menu

With the certificates of the unit data in `Mass/RoundPolyTime.lean` (`hostOf`, `unitAt`,
`UnitW.V`, `uEdges`, `pieceC`, `incOf`), the hypothesis `hdat` of `pCands_polytime` is
discharged: **`pCands_polytimeR`** is the certificate of the plug-in `P = pCands J X` of the menu
in the form `unitResP_polytime` takes (input `RPT.encUIn`), given certificates of `J` and of `X`.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendU

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

/-- **The unit data** of the pendant candidates in polynomial time. -/
theorem pData_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦ pData x.1.1 x.1.2.1 x.1.2.2 x.2.1)
    RPT.encUIn encPData := by
  unfold pData
  polytime

/-- **The plug-in `P = pCands J X` in polynomial time** (the form of `unitResP_polytime`),
given certificates of the minimum-join algorithm and of the candidates of the remaining case. -/
theorem pCands_polytimeR {J : JoinQuery → Option (List Bool)}
    {X : MGraph → Cover → BTree → ℕ → List Group → List Res}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hX : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      X x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) RPT.encUIn (encList encRes)) :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      pCands J X x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) RPT.encUIn (encList encRes) :=
  pCands_polytime hJ pData_polytime hX

/-- The candidates of the remaining case may be empty (`X = []`): a certificate. -/
theorem nilX_polytime : ComputableInPolyTime
    (fun _ : (MGraph × Cover × BTree) × ℕ × List Group ↦ ([] : List Res)) RPT.encUIn
      (encList encRes) := by
  polytime

end GraphicTSP.Mass.PendU
