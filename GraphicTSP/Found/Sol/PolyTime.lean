module

public import GraphicTSP.Found.Sol.Tour
public import GraphicTSP.Found.PolyTime.EvenCover
public import GraphicTSP.Found.ListGraph.PolyTime

/-!
# Polynomial-time certificates: the price layer and tours

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
computable functions of `Found/Sol/Price.lean` and `Found/Sol/Tour.lean`, with the encodings of
`Found/Spec.lean` (`encGraphSol` for a graph with a solution, `encSol` for solutions, `encMGraph`
for graphs).

* `getDN`, `List.getD` on lists of numbers with default `0` kept folded for the `polytime` tactic
  (whose normalization would turn it into `getElem?` and `Option.getD`), with its rule `getDN'`.
* **Main results**: `supportBits_polytime`, `connectAtPrice_polytime`, `doubledTree_polytime`,
  `isPartialB_polytime`, `isTourB_polytime`, `isConnectedB_polytime`, each with a composable
  `@[fun_prop]` form (`supportBits'`, `connectAtPrice'`, `doubledTree'`, `isPartialB'`,
  `isTourB'`, `isConnectedB'`).
-/

@[expose] public section

namespace GraphicTSP.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Reading lists of numbers -/

/-- `List.getD` on lists of numbers with default `0`, kept folded for `polytime`. -/
def getDN (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

theorem getD_eq_getDN (l : List ℕ) (i : ℕ) : l.getD i 0 = getDN l i := rfl

@[fun_prop]
theorem getDN' {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encUnary))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ getDN (f a) (g a)) input encUnary :=
  listGetDWithInput hf hg 0

/-! ### Connecting at price -/

theorem supportBits_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.supportBits p.2)
      (encPair encMGraph (encList encUnary)) (encList encBool) := by
  unfold MGraph.supportBits
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem supportBits' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).supportBits (g a)) input (encList encBool) :=
  supportBits_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem connectAtPrice_polytime' : ComputableInPolyTime MGraph.connectAtPrice
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold MGraph.connectAtPrice
  simp only [getD_eq_getDB, getD_eq_getDN]
  polytime

/-- **`connectAtPrice` runs in polynomial time.** -/
theorem connectAtPrice_polytime :
    ComputableInPolyTime MGraph.connectAtPrice encGraphSol encSol :=
  connectAtPrice_polytime'

@[fun_prop]
theorem connectAtPrice' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ MGraph.connectAtPrice (f a, g a)) input (encList encUnary) :=
  connectAtPrice_polytime'.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **The doubled tree** is computed in polynomial time. -/
theorem doubledTree_polytime : ComputableInPolyTime MGraph.doubledTree encMGraph encSol := by
  unfold MGraph.doubledTree
  exact connectAtPrice' id' (const [])

@[fun_prop]
theorem doubledTree' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).doubledTree) input (encList encUnary) :=
  doubledTree_polytime.comp hf

/-! ### Checking partial solutions and tours -/

theorem isPartialB_polytime' : ComputableInPolyTime MGraph.isPartialB
    (encPair encMGraph (encList encUnary)) encBool := by
  unfold MGraph.isPartialB
  polytime

/-- **`isPartialB` runs in polynomial time.** -/
theorem isPartialB_polytime : ComputableInPolyTime MGraph.isPartialB encGraphSol encBool :=
  isPartialB_polytime'

@[fun_prop]
theorem isPartialB' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ MGraph.isPartialB (f a, g a)) input encBool :=
  isPartialB_polytime'.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem isTourB_polytime' : ComputableInPolyTime MGraph.isTourB
    (encPair encMGraph (encList encUnary)) encBool := by
  have h : MGraph.isTourB = fun p : MGraph × List ℕ ↦ MGraph.isPartialB (p.1, p.2) &&
      p.1.verts.all fun v ↦ ((p.1.edgesAtN v).map fun i ↦ getDN p.2 i).sum % 2 == 0 := rfl
  rw [h]
  polytime

/-- **`isTourB` runs in polynomial time.** -/
theorem isTourB_polytime : ComputableInPolyTime MGraph.isTourB encGraphSol encBool :=
  isTourB_polytime'

@[fun_prop]
theorem isTourB' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ MGraph.isTourB (f a, g a)) input encBool :=
  isTourB_polytime'.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **`isConnectedB` runs in polynomial time.** -/
theorem isConnectedB_polytime : ComputableInPolyTime MGraph.isConnectedB encMGraph encBool := by
  unfold MGraph.isConnectedB
  polytime

@[fun_prop]
theorem isConnectedB' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ MGraph.isConnectedB (f a)) input encBool :=
  isConnectedB_polytime.comp hf

end GraphicTSP.PolyTime
