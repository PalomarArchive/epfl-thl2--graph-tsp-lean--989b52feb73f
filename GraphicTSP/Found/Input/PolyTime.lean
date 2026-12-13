module

public import GraphicTSP.Found.Input.Decode
public import GraphicTSP.Found.ListGraph.PolyTime
public import GraphicTSP.Found.Matching.TruncPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Decoding the input in polynomial time

Polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the decoding of
`Found/Input/Decode.lean`, from the graph input (`encGraphInput`: the number of vertices in
binary, the adjacency bits).

* `numVerts_polytime`: `numVerts` is the minimum of a unary and a binary number (cslib-frontier's
  `binary_min_unary'`), so it is unary.
* `pairsBelow_polytime`, `edgesOfInput_polytime` (edge lists `encE`, vertex numbers in unary),
  `mgraphOfInput_polytime` (to `encMGraph`), with composable forms `edgesOfInput'`, `numVerts'`.
-/

@[expose] public section

namespace GraphicTSP.Input

open Turing.MultiTapeTM ComputableInPolyTime ListGraph

variable {α : Type} {input : α ↪ List Bool}

/-! ### Decoding -/

theorem encGraphInput_eq : encGraphInput = encPair encNat encBits := rfl

theorem inputBits_polytime :
    ComputableInPolyTime (fun inp : GraphInput ↦ inp.2) encGraphInput (encList encBool) := by
  rw [encGraphInput_eq]
  exact (bits_encList_polyTime encBool).1.comp (snd _ _)

theorem numVerts_polytime : ComputableInPolyTime numVerts encGraphInput encUnary := by
  unfold numVerts
  have hl : ComputableInPolyTime (fun inp : GraphInput ↦ inp.2.length + 2) encGraphInput
      encUnary := by
    have := inputBits_polytime
    polytime
  have hn : ComputableInPolyTime (fun inp : GraphInput ↦ inp.1) encGraphInput encNat := by
    rw [encGraphInput_eq]
    exact fst _ _
  exact binary_min_unary' hl hn

theorem pairsBelow_polytime : ComputableInPolyTime pairsBelow encUnary
    (encList (encPair encUnary encUnary)) := by
  unfold pairsBelow
  polytime

theorem edgesOfInput_polytime : ComputableInPolyTime edgesOfInput encGraphInput encE := by
  unfold edgesOfInput
  have hp := pairsBelow_polytime.comp numVerts_polytime
  have hb := inputBits_polytime
  have hz : ComputableInPolyTime (fun inp : GraphInput ↦ (pairsBelow (numVerts inp)).zip inp.2)
      encGraphInput (encList (encPair (encPair encUnary encUnary) encBool)) :=
    (zip _ _).comp (hp.prod hb)
  polytime

@[fun_prop] theorem edgesOfInput' {f : α → GraphInput}
    (hf : ComputableInPolyTime f input encGraphInput) :
    ComputableInPolyTime (fun x ↦ edgesOfInput (f x)) input encE :=
  edgesOfInput_polytime.comp hf

@[fun_prop] theorem numVerts' {f : α → GraphInput}
    (hf : ComputableInPolyTime f input encGraphInput) :
    ComputableInPolyTime (fun x ↦ numVerts (f x)) input encUnary :=
  numVerts_polytime.comp hf

theorem mgraphOfInput_polytime : ComputableInPolyTime mgraphOfInput encGraphInput encMGraph := by
  unfold mgraphOfInput
  exact Matching.mk' (by polytime) edgesOfInput_polytime

end GraphicTSP.Input
