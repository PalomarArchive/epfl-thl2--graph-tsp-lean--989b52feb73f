module

public import GraphicTSP.Mass.L71PolyTime
public import GraphicTSP.Mass.RoundPolyTime2

/-!
# The cycle decomposition and the split constituents in the encodings of the menu

`Mass/L71PolyTime.lean` certifies the cycle decomposition `decomp` as a bounded loop
(`PendU.decomp_polytime`, through `PendU.dStep` and `PendU.decomp_eq_iterate`) and, from it, the
constituents of the split walk (`PendU.splitD_polytime`), in the encodings `Pend.encWalk` and
`encList Pend.encCon`. This file restates them in the encodings of `Mass/RoundPolyTime2.lean`
(`RPT.encCyc`, the same pair of unary lists), where they discharge the hypotheses `hD` and `hN` of
`unitResP_polytime`:

* `decomp_polytimeD`, `splitD_polytimeD`, each with a composable `@[fun_prop]` form;
* `swNet_polytimeD`, the split-walk network in `RPT.encSW`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open Nets Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- **The cycle decomposition is computed in polynomial time** (in the encoding `RPT.encCyc`). -/
theorem decomp_polytimeD : ComputableInPolyTime
    (fun q : List ℕ × List ℕ ↦ decomp q.1.length q.1 q.2) RPT.encCyc (encList RPT.encCyc) :=
  PendU.decomp_polytime

@[fun_prop] theorem decompD' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ decomp (p a).length (p a) (e a)) input (encList RPT.encCyc) :=
  decomp_polytimeD.comp (g := fun a ↦ (p a, e a)) (hp.prod he)

/-- **The constituents of the split walk are computed in polynomial time** (the hypothesis `hD`
of `unitResP_polytime`). -/
theorem splitD_polytimeD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2)
    RPT.encCyc (encList RPT.encCyc) :=
  Pend.splitD_polytime decomp_polytimeD

@[fun_prop] theorem splitDD' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ splitD (p a) (e a)) input (encList RPT.encCyc) :=
  splitD_polytimeD.comp (g := fun a ↦ (p a, e a)) (hp.prod he)

/-- **The split-walk network is computed in polynomial time** (the hypothesis `hN` of
`unitResP_polytime`). -/
theorem swNet_polytimeD : ComputableInPolyTime
    (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
    RPT.encSW encNet :=
  Pend.swNet_polytime

end GraphicTSP.Mass
