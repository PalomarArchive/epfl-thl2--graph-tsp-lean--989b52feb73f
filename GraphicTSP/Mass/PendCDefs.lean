module

public import GraphicTSP.Mass.PendantUnit
public import GraphicTSP.Mass.RingUnit

/-!
# The ring candidates of the doubled pendant edge, case (c) (definitions)

The doubled pendant edge `xz` of §8.3 (`x` on the long cycle `C` of length `j = k − 2`, `z`
off it), when some group is variable and no variable group is linked at `z` and elsewhere
(`Pend.mixedB = false`). The groups are split in two:

* **the ring groups** (`ringG`): the variable groups with no link at `z`; their links reach `C`;
* **the outside groups**: the variable groups linked at `z` (`zG`, all their links at `z`), closed
  at `z` by a minimum even edge set (`zRes`: the empty walk at `z` combined with them), and the
  fixed groups, whose multisets are added as they are. Their total `zL` costs at most their
  charges.

The ring algorithm is called on `C` with the ring groups in an **auxiliary host** (`auxHost`):
the edges leaving the piece keep their indices with `z` replaced by `x` (`auxE`), the other edges
at `z` or at an outside group are moved to a fresh vertex `ν` (so the ring piece has no other
leaving edges), and every other edge is kept. The outer incidences at `z` become incidences at `x`
(`incX`).

A ring candidate is translated back (`trRes`): its incidences at `x` that come from `z` return to
`z` (`unp`), the outside groups' multiset `zL` is added, and the doubled edge `xz` once when the
incidence bits at `z` have odd sum, twice otherwise (`xRules`; cost at most `2`). When all ports
are `x` and `z` (`spB`), a closed candidate also gives a type (S) result (`spRes`), the sides
being the ports: the closed solution and `zL`, with `xz` once when both sides are odd, twice
otherwise.

`xCore` returns the candidates and their (A) mixtures, normalized, behind the runtime guard of
the case; `X` is its form on the unit data.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets

/-! ### The doubled edge and the groups -/

/-- The end of the doubled edge `c` on the long cycle `C`. -/
def xOf (c C : List ℕ × List ℕ) : ℕ :=
  if C.1.contains (c.1.getD 0 0) then c.1.getD 0 0 else c.1.getD 1 0

/-- `z` replaced by `x`. -/
def swp (x z v : ℕ) : ℕ := if v = z then x else v

/-- The group is passed to the ring algorithm: variable, with no link at `z`. -/
def ringG (z : ℕ) (g : Group) : Bool := g.var && !(g.net.inc.any fun j ↦ j.far == z)

/-- The variable groups linked at `z`. -/
def zG (z : ℕ) (g : Group) : Bool := g.var && g.net.inc.any fun j ↦ j.far == z

/-- The vertices outside the ring piece: `z` and the vertices of the outside groups. -/
def zsOf (z : ℕ) (gs : List Group) : List ℕ := z :: (gs.filter fun g ↦ !ringG z g).flatMap Group.U

/-! ### The auxiliary host -/

/-- A vertex not in `Gx`. -/
def freshV (Gx : MGraph) : ℕ := Gx.verts.sum + 1

/-- An edge of the auxiliary host: an edge leaving `W` with `z` replaced by `x`; an edge at `Zs`
moved to `(z, ν)`; any other edge kept. -/
def auxE (W Zs : List ℕ) (x z ν : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if W.contains p.1 != W.contains p.2 then (swp x z p.1, swp x z p.2)
  else if Zs.contains p.1 || Zs.contains p.2 then (z, ν) else p

/-- **The auxiliary host** of the ring algorithm. -/
def auxHost (Gx : MGraph) (W Zs : List ℕ) (x z : ℕ) : MGraph :=
  ⟨Gx.verts ++ [freshV Gx], Gx.edges.map (auxE W Zs x z (freshV Gx))⟩

/-- An incidence at `z` moved to `x`. -/
def incX (x z : ℕ) (j : Inc) : Inc := if j.port = z then ⟨x, j.far, j.edge⟩ else j

/-- **The ring input**: the long cycle, the outer incidences with those at `z` moved to `x`,
the ring groups and the tag `t`. -/
def ringInC (C : List ℕ × List ℕ) (x z : ℕ) (gs : List Group) (inc : List Inc) (t : ℕ) :
    RingIn :=
  ⟨C.1, C.2, inc.map (incX x z), gs.filter (ringG z), t⟩

/-! ### The outside groups -/

/-- The closed result of the variable groups linked at `z`: the empty walk at `z` combined with
them. -/
def zRes (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (z : ℕ) (gs : List Group) (t : ℕ) :
    Res :=
  Pend.unitRes J Gx [z] [] (gs.filter (zG z)) [] t

/-- The sum of two multisets on `n` edges. -/
def addN (n : ℕ) (a b : List ℕ) : List ℕ := (List.range n).map fun i ↦ a.getD i 0 + b.getD i 0

/-- The sum of the multisets of the fixed groups on `n` edges. -/
def fixSum (n : ℕ) (gs : List Group) : List ℕ :=
  (List.range n).map fun i ↦ ((gs.filter fun g ↦ !g.var).map fun g ↦ g.fix.getD i 0).sum

/-- **The multiset of the outside groups.** -/
def zL (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (z : ℕ) (gs : List Group) (t : ℕ) :
    List ℕ :=
  addN Gx.edges.length (zRes J Gx z gs t).closed (fixSum Gx.edges.length gs)

/-- Two copies of edge `e` on `n` edges. -/
def twoAt (n e : ℕ) : List ℕ := (List.range n).map fun i ↦ if i = e then 2 else 0

/-! ### Translating the ring candidates -/

/-- The host edges of the outer incidences at `z`. -/
def zEdges (z : ℕ) (inc : List Inc) : List ℕ := (inc.filter fun j ↦ j.port = z).map Inc.edge

/-- An incidence of an edge at `z` returned to `z`. -/
def unp (z : ℕ) (zE : List ℕ) (j : Inc) : Inc := if j.edge ∈ zE then ⟨z, j.far, j.edge⟩ else j

/-- The added rules: the outside groups, and the doubled edge `exz` once when the bits `zN` have
odd sum, twice otherwise. -/
def xRules (zl zN : List ℕ) (exz : ℕ) : List Rule :=
  [Rule.const (fixDelta zl), ⟨[Clause.xorOf zN true], [(exz, 1)]⟩,
    ⟨[Clause.xorOf zN false], [(exz, 2)]⟩]

/-- **A ring network translated back** to the piece. -/
def trNet (N : Net) (z : ℕ) (inc : List Inc) (zl : List ℕ) (exz : ℕ) : Net :=
  { N with inc := N.inc.map (unp z (zEdges z inc)), c0 := N.c0 + (zl.sum : ℚ) + 2,
           rules := N.rules ++ xRules zl ((zEdges z inc).map extName) exz }

/-- **A ring candidate translated back** (its closed solution with the outside groups and `xz`
twice). -/
def trRes (n z exz : ℕ) (inc : List Inc) (zl : List ℕ) (r : Res) : Res :=
  { r with net := trNet r.net z inc zl exz, closed := addN n r.closed (addN n zl (twoAt n exz)) }

/-! ### The split result when the ports are `x` and `z` -/

/-- All ports are `x` or `z`, and both occur. -/
def spB (x z : ℕ) (inc : List Inc) : Bool :=
  inc.all (fun j ↦ j.port == x || j.port == z) && inc.any (fun j ↦ j.port == x) &&
    inc.any fun j ↦ j.port == z

/-- The split network of a closed multiset `cl` when all ports are `x` and `z`: the incidences
at `x` on one side, those at `z` on the other, joined by the auxiliary edge named `s`; `cl` is
constant, the doubled edge `exz` is added once when `s` is selected, twice otherwise. -/
def spNet (x z exz s : ℕ) (inc : List Inc) (cl : List ℕ) : Net :=
  ⟨⟨[Nat.pair x 0, Nat.pair z 0], [(Nat.pair x 0, Nat.pair z 0)]⟩, [s], inc,
    inc.map (fun j ↦ if j.port = z then Nat.pair z 0 else Nat.pair x 0),
    inc.map (fun j ↦ extName j.edge), (cl.sum : ℚ) + 2, [-1], inc.map (fun _ ↦ 0),
    [Rule.const (fixDelta cl), Rule.when s true [(exz, 1)], Rule.when s false [(exz, 2)]]⟩

/-- **The split result** of a closed ring candidate `r`: its closed solution with the outside
groups' multiset `zl`, with fresh name `freshName t 0`. -/
def spRes (n z x exz t : ℕ) (inc : List Inc) (zl : List ℕ) (r : Res) : Res :=
  ⟨.S, spNet x z exz (freshName t 0) inc (addN n r.closed zl), [],
    inc.map (fun j ↦ decide (j.port = z)), []⟩

/-! ### The candidates -/

/-- The translated candidates and the split results of the ring candidates `rs`. -/
def candsOf (n z x exz t : ℕ) (inc : List Inc) (zl : List ℕ) (rs : List Res) : List Res :=
  rs.map (trRes n z exz inc zl) ++
    if spB x z inc then (rs.filter fun r ↦ decide (r.ty = .A)).map (spRes n z x exz t inc zl)
    else []

/-- The candidates for the doubled edge `c` beside the long cycle `C`. -/
def xCands (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res) (Gx : MGraph)
    (V : List ℕ) (c C : List ℕ × List ℕ) (gs : List Group) (inc : List Inc) (t : ℕ) :
    List Res :=
  candsOf Gx.edges.length (Pend.zOf c C) (xOf c C) (c.2.getD 0 0) t inc
    (zL J Gx (Pend.zOf c C) gs t)
    (R (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C),
      ringInC C (xOf c C) (Pend.zOf c C) gs inc t))

/-- The runtime guard of case (c): a loopless closed walk of length at least `7` with a repeated
visit, whose canonical pair is the doubled pendant edge, no variable group linked at the pendant
vertex and elsewhere. -/
def xGuard (Gx : MGraph) (V p es : List ℕ) (gs : List Group) : Bool :=
  PendU.walkB Gx p es && decide (7 ≤ p.length) && decide (V.length < p.length) &&
    PendU.pendOKB Gx p V (pendPair p es).1 (pendPair p es).2 &&
    !Pend.mixedB (Pend.zOf (pendPair p es).1 (pendPair p es).2) gs

/-- **The candidates of case (c)** at a unit with actual vertices `V`, walk `p` along host edges
`es`, groups `gs`, outer incidences `inc` and tag `t`: the translated ring candidates, the split
results and their (A) mixtures, normalized. -/
def xCore (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res) (Gx : MGraph)
    (V p es : List ℕ) (gs : List Group) (inc : List Inc) (t : ℕ) : List Res :=
  if xGuard Gx V p es gs then
    (mixMenu (xCands J R Gx V (pendPair p es).1 (pendPair p es).2 gs inc t)).map normRes
  else []

/-- **The candidates `X` of case (c)** on the unit data. -/
def X (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res) (G : MGraph)
    (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : List Res :=
  xCore J R (hostOf G C) (unitAt C w).V (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)) gs
    (incOf (hostOf G C) (pieceC G C T w)) (2 * w)

end GraphicTSP.Mass.PendC
