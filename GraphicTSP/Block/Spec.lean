module

public import GraphicTSP.Reduce.Spec
public import GraphicTSP.Covers.Spec

/-!
# Parity networks, pieces, groups and the tree of blocks (§5)

The definitions of `Block`, shared with `Ring` and `Mass`. They fix the one language in which all
parts describe parity networks and their realizations.

**Signals.** A selection is a map `σ : ℕ → Bool` on *signal names*. Every auxiliary edge and every
external incidence of a network carries a name, and names are global: the incidence bit of host
edge `e` is `extName e = 2e`, and fresh names are `freshName t i = 2 ⟪t, i⟫ + 1` for an owner tag
`t` (`Mass` gives every unit and every block its own tag). Combining networks is then concatenation,
with no renaming, so sizes add up (needed for the polynomial time of the bottom-up pass). The
constants and incidence coefficients are multiples of `1/3` (`Net.Thirds`), so their sums add up in
size too.

**Rules.** The realization language (Definition 5.1) has one constructor: a `Rule` adds `delta`
(host edge index, change of multiplicity) when every `Clause` of its `guard` holds, a clause saying
either that the XOR of some signals has a given value or (with a threshold) whether fewer than a
given number of some signals and some XOR terms are true. Fixed multisets, single uses of links,
reservations, two-state links, the circle rule (the shorter of the two joins of the selection,
chosen by a threshold clause; the first selected edge after a position is a conjunction of literals)
and lookup tables for small pieces are all expressible. Threshold clauses are needed: choosing the
shorter join is a majority of the circle signals, which XOR clauses cannot express in polynomial
size; thresholds over XOR terms give the far-row realizations of types (S) and (P), a majority of
prefix parities of the incidence bits. `evalRules` is the single evaluator.

**Networks** (`Net`, Definition 5.2): an auxiliary multigraph `H`, its edge names `aux`, the
external incidences `inc` with their attachment vertices `att` and names `ext`, an affine cost
`c0 + Σ cAux·y + Σ cExt·b`, and the rules. `Net.Sound Gx W N`: every even selection realizes a
multiset of host edges inside `W`, connected on `W`, with odd set given by the incidence bits,
of size at most the cost (the pointwise guarantee; bridgelessness is separate).

**Pieces** (`Res`, types (A), (S), (P), Definition 5.8), **groups** (`Group`, Definition 5.9),
the input of a block (`BlockIn`, Definition 5.11), the tree of blocks (`BTree`), and the contracts
`IsRoundBlockAlg` (Lemma 5.12) and `IsBlockTreeAlg` (Lemma 5.10).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-! ### Signals and rules -/

/-- The signal name of the incidence bit of host edge `e`. -/
def extName (e : ℕ) : ℕ := 2 * e

/-- The `i`-th fresh signal name of the owner with tag `t` (odd, so never an `extName`). -/
def freshName (t i : ℕ) : ℕ := 2 * Nat.pair t i + 1

/-- A clause. With `thr = 0` (the default): the XOR of the signals `sigs` equals `val` (`terms` is
ignored). With `thr > 0`: the statement "fewer than `thr` of the signals `sigs` are true and of the
XOR terms `terms` hold" has truth value `val`, where a term `(l, b)` holds when the XOR of the
signals `l` is `b`. Thresholds over XOR terms express majorities of prefix parities (the far-row
realizations of type (S) and (P), which have no circle signals). -/
structure Clause where
  sigs : List ℕ
  val : Bool
  thr : ℕ := 0
  terms : List (List ℕ × Bool) := []

/-- A rule: when every clause of `guard` holds, add `delta`, a list of
`(host edge index, change of multiplicity)`. -/
structure Rule where
  guard : List Clause
  delta : List (ℕ × ℤ)

/-- Encoding of a clause. -/
enc_structure encClause : Clause where
  sigs : encUnaryList, val : encBool, thr : encUnary,
  terms : (encList (encPair encUnaryList encBool))

/-- Encoding of a rule. -/
enc_structure encRule : Rule where
  guard : (encList encClause), delta : (encList (encPair encUnary encIntBin))

/-- The clause holds under the selection `σ`. -/
def Clause.holds (σ : ℕ → Bool) (c : Clause) : Bool :=
  if c.thr == 0 then (c.sigs.foldl (fun b s ↦ Bool.xor b (σ s)) false) == c.val
  else decide ((c.sigs.filter σ).length +
      (c.terms.filter fun t ↦ (t.1.foldl (fun b s ↦ Bool.xor b (σ s)) false) == t.2).length <
        c.thr) == c.val

/-- The rule fires under `σ`: all clauses of its guard hold. -/
def Rule.fires (σ : ℕ → Bool) (r : Rule) : Bool := r.guard.all (Clause.holds σ)

/-- **The evaluator**: the total change of multiplicity of host edge `i` over the rules that
fire. -/
def evalRules (rs : List Rule) (σ : ℕ → Bool) (i : ℕ) : ℤ :=
  ((((rs.filter (Rule.fires σ)).flatMap Rule.delta).filter fun p ↦ p.1 == i).map Prod.snd).sum

/-! ### Networks -/

/-- An external incidence: host edge `edge` from `port` (inside the piece) to `far` (outside). -/
structure Inc where
  port : ℕ
  far : ℕ
  edge : ℕ

/-- Encoding of an incidence. -/
enc_structure encInc : Inc where
  port : encUnary, far : encUnary, edge : encUnary

/-- A **parity network**: auxiliary multigraph `H` with edge names `aux` (aligned with `H.edges`)
and coefficients `cAux`; external incidences `inc` with attachment vertices `att`, names `ext` and
coefficients `cExt` (aligned with `inc`); constant `c0`; realization rules. -/
structure Net where
  H : MGraph
  aux : List ℕ
  inc : List Inc
  att : List ℕ
  ext : List ℕ
  c0 : ℚ
  cAux : List ℚ
  cExt : List ℚ
  rules : List Rule

/-- Encoding of a network. -/
enc_structure encNet : Net where
  H : encMGraph, aux : encUnaryList, inc : (encList encInc), att : encUnaryList,
  ext : encUnaryList, c0 : encRat, cAux : (encList encRat), cExt : (encList encRat),
  rules : (encList encRule)

namespace Net

variable (N : Net)

/-- Well-formedness: aligned lists, attachments at auxiliary vertices, canonical incidence names,
and distinct names. -/
def WF : Prop :=
  N.H.WF ∧ N.aux.length = N.H.edges.length ∧ N.cAux.length = N.H.edges.length ∧
    N.att.length = N.inc.length ∧ N.cExt.length = N.inc.length ∧ (∀ a ∈ N.att, a ∈ N.H.verts) ∧
    N.ext = N.inc.map (fun j ↦ extName j.edge) ∧ (N.aux ++ N.ext).Nodup

/-- The constant and the incidence coefficients of the network are multiples of `1/3` (as in every
network of the proof), so that the sums formed when networks are combined grow additively in
encoding length. The auxiliary coefficients are not constrained (a circle of length `k` has
coefficients `4/k − 1`); combining networks copies them and never adds them up. -/
def Thirds : Prop :=
  (3 * N.c0).den = 1 ∧ ∀ q ∈ N.cExt, (3 * q).den = 1

/-- Every auxiliary vertex of the network is **owned** by a vertex of `W`: it is `⟪v, j⟫` for some
`v ∈ W`. Networks of disjoint pieces then have disjoint auxiliary vertices, so combining them is
concatenation, with no renumbering (vertices are encoded in unary, and no renumbering is additive
in size). -/
def Owned (W : List ℕ) : Prop := ∀ x ∈ N.H.verts, (Nat.unpair x).1 ∈ W

/-- The **attachment weight**: the encoded length of the attachment list. Closing two incidences
into an auxiliary edge (gluing) writes their attachments into `H`, where they are framed once more
than in `att`; the growth clauses count this weight with a factor, so that gluing is additive. -/
def attW : ℕ := (encUnaryList N.att).length

/-- `σ` is **even**: at every auxiliary vertex, the selected auxiliary edges and the selected
incidence bits attached there have even total. -/
def EvenSel (σ : ℕ → Bool) : Prop :=
  ∀ x ∈ N.H.verts, Even
    (((N.H.edges.zip N.aux).filter fun p ↦ (p.1.1 == x || p.1.2 == x) && σ p.2).length +
      ((N.att.zip N.ext).filter fun p ↦ p.1 == x && σ p.2).length)

/-- The affine cost of the selection `σ`. -/
def cost (σ : ℕ → Bool) : ℚ :=
  N.c0 + ((N.aux.zip N.cAux).map fun p ↦ if σ p.1 then p.2 else 0).sum +
    ((N.ext.zip N.cExt).map fun p ↦ if σ p.1 then p.2 else 0).sum

/-- The **value**: the cost at the all-`2/3` vector. -/
def value : ℚ := N.c0 + 2 / 3 * (N.cAux.sum + N.cExt.sum)

/-- The realization of `σ` on host edge index `i`. -/
def realize (σ : ℕ → Bool) (i : ℕ) : ℤ := evalRules N.rules σ i

/-- The realization of `σ` as a multiset of edges of the host graph `Gx`. -/
def realizeOn (Gx : MGraph) (σ : ℕ → Bool) : Gx.Edge → ℕ := fun e ↦ (N.realize σ e.val).toNat

/-- The incidence bits select an odd number of incidences at `v`. -/
def OddAt (σ : ℕ → Bool) (v : ℕ) : Prop :=
  ((N.inc.zip N.ext).filter fun p ↦ p.1.port == v && σ p.2).length % 2 = 1

/-- **Soundness on `W`** (the pointwise guarantee): every even selection realizes a nonnegative
multiset of host edges inside `W`, connected on `W`, odd at `v ∈ W` exactly when an odd number
of incidence bits at `v` are selected, of size at most the cost. -/
def Sound (Gx : MGraph) (W : List ℕ) : Prop :=
  ∀ σ, N.EvenSel σ →
    (∀ i, 0 ≤ N.realize σ i) ∧ (∀ i, Gx.edges.length ≤ i → N.realize σ i = 0) ∧
      Gx.InsideOn (N.realizeOn Gx σ) W ∧ Gx.ConnOn (N.realizeOn Gx σ) W ∧
      (∀ v ∈ W, (Gx.degOf (N.realizeOn Gx σ) v % 2 = 1 ↔ N.OddAt σ v)) ∧
      (Gx.size (N.realizeOn Gx σ) : ℚ) ≤ N.cost σ

/-- `H` with one new vertex joined to the attachment of every incidence (all far ends
identified). -/
def closeAt : MGraph :=
  let ρ := N.H.verts.foldr max 0 + 1
  ⟨ρ :: N.H.verts, N.H.edges ++ N.att.map fun a ↦ (a, ρ)⟩

/-- Type (S) network: two auxiliary vertices joined by one edge of coefficient `−1`, incidences
attached by side (both sides nonempty), no incidence coefficients. -/
def IsSplit (side : List Bool) : Prop :=
  ∃ a b : ℕ, a ≠ b ∧ N.H.verts = [a, b] ∧ N.H.edges = [(a, b)] ∧ N.cAux = [-1] ∧
    (∀ c ∈ N.cExt, c = 0) ∧ side.length = N.inc.length ∧
    N.att = side.map (fun s ↦ if s then b else a) ∧ true ∈ side ∧ false ∈ side

/-- Type (P) network: one auxiliary vertex, no incidence coefficients, at least two incidences,
and a connected graph of compatible pairs of incidences (at distinct ports) whose realizations
cost one less. -/
def IsPair (Gx : MGraph) (compat : List (ℕ × ℕ)) : Prop :=
  ∃ a : ℕ, N.H.verts = [a] ∧ N.H.edges = [] ∧ (∀ c ∈ N.cExt, c = 0) ∧ (∀ x ∈ N.att, x = a) ∧
    2 ≤ N.inc.length ∧
    (∀ p ∈ compat, p.1 < N.inc.length ∧ p.2 < N.inc.length ∧
      (N.inc.map Inc.port).getD p.1 0 ≠ (N.inc.map Inc.port).getD p.2 0) ∧
    (⟨List.range N.inc.length, compat⟩ : MGraph).IsConnected ∧
    ∀ p ∈ compat, ∀ σ : ℕ → Bool,
      (∀ j < N.inc.length, σ (N.ext.getD j 0) = (j == p.1 || j == p.2)) →
      (Gx.size (N.realizeOn Gx σ) : ℚ) ≤ N.c0 - 1

end Net

/-- The incidences `inc` are distinct host edges of `Gx` from a port in `W` to a vertex outside. -/
def IncOK (Gx : MGraph) (W : List ℕ) (inc : List Inc) : Prop :=
  (inc.map Inc.edge).Nodup ∧ ∀ j ∈ inc, j.edge < Gx.edges.length ∧ j.port ∈ W ∧ j.far ∉ W ∧
    (Gx.edges.getD j.edge (0, 0) = (j.port, j.far) ∨ Gx.edges.getD j.edge (0, 0) = (j.far, j.port))

/-! ### Pieces -/

/-- The three types of guarantee of a piece (Definition 5.8). -/
inductive PieceTy
  | A
  | S
  | P
  deriving DecidableEq

/-- Encoding of a piece type. -/
enc_inductive encPieceTy : PieceTy where
  | A
  | S
  | P

/-- The result for a piece: its type, its network (for (S), (P) the constant `c0` is the bound on
every prescription), for (A) a closed solution (multiplicities on the host edges), for (S) the side
of each incidence, for (P) the compatible pairs of incidence indices. -/
structure Res where
  ty : PieceTy
  net : Net
  closed : List ℕ
  side : List Bool
  compat : List (ℕ × ℕ)

/-- Encoding of a piece result. -/
enc_structure encRes : Res where
  ty : encPieceTy, net : encNet, closed : encSol, side : encBoolList,
  compat : (encList (encPair encUnary encUnary))

namespace Res

variable (r : Res)

/-- The least budget the result meets: (A) `max(value + 4/3, |closed| + 2)`, (S) `c0 + 4/3`,
(P) `c0 + 5/3`. -/
def beta : ℚ :=
  match r.ty with
  | .A => max (r.net.value + 4 / 3) ((r.closed.sum : ℚ) + 2)
  | .S => r.net.c0 + 4 / 3
  | .P => r.net.c0 + 5 / 3

/-- The effective budget `β − [P]/9`: a (P) piece saves `1/9` in its block. -/
def eff : ℚ := r.beta - if r.ty = .P then 1 / 9 else 0

/-- The result is **valid** for the piece `W` of the host graph `Gx`. The incidence coefficients
are nonnegative (they are `0` in every network of the proof; for (A) this is what lets a block
fix unused incidences to `0` without raising the value). -/
def Valid (Gx : MGraph) (W : List ℕ) : Prop :=
  r.net.WF ∧ r.net.Sound Gx W ∧ IncOK Gx W r.net.inc ∧ (∀ c ∈ r.net.cExt, 0 ≤ c) ∧
    match r.ty with
    | .A => r.net.H.IsBridgeless ∧ r.closed.length = Gx.edges.length ∧
        Gx.InsideOn (Gx.mult r.closed) W ∧ Gx.ConnOn (Gx.mult r.closed) W ∧
        ∀ v ∈ W, Even (Gx.degOf (Gx.mult r.closed) v)
    | .S => r.net.IsSplit r.side
    | .P => r.net.IsPair Gx r.compat

end Res

/-! ### Groups -/

/-- A group at a parent unit (Definition 5.9): its vertices `U`; if `var`, a network whose
incidences are the links to the parent's sites (realizations never include the links themselves;
the user of the group adds each selected link once); otherwise the fixed multiset `fix` on the host
edges. -/
structure Group where
  var : Bool
  U : List ℕ
  net : Net
  fix : List ℕ

/-- Encoding of a group. -/
enc_structure encGroup : Group where
  var : encBool, U : encUnaryList, net : encNet, fix : encSol

namespace Group

variable (g : Group)

/-- The charge: for a variable group the value plus `2/3` per link (single uses) plus `2/3` (the
designated link's reservation, added by the user of the group); for a fixed group its size. -/
def charge : ℚ :=
  if g.var then g.net.value + 2 / 3 * ((g.net.inc.length : ℚ) + 1) else (g.fix.sum : ℚ)

/-- The group is **valid** at the parent unit with actual vertices `V`. -/
def Valid (Gx : MGraph) (V : List ℕ) : Prop :=
  g.U ≠ [] ∧ g.U.Nodup ∧ g.U ⊆ Gx.verts ∧ g.U.Disjoint V ∧
    if g.var then
      g.net.WF ∧ g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧ IncOK Gx g.U g.net.inc ∧
        (∀ j ∈ g.net.inc, j.far ∈ V) ∧ g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected
    else
      g.fix.length = Gx.edges.length ∧
        (∀ e : Gx.Edge, 0 < Gx.mult g.fix e →
          ((Gx.ends e).1 ∈ g.U ∨ (Gx.ends e).2 ∈ g.U) ∧
            (Gx.ends e).1 ∈ g.U ++ V ∧ (Gx.ends e).2 ∈ g.U ++ V) ∧
        Gx.ConnOn (Gx.mult g.fix) g.U ∧
        (∃ e : Gx.Edge, 0 < Gx.mult g.fix e ∧ ((Gx.ends e).1 ∈ V ∨ (Gx.ends e).2 ∈ V)) ∧
        ∀ v ∈ g.U ++ V, Even (Gx.degOf (Gx.mult g.fix) v)

end Group

/-! ### Rounding one block (Lemma 5.12) -/

/-- A nonparent unit of a block: its actual vertices `V`, its piece `W` and the piece's result. -/
structure Kid where
  V : List ℕ
  W : List ℕ
  res : Res

/-- The input of a block: the parent unit's actual vertices, the other units with their pieces,
the host edge indices of the block, and the owner tag for fresh names. -/
structure BlockIn where
  par : List ℕ
  kids : List Kid
  edges : List ℕ
  tag : ℕ

/-- Encoding of a nonparent unit of a block. -/
enc_structure encKid : Kid where
  V : encUnaryList, W : encUnaryList, res : encRes

/-- Encoding of the input of a block. -/
enc_structure encBlockIn : BlockIn where
  par : encUnaryList, kids : (encList encKid), edges : encUnaryList, tag : encUnary

namespace BlockIn

variable (bi : BlockIn)

/-- The member of the block containing `v`: `0` for the parent, `i + 1` for kid `i`. -/
def memberOf (v : ℕ) : ℕ :=
  if v ∈ bi.par then 0 else bi.kids.findIdx (fun k ↦ k.V.contains v) + 1

/-- The block as a multigraph on its members (`0` the parent, `i + 1` kid `i`). -/
def quot (Gx : MGraph) : MGraph :=
  ⟨List.range (bi.kids.length + 1), bi.edges.map fun i ↦
    (bi.memberOf (Gx.edges.getD i (0, 0)).1, bi.memberOf (Gx.edges.getD i (0, 0)).2)⟩

/-- The auxiliary names of the kids' networks. -/
def auxNames : List ℕ := bi.kids.flatMap fun k ↦ k.res.net.aux

/-- The incidence names of the kids' networks. -/
def extNames : List ℕ := bi.kids.flatMap fun k ↦ k.res.net.ext

/-- The input is **valid** in the host graph `Gx`. -/
def OK (Gx : MGraph) : Prop :=
  bi.par ≠ [] ∧ bi.par ⊆ Gx.verts ∧ bi.kids ≠ [] ∧ (bi.par ++ bi.kids.flatMap Kid.W).Nodup ∧
  (∀ k ∈ bi.kids, k.V ≠ [] ∧ k.V ⊆ k.W ∧ k.W ⊆ Gx.verts ∧ k.res.Valid Gx k.W ∧
    (k.res.net.inc.map Inc.edge).Perm (bi.edges.filter fun i ↦
      decide ((Gx.edges.getD i (0, 0)).1 ∈ k.V ∨ (Gx.edges.getD i (0, 0)).2 ∈ k.V)) ∧
    ∀ e : Gx.Edge, ((Gx.ends e).1 ∈ k.W ↔ (Gx.ends e).2 ∉ k.W) → e.val ∈ bi.edges) ∧
  bi.edges.Nodup ∧
  (∀ i ∈ bi.edges, i < Gx.edges.length ∧
    (Gx.edges.getD i (0, 0)).1 ∈ bi.par ++ bi.kids.flatMap Kid.V ∧
    (Gx.edges.getD i (0, 0)).2 ∈ bi.par ++ bi.kids.flatMap Kid.V ∧
    bi.memberOf (Gx.edges.getD i (0, 0)).1 ≠ bi.memberOf (Gx.edges.getD i (0, 0)).2) ∧
  (bi.quot Gx).Nonsep ∧
  bi.auxNames.Nodup ∧ bi.auxNames.Disjoint bi.extNames ∧
  ∀ s ∈ bi.auxNames, ∀ i, s ≠ freshName bi.tag i

end BlockIn

/-- The size of a block input other than the kids' results: the host graph, the input without its
kids, and the kids' vertex lists. -/
def blockSkel (x : MGraph × BlockIn) : ℕ :=
  (encMGraph x.1).length + (encBlockIn { x.2 with kids := [] }).length +
    (encList (encPair encUnaryList encUnaryList) (x.2.kids.map fun k ↦ (k.V, k.W))).length

/-- **Lemma 5.12** (rounding one block). A polynomial-time algorithm whose
output grows only additively over the kids' results (both measured as lists, so at the same
framing depth, plus the attachment weights, and for owned kids' networks with constants in
thirds), returning groups at the parent that are valid, partition the kids' pieces, link only
through block edges, use only the kids' names or fresh names of the block's tag, whose charges sum
to at most the kids' effective budgets (so `p/9` is saved for `p` pieces of type (P)), and whose
networks keep constants in thirds and auxiliary vertices owned by the group (given kids' networks
owned by their pieces); with only kids of type (A) no ear is grown and every group is fixed. -/
def IsRoundBlockAlg (RB : MGraph × BlockIn → List Group) : Prop :=
  ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup) ∧
    (∃ c d : ℕ, ∀ x : MGraph × BlockIn,
      (∀ k ∈ x.2.kids, k.res.net.Thirds ∧ k.res.net.Owned k.W) →
      (encList encGroup (RB x)).length + 16 * ((RB x).map fun g ↦ g.net.attW).sum ≤
        (encList encRes (x.2.kids.map Kid.res)).length +
          16 * (x.2.kids.map fun k ↦ k.res.net.attW).sum + c * (blockSkel x + 2) ^ d) ∧
    ∀ (Gx : MGraph) (bi : BlockIn), Gx.WF → bi.OK Gx → (∀ k ∈ bi.kids, k.res.net.Owned k.W) →
      (∀ g ∈ RB (Gx, bi), g.Valid Gx bi.par) ∧
      ((RB (Gx, bi)).flatMap Group.U).Perm (bi.kids.flatMap Kid.W) ∧
      (∀ g ∈ RB (Gx, bi), g.var = true → ∀ j ∈ g.net.inc, j.edge ∈ bi.edges) ∧
      (((RB (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup ∧
      (((RB (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
        (((RB (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.ext) ∧
      (∀ g ∈ RB (Gx, bi), g.var = true → ∀ s ∈ g.net.aux,
        s ∈ bi.auxNames ∨ s ∈ bi.extNames ∨ ∃ i, s = freshName bi.tag i) ∧
      ((RB (Gx, bi)).map Group.charge).sum ≤ (bi.kids.map fun k ↦ k.res.eff).sum ∧
      ((∀ k ∈ bi.kids, k.res.net.Thirds) → ∀ g ∈ RB (Gx, bi), g.var = true → g.net.Thirds) ∧
      (∀ g ∈ RB (Gx, bi), g.var = true → g.net.Owned g.U) ∧
      ((∀ k ∈ bi.kids, k.res.ty = .A) → ∀ g ∈ RB (Gx, bi), g.var = false)

/-! ### The tree of blocks (§5.3) -/

/-- A block of the quotient `Q`: its parent unit, its other units (indices into the cover's units),
and its host edge indices (real edges between different units). -/
structure BBlock where
  par : ℕ
  kids : List ℕ
  edges : List ℕ

/-- The rooted tree of blocks: the root unit, and the blocks children first. -/
structure BTree where
  root : ℕ
  blocks : List BBlock

/-- Encoding of a block of the tree. -/
enc_structure encBBlock : BBlock where
  par : encUnary, kids : encUnaryList, edges : encUnaryList

/-- Encoding of the tree of blocks. -/
enc_structure encBTree : BTree where
  root : encUnary, blocks : (encList encBBlock)

/-- The index of the unit of `C` containing the vertex `v`. -/
def Cover.unitOf (C : Cover) (v : ℕ) : ℕ := C.units.findIdx fun U ↦ U.V.contains v

namespace BTree

variable (T : BTree)

/-- The descendants of the unit `u` (itself included), with fuel. -/
def descF (T : BTree) : ℕ → ℕ → List ℕ
  | 0, u => [u]
  | f + 1, u => u :: (T.blocks.filter (·.par == u)).flatMap fun b ↦ b.kids.flatMap (T.descF f)

/-- The piece `W_u`: the actual vertices of `u` and of its descendants. -/
def piece (C : Cover) (u : ℕ) : List ℕ := (T.descF C.units.length u).flatMap C.V

/-- A block as a multigraph on its units. -/
def _root_.GraphicTSP.BBlock.quot (b : BBlock) (G : MGraph) (C : Cover) : MGraph :=
  ⟨b.par :: b.kids, b.edges.map fun i ↦
    (C.unitOf (G.edges.getD i (0, 0)).1, C.unitOf (G.edges.getD i (0, 0)).2)⟩

/-- The tree is **valid** for the cover `C` of `G` (Lemma 5.10): a rooted block tree of the
quotient, children first, with a weighted centroid root, pieces whose leaving edges are edges of
the parent block at the unit, and at least two ports unless the piece is a single vertex. -/
def OK (G : MGraph) (C : Cover) : Prop :=
  T.root < C.units.length ∧
  (∀ b ∈ T.blocks, b.par < C.units.length ∧ b.kids ≠ [] ∧ (b.par :: b.kids).Nodup ∧
    (∀ u ∈ b.kids, u < C.units.length) ∧
    (∀ i ∈ b.edges, C.unitOf (G.edges.getD i (0, 0)).1 ∈ b.par :: b.kids ∧
      C.unitOf (G.edges.getD i (0, 0)).2 ∈ b.par :: b.kids) ∧
    (b.quot G C).Nonsep) ∧
  (T.blocks.flatMap BBlock.kids).Perm ((List.range C.units.length).erase T.root) ∧
  (∀ i j : ℕ, ∀ (hi : i < T.blocks.length) (hj : j < T.blocks.length),
    T.blocks[j].par ∈ T.blocks[i].kids → j < i) ∧
  (T.blocks.flatMap BBlock.edges).Perm ((List.range G.edges.length).filter fun i ↦
    C.unitOf (G.edges.getD i (0, 0)).1 != C.unitOf (G.edges.getD i (0, 0)).2) ∧
  ∀ u < C.units.length, u ≠ T.root →
    2 * (T.piece C u).length ≤ G.card ∧
    (∀ e : G.Edge, ((G.ends e).1 ∈ T.piece C u ↔ (G.ends e).2 ∉ T.piece C u) →
      (∃ b ∈ T.blocks, u ∈ b.kids ∧ e.val ∈ b.edges) ∧
        ((G.ends e).1 ∈ C.V u ∨ (G.ends e).2 ∈ C.V u)) ∧
    (2 ≤ (T.piece C u).length → 2 ≤ (G.bdry (T.piece C u)).length)

end BTree

/-- A polynomial-time algorithm for the **tree of blocks** of a cover of a reduced graph. -/
def IsBlockTreeAlg (BT : MGraph × Cover → BTree) : Prop :=
  ComputableInPolyTime BT (encPair encMGraph encCover) encBTree ∧
    ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      (BT (G, C)).OK G C

/-- The contracts of `Block`. -/
def BlockSpec : Prop := (∃ RB, IsRoundBlockAlg RB) ∧ ∃ BT, IsBlockTreeAlg BT

end GraphicTSP
