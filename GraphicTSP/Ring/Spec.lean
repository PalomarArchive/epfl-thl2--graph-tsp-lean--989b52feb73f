module

public import GraphicTSP.Block.Spec

/-!
# Closing a circle with attached groups and the port test (§6)

The definitions of `Ring`, used by `Mass`.

* `RingIn`: a simple cycle of the host graph (positions `cyc`, circle edges `ces`), the groups
  attached to it (from `Block`, over all child blocks of the unit), the incidences of the piece
  toward its parent block, and the owner tag for fresh names. Its piece is `W = cyc ∪ ⋃ U` and
  `F` is the sum of the group charges.
* `IsRingAlg`: a polynomial-time candidate generator, each of whose candidates grows additively
  over the groups (constants in thirds), all of whose candidates are valid results for the piece.
* `RingOutcome` (the facts that `Mass` uses; Theorem 6.17): for some simplified charge `F' ≤ F`
  with `B' = 4k/3 + F'`, a candidate network of value at most `B' − 4/3` (Lemma 6.9), and either a
  candidate closed solution of size at most `B' − 2` (Lemma 6.11, and Lemma 6.12 when
  `C ≤ B' − 2`), or an integer `C` with `B' − C ∈ {4/3, 5/3}`, a closed candidate of size at most
  `C`, a candidate of type (S) or (P) at budget `B'` when `k ≥ 6` and there are two ports (the far
  rows of Table 1), and the exact-cost row facts when `k ≤ 5` (small pieces are realized by the
  exact solver, so these rows are existence-only).
* `PortTest`: Lemma 6.16 as a standalone statement about exact costs.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-- A ring input (Definition 6.1): a simple cycle `cyc` with circle edges `ces` (`ces[i]` joins
`cyc[i]` and `cyc[(i+1) % k]`), incidences `inc` of the piece toward its parent block (ports on the
cycle), the groups `gs` at the cycle, and the owner tag for fresh names. -/
structure RingIn where
  cyc : List ℕ
  ces : List ℕ
  inc : List Inc
  gs : List Group
  tag : ℕ

/-- Encoding of a ring input. -/
enc_structure encRingIn : RingIn where
  cyc : encUnaryList, ces : encUnaryList, inc : (encList encInc), gs : (encList encGroup),
  tag : encUnary

namespace RingIn

variable (ri : RingIn)

/-- The length `k` of the cycle. -/
def k : ℕ := ri.cyc.length

/-- The piece: the cycle and the vertices of all groups. -/
def W : List ℕ := ri.cyc ++ ri.gs.flatMap Group.U

/-- The sum `F` of the group charges. -/
def F : ℚ := (ri.gs.map Group.charge).sum

/-- The distinct ports. -/
def ports : List ℕ := (ri.inc.map Inc.port).dedup

/-- The input is **valid** in the host graph `Gx`. -/
def OK (Gx : MGraph) : Prop :=
  4 ≤ ri.k ∧ ri.cyc.Nodup ∧ ri.cyc ⊆ Gx.verts ∧ ri.ces.length = ri.k ∧ ri.ces.Nodup ∧
  (∀ i < ri.k, ri.ces.getD i 0 < Gx.edges.length ∧
    (Gx.edges.getD (ri.ces.getD i 0) (0, 0) = (ri.cyc.getD i 0, ri.cyc.getD ((i + 1) % ri.k) 0) ∨
      Gx.edges.getD (ri.ces.getD i 0) (0, 0) = (ri.cyc.getD ((i + 1) % ri.k) 0, ri.cyc.getD i 0))) ∧
  (∀ g ∈ ri.gs, g.Valid Gx ri.cyc) ∧ ri.W.Nodup ∧
  ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup ∧
  (∀ g ∈ ri.gs, g.var = true → ∀ s ∈ g.net.aux, ∀ i, s ≠ freshName ri.tag i) ∧
  IncOK Gx ri.W ri.inc ∧ (∀ j ∈ ri.inc, j.port ∈ ri.cyc) ∧
  ∀ e : Gx.Edge, ((Gx.ends e).1 ∈ ri.W ↔ (Gx.ends e).2 ∉ ri.W) → e.val ∈ ri.inc.map Inc.edge

/-- The **row facts** of Lemma 6.12(a) for `k ≤ 5`, in exact costs on the host graph: every even
prescription on the ports costs at most `C`, and two adjacent ports at most `C − 1`; a split
(`B' − C = 4/3`) only on a square. -/
def RowFacts (Gx : MGraph) (C : ℤ) (B' : ℚ) : Prop :=
  (B' - C = 4 / 3 → ri.k = 4) ∧
  (∀ X : List ℕ, X.Nodup → X ⊆ ri.ports → Even X.length → (Gx.cW ri.W X : ℤ) ≤ C) ∧
  ∀ i < ri.k, ri.cyc.getD i 0 ∈ ri.ports → ri.cyc.getD ((i + 1) % ri.k) 0 ∈ ri.ports →
    (Gx.cW ri.W [ri.cyc.getD i 0, ri.cyc.getD ((i + 1) % ri.k) 0] : ℤ) + 1 ≤ C

end RingIn

/-- What the ring algorithm guarantees about its candidates `cands` for a valid input
(Theorem 6.17; the provision for the designated link is in the charge). -/
def RingOutcome (Gx : MGraph) (ri : RingIn) (cands : List Res) : Prop :=
  ∃ F' : ℚ, F' ≤ ri.F ∧
    (∃ r ∈ cands, r.ty = .A ∧ r.net.value ≤ 4 / 3 * ri.k + F' - 4 / 3) ∧
    ((∃ r ∈ cands, r.ty = .A ∧ (r.closed.sum : ℚ) ≤ 4 / 3 * ri.k + F' - 2) ∨
      ∃ C : ℤ, (4 / 3 * ri.k + F' - C = 4 / 3 ∨ 4 / 3 * ri.k + F' - C = 5 / 3) ∧
        (∃ r ∈ cands, r.ty = .A ∧ (r.closed.sum : ℚ) ≤ C) ∧
        (6 ≤ ri.k → 2 ≤ ri.ports.length →
          ∃ r ∈ cands, r.ty ≠ .A ∧ r.beta ≤ 4 / 3 * ri.k + F') ∧
        (ri.k ≤ 5 → ri.RowFacts Gx C (4 / 3 * ri.k + F')))

/-- The size of a ring input other than its groups: the host graph and the input without groups. -/
def ringSkel (x : MGraph × RingIn) : ℕ :=
  (encMGraph x.1).length + (encRingIn { x.2 with gs := [] }).length

/-- A polynomial-time **ring algorithm**: additive growth (for owned variable groups with constants
in thirds: polynomially many candidates, each at most the groups plus a polynomial in the rest of
the input, both measured as lists so at the same framing depth, plus the attachment weights), valid
candidates for the piece with the input's incidences, fresh names only from the input's tag, the
outcome of Theorem 6.17, constants kept in thirds, and auxiliary vertices owned by the piece (given
variable groups' networks owned by their vertices, whose auxiliary names avoid all their incidence
names and the names of the piece's own incidences). -/
def IsRingAlg (R : MGraph × RingIn → List Res) : Prop :=
  ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes) ∧
    (∃ c d : ℕ, ∀ x : MGraph × RingIn,
      (∀ g ∈ x.2.gs, g.var = true → g.net.Thirds ∧ g.net.Owned g.U) →
      (R x).length ≤ c * (ringSkel x + 2) ^ d ∧
      ∀ r ∈ R x, (encList encRes [r]).length + 16 * r.net.attW ≤
        (encList encGroup x.2.gs).length + 16 * (x.2.gs.map fun g ↦ g.net.attW).sum +
          c * (ringSkel x + 2) ^ d) ∧
    ∀ (Gx : MGraph) (ri : RingIn), Gx.WF → ri.OK Gx →
      (∀ g ∈ ri.gs, g.var = true → g.net.Owned g.U) →
      ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
        ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.ext) →
      ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
        (ri.inc.map fun j ↦ extName j.edge) →
      (∀ r ∈ R (Gx, ri), r.Valid Gx ri.W ∧ r.net.inc.Perm ri.inc ∧ ∀ s ∈ r.net.aux,
        (∃ g ∈ ri.gs, s ∈ g.net.aux ∨ s ∈ g.net.ext) ∨ ∃ i, s = freshName ri.tag i) ∧
      RingOutcome Gx ri (R (Gx, ri)) ∧
      ((∀ g ∈ ri.gs, g.var = true → g.net.Thirds) → ∀ r ∈ R (Gx, ri), r.net.Thirds) ∧
      ∀ r ∈ R (Gx, ri), r.net.Owned ri.W

/-- **The port test** (Lemma 6.16, with all hypotheses explicit). `Z` is the central
square or pentagon of a nonroot piece `W` of a reduced graph `G` without exceptional units, with
ports `∂W ⊆ Z`, total unit length `LW` and budget `B = 4 LW / 3`; every even prescription costs at
most `C`, adjacent port pairs at most `C − 1`. Then the empty prescription costs at most `C − 1`,
or (S) holds with a side function on the ports, or (P) holds with a connected graph of cheap pairs
on the ports. -/
def PortTest : Prop :=
  ∀ (K : ℕ) (G : MGraph) (Z W : List ℕ) (C LW : ℕ), 30 ≤ K → ReducedProps K G →
    (Z.length = 4 ∨ Z.length = 5) → Z.Nodup → (Z ++ Z.take 1).IsChain G.Adj →
    Z ⊆ W → W.Nodup → W ⊆ G.verts → G.ConnSet W → 2 * W.length ≤ G.card →
    G.bdry W ⊆ Z → 2 ≤ (G.bdry W).length →
    ((W.Perm Z ∧ LW = Z.length) ∨ Z.length + 4 ≤ LW) →
    (∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length → G.cW W X ≤ C) →
    (∀ i < Z.length, Z.getD i 0 ∈ G.bdry W → Z.getD ((i + 1) % Z.length) 0 ∈ G.bdry W →
      G.cW W [Z.getD i 0, Z.getD ((i + 1) % Z.length) 0] + 1 ≤ C) →
    (4 / 3 * (LW : ℚ) - C = 4 / 3 ∨ 4 / 3 * (LW : ℚ) - C = 5 / 3 ∨ 4 / 3 * (LW : ℚ) - C = 2) →
    (4 / 3 * (LW : ℚ) - C = 4 / 3 → Z.length = 4) →
    (4 / 3 * (LW : ℚ) - C = 2 → Z.length = 5 → LW ≠ 9) →
    G.cW W [] + 1 ≤ C ∨
    (4 / 3 * (LW : ℚ) - C = 4 / 3 ∧ ∃ side : ℕ → Bool,
      (∃ p ∈ G.bdry W, side p = true) ∧ (∃ p ∈ G.bdry W, side p = false) ∧
      ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length →
        (X.filter side).length % 2 = 1 → G.cW W X + 1 ≤ C) ∨
    (4 / 3 * (LW : ℚ) - C ≠ 4 / 3 ∧
      (⟨G.bdry W, (G.bdry W).flatMap fun p ↦ ((G.bdry W).filter fun q ↦
        decide (p < q ∧ G.cW W [p, q] + 1 ≤ C)).map fun q ↦ (p, q)⟩ : MGraph).IsConnected)

/-- The contracts of `Ring`. -/
def RingSpec : Prop := (∃ R, IsRingAlg R) ∧ PortTest

end GraphicTSP
