module

public import GraphicTSP.Found.Spec

/-!
# Parity: from few odd vertices to a tour (§9)

The statements of §9.

* `TransferSpec` (Theorem 9.1, used by `Main`): for every `ξ > 0` some `η > 0` and a
  transformer `PT` keeping polynomial time such that, for `1 ≤ α ≤ 2`, a box with the guarantee
  `(α, η)` on every simple connected graph becomes a tour algorithm within `(α + ξ) tsp`. `PT`
  never calls the box on a graph with fewer than two vertices.
* `RepairSpec` (Theorem 9.2, used by `Main` and `Six`): for every `0 < q < 1/10` some `C ≥ 1`
  and a polynomial-time `R` turning any multiset `U` on a simple connected graph into a tour of
  size at most `price U + (tsp − n) + 35qn + 10C·odd U`. As `n ≤ tsp`, this implies the weaker
  `price U + 2(tsp − n) + 50qn + 10C·odd U`.
* **The decomposition** (Definition 9.3, Lemma 9.4): the decomposition `PDec`, its validity
  `PDec.Valid` (the conditions (P1)–(P6), on `MGraph`), and `DecompSpec`. The completion
  (`Parity/Complete/`) derives `TransferSpec ∧ RepairSpec` from a valid decomposition, through
  one shared completion lemma (Lemma 9.20) whose algorithm ends with a tour test and a fallback.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-- **Theorem 9.1** (transfer). -/
def TransferSpec : Prop :=
  ∀ ξ : ℚ, 0 < ξ → ∃ η : ℚ, 0 < η ∧ ∃ PT : (MGraph → List ℕ) → MGraph → List ℕ,
    (∀ S, ComputableInPolyTime S encMGraph encSol → ComputableInPolyTime (PT S) encMGraph encSol) ∧
      ∀ (α : ℚ) (S : MGraph → List ℕ), 1 ≤ α → α ≤ 2 →
        (∀ G : MGraph, G.IsSimpleConn → BoxGuarantee α η G (G.mult (S G))) →
        ∀ G : MGraph, G.IsSimpleConn →
          G.IsTour (G.mult (PT S G)) ∧ (G.size (G.mult (PT S G)) : ℚ) ≤ (α + ξ) * G.tsp

/-- **Theorem 9.2** (repair). -/
def RepairSpec : Prop :=
  ∀ q : ℚ, 0 < q → q < 1 / 10 → ∃ C : ℕ, 1 ≤ C ∧ ∃ R : MGraph × List ℕ → List ℕ,
    ComputableInPolyTime R encGraphSol encSol ∧
      ∀ (G : MGraph) (u : List ℕ), G.IsSimpleConn →
        G.IsTour (G.mult (R (G, u))) ∧
          (G.size (G.mult (R (G, u))) : ℚ) ≤ G.price (G.mult u) + ((G.tsp : ℚ) - G.card) +
            35 * q * G.card + 10 * C * G.oddCount (G.mult u)

/-- The contracts of `Parity`: Theorems 9.1 and 9.2. -/
def ParitySpec : Prop := TransferSpec ∧ RepairSpec

/-! ### The decomposition (Definition 9.3, Lemma 9.4) -/

/-- A part `I` with its two boundary sides `Bm` and `Bp`. -/
structure Part where
  I : List ℕ
  Bm : List ℕ
  Bp : List ℕ

/-- A decomposition: the scale `r`, the parts, the skeleton (edge indices `D` on the
vertices `DV`), and for each vertex (aligned with `G.verts`) a walk to its target in `DV`. -/
structure PDec where
  r : ℕ
  parts : List Part
  D : List ℕ
  DV : List ℕ
  walks : List (List ℕ)

/-- Encoding of a part. -/
enc_structure encPart : Part where
  I : encUnaryList, Bm : encUnaryList, Bp : encUnaryList

/-- Encoding of a decomposition. -/
enc_structure encPDec : PDec where
  r : encUnary, parts : (encList encPart), D : encUnaryList, DV : encUnaryList,
  walks : encNatLists

namespace PDec

variable (P : PDec) (G : MGraph)

/-- The walk of `v`. -/
def walkOf (v : ℕ) : List ℕ := P.walks.getD (G.verts.idxOf v) []

/-- The target `d(v)` of `v`: the last vertex of its walk. -/
def tgt (v : ℕ) : ℕ := (P.walkOf G v).getLastD v

/-- The interior vertices `J0` of the parts. -/
def J0 : List ℕ := P.parts.flatMap fun p ↦ p.I.filter fun v ↦ v ∉ p.Bm ∧ v ∉ p.Bp

/-- The boundary vertices of the parts. -/
def B : List ℕ := P.parts.flatMap fun p ↦ p.Bm ++ p.Bp

/-- The vertices outside the part interiors. -/
def R : List ℕ := G.verts.filter (· ∉ P.J0)

/-- The skeleton `(DV, D)`. -/
def skel : MGraph := G.sub P.DV P.D

/-- `u` and `v` have targets in the same skeleton component. -/
def SameComp (u v : ℕ) : Prop := (P.skel G).Linked (fun _ ↦ True) (P.tgt G u) (P.tgt G v)

end PDec

/-- **Validity of a decomposition** with parameters `q` and `C` (Definition 9.3, on `MGraph`). -/
structure PDec.Valid (G : MGraph) (q : ℚ) (C : ℕ) (P : PDec) : Prop where
  r_pos : 1 ≤ P.r
  r_le : P.r ≤ C
  disj : P.parts.Pairwise fun p p' ↦ p.I.Disjoint p'.I
  part : ∀ p ∈ P.parts, p.I.Nodup ∧ p.I ⊆ G.verts ∧ p.I.length ≤ C ∧ p.Bm ⊆ p.I ∧ p.Bp ⊆ p.I ∧
    p.Bm.Disjoint p.Bp ∧ p.Bm ≠ [] ∧ p.Bp ≠ []
  sealed : ∀ p ∈ P.parts, ∀ v ∈ p.I, v ∉ p.Bm → v ∉ p.Bp → ∀ w, G.Adj v w → w ∈ p.I
  rb : (P.r : ℚ) * P.B.length ≤ q * G.card
  D_on : ∀ i ∈ P.D, i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ P.DV ∧
    (G.edges.getD i (0, 0)).2 ∈ P.DV
  DV_sub : P.DV ⊆ G.verts
  D_size : (P.D.length : ℚ) ≤ q * G.card
  D_comp : (P.skel G).numComponents (fun _ ↦ True) ≤ 1 + P.parts.length
  walks : ∀ v ∈ P.R G, P.tgt G v ∈ P.DV ∧ G.IsWalkFrom (P.walkOf G v) v ∧
    (P.walkOf G v).length ≤ 10 * P.r + 1
  bdry : ∀ p ∈ P.parts, (∀ v ∈ p.Bm, ∀ w ∈ p.Bm, P.SameComp G v w) ∧
    ∀ v ∈ p.Bp, ∀ w ∈ p.Bp, P.SameComp G v w

/-- **Lemma 9.4** (decomposition). -/
def DecompSpec : Prop :=
  ∀ q : ℚ, 0 < q → q < 1 / 10 → ∃ C : ℕ, 1 ≤ C ∧ ∃ dec : MGraph → PDec,
    ComputableInPolyTime dec encMGraph encPDec ∧
      ∀ G : MGraph, G.IsSimpleConn → (dec G).Valid G q C

end GraphicTSP
