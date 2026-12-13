module

public import GraphicTSP.Found.Spec

/-!
# The two covers, units, and removing artificial edges (§4)

The interface of `Covers`, used by `Block`, `Ring`, `Mass` and `Main`.

* `UnitW`: a unit, the closed walk `pos[0] → pos[1] → ⋯ → pos[k-1] → pos[0]`; `art[i]` marks
  step `i` as artificial; `exc` is the exceptional label. `Cover`: units and the number `h` of
  closures. `TwoMatching`: cycles and paths of a 2-matching.
* `CoverOK` (U1–U8 of Definition 4.1), `WalkCaseOK`, `CycleCaseOK`, `TwoMatching.Valid`.
* `Cover.artEdges` (the artificial non-loop steps) and the host graph `G.addEdges C.artEdges`.
* `TwoMatching.toSol` (concrete) and `CoversSpec`: the walk cover (Proposition 4.13), the
  square-free 2-matching (Proposition 4.20), the cycle cover (Lemma 4.21), the price of a
  2-matching (Lemma 4.22), and the removal of artificial edges (Lemma 4.3).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-! ### Data -/

/-- A **unit**: a closed walk on the positions `pos`, with artificial steps marked in `art`
(step `i` goes from `pos[i]` to `pos[(i+1) % k]`), and the exceptional label `exc`. -/
structure UnitW where
  pos : List ℕ
  art : List Bool
  exc : Bool

/-- A **cover**: its units, and `h`, the number of closures (exceptional units and artificial
edges are counted against it). -/
structure Cover where
  units : List UnitW
  h : ℕ

/-- A **2-matching**: vertex lists of its cycles (in cyclic order) and of its paths (in order;
single vertices allowed). -/
structure TwoMatching where
  cycles : List (List ℕ)
  paths : List (List ℕ)

/-- Encoding of a unit. -/
enc_structure encUnitW : UnitW where
  pos : encUnaryList, art : encBoolList, exc : encBool

/-- Encoding of a cover. -/
enc_structure encCover : Cover where
  units : (encList encUnitW), h : encUnary

/-- Encoding of a 2-matching. -/
enc_structure encTwoMatching : TwoMatching where
  cycles : encNatLists, paths : encNatLists

namespace UnitW

variable (U : UnitW)

/-- The length `k` of the walk. -/
def k : ℕ := U.pos.length

/-- The actual vertices of the unit (`V(U)`). -/
def V : List ℕ := U.pos.dedup

/-- `n_v`, the number of actual vertices. -/
def nv : ℕ := U.V.length

/-- `d_v = k − n_v`, the number of repeated visits. -/
def d : ℕ := U.k - U.nv

/-- The steps of the walk, `(pos[i], pos[(i+1) % k])`. -/
def steps : List (ℕ × ℕ) := U.pos.zip (U.pos.rotate 1)

/-- The artificial steps that are not loops. -/
def artSteps : List (ℕ × ℕ) :=
  ((U.steps.zip U.art).filter fun s ↦ s.2 && s.1.1 != s.1.2).map Prod.fst

end UnitW

namespace Cover

variable (C : Cover)

/-- The total length `L = Σ k`. -/
def L : ℕ := (C.units.map UnitW.k).sum

/-- The number of nonexceptional units of length five (pentagons in the cycle case). -/
def pent : ℕ := (C.units.filter fun U ↦ !U.exc && U.k == 5).length

/-- The artificial non-loop edges of all units. -/
def artEdges : List (ℕ × ℕ) := C.units.flatMap UnitW.artSteps

/-- The actual vertices of unit `u`. -/
def V (u : ℕ) : List ℕ := ((C.units.map UnitW.V).getD u [])

end Cover

/-! ### Validity -/

/-- The common properties **U1–U8** of a cover of `G` (Definition 4.1). -/
def CoverOK (G : MGraph) (C : Cover) : Prop :=
  -- U1: steps flagged one by one, length at least four
  (∀ U ∈ C.units, U.art.length = U.k ∧ 4 ≤ U.k) ∧
  -- U2: real steps are edges of `G`
  (∀ U ∈ C.units, ∀ i < U.k, U.art.getD i false = false →
      G.Adj (U.pos.getD i 0) (U.pos.getD ((i + 1) % U.k) 0)) ∧
  -- U3: the vertex sets partition the vertices of `G`
  (C.units.flatMap UnitW.V).Perm G.verts ∧
  -- U4: each unit induces a connected subgraph
  (∀ U ∈ C.units, G.ConnSet U.V) ∧
  -- U5: nonexceptional units have no artificial step
  (∀ U ∈ C.units, U.exc = false → ∀ b ∈ U.art, b = false) ∧
  -- U6: units with at most three actual vertices are exceptional of length four
  (∀ U ∈ C.units, U.nv ≤ 3 → U.exc = true ∧ U.k = 4) ∧
  -- U7: units with at least four actual vertices have length at most twice that
  (∀ U ∈ C.units, 4 ≤ U.nv → U.k ≤ 2 * U.nv) ∧
  -- U8: at most `h` exceptional units and `4h` artificial steps
  (C.units.filter (·.exc)).length ≤ C.h ∧ ((C.units.map fun U ↦ U.art.count true).sum ≤ 4 * C.h)

/-- The **walk case**: nonexceptional units have at least four actual vertices. -/
def WalkCaseOK (G : MGraph) (C : Cover) : Prop :=
  CoverOK G C ∧ ∀ U ∈ C.units, U.exc = false → 4 ≤ U.nv

/-- The **cycle case**: nonexceptional units are simple cycles of length at least five. -/
def CycleCaseOK (G : MGraph) (C : Cover) : Prop :=
  CoverOK G C ∧ ∀ U ∈ C.units, U.exc = false → U.pos.Nodup ∧ 5 ≤ U.k

namespace TwoMatching

variable (M : TwoMatching)

/-- `M` is a 2-matching of `G` whose cycles have length at least five: the cycles and paths
partition the vertices, consecutive vertices are adjacent (cyclically on cycles). -/
def Valid (G : MGraph) : Prop :=
  (M.cycles ++ M.paths).flatten.Perm G.verts ∧
    (∀ c ∈ M.cycles, 5 ≤ c.length ∧ (c ++ c.take 1).IsChain G.Adj) ∧
    ∀ p ∈ M.paths, p ≠ [] ∧ p.IsChain G.Adj

/-- The consecutive pairs of `M`: the edges of its cycles and paths. -/
def pairs : List (ℕ × ℕ) :=
  M.cycles.flatMap (fun c ↦ c.zip (c.rotate 1)) ++ M.paths.flatMap fun p ↦ p.zip p.tail

/-- `M` as a solution of `G`: each edge of `G` with the number of times `M` uses it. -/
def toSol (G : MGraph) : List ℕ :=
  G.edges.map fun e ↦ (M.pairs.filter fun p ↦ p == e || p == e.swap).length

end TwoMatching

/-! ### Contracts -/

/-- **Removing artificial edges** (Lemma 4.3): from a partial solution `m` on `G` plus the edges
`A` (an `MGraph` whose extra edges are listed after those of `G`), a partial solution on `G` with
at most `2|A|` more edges and at most `2|A|` more odd vertices. -/
def IsDropArtAlg (R : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ) : Prop :=
  ComputableInPolyTime R (encPair encMGraph (encPair (encList (encPair encUnary encUnary)) encSol))
      encSol ∧
    ∀ (G : MGraph) (A : List (ℕ × ℕ)) (m : List ℕ), G.WF → G.IsConnected →
      (G.addEdges A).WF → (G.addEdges A).IsPartial ((G.addEdges A).mult m) →
      let m' := G.mult (R (G, A, m))
      G.IsPartial m' ∧ G.size m' ≤ (G.addEdges A).size ((G.addEdges A).mult m) + 2 * A.length ∧
        G.oddCount m' ≤ (G.addEdges A).oddCount ((G.addEdges A).mult m) + 2 * A.length

/-- The contracts of `Covers` (§4). For every `0 < ζ`:
* the **walk cover** (Proposition 4.13): `WalkCaseOK`, `h ≤ ζ n`, `L ≤ tsp + ζ n`;
* the **square-free 2-matching** (Proposition 4.20): valid, with at most `(tsp − n) + ζ n` paths;
and
* the **cycle cover** of a valid 2-matching (Lemma 4.21): `CycleCaseOK`, `h` the number of paths,
  `L ≤ n + 3h`, and as many pentagons as cycles of length five;
* `toSol` is polynomial, and for a valid 2-matching with `c` cycles and `h` paths,
  `price = n − h + 2(c + h − 1)` and at most `2h` odd vertices (Lemma 4.22);
* removing artificial edges (`IsDropArtAlg`, Lemma 4.3).
All algorithms are polynomial on every input; the bounds hold on simple connected graphs with at
least five vertices. -/
def CoversSpec : Prop :=
  (∀ ζ : ℚ, 0 < ζ → ∃ wc : MGraph → Cover, ComputableInPolyTime wc encMGraph encCover ∧
    ∀ G : MGraph, G.IsSimpleConn → 5 ≤ G.card →
      WalkCaseOK G (wc G) ∧ ((wc G).h : ℚ) ≤ ζ * G.card ∧
        ((wc G).L : ℚ) ≤ G.tsp + ζ * G.card) ∧
  (∀ ζ : ℚ, 0 < ζ → ∃ sq : MGraph → TwoMatching, ComputableInPolyTime sq encMGraph encTwoMatching ∧
    ∀ G : MGraph, G.IsSimpleConn → 5 ≤ G.card →
      (sq G).Valid G ∧ ((sq G).paths.length : ℚ) ≤ ((G.tsp : ℚ) - G.card) + ζ * G.card) ∧
  (∃ cc : MGraph × TwoMatching → Cover,
    ComputableInPolyTime cc (encPair encMGraph encTwoMatching) encCover ∧
    ∀ (G : MGraph) (M : TwoMatching), G.IsSimpleConn → 5 ≤ G.card → M.Valid G →
      CycleCaseOK G (cc (G, M)) ∧ (cc (G, M)).h = M.paths.length ∧
        (cc (G, M)).L ≤ G.card + 3 * M.paths.length ∧
        (cc (G, M)).pent = (M.cycles.filter (·.length = 5)).length) ∧
  ComputableInPolyTime (fun x : MGraph × TwoMatching ↦ x.2.toSol x.1)
    (encPair encMGraph encTwoMatching) encSol ∧
  (∀ (G : MGraph) (M : TwoMatching), G.IsSimpleConn → M.Valid G →
    G.price (G.mult (M.toSol G)) + M.paths.length + 2 =
        G.card + 2 * (M.cycles.length + M.paths.length) ∧
      G.oddCount (G.mult (M.toSol G)) ≤ 2 * M.paths.length) ∧
  ∃ R, IsDropArtAlg R

end GraphicTSP
