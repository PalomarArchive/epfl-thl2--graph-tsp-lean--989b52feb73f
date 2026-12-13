module

public import GraphicTSP.Found.Encodings
public import GraphicTSP.Found.Graph.EulerWalk
public import GraphicTSP.Found.Graph.Forest
public import GraphicTSP.Found.Graph.EvenCover
public import GraphicTSP.Found.Matching.Cert
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Inductive
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import Mathlib.Data.Sym.Sym2

/-!
# Shared definitions and the statements of the foundation (§2)

The definitions shared by all parts of the proof, and the statements that the foundation
(`GraphicTSP/Found/`) provides to the other parts (`Reduce`, `Covers`, `Block`, `Ring`, `Mass`,
`Parity`, `Six`) and to the final combination (`Main`).

* **Encodings.** Internal data are encoded with cslib-frontier's encodings
  (`Turing.MultiTapeTM.encPair`, `encList`, `encUnary`, `encBool`, `encRat`, `encIntBin`,
  `encOption`), which agree definitionally with those of `Background/Encoding.lean`. Vertex
  numbers, edge indices, multiplicities and counts are in unary (`encUnaryList`, `encMGraph`);
  weights and costs are rationals in binary (`encRat`). A **solution** on `G` is a list of
  multiplicities aligned with `G.edges` (`encSol`), read by `G.mult`.
* **Graph notions** on `MGraph`: simple graphs (`IsSimple`, `IsSimpleConn`), odd sets, the
  price `size + 2 (components − 1)` (Definition 2.5), partial solutions, solutions connected on or
  inside a vertex list, induced subgraphs with provenance (`induce`, `insideIdx`, `liftSol`),
  boundaries, paths, separators, nonseparable graphs, exact costs `cW` (Definition 2.7,
  `c_W(X)`), even edge sets.
* **Statements of the foundation** (propositions, proved in `Found/` and used by the other
  parts): `IsMinJoinAlg` (minimum `T`-joins, signed rational weights, fixed bits; Theorem 2.10),
  `TwoThirdsSpec` (the 2/3 theorem in min form with its corollaries; Theorem 2.13),
  `IsDisjointPathsAlg k` (Menger; Theorem 2.18), `IsBlocksAlg` (rooted blocks; Lemma 2.19),
  `IsShortestPathAlg`, `IsCompLabelAlg` (breadth-first search; Lemma 2.20), `IsExactConnAlg cap`
  (capped exact solver; Lemma 2.21), and `BoxGuarantee` (Definition 3.4), the guarantee that the
  solvers of `Reduce`, `Parity` and `Main` exchange. `FoundSpec` bundles these statements.
* **Used inside the foundation**: `IsCertPMAlgBin`, the certifying weighted perfect matching
  algorithm with costs in binary (Theorem 2.9), provided by Edmonds' algorithm and used by the
  `T`-join gadget.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-! ### Encodings -/

/-- A solution: multiplicities aligned with the edges of a graph, in unary. -/
abbrev encSol : List ℕ ↪ List Bool := encUnaryList

/-- Lists of lists of numbers (vertex lists, walks), in unary. -/
abbrev encNatLists : List (List ℕ) ↪ List Bool := encList encUnaryList

/-- A graph together with a solution (or any list of numbers aligned with its edges). -/
abbrev encGraphSol : MGraph × List ℕ ↪ List Bool := encPair encMGraph encUnaryList

namespace MGraph

variable (G : MGraph)

/-! ### Simple graphs and graph operations -/

/-- `G` is **simple**: well formed (no repeated vertex, no loop) and no two edges join the same
pair of vertices. -/
def IsSimple : Prop := G.WF ∧ (G.edges.map fun p ↦ s(p.1, p.2)).Nodup

/-- `G` is simple, connected, and has at least two vertices: the graphs on which the solvers of
`Reduce`, `Parity` and `Main` must be correct. -/
def IsSimpleConn : Prop := G.IsSimple ∧ G.IsConnected ∧ 2 ≤ G.card

/-- `G` plus the edges `A` (for instance the artificial edges of a cover). The edges of `G` keep
their indices, so a solution on `G` is a solution on `G.addEdges A`. -/
def addEdges (A : List (ℕ × ℕ)) : MGraph := ⟨G.verts, G.edges ++ A⟩

/-- The indices of the edges with both ends in `U`, in increasing order. -/
def insideIdx (U : List ℕ) : List ℕ :=
  (List.range G.edges.length).filter fun i ↦
    decide ((G.edges.getD i (0, 0)).1 ∈ U ∧ (G.edges.getD i (0, 0)).2 ∈ U)

/-- The subgraph induced by `U`: the vertices of `G` in `U`, and the edges with both ends in `U`
(edge `j` of `G.induce U` is edge `(G.insideIdx U)[j]` of `G`). -/
def induce (U : List ℕ) : MGraph :=
  ⟨G.verts.filter (· ∈ U), (G.insideIdx U).map fun i ↦ G.edges.getD i (0, 0)⟩

/-- A solution `m` of `G.induce U` as a solution of `G` (zero outside `G[U]`). -/
def liftSol (U : List ℕ) (m : List ℕ) : List ℕ :=
  (List.range G.edges.length).map fun i ↦ m.getD ((G.insideIdx U).idxOf i) 0

/-- The subgraph with vertex list `vs` and the edges of `G` with indices `es`. -/
def sub (vs es : List ℕ) : MGraph := ⟨vs, es.map fun i ↦ G.edges.getD i (0, 0)⟩

/-- The boundary `∂U`: the vertices of `U` with a neighbor outside `U`. -/
def bdry (U : List ℕ) : List ℕ :=
  U.filter fun u ↦ G.edges.any fun p ↦
    (p.1 == u && !(U.contains p.2)) || (p.2 == u && !(U.contains p.1))

/-- `U` is nonempty and induces a connected subgraph. -/
def ConnSet (U : List ℕ) : Prop := U ≠ [] ∧ (G.induce U).IsConnected

/-- `G` is **nonseparable**: connected, and connected after deleting any one vertex when it has at
least three vertices (a block; two vertices with parallel edges included). -/
def Nonsep : Prop :=
  G.IsConnected ∧ (3 ≤ G.card → ∀ z ∈ G.verts, (G.induce (G.verts.erase z)).IsConnected)

/-- Every edge lies on a cycle: deleting it leaves its ends linked. Unlike `IsBridgeless`, this
does not ask for connectivity (a graph whose components are bridgeless). -/
def NoBridge : Prop :=
  ∀ f : G.Edge, G.Linked (fun e ↦ e ≠ f) (G.ends f).1 (G.ends f).2

/-! ### Paths and separators -/

/-- `p` is a **path**: nonempty, no repeated vertex, consecutive entries adjacent. -/
def IsPath (p : List ℕ) : Prop := p ≠ [] ∧ p.Nodup ∧ p.IsChain G.Adj

/-- `p` is a walk starting at `v`: consecutive entries adjacent. -/
def IsWalkFrom (p : List ℕ) (v : ℕ) : Prop := p.head? = some v ∧ p.IsChain G.Adj

/-- `p` is a path from `S` to `T`: a path whose first vertex is in `S` and last vertex in `T`. -/
def PathFrom (S T : List ℕ) (p : List ℕ) : Prop :=
  G.IsPath p ∧ (∀ a ∈ p.head?, a ∈ S) ∧ ∀ b ∈ p.getLast?, b ∈ T

/-- `Y` meets every path from `S` to `T`. -/
def Separates (Y S T : List ℕ) : Prop := ∀ p, G.PathFrom S T p → ∃ y ∈ Y, y ∈ p

/-! ### Solutions -/

/-- The **odd set** of the multiset `m`: the vertices of odd degree, in the order of `G.verts`. -/
def oddSet (m : G.Edge → ℕ) : List ℕ := G.verts.filter fun v ↦ G.degOf m v % 2 = 1

/-- The number of odd vertices. -/
def oddCount (m : G.Edge → ℕ) : ℕ := (G.oddSet m).length

/-- The **price** of `m`: its size plus two for each component beyond the first (isolated vertices
count as components). It is what an Eulerian tour costs after the odd vertices are fixed. -/
noncomputable def price (m : G.Edge → ℕ) : ℕ :=
  G.size m + 2 * (G.numComponents (fun e ↦ 0 < m e) - 1)

/-- `m` is a **partial solution**: its support connects all vertices (so its price is its size). -/
def IsPartial (m : G.Edge → ℕ) : Prop := G.ConnectedBy fun e ↦ 0 < m e

/-- The support of `m` lies inside `U`: every used edge has both ends in `U`. -/
def InsideOn (m : G.Edge → ℕ) (U : List ℕ) : Prop :=
  ∀ e, 0 < m e → (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U

/-- The support of `m` links every two vertices of `U`. -/
def ConnOn (m : G.Edge → ℕ) (U : List ℕ) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.Linked (fun e ↦ 0 < m e) u v

/-- `m` lives inside `W`, connects `W`, and its odd vertices in `W` are exactly those of `X`. -/
def IsConnOdd (m : G.Edge → ℕ) (W X : List ℕ) : Prop :=
  G.InsideOn m W ∧ G.ConnOn m W ∧ ∀ v ∈ W, (G.degOf m v % 2 = 1 ↔ v ∈ X)

/-- The **exact cost** `c_W(X)` (Definition 2.7): the least size of a multiset of edges inside `W`,
connecting `W`, with odd set `X` (`0` if there is none). -/
noncomputable def cW (W X : List ℕ) : ℕ :=
  sInf {k | ∃ m : G.Edge → ℕ, G.IsConnOdd m W X ∧ G.size m = k}

/-! ### Even edge sets and weights -/

/-- `C` is an **even** edge set: every vertex has even degree in `C`. -/
def IsEvenSet (C : G.Edge → Bool) : Prop := ∀ v ∈ G.verts, Even (G.degOf (G.ind C) v)

/-- `C` is even and has degree exactly two at every vertex of `D`. -/
def EvenOn (D : List ℕ) (C : G.Edge → Bool) : Prop :=
  G.IsEvenSet C ∧ ∀ v ∈ D, G.degOf (G.ind C) v = 2

/-- The weight of the edge set `C` under the weights `w`. -/
def wsum (w : G.Edge → ℚ) (C : G.Edge → Bool) : ℚ := ∑ e, if C e then w e else 0

end MGraph

/-! ### The guarantee exchanged by the solvers -/

/-- The guarantee of a **box** (Definition 3.4; used in Lemma 3.5, Theorem 9.1 and §11) at
`(α, η)` for the solution `m` on `G`: at most `η n` odd vertices and price at most `α tsp + η n`. -/
def BoxGuarantee (α η : ℚ) (G : MGraph) (m : G.Edge → ℕ) : Prop :=
  (G.oddCount m : ℚ) ≤ η * G.card ∧ (G.price m : ℚ) ≤ α * G.tsp + η * G.card

/-! ### Certifying perfect matching with binary costs (Theorem 2.9; used inside `Found`) -/

/-- A multigraph with natural costs in binary. -/
abbrev encWeightedBin : MGraph × List ℕ ↪ List Bool := encPair encMGraph (encList encNat)

/-- `Matching.IsCertPMAlg` with costs in binary (Theorem 2.9): polynomial in the bit length of the
costs. -/
def IsCertPMAlgBin (A : MGraph × List ℕ → List Bool) : Prop :=
  ComputableInPolyTime A encWeightedBin encBoolList ∧
    ∀ (G : MGraph) (c : List ℕ), G.WF → c.length = G.edges.length →
      (∃ M, Matching.IsPerfectMatching G M) →
        ∃ π, Matching.IsCertFor G c (G.edgeSet (A (G, c))) π

/-! ### Minimum `T`-joins (Theorem 2.10) -/

/-- A query for a minimum `T`-join: a graph, the set `T`, rational weights aligned with the edges
(any sign), and fixed bits `(edge index, value)`. -/
structure JoinQuery where
  G : MGraph
  T : List ℕ
  w : List ℚ
  fix : List (ℕ × Bool)

/-- Encoding of a join query. -/
enc_structure encJoinQuery : JoinQuery where
  G : encMGraph, T : encUnaryList, w : (encList encRat), fix : (encList (encPair encUnary encBool))

namespace JoinQuery

variable (q : JoinQuery)

/-- `J` is a feasible join: odd exactly at the vertices of `q.G` in `T`, and agreeing with the
fixed bits. -/
def Feasible (J : q.G.Edge → Bool) : Prop :=
  (∀ v ∈ q.G.verts, (q.G.degOf (q.G.ind J) v % 2 = 1 ↔ v ∈ q.T)) ∧
    ∀ p ∈ q.fix, ∀ e : q.G.Edge, e.val = p.1 → J e = p.2

/-- The weight of `J`. -/
def cost (J : q.G.Edge → Bool) : ℚ := ∑ e, if J e then q.w.getD e.val 0 else 0

end JoinQuery

/-- A polynomial-time algorithm for **minimum-weight `T`-joins** with signed rational weights and
fixed bits on well-formed multigraphs (Theorem 2.10). It answers `none` exactly when no join is
feasible; otherwise the indicator (aligned with the edges) of a feasible join of least weight. Bits
are read with `MGraph.bits`. -/
def IsMinJoinAlg (A : JoinQuery → Option (List Bool)) : Prop :=
  ComputableInPolyTime A encJoinQuery (encOption encBoolList) ∧
    ∀ q : JoinQuery, q.G.WF → q.w.length = q.G.edges.length →
      match A q with
      | none => ∀ J, ¬ q.Feasible J
      | some l => q.Feasible (q.G.bits l) ∧ ∀ J, q.Feasible J → q.cost (q.G.bits l) ≤ q.cost J

/-! ### The 2/3 theorem (Theorem 2.13) -/

/-- **The 2/3 theorem in min form** (Theorem 2.13), with the corollaries the parts use. In a
well-formed multigraph without bridges, for rational weights `w` (any sign) and a set `D` of
vertices of degree three:
* some even edge set with degree two on `D` weighs at most `2/3` of all edges;
* for every edge `f`, some such sets `C₀ ∌ f` and `C₁ ∋ f` have `w(C₀) + 2 w(C₁) ≤ 2 w(E)`
  (the fixed-bit two-state inequality, Theorem 2.13(b)).
Loops are not edges of an `MGraph`; where loops occur, a loop is taken iff its weight is negative,
which keeps both bounds. -/
def TwoThirdsSpec : Prop :=
  ∀ (G : MGraph) (w : G.Edge → ℚ) (D : List ℕ), G.WF → G.NoBridge → (∀ v ∈ D, G.deg v = 3) →
    (∃ C, G.EvenOn D C ∧ 3 * G.wsum w C ≤ 2 * G.wsum w (fun _ ↦ true)) ∧
      ∀ f : G.Edge, ∃ C₀ C₁, G.EvenOn D C₀ ∧ G.EvenOn D C₁ ∧ C₀ f = false ∧ C₁ f = true ∧
        G.wsum w C₀ + 2 * G.wsum w C₁ ≤ 2 * G.wsum w (fun _ ↦ true)

/-! ### Graph algorithms (§§2.7–2.9) -/

/-- Encoding of the input of the disjoint-paths algorithm: a graph, sources, targets. -/
abbrev encPathsIn : MGraph × List ℕ × List ℕ ↪ List Bool :=
  encPair encMGraph (encPair encUnaryList encUnaryList)

/-- **Menger** (Theorem 2.18), for a fixed `k`: on a well-formed graph and vertex lists `S`, `T`,
either `k` vertex-disjoint paths from `S` to `T`, or (`none`) a set of fewer than `k` vertices
meeting every such path. -/
def IsDisjointPathsAlg (k : ℕ) (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) :
    Prop :=
  ComputableInPolyTime P encPathsIn (encOption encNatLists) ∧
    ∀ (G : MGraph) (S T : List ℕ), G.WF →
      match P (G, S, T) with
      | some ps => ps.length = k ∧ (∀ p ∈ ps, G.PathFrom S T p) ∧ ps.Pairwise List.Disjoint
      | none => ∃ Y : List ℕ, Y.length < k ∧ G.Separates Y S T

/-- A **rooted block decomposition** of `G` at `r`: entries `(a, vs, es)`, a block with vertex list
`vs`, edge indices `es` and attachment vertex `a` (its vertex closest to `r`), listed children
first. -/
def BlocksOK (G : MGraph) (r : ℕ) (bs : List (ℕ × List ℕ × List ℕ)) : Prop :=
  -- each block: attachment inside, distinct vertices of `G`, at least two, nonseparable
  (∀ b ∈ bs, b.1 ∈ b.2.1 ∧ b.2.1.Nodup ∧ b.2.1 ⊆ G.verts ∧ 2 ≤ b.2.1.length ∧
      (∀ i ∈ b.2.2, i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ b.2.1 ∧
        (G.edges.getD i (0, 0)).2 ∈ b.2.1) ∧ (G.sub b.2.1 b.2.2).Nonsep) ∧
  -- the blocks partition the edges
  (bs.flatMap fun b ↦ b.2.2).Perm (List.range G.edges.length) ∧
  -- every vertex other than `r` is a non-attachment vertex of exactly one block; `r` of none
  (bs.flatMap fun b ↦ b.2.1.erase b.1).Perm (G.verts.erase r) ∧
  -- the attachment separates the rest of its block from `r`
  (∀ b ∈ bs, ∀ v ∈ b.2.1, v ≠ b.1 → G.Separates [b.1] [v] [r]) ∧
  -- children first: a block hanging below a vertex of block `i` comes before `i`
  ∀ i j : ℕ, (hi : i < bs.length) → (hj : j < bs.length) →
    bs[j].1 ∈ bs[i].2.1 → bs[j].1 ≠ bs[i].1 → j < i

/-- A polynomial-time **block decomposition** (Lemma 2.19): on a connected well-formed graph and a
vertex `r` of it, the rooted blocks. -/
def IsBlocksAlg (B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)) : Prop :=
  ComputableInPolyTime B (encPair encMGraph encUnary)
      (encList (encPair encUnary (encPair encUnaryList encUnaryList))) ∧
    ∀ (G : MGraph) (r : ℕ), G.WF → G.IsConnected → r ∈ G.verts → BlocksOK G r (B (G, r))

/-- **Shortest paths** (Lemma 2.20): `some p`, a shortest path from `u` to `v`, if `u` and `v` are
linked; `none` otherwise. -/
def IsShortestPathAlg (P : MGraph × ℕ × ℕ → Option (List ℕ)) : Prop :=
  ComputableInPolyTime P (encPair encMGraph (encPair encUnary encUnary)) (encOption encUnaryList) ∧
    ∀ (G : MGraph) (u v : ℕ), G.WF → u ∈ G.verts → v ∈ G.verts →
      match P (G, u, v) with
      | some p => G.PathFrom [u] [v] p ∧ ∀ q, G.PathFrom [u] [v] q → p.length ≤ q.length
      | none => ¬ G.Linked (fun _ ↦ True) u v

/-- **Components** (Lemma 2.20): a label for each vertex (aligned with `G.verts`) such that two
vertices have the same label iff the edges selected by `l` (aligned with `G.edges`) link them. -/
def IsCompLabelAlg (L : MGraph × List Bool → List ℕ) : Prop :=
  ComputableInPolyTime L (encPair encMGraph encBoolList) encUnaryList ∧
    ∀ (G : MGraph) (l : List Bool), G.WF → (L (G, l)).length = G.verts.length ∧
      ∀ i j : ℕ, i < G.verts.length → j < G.verts.length →
        ((L (G, l)).getD i 0 = (L (G, l)).getD j 0 ↔
          G.Linked (G.edgeSet l) (G.verts.getD i 0) (G.verts.getD j 0))

/-- The **capped exact solver** (Lemma 2.21): on `(G, W, X)` with at most `cap` edges inside `W`, a
least solution inside `W`, connecting `W`, with odd set `X` on `W` (so of size `G.cW W X`), with
multiplicities at most two; `none` iff there is none. Polynomial on every input (the cap is inside
the solver). -/
def IsExactConnAlg (cap : ℕ) (E : MGraph × List ℕ × List ℕ → Option (List ℕ)) : Prop :=
  ComputableInPolyTime E encPathsIn (encOption encSol) ∧
    ∀ (G : MGraph) (W X : List ℕ), G.WF → W.Nodup → W ⊆ G.verts →
      (G.insideIdx W).length ≤ cap →
      match E (G, W, X) with
      | some l => l.length = G.edges.length ∧ (∀ k ∈ l, k ≤ 2) ∧ G.IsConnOdd (G.mult l) W X ∧
          ∀ m, G.IsConnOdd m W X → G.size (G.mult l) ≤ G.size m
      | none => ∀ m, ¬ G.IsConnOdd m W X

/-! ### The foundation as one statement -/

/-- All statements of the foundation (§2), as one proposition. `foundSpec` (`Found/All.lean`)
proves it. -/
def FoundSpec : Prop :=
  (∃ A, IsMinJoinAlg A) ∧ TwoThirdsSpec ∧ (∀ k, ∃ P, IsDisjointPathsAlg k P) ∧
    (∃ B, IsBlocksAlg B) ∧ (∃ P, IsShortestPathAlg P) ∧ (∃ L, IsCompLabelAlg L) ∧
    ∀ cap, ∃ E, IsExactConnAlg cap E

end GraphicTSP
