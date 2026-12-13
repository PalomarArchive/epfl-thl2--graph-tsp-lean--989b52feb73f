module

public import GraphicTSP.Model
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Relation

/-!
# Multigraphs and tours (shared definitions)

The proof works with finite loopless **multigraphs** given as data: a list of vertex numbers and a
list of edges, each a pair of vertex numbers (`MGraph`). Parallel edges are distinct list entries.
Vertex numbers need not be `0, …, n - 1`, so deleting vertices and adding fresh ones needs no
renumbering.

* `G.Edge = Fin G.edges.length` indexes the edges; `G.ends e` is the pair of endpoints of `e`.
* `G.WF`: the vertex list has no repetitions, and every edge joins two distinct listed vertices.
* `G.deg v`: the number of edge ends at `v`. `IsCubic`: every vertex has degree three.
* A **multiplicity vector** `m : G.Edge → ℕ` is a multiset of edges; `G.degOf m v` is its degree
  at `v` and `G.size m = ∑ m e` its number of edges.
* `G.Linked S u v`: `u` and `v` are joined by a path of edges satisfying `S`; `G.ConnectedBy S`:
  every two vertices of `G` are. `IsConnected` (`S` = all edges) and `IsBridgeless` (connected
  after deleting any one edge).
* A **tour** (`G.IsTour m`): every vertex has even degree in `m`, and the edges with `m e > 0`
  connect all vertices: a connected Eulerian multigraph on the vertices of `G` with edges copied
  from `G`. `G.tsp` is the least size of a tour. On a simple graph this is the length of a shortest
  closed walk visiting every vertex (Euler's theorem; proved in `Found/Graph/Euler.lean`), the
  `tsp` of `Model.lean`.
* `ofSimpleGraph G`: a simple graph on `Fin n` as a multigraph on `0, …, n - 1`, with one edge
  `(i, j)` for each adjacent pair `i < j`.
-/

@[expose] public section

namespace GraphicTSP

/-! ### Multigraphs -/

/-- A finite multigraph given as data: vertex numbers and edges (pairs of vertex numbers). -/
structure MGraph where
  verts : List ℕ
  edges : List (ℕ × ℕ)

namespace MGraph

variable (G : MGraph)

/-- The edges of `G`, indexed by their positions in `G.edges`. -/
abbrev Edge : Type := Fin G.edges.length

/-- The endpoints of an edge. -/
def ends (e : G.Edge) : ℕ × ℕ := G.edges.get e

/-- `e` is incident with `v`. -/
def Incident (e : G.Edge) (v : ℕ) : Prop := (G.ends e).1 = v ∨ (G.ends e).2 = v

instance (e : G.Edge) (v : ℕ) : Decidable (G.Incident e v) := by
  unfold Incident; infer_instance

/-- Well-formedness: no repeated vertex, and every edge joins two distinct vertices of `G` (no
loops; parallel edges are allowed). -/
def WF : Prop :=
  G.verts.Nodup ∧ ∀ p ∈ G.edges, p.1 ∈ G.verts ∧ p.2 ∈ G.verts ∧ p.1 ≠ p.2

/-- The number of vertices. -/
def card : ℕ := G.verts.length

/-- The degree of `v`: the number of edge ends at `v` (each edge of a loopless graph has at most
one end at `v`). -/
def deg (v : ℕ) : ℕ := (Finset.univ.filter fun e : G.Edge ↦ G.Incident e v).card

/-- Every vertex has degree three. -/
def IsCubic : Prop := ∀ v ∈ G.verts, G.deg v = 3

/-! ### Multiplicity vectors -/

/-- The degree of `v` in the multiset of edges `m`. -/
def degOf (m : G.Edge → ℕ) (v : ℕ) : ℕ :=
  ∑ e, if G.Incident e v then m e else 0

/-- The number of edges of the multiset `m`. -/
def size (m : G.Edge → ℕ) : ℕ := ∑ e, m e

/-! ### Connectivity -/

/-- `u` and `v` are joined by a path of edges satisfying `S` (the equivalence relation generated
by the edges in `S`). -/
def Linked (S : G.Edge → Prop) : ℕ → ℕ → Prop :=
  Relation.EqvGen fun u v ↦ ∃ e, S e ∧ G.ends e = (u, v)

/-- The edges satisfying `S` connect every two vertices of `G`. -/
def ConnectedBy (S : G.Edge → Prop) : Prop :=
  ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.Linked S u v

/-- `G` is connected. -/
def IsConnected : Prop := G.ConnectedBy fun _ ↦ True

/-- `G` is bridgeless: connected, and still connected after deleting any one edge. -/
def IsBridgeless : Prop := G.IsConnected ∧ ∀ f : G.Edge, G.ConnectedBy fun e ↦ e ≠ f

/-! ### Tours -/

/-- `m` is a **tour** of `G`: every vertex has even degree in `m`, and the edges used by `m`
connect all vertices. -/
def IsTour (m : G.Edge → ℕ) : Prop :=
  (∀ v ∈ G.verts, Even (G.degOf m v)) ∧ G.ConnectedBy fun e ↦ 0 < m e

/-- The least size of a tour of `G` (`0` if there is none). -/
noncomputable def tsp : ℕ := sInf {k | ∃ m : G.Edge → ℕ, G.IsTour m ∧ G.size m = k}

end MGraph

/-! ### Simple graphs as multigraphs -/

open Classical in
/-- A simple graph on `Fin n` as a multigraph on the vertices `0, …, n - 1`, with one edge
`(i, j)` for each adjacent pair `i < j`, in lexicographic order. -/
noncomputable def ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) : MGraph where
  verts := List.range n
  edges := (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ i < j ∧ G.Adj i j).map fun j : Fin n ↦ ((i : ℕ), (j : ℕ))

end GraphicTSP
