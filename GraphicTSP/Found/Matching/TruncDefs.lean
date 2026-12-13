module

public import GraphicTSP.Found.Encodings

/-!
# The truncation of a multigraph (definitions)

The **truncation** `trunc K` of a multigraph `K` replaces every vertex by a triangle on its ports:

* the ports of `K` are `2 i` and `2 i + 1`, the first and the second end of the edge `i`
  (`ports`); `portVertex K p` is the vertex of `K` at the port `p`, and `portsAt K v` the list of
  ports at `v`;
* the edges of `trunc K` are first the **port edges** `(2 i, 2 i + 1)`, one for each edge `i` of
  `K` and at the same position, then the **triangle edges**: for each vertex `v` of `K`, the
  triangle on the first three ports at `v` (`triangle`, `triangleEdges`).

For a well-formed cubic `K` this is the usual truncation, a cubic graph on `3 |V(K)|` vertices,
and its perfect matchings correspond to the `V(K)`-joins of `K` (`Found/Matching/Truncation.lean`).
Costs on `trunc K` (`truncCost K f`) are `f i` on the port edge of `i` and `0` on triangle edges.

The two inputs built for a matching algorithm `A` (`truncInput`, `bsssInput`) and the two
resulting algorithms (`joinVia A`, `bsssVia A`: read off the port edges of `A`'s output) are
defined here too; `Found/Matching/TruncPolyTime.lean` proves them polynomial-time.
-/

@[expose] public section

namespace GraphicTSP.Matching

variable (K : MGraph)

/-- The ports of `K`: `2 i` and `2 i + 1` are the first and the second end of the edge `i`. -/
def ports : List ℕ := (List.range K.edges.length).flatMap fun i ↦ [2 * i, 2 * i + 1]

/-- The vertex of `K` at the port `p`. -/
def portVertex (p : ℕ) : ℕ :=
  if p % 2 = 0 then (K.edges.getD (p / 2) (0, 0)).1 else (K.edges.getD (p / 2) (0, 0)).2

/-- The ports at the vertex `v`, in increasing order. -/
def portsAt (v : ℕ) : List ℕ := (ports K).filter fun p ↦ portVertex K p = v

/-- The triangle on the first three entries of a list. -/
def triangle (l : List ℕ) : List (ℕ × ℕ) :=
  [(l.getD 0 0, l.getD 1 0), (l.getD 0 0, l.getD 2 0), (l.getD 1 0, l.getD 2 0)]

/-- The port edges `(2 i, 2 i + 1)`, one for each edge `i` of `K`. -/
def portEdges : List (ℕ × ℕ) := (List.range K.edges.length).map fun i ↦ (2 * i, 2 * i + 1)

/-- The triangle edges: for each vertex of `K`, the triangle on its ports. -/
def triangleEdges : List (ℕ × ℕ) := K.verts.flatMap fun v ↦ triangle (portsAt K v)

/-- The **truncation** of `K`: the ports, joined by the port edges and the triangle edges. -/
def trunc : MGraph where
  verts := ports K
  edges := portEdges K ++ triangleEdges K

/-- Costs on the truncation: `f i` on the port edge of the edge `i`, `0` on the triangle edges
(aligned with `(trunc K).edges`). -/
def truncCost (f : ℕ → ℕ) : List ℕ :=
  (List.range K.edges.length).map f ++ List.replicate (3 * K.verts.length) 0

/-- The matching instance for a minimum `V(K)`-join: the truncation, with the weight of an edge on
its port edge. -/
def truncInput (x : MGraph × List ℕ) : MGraph × List ℕ :=
  (trunc x.1, truncCost x.1 fun i ↦ x.2.getD i 0)

/-- The matching instance for the Boyd–Sitters–van der Ster–Stougie step: the truncation, with
cost `c_i + C` on the port edge of `i`, where `C = ∑ c + 1` exceeds the total cost. -/
def bsssInput (x : MGraph × List ℕ) : MGraph × List ℕ :=
  (trunc x.1, truncCost x.1 fun i ↦ x.2.getD i 0 + (x.2.sum + 1))

/-- A `V(K)`-join from a matching algorithm `A`: the port edges of `A`'s matching of the
truncation. -/
def joinVia (A : MGraph × List ℕ → List Bool) (x : MGraph × List ℕ) : List Bool :=
  (A (truncInput x)).take x.1.edges.length

/-- A perfect matching of `K` with `3 c(M) ≤ c(E)` from a matching algorithm `A`: the port edges
of `A`'s matching of the truncation with the costs of `bsssInput`. -/
def bsssVia (A : MGraph × List ℕ → List Bool) (x : MGraph × List ℕ) : List Bool :=
  (A (bsssInput x)).take x.1.edges.length

end GraphicTSP.Matching
