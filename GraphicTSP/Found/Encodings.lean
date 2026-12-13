module

public import GraphicTSP.Found.Graph.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

/-!
# Encodings of internal data, and edge sets read from lists

The bit-string encodings (`Background/Encoding.lean`) of the data that the algorithms pass around,
for cslib-frontier's `Turing.MultiTapeTM.ComputableInPolyTime`, and the reading of lists aligned
with the edges of a multigraph as edge sets and multiplicities.

* `encUnaryList` (lists of numbers in unary), `encBoolList`, `encMGraph` (multigraphs, vertex
  numbers in unary, through `MGraph.toPair`), `encWeighted` (a multigraph with a list of weights,
  in unary). Unary numbers are polynomial in the input size as long as they are vertex numbers,
  edge indices or counts.
* `G.edgeSet l`: a list of booleans aligned with `G.edges`, read as an edge set; `G.multOf m`: a
  list of numbers read as a multiplicity vector.
* `G.IsVJoin Q`: the edge set `Q` has odd degree at every vertex; `G.weight w Q`: its weight under
  the weights `w` (aligned with `G.edges`).
-/

@[expose] public section

namespace GraphicTSP

open Encoding

/-! ### Encodings of internal data -/

/-- Lists of numbers, each in unary. -/
def encUnaryList : List ℕ ↪ List Bool := encList encUnary

/-- Lists of booleans. -/
def encBoolList : List Bool ↪ List Bool := encList encBool

/-- The underlying pair of lists of a multigraph. -/
def MGraph.toPair (G : MGraph) : List ℕ × List (ℕ × ℕ) := (G.verts, G.edges)

theorem MGraph.toPair_injective : Function.Injective MGraph.toPair := by
  rintro ⟨v, e⟩ ⟨v', e'⟩ h
  simp only [MGraph.toPair, Prod.mk.injEq] at h
  rw [h.1, h.2]

/-- Multigraphs, with vertex numbers in unary. -/
def encMGraph : MGraph ↪ List Bool :=
  ⟨fun G ↦ encPair encUnaryList (encList (encPair encUnary encUnary)) G.toPair,
    fun _ _ h ↦ MGraph.toPair_injective
      ((encPair encUnaryList (encList (encPair encUnary encUnary))).injective h)⟩

/-- A multigraph with a list of edge weights. -/
def encWeighted : MGraph × List ℕ ↪ List Bool := encPair encMGraph encUnaryList

/-! ### Edge sets, joins and multiplicities read from lists -/

namespace MGraph

variable (G : MGraph)

/-- The list `l` (aligned with `G.edges`) read as an edge set. -/
def edgeSet (l : List Bool) : G.Edge → Prop := fun e ↦ l.getD e.val false = true

open Classical in
/-- The edge set `Q` has odd degree at every vertex: a `V(G)`-join. -/
def IsVJoin (Q : G.Edge → Prop) : Prop :=
  ∀ v ∈ G.verts, Odd (Finset.univ.filter fun e ↦ Q e ∧ G.Incident e v).card

open Classical in
/-- The weight of the edge set `Q` under the weights `w` (aligned with `G.edges`). -/
noncomputable def weight (w : List ℕ) (Q : G.Edge → Prop) : ℕ :=
  ∑ e ∈ Finset.univ.filter Q, w.getD e.val 0

/-- The list `m` (aligned with `G.edges`) read as a multiplicity vector. -/
def multOf (m : List ℕ) : G.Edge → ℕ := fun e ↦ m.getD e.val 0

end MGraph

end GraphicTSP
