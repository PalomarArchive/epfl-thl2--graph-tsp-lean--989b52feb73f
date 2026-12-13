module

public import Background.Encoding
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic

/-!
# Graphic TSP: definitions

The definitions that the main result is stated in, for the proof (`GraphicTSP/Solution.lean`).
`GraphicTSP/Challenge.lean` restates them, so that it is self-contained, and `lake comparator`
checks that its copies are identical to these. Do not change their code without changing the
copies. All names are in the namespace `GraphicTSP`.

* **Graphs** are simple graphs on `Fin n` (Mathlib's `SimpleGraph`: no loops, no parallel edges).
  Connectivity is Mathlib's `SimpleGraph.Connected`.
* **Tours.** A list `l = [v₀, …, v_{k-1}]` of vertices is a *tour* of `G` (`IsTour`) if it visits
  every vertex and consecutive entries, cyclically (`v_{k-1}` to `v₀` included), are adjacent: it
  is the closed walk `v₀ v₁ ⋯ v_{k-1} v₀`, of length `k`, which visits every vertex. Vertices and
  edges may repeat. `tsp G` is the least length of a tour (`0` if there is none, which does not
  happen for connected graphs on at least two vertices). This is graphic TSP: equivalently, the
  least number of edges of a connected Eulerian multigraph on the vertices of `G` whose edges are
  copies of edges of `G`.
* **Encodings.** The input for `G` is the pair of `n` and the adjacency bits of `G`, one bit for
  each pair `i < j` (`graphInput`); an output is a list of vertex numbers. Both are encoded as bit
  strings with `Background/Encoding.lean`. `IsTourOutput G out`: every entry of `out` is a vertex
  of `G` (a number `< n`), and as a list of vertices `out` is a tour of `G`.
* **Polynomial time** (`RunsInPolyTime`): a binary multitape Turing machine (CSLib's
  `MultiTapeTM`) with finitely many states computes the function from the encoded input within
  `c (N + 2)^d` steps and work-tape cells on inputs of encoded length `N`, for constants `c, d`.
-/

@[expose] public section

namespace GraphicTSP

open Encoding

/-! ### Tours -/

/-- The list `l = [v₀, …, v_{k-1}]` is a **tour** of `G`: it is nonempty, it visits every vertex,
and consecutive entries are adjacent, cyclically (the list `v₀, …, v_{k-1}, v₀` is a chain of
adjacent vertices). It describes the closed walk `v₀ v₁ ⋯ v_{k-1} v₀` of length `k`. -/
def IsTour {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  l ≠ [] ∧ (∀ v : Fin n, v ∈ l) ∧ (l ++ l.take 1).IsChain G.Adj

/-- `tsp G`: the least length of a tour of `G`, the **graphic TSP** value. It is `0` if `G` has
no tour. -/
noncomputable def tsp {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ l : List (Fin n), IsTour G l ∧ l.length = k}

/-! ### Inputs and outputs -/

/-- A graph input `(n, a)`: the number of vertices and the adjacency bits of a graph. -/
abbrev GraphInput := ℕ × List Bool

def encGraphInput : GraphInput ↪ List Bool := encPair encNat encBits

/-- A list of vertex numbers. -/
def encVertexList : List ℕ ↪ List Bool := encList encNat

open Classical in
/-- The adjacency bits of a graph on `Fin n`: one bit for each pair `i < j`, in lexicographic
order, saying whether `i` and `j` are adjacent. -/
noncomputable def adjBits {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ i < j).map fun j ↦ decide (G.Adj i j)

/-- The input for a graph `G` on `Fin n`. -/
noncomputable def graphInput {n : ℕ} (G : SimpleGraph (Fin n)) : GraphInput :=
  (n, adjBits G)

/-- The output `out`, a list of numbers, is a tour of `G`: every entry is a vertex of `G` (less
than `n`), and the list of these vertices is a tour. Its length is `out.length`. -/
def IsTourOutput {n : ℕ} (G : SimpleGraph (Fin n)) (out : List ℕ) : Prop :=
  ∃ l : List (Fin n), l.map Fin.val = out ∧ IsTour G l

/-! ### Polynomial time -/

/-- `A` runs in **polynomial time**: for constants `c` and `d`, a binary multitape Turing machine
with finitely many states computes `A x` from the encoded input `x` within `c (N + 2)^d` steps and
work-tape cells, where `N` is the length of the encoded input. Inputs are encoded by `encIn` and
outputs by `encOut`. -/
def RunsInPolyTime {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (A : α → β) : Prop :=
  ∃ c d : ℕ, Turing.MultiTapeTM.ComputableInTimeAndSpace A encIn encOut
    (fun x ↦ c * ((encIn x).length + 2) ^ d) (fun x ↦ c * ((encIn x).length + 2) ^ d)

end GraphicTSP
