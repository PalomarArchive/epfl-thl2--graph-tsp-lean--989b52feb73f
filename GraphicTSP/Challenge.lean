module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Rat.Defs

/-!
# Main result: statement

A deterministic polynomial-time `(4/3 - ε)`-approximation algorithm for graphic TSP, for some
constant `ε > 0` (`GraphicTSP.approximation`). It is stated here with `sorry` and proved in
`GraphicTSP/Solution.lean`, and `lake comparator` checks that the proof proves exactly this
statement (see `comparator.json`).

This file is self-contained: it imports only Mathlib and CSLib, and it states every other
definition that the theorem uses. These definitions are copies, with the same names and the same
code, of those the proof uses: `GraphicTSP/Model.lean` (graphs, tours, `tsp`, inputs and outputs,
polynomial time) and the encodings of `Background/Encoding.lean`. `lake comparator` requires each
copy to be identical to the declaration of the proof, so this file, Mathlib and CSLib (its
multitape Turing machines) are all a reader has to check.

## The statement

There are a constant `ε > 0` and an algorithm `A`, computed by a Turing machine in polynomial
time, such that for every connected simple graph `G` on `Fin n` with at least two vertices, the
output of `A` on the input of `G` is a tour of `G` (a closed walk that visits every vertex) of
length at most `(4/3 - ε) tsp G`, where `tsp G` is the least length of such a walk.

## Remarks on the formulation

* **Tours are closed walks**, given as the list of their vertices in order (`IsTour`); the length
  is the number of entries, which is the number of steps of the walk. The shortest closed walk
  visiting every vertex has the same length as the smallest connected Eulerian multigraph on the
  vertices of `G` with edges taken from `G`; either is the usual definition of graphic TSP.
* **Every connected graph is covered**, with no condition on degrees or connectivity beyond being
  connected; the algorithm may treat small graphs separately. A disconnected graph has no tour. A
  graph on one vertex is excluded: its only closed walk has length `0`, and a list of vertices
  cannot describe it (`[v]` would be a step from `v` to itself). Simple means Mathlib's
  `SimpleGraph`.
* **Deterministic polynomial time**: one Turing machine, with a running time `c (N + 2)^d` in the
  encoded input length `N`, which for a graph on `n` vertices is `n (n - 1) / 2 + O(log n)`; so the
  time is `n^O(d)`. The input is the adjacency bits of `G`; the output is a list of vertex
  numbers, and the guarantee requires it to be a valid tour on every input, not only to be short.
* **The ratio** is `4/3 - ε` for one fixed `ε > 0`, the same for all graphs; its value is not
  part of the statement. (The proof gives an extremely small `ε`, and a polynomial running time
  whose degree is an extremely large constant.)
-/

/-! ### Encodings as bit strings (copied from `Background/Encoding.lean`) -/

@[expose] public section

namespace Encoding

/-- A self-delimiting copy of a bit string: each bit `b` becomes `true, b`, then `false` ends the
frame. -/
def frame (w : List Bool) : List Bool := w.flatMap (fun b ↦ [true, b]) ++ [false]

/-- The bits of a frame at the start of a string. -/
def unframe : List Bool → List Bool
  | true :: b :: v => b :: unframe v
  | _ => []

/-- What follows a frame at the start of a string. -/
def dropFrame : List Bool → List Bool
  | true :: _ :: v => dropFrame v
  | false :: v => v
  | _ => []

-- Proved by unfolding: `simp [unframe]` would create private auxiliary declarations, whose names
-- contain this module's name, so that a copy of this file's declarations in another module (as in
-- a self-contained Challenge, checked by `lake comparator`) could not be identical to them.
theorem unframe_frame_append (w u : List Bool) : unframe (frame w ++ u) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (b :: ·) ih

theorem dropFrame_frame_append (w u : List Bool) : dropFrame (frame w ++ u) = u := by
  induction w <;> simp_all [frame, dropFrame]

theorem frame_append_inj {w w' u u' : List Bool} (h : frame w ++ u = frame w' ++ u') :
    w = w' ∧ u = u' :=
  ⟨by simpa [unframe_frame_append] using congrArg unframe h,
    by simpa [dropFrame_frame_append] using congrArg dropFrame h⟩

/-- A pair: the first component framed, followed by the second. -/
def encPair {α β : Type} (a : α ↪ List Bool) (b : β ↪ List Bool) : α × β ↪ List Bool :=
  ⟨fun p ↦ frame (a p.1) ++ b p.2, fun _ _ h ↦
    Prod.ext (a.injective (frame_append_inj h).1) (b.injective (frame_append_inj h).2)⟩

/-- A list: its elements, each framed, one after the other. -/
def encList {α : Type} (enc : α ↪ List Bool) : List α ↪ List Bool :=
  ⟨fun l ↦ l.flatMap (frame ∘ enc), fun l l' h ↦ by
    induction l generalizing l' with
    | nil => cases l' <;> simp_all [frame]
    | cons a l ih =>
      cases l' with
      | nil => simp [frame] at h
      | cons a' l' =>
        simp only [List.flatMap_cons, Function.comp_apply] at h
        rw [enc.injective (frame_append_inj h).1, ih _ (frame_append_inj h).2]⟩

/-- A natural number in binary, least significant bit first. -/
def encNat : ℕ ↪ List Bool :=
  ⟨Nat.bits, fun m n h ↦ Nat.eq_of_testBit_eq fun i ↦ by simp [Nat.testBit_eq_inth, h]⟩

/-- A bit string, as itself. -/
def encBits : List Bool ↪ List Bool := Function.Embedding.refl _

end Encoding

end

/-! ### Tours, inputs and outputs, polynomial time (copied from `GraphicTSP/Model.lean`) -/

@[expose] public section

namespace GraphicTSP

open Encoding

/-! #### Tours -/

/-- The list `l = [v₀, …, v_{k-1}]` is a **tour** of `G`: it is nonempty, it visits every vertex,
and consecutive entries are adjacent, cyclically (the list `v₀, …, v_{k-1}, v₀` is a chain of
adjacent vertices). It describes the closed walk `v₀ v₁ ⋯ v_{k-1} v₀` of length `k`. -/
def IsTour {n : ℕ} (G : SimpleGraph (Fin n)) (l : List (Fin n)) : Prop :=
  l ≠ [] ∧ (∀ v : Fin n, v ∈ l) ∧ (l ++ l.take 1).IsChain G.Adj

/-- `tsp G`: the least length of a tour of `G`, the **graphic TSP** value. It is `0` if `G` has
no tour. -/
noncomputable def tsp {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k | ∃ l : List (Fin n), IsTour G l ∧ l.length = k}

/-! #### Inputs and outputs -/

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

/-! #### Polynomial time -/

/-- `A` runs in **polynomial time**: for constants `c` and `d`, a binary multitape Turing machine
with finitely many states computes `A x` from the encoded input `x` within `c (N + 2)^d` steps and
work-tape cells, where `N` is the length of the encoded input. Inputs are encoded by `encIn` and
outputs by `encOut`. -/
def RunsInPolyTime {α β : Type} (encIn : α ↪ List Bool) (encOut : β ↪ List Bool)
    (A : α → β) : Prop :=
  ∃ c d : ℕ, Turing.MultiTapeTM.ComputableInTimeAndSpace A encIn encOut
    (fun x ↦ c * ((encIn x).length + 2) ^ d) (fun x ↦ c * ((encIn x).length + 2) ^ d)

end GraphicTSP

end

/-! ### The main result -/

public section

namespace GraphicTSP

/-- **Graphic TSP below `4/3`**: for some constant `ε > 0`, a deterministic polynomial-time
algorithm that, on every connected simple graph `G` with at least two vertices, outputs a tour of
`G` of length at most `(4/3 - ε) tsp G`. -/
theorem approximation :
    ∃ ε : ℝ, 0 < ε ∧ ∃ A : GraphInput → List ℕ, RunsInPolyTime encGraphInput encVertexList A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
        IsTourOutput G (A (graphInput G)) ∧
          ((A (graphInput G)).length : ℝ) ≤ (4 / 3 - ε) * tsp G :=
  sorry

end GraphicTSP

end
