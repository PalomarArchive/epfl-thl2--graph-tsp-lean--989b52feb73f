module

public import GraphicTSP.Model
public import GraphicTSP.Solution

/-!
# Graphic TSP below 4/3

Formalization of a deterministic polynomial-time `(4/3 - ε)`-approximation algorithm for graphic
TSP on connected graphs, for some constant `ε > 0`.

* `GraphicTSP/Challenge.lean`: the main result, stated without proof: `approximation`. This file
  and what it imports are all a reader needs to check.
* `GraphicTSP/Model.lean`: the definitions it is stated in.
* `GraphicTSP/Solution.lean`: the statement, proved with the standard axioms only.
* `GraphicTSP/comparator.json`: tells `lake comparator` which theorems to compare.

The development (numbers refer to the paper, `paper/main.pdf`; see also
`GraphicTSP/README.md`). Each folder states what it provides in its `Spec.lean`, as a
proposition; `Main.lean` derives the main theorem from these propositions, and `Solution.lean`
supplies their proofs.

* `Found/` (§2): the shared foundations: multigraphs, tours and prices, Euler tours, input
  decoding, Edmonds' weighted perfect matching (Theorem 2.9), minimum joins (Theorem 2.10), the
  2/3 theorem (Theorem 2.13), disjoint paths (Theorem 2.18), rooted blocks, breadth-first search,
  exact solvers, local search, and tools for polynomial time; `FoundSpec`.
* `Reduce/` (§3): the reduction lemma (Lemma 3.5, `ReduceSpec`): a solver with the box guarantee
  on reduced graphs gives one on every simple connected graph.
* `Covers/` (§4): the walk cover (Proposition 4.13), the square-free 2-matching
  (Proposition 4.20) and the cycle cover (Lemma 4.21); `CoversSpec`.
* `Block/` (§5): parity networks, the tree of blocks (Lemma 5.10) and the rounding of one block
  (Lemma 5.12); `BlockSpec`.
* `Ring/` (§6): closing a circle with its attached groups: the port test (Lemma 6.16) and the
  ring outcome (Theorem 6.17); `RingSpec`.
* `Mass/` (§§7–8): the rounding of a cover (Theorem 7.1, `MassSpec`), with the savings on
  repeated visits and in small pieces of §8.
* `Parity/` (§9): the transfer theorem (Theorem 9.1) and the repair theorem (Theorem 9.2);
  `ParitySpec`.
* `Six/` (§10): a short tour of a graph almost covered by disjoint six-cycles (Theorem 10.1,
  `SixSpec`).
* `Main/` and `Main.lean` (§11): the constants, the reduced solver (Proposition 11.6), and the
  main theorem from the propositions of the parts (Theorem 11.1, `approximation_of_specs`).
-/
