# Graphic TSP below 4/3

In graphic TSP the input is a connected graph `G`, and the task is to find a shortest closed walk
that visits every vertex. Equivalently, the task is to find a smallest connected multigraph with
even degrees on the vertices of `G` whose edges are copies of edges of `G`. This result is a
deterministic polynomial-time algorithm that outputs, on every connected graph, such a walk of
length at most `(4/3 − ε) tsp(G)`, for an absolute constant `ε > 0`.

Christofides and Serdyukov gave a `3/2`-approximation for metric TSP. For graphic TSP, the ratio
was improved to `1.461` by Mömke and Svensson, to `13/9` by Mucha, to `7/5` by Sebő and Vygen,
and recently to `89/64` by Gupta, Sohrabi and Tunçel. All of these are relative to the subtour
elimination relaxation, whose integrality gap is conjectured to be `4/3` and is at least `4/3`
already on graphic instances. Ratios at or below `4/3` were known only for restricted classes,
for example 2-connected subcubic graphs (`4/3`) and 2-connected cubic graphs. This result
compares with an optimal tour rather than with the relaxation, so it does not bound the
integrality gap. The constant `ε` is not explicit and is extremely small.

The theorem is stated in [Challenge.lean](Challenge.lean) and proved in
[Solution.lean](Solution.lean) with only the standard axioms. `lake comparator` checks it (see
[Checking the result](../README.md#checking-the-result)). `Challenge.lean` imports only Mathlib
and CSLib: it restates the definitions of [Model.lean](Model.lean) and the encodings of
[Background/Encoding.lean](../Background/Encoding.lean), and `lake comparator` checks that these
copies are identical to the definitions the proof uses.
The paper [paper/main.pdf](../paper/main.pdf) (LaTeX source in [paper/](../paper/)) was written from
the formalization, in the style of a submission. It describes the algorithm that is verified and
gives the formal proofs in prose. Appendix A of the paper names the Lean declarations that prove
its statements.

## The statement

| Result | Lean name | Content |
| --- | --- | --- |
| Approximation | `approximation` | `∃ ε : ℝ, 0 < ε ∧ ∃ A : GraphInput → List ℕ, RunsInPolyTime encGraphInput encVertexList A ∧ ∀ n (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected → IsTourOutput G (A (graphInput G)) ∧ ((A (graphInput G)).length : ℝ) ≤ (4/3 − ε) * tsp G` |

* **Graphs** ([Model.lean](Model.lean)) are Mathlib's simple graphs on `Fin n`. They must be
  connected and have at least two vertices; a graph on one vertex has no tour in this
  formulation, as explained below.
* **Tours** are closed walks, given as the list of their vertices in order.
  * `IsTour` requires the list to be nonempty, to contain every vertex, and to have consecutive
    vertices adjacent, cyclically.
  * The length of a tour is the number of entries, which is the number of steps, and `tsp G` is
    the least length.
  * This equals the least number of edges of a connected Eulerian multigraph on the vertices of
    `G` with edges copied from `G`. [Found/Graph/Euler.lean](Found/Graph/Euler.lean) proves this.
* **The input** is `n` in binary together with the adjacency bits of `G`. The output is a list of
  vertex numbers (`IsTourOutput`), and it must be a valid tour on every input.
* **Polynomial time** (`RunsInPolyTime`): one multitape Turing machine (CSLib) computes `A`
  within `c (N + 2)^d` steps and cells on inputs of encoded length `N`. The proofs use
  cslib-frontier's `ComputableInPolyTime`, bridged in [PolyTime.lean](PolyTime.lean).

The module doc of [Challenge.lean](Challenge.lean) explains each choice.

## How the proof is implemented

The algorithm reads the graph and runs three layers: a reduction, a solver on reduced graphs,
and a transfer that turns the solver's output into a tour.

* **The solver on reduced graphs** computes four candidate multisets of edges, each allowed a few
  odd-degree vertices:
  1. a rounding of a cover of the graph by closed walks;
  2. a rounding of a cover by the cycles of a square-free 2-matching, repaired into a tour;
  3. that 2-matching itself, repaired;
  4. a tour through its six-cycles.

  It keeps the cheapest candidate that passes a runtime check (connected, with at most `η n` odd
  vertices), with a doubled spanning tree as a fallback.
* **The reduction** reduces general graphs to large two-connected graphs without small
  separators or cheap contractions, solving small graphs exactly.
* **The transfer** turns a solver whose solutions have few odd vertices into a tour algorithm.

The analysis splits into four cases by the gap `tsp − n` and by the structure of the 2-matching;
the algorithm itself makes no case distinction.

The proof has one folder per part. Each part states what it provides in its `Spec.lean`, as a
proposition. The final assembly derives the theorem from these propositions
(`approximation_of_specs` in [Main.lean](Main.lean)), and [Solution.lean](Solution.lean)
supplies the theorems that prove them. The folders, with the sections of the paper:

* [Found/](Found/) (§2): the foundations.
  * Multigraphs as lists (`MGraph`), tours, the price `|F| + 2 (components − 1)` of a multiset
    of edges, Euler walks (Hierholzer), and the input decoding.
  * Edmonds' weighted perfect matching algorithm with a dual certificate and weights in binary,
    and minimum joins with signed weights and fixed edges built on it.
  * The `2/3` theorem for bridgeless multigraphs, disjoint paths between a bounded number of
    terminals, rooted blocks, exact solvers for constant-size instances, bounded local search,
    and tools for polynomial-time certificates.
* [Reduce/](Reduce/) (§3): reduced graphs, the prices `ℓ` and `u`, contraction and splitting,
  the small-boundary lemma, and the reduction lemma.
* [Covers/](Covers/) (§4): covers by closed walks and their units, weighted triangle-free and
  square-free 2-matchings by local search, the walk cover, the cycle cover, and the price of a
  2-matching.
* [Block/](Block/) (§5): parity networks (rules with XOR and threshold clauses, parity
  optimization, gluing, the circle network), results and groups, the tree of blocks of the
  quotient, and the rounding of one block along ears.
* [Ring/](Ring/) (§6): closing a cycle with the groups attached to it. This covers simplifying
  the groups, the cases of at least three and at most two used sites, the far row, the port
  test, and the ring outcome.
* [Mass/](Mass/) (§§7–8): the rounding theorem.
  * The pass over the blocks and the unit menu, with tree credit, shares and marks, and the
    accounting by effective budgets.
  * Split walks for repeated vertices and the doubled pendant edge.
  * Small pieces and small subtrees, with exact solvers and exact tables (the `SmallCfg`
    files).
* [Parity/](Parity/) (§9): the decomposition into parts, the completion of a core multiset, the
  repair theorem and the transfer theorem.
* [Six/](Six/) (§10): the path lemma by random walks, the partition corollary, and the tour
  through six-cycles.
* [Main/](Main/) and [Main.lean](Main.lean) (§11): the constants, the reduced solver, the
  case analysis and the final algorithm.

Every function of the algorithm has a proof of polynomial time on every input. Where needed, the
algorithm contains safeguards that make this provable without the analysis, such as size clamps,
multiplicities normalized to `{0, 1, 2}`, and runtime checks with fallbacks. The paper mentions
them in its running-time paragraphs.

## Differences from the paper

* **Statements**: none. The main theorem of the paper is `approximation`. The paper's sections
  state the contracts of the parts (the `Spec.lean` propositions) and prove them, following the
  Lean proofs, with the same constants.
* **Proofs**: the paper gives routine verifications and formal bookkeeping in brief, for example
  encodings, names of auxiliary edges, and polynomial bounds on sizes. It cites standard results
  that the formalization proves, such as Edmonds' algorithm, Menger's theorem and Euler tours.
