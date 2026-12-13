# A (4/3 − ε)-approximation for graphic TSP

[![CI](https://github.com/epfl-thl2/graph-tsp-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/epfl-thl2/graph-tsp-lean/actions/workflows/ci.yml)

A result in theoretical computer science, with a paper and a Lean 4 formalization, by Rares-Darius
Buhai (EPFL), David Steurer (ETH Zurich) and Ola Svensson (EPFL). The proofs were found by AI
models, and the formalization and the paper were written by an AI model:

* In 2013, David Steurer and Ola Svensson studied graphic TSP on subcubic graphs. The known graphic
  instances on which the subtour elimination (Held–Karp) relaxation has integrality gap close to
  4/3 are subcubic, and in an unpublished note they showed that on these instances a sum-of-squares
  relaxation has integrality gap at most 4/3 − ε, for a constant ε > 0. This did not, however, give
  a (4/3 − ε)-approximation algorithm for subcubic graphs.
* In 2026, Rares-Darius Buhai prompted GPT-5.6 Sol (OpenAI) with this note as input, and it
  obtained a (4/3 − ε)-approximation for subcubic graphs. Rares-Darius Buhai then prompted
  GPT-6.3 Astra (OpenAI) with the subcubic result, and it extended the result to all connected
  graphs. The subcubic manuscript is not included here. The general one, from which the
  formalization started, is in [manuscript/](manuscript/)
  ([PDF](manuscript/graphic_tsp_strict.pdf)), unchanged.
* Claude Opus 5.5 (Anthropic) formalized the result in Lean, filling gaps and in places changing
  the arguments, and then wrote the paper as a prose account of the formal proof.
* Rares-Darius Buhai reviewed the formal statement in
  [GraphicTSP/Challenge.lean](GraphicTSP/Challenge.lean) and checked with `lake comparator` that
  the proof establishes it. The proofs themselves are checked by the Lean kernel.

The result is available under a permissive license.

## The result

Graphic TSP asks for a shortest closed walk that visits every vertex of a connected graph. A
deterministic polynomial-time algorithm finds, on every connected graph, a closed walk of length at
most `4/3 − ε` times the optimum, for an absolute constant `ε > 0`. The subtour elimination
(Held–Karp) relaxation, conjectured to have integrality gap `4/3`, has gap at least `4/3` already on
graphic instances, so no analysis relative to it gives a ratio below `4/3`. Before, ratios below
`4/3` were known only for restricted classes such as cubic graphs, and the best ratio on all graphs
was `89/64`, relative to the relaxation; the result compares with an optimal tour instead.

* The paper: [paper/main.pdf](paper/main.pdf) (LaTeX source in
  [paper/](paper/)).
* What is proved, how it differs from the paper, and a map of the proof:
  [GraphicTSP/README.md](GraphicTSP/README.md).

The main theorem is stated in [GraphicTSP/Challenge.lean](GraphicTSP/Challenge.lean) and proved in
[GraphicTSP/Solution.lean](GraphicTSP/Solution.lean), and `lake comparator` checks that the proof
proves exactly that statement (see [Checking the result](#checking-the-result)). The statement to
rely on is the one in `Challenge.lean`. It imports only Mathlib and CSLib, and it restates every
other definition the statement uses. The formal proofs may not be identical to the paper's;
[GraphicTSP/README.md](GraphicTSP/README.md) states the differences.

Algorithms and their running times are formalized on top of
[cslib-frontier](https://github.com/cslib-community/cslib-frontier), the complexity-theory library
of the [CSLib](https://www.cslib.io/) community. It defines machine models and classes such as P,
and its `polytime` tactic proves ordinary Lean functions polynomial-time on multi-tape Turing
machines. Mathlib is pinned at the commit that cslib-frontier uses.

We know of no earlier formalization of this result. The development builds only on Mathlib, CSLib
and cslib-frontier, and proves the classical tools it uses (Edmonds' weighted matching algorithm,
minimum joins, disjoint paths, Euler tours) itself rather than importing other formalizations.

## Layout

```
paper/                      the paper: LaTeX source and the compiled PDF
manuscript/                 GPT-6.3 Astra's manuscript, from which the formalization started
GraphicTSP/
  README.md                 what is proved, how it differs from the paper, a map of the files
  Challenge.lean            the main result, stated without proof, with every definition it uses
  Model.lean                the definitions the statement uses, for the proof
  Solution.lean             the same statement, proved
  ...                       the development
Background/                 binary encodings of inputs and outputs
comparator.json             which theorems lake comparator compares
formalization.yaml          metadata on the formalization (formalization.yaml v0.4)
```

Files use Lean's module system: each starts with `module`, imports with `public import`, and puts
declarations in a `public section`.

## Building

Install Lean with [elan](https://github.com/leanprover/elan); it reads the version from
`lean-toolchain`. Then:

```sh
git clone https://github.com/epfl-thl2/graph-tsp-lean.git
cd graph-tsp-lean
scripts/get-cache.sh  # download prebuilt Mathlib and cslib-frontier
lake build
```

## Checking the result

To check what is proved, read [GraphicTSP/Challenge.lean](GraphicTSP/Challenge.lean). Then run
`lake comparator`, which checks that `GraphicTSP/Solution.lean` proves exactly that statement, is
accepted by the kernel, and uses only the axioms listed in `comparator.json`.

`lake help comparator` lists the conditions for its guarantees. In short, run it on Linux with
[bubblewrap](https://github.com/containers/bubblewrap) installed, as a non-privileged user, in a
fresh clone (no `.lake` directory, so without running `scripts/get-cache.sh` or `lake build`
first):

```sh
git clone https://github.com/epfl-thl2/graph-tsp-lean.git
cd graph-tsp-lean
lake comparator --paranoid --config comparator.json
```

The solution is then built in a sandbox, which protects against malicious code in the project being
checked. `--paranoid` also has the proof checked by the independent checkers bundled with Lean
(`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`), besides Lean's own
kernel. This is much slower than the quick check below.

For a quick check, for example on macOS, where bubblewrap is not available, build as in
[Building](#building) and skip the sandbox:

```sh
lake comparator --inadvisably-no-sandbox --config comparator.json
```

This trusts the project's own build. CI runs this quick check on each push, reusing the outputs of
earlier runs.

## License

The Lean files are under Apache-2.0, see [LICENSE](LICENSE). The paper (`paper/`) and the
manuscript (`manuscript/`) are under Apache-2.0 as well, and also under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), at your choice.
