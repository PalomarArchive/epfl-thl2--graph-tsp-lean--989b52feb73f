module

public import GraphicTSP.Six.Spec
public import GraphicTSP.Parity.Spec
public import CslibFrontier.Foundations.Data.List.ListsUpTo

/-!
# The algorithm of Theorem 10.1 (graphs almost covered by six-cycles, §10.7)

A plain list program, with explicit fuel everywhere, certified as a polynomial-time function in
`Six/Alg.lean`. The input is a graph `G` and a list `cyc` of vertex lists, meant to be
vertex-disjoint six-cycles of `G` (`IsSixFamily`).

**Walks as replacements.** Every multiset of edges built here is the edge multiset of a list of
*walks* (vertex lists, consecutive entries adjacent). A walk with `k` entries has `k − 1` steps; it
is connected, and only its two ends can be odd. So the price of the multiset of a list `ws` of walks
through every vertex is at most its charge `chi ws = ∑ (|w| + 1)`, and its odd vertices are at most
two per open walk (Lemma 10.16, `Six/Prize/Walks.lean`). The witnesses of the analysis are lists of
walks too.

* Edge lists: `adjB` (adjacency test), `edgeIdx` (index of an edge joining two vertices),
  `stepIdx` (the edge indices of the steps of a walk), and the **converter** `solOfIdx` from a list
  of edge indices to a solution (multiplicities aligned with `G.edges`); `walksSol G ws` is the
  solution of the steps of all walks of `ws`. `solSize` computes `G.size (G.mult m)`.
* The family: `validate` (the family itself if `isSixFamilyB` accepts it, else `[]`), `cycAt`.
* The graph `Γ` on cycle indices and its labels: `repPair i j` (the least pair of positions `(a, b)`
  with `cyc[i][a]` adjacent to `cyc[j][b]`, computed for `i < j` and swapped for `i > j`, so that
  both ends read the same representative edge), `adjCyc`, `labIdx`, `lab` (a label in `ZMod 6`), and
  `gtCount`, the computable count of good turns.
* Port walks: `portWalk k` goes from port `0` to port `k` of a six-cycle through all six positions
  in `6, 5, 6, 7, 6, 5` steps; `piece c a b` is its rotation from port `a` to port `b` of the cycle
  `c`. `pathWalk p` joins the pieces of the cycles of a `Γ`-path `p` by the representative edges
  (the end cycles are entered or left by a Hamilton path).
* First greedy (`greedyPaths`): at most `N + 1` rounds; each takes the first list of at most
  `L + 1` alive indices that is a `Γ`-path with at least `G₀` good turns and removes it.
  `manyWalks`: the path walks, the closed walks of the other cycles, the vertices outside.
* Second greedy (`greedyRepl`): at most `N + 1` rounds; each takes the first candidate `(S, ws)`
  (from `candidates`: `S` a list of at most `K` indices, `ws` at most `K` walks of at most `6K`
  vertices of the cycles of `S`) accepted by `candOK`: `S` nonempty without repetition, the walks
  nonempty chains covering the cycles of `S`, at most `u |S|` walks (`u = uNum / uDen`), and
  `|S| + chi ws ≤ 8 · (new cycles of S)`. It runs to exhaustion (Lemma 10.18(c)). `fewWalks`: the
  accepted walks, the closed walks of the uncovered cycles, the vertices outside.
* `sixAlg prm R₀ R₁`: the shorter of `R₁ (G, manyWalks)` and `R₀ (G, fewWalks)` (no case
  split).
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

/-- The parameters of the algorithm: paths of at most `L + 1` cycles with at least `G₀` good
turns; parts of at most `K` cycles; at most `uNum / uDen` walks per cycle of a replacement. -/
structure SixParams where
  L : ℕ
  K : ℕ
  G₀ : ℕ
  uNum : ℕ
  uDen : ℕ

/-! ### Edges and solutions -/

section Edges

variable (G : MGraph)

/-- The vertices `x` and `y` are joined by an edge (computable `G.Adj`). -/
def adjB (x y : ℕ) : Bool := G.edges.contains (x, y) || G.edges.contains (y, x)

/-- The consecutive entries of `w` are adjacent (computable `IsChain G.Adj`). -/
def chainB (w : List ℕ) : Bool := (w.zip w.tail).all fun p ↦ adjB G p.1 p.2

/-- The index of the first edge joining `x` and `y` (`G.edges.length` if there is none). -/
def edgeIdx (x y : ℕ) : ℕ := G.edges.findIdx fun p ↦ p == (x, y) || p == (y, x)

/-- The edge indices of the steps of the walk `w`. -/
def stepIdx (w : List ℕ) : List ℕ := (w.zip w.tail).map fun p ↦ edgeIdx G p.1 p.2

/-- **The converter**: a list of edge indices as a solution (multiplicities aligned with
`G.edges`). -/
def solOfIdx (is : List ℕ) : List ℕ := (List.range G.edges.length).map fun i ↦ is.count i

/-- The solution formed by the steps of all walks of `ws`. -/
def walksSol (ws : List (List ℕ)) : List ℕ := solOfIdx G (ws.flatMap (stepIdx G))

/-- The size of the solution `m` (`= G.size (G.mult m)`). -/
def solSize (m : List ℕ) : ℕ := ((List.range G.edges.length).map fun i ↦ m.getD i 0).sum

end Edges

/-! ### The family of six-cycles -/

section Family

variable (G : MGraph) (cyc : List (List ℕ))

/-- Computable test of `IsSixFamily G cyc`. -/
def isSixFamilyB : Bool :=
  cyc.all (fun c ↦ c.length == 6 && chainB G (c ++ c.take 1)) && decide cyc.flatten.Nodup &&
    cyc.flatten.all fun v ↦ G.verts.contains v

/-- The family if it is valid, the empty family otherwise. -/
def validate : List (List ℕ) := if isSixFamilyB G cyc then cyc else []

/-- The `i`-th cycle (`[]` out of range). -/
def cycAt (i : ℕ) : List ℕ := cyc.getD i []

/-- The vertices of the cycles with indices in `S`. -/
def cycVerts (S : List ℕ) : List ℕ := S.flatMap (cycAt cyc)

/-- The vertices of `G` on no cycle of the family. -/
def outside : List ℕ := G.verts.filter fun v ↦ !cyc.flatten.contains v

/-- The closed walk around a cycle. -/
def closedCyc (c : List ℕ) : List ℕ := c ++ c.take 1

/-- The pairs of positions `(a, b)` of two six-cycles, in lexicographic order. -/
def pairs6 : List (ℕ × ℕ) := (List.range 6).flatMap fun a ↦ (List.range 6).map fun b ↦ (a, b)

/-- The least pair of positions `(a, b)` with `c[a]` adjacent to `d[b]`. -/
def firstAdj (c d : List ℕ) : Option (ℕ × ℕ) :=
  pairs6.find? fun ab ↦ adjB G (c.getD ab.1 0) (d.getD ab.2 0)

/-- The representative edge between the cycles `i` and `j`, as a pair of positions on them
(computed for `i < j` and swapped for `i > j`, so that both ends read the same edge). -/
def repPair (i j : ℕ) : Option (ℕ × ℕ) :=
  if i < j then firstAdj G (cycAt cyc i) (cycAt cyc j)
  else if j < i then (firstAdj G (cycAt cyc j) (cycAt cyc i)).map Prod.swap
  else none

/-- The cycles `i` and `j` are adjacent in `Γ`. -/
def adjCyc (i j : ℕ) : Bool := (repPair G cyc i j).isSome

/-- The label at the cycle `i` of the representative edge to the cycle `j`: its position on `i`. -/
def labIdx (i j : ℕ) : ℕ := ((repPair G cyc i j).getD (0, 0)).1

/-- The labels as elements of `ZMod 6`. -/
def lab (i j : ℕ) : ZMod 6 := (labIdx G cyc i j : ZMod 6)

/-- The turn with entry label `a` and exit label `b` is good: they do not differ by three. -/
def goodB (a b : ℕ) : Bool := (a + 6 - b) % 6 != 3

/-- The number of good turns of the list of cycle indices `p` (computable `goodTurns`). -/
def gtCount (p : List ℕ) : ℕ :=
  ((List.range p.length).filter fun i ↦ 0 < i && i + 1 < p.length &&
    goodB (labIdx G cyc (p.getD i 0) (p.getD (i - 1) 0))
      (labIdx G cyc (p.getD i 0) (p.getD (i + 1) 0))).length

end Family

/-! ### Port walks and path walks -/

/-- **Port walks**: from position `0` to position `k` of a six-cycle, through all six positions,
consecutive entries adjacent on the cycle; `6, 5, 6, 7, 6, 5` steps for `k = 0, …, 5`. -/
def portWalk : ℕ → List ℕ
  | 0 => [0, 1, 2, 3, 4, 5, 0]
  | 1 => [0, 5, 4, 3, 2, 1]
  | 2 => [0, 1, 0, 5, 4, 3, 2]
  | 3 => [0, 1, 2, 1, 0, 5, 4, 3]
  | 4 => [0, 5, 0, 1, 2, 3, 4]
  | _ => [0, 1, 2, 3, 4, 5]

/-- The port walk of the cycle `c` from position `a` to position `b`. -/
def piece (c : List ℕ) (a b : ℕ) : List ℕ :=
  (portWalk ((b + 6 - a) % 6)).map fun i ↦ c.getD ((a + i) % 6) 0

section Path

variable (G : MGraph) (cyc : List (List ℕ))

/-- The entry port of the `k`-th cycle of the path `p` (the first cycle is entered next to its
exit port, so that its piece is a Hamilton path). -/
def entryPort (p : List ℕ) (k : ℕ) : ℕ :=
  if k = 0 then (labIdx G cyc (p.getD 0 0) (p.getD 1 0) + 5) % 6
  else labIdx G cyc (p.getD k 0) (p.getD (k - 1) 0)

/-- The exit port of the `k`-th cycle of the path `p` (the last cycle is left next to its entry
port). -/
def exitPort (p : List ℕ) (k : ℕ) : ℕ :=
  if k + 1 < p.length then labIdx G cyc (p.getD k 0) (p.getD (k + 1) 0)
  else (entryPort G cyc p k + 1) % 6

/-- The pieces of the cycles of the path `p`. -/
def pieces (p : List ℕ) : List (List ℕ) :=
  (List.range p.length).map fun k ↦
    piece (cycAt cyc (p.getD k 0)) (entryPort G cyc p k) (exitPort G cyc p k)

/-- **The walk of a path of cycles**: its pieces, joined by the representative edges. -/
def pathWalk (p : List ℕ) : List ℕ := (pieces G cyc p).flatten

end Path

/-! ### The greedy searches -/

/-- A loop with explicit fuel: while `find` finds something, update the state with it. -/
def loop {σ α : Type} (find : σ → Option α) (upd : σ → α → σ) : ℕ → σ → σ
  | 0, s => s
  | f + 1, s =>
    match find s with
    | none => s
    | some a => loop find upd f (upd s a)

section Greedy

variable (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams)

/-- The list `p` of cycle indices is a nonempty `Γ`-path without repetition and with at least
`G₀` good turns. -/
def pathOK (p : List ℕ) : Bool :=
  !p.isEmpty && decide p.Nodup && (p.zip p.tail).all (fun q ↦ adjCyc G cyc q.1 q.2) &&
    decide (prm.G₀ ≤ gtCount G cyc p)

/-- The first good path of at most `L + 1` cycles among the alive indices. -/
def findPath (alive : List ℕ) : Option (List ℕ) :=
  (alive.listsUpTo (prm.L + 1)).find? (pathOK G cyc prm)

/-- Remove a path from the alive indices and record it. -/
def pathUpd (st : List ℕ × List (List ℕ)) (p : List ℕ) : List ℕ × List (List ℕ) :=
  (st.1.filter fun i ↦ !p.contains i, st.2 ++ [p])

/-- **The first greedy**: the alive indices and the selected paths. -/
def greedyPaths : List ℕ × List (List ℕ) :=
  loop (fun st ↦ findPath G cyc prm st.1) pathUpd (cyc.length + 1) (List.range cyc.length, [])

/-- The walks of the first candidate: the path walks, the closed walks of the alive cycles and
the vertices outside the cycles. -/
def manyWalks : List (List ℕ) :=
  (greedyPaths G cyc prm).2.map (pathWalk G cyc) ++
    (greedyPaths G cyc prm).1.map (fun i ↦ closedCyc (cycAt cyc i)) ++
      (outside G cyc).map fun v ↦ [v]

/-- The charge of a list of walks: `∑ (|w| + 1)` (steps plus two per walk). -/
def chi (ws : List (List ℕ)) : ℕ := (ws.map fun w ↦ w.length + 1).sum

/-- The number of entries of `S` not in `cov`. -/
def newCount (cov S : List ℕ) : ℕ := (S.filter fun i ↦ !cov.contains i).length

/-- The candidate replacements `(S, ws)`. -/
def candidates : List (List ℕ × List (List ℕ)) :=
  ((List.range cyc.length).listsUpTo prm.K).flatMap fun S ↦
    (((cycVerts cyc S).listsUpTo (6 * prm.K)).listsUpTo prm.K).map fun ws ↦ (S, ws)

/-- The candidate `c = (S, ws)` is allowed when the cycles in `cov` are already covered. -/
def candOK (cov : List ℕ) (c : List ℕ × List (List ℕ)) : Bool :=
  !c.1.isEmpty && decide c.1.Nodup && c.2.all (fun w ↦ !w.isEmpty && chainB G w) &&
    (cycVerts cyc c.1).all (fun v ↦ c.2.any fun w ↦ w.contains v) &&
    decide (c.2.length * prm.uDen ≤ prm.uNum * c.1.length) &&
    decide (c.1.length + chi c.2 ≤ 8 * newCount cov c.1)

/-- Accept a candidate: cover its cycles and record it. -/
def replUpd (st : List ℕ × List (List ℕ × List (List ℕ))) (c : List ℕ × List (List ℕ)) :
    List ℕ × List (List ℕ × List (List ℕ)) :=
  (st.1 ++ c.1.filter (fun i ↦ !st.1.contains i), st.2 ++ [c])

/-- **The second greedy**: the covered indices and the accepted replacements. -/
def greedyRepl : List ℕ × List (List ℕ × List (List ℕ)) :=
  loop (fun st ↦ (candidates cyc prm).find? (candOK G cyc prm st.1)) replUpd (cyc.length + 1)
    ([], [])

/-- The walks of the second candidate: the accepted walks, the closed walks of the uncovered
cycles and the vertices outside the cycles. -/
def fewWalks : List (List ℕ) :=
  (greedyRepl G cyc prm).2.flatMap (·.2) ++
    ((List.range cyc.length).filter fun i ↦ !(greedyRepl G cyc prm).1.contains i).map
      (fun i ↦ closedCyc (cycAt cyc i)) ++
    (outside G cyc).map fun v ↦ [v]

end Greedy

/-- **The algorithm of Theorem 10.1**: validate the family, then return the shorter of the repaired
walks of the two greedy searches (`R₁` for the paths, `R₀` for the replacements). -/
def sixAlg (prm : SixParams) (R₀ R₁ : MGraph × List ℕ → List ℕ) (x : MGraph × List (List ℕ)) :
    List ℕ :=
  let a := R₁ (x.1, walksSol x.1 (manyWalks x.1 (validate x.1 x.2) prm))
  let b := R₀ (x.1, walksSol x.1 (fewWalks x.1 (validate x.1 x.2) prm))
  if solSize x.1 a ≤ solSize x.1 b then a else b

end SixPrize

end GraphicTSP
