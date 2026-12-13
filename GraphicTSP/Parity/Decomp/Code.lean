module

public import GraphicTSP.Parity.Spec
public import GraphicTSP.Found.ListGraph.Reach
public import Mathlib.Data.Rat.Floor

/-!
# The decomposition algorithm (§9.1)

The whole decomposition `decomp q : MGraph → PDec` of Lemma 9.4, as plain list code on the
original vertex names: every loop has explicit fuel, every choice is a first minimizer or a first
match in a list, nothing is noncomputable. The proofs live in `Trees.lean` (distances, tree paths,
`span`, segments, runs), `Shorten.lean` (the shortening and the packing of `Z`), `Rounds.lean`
(the rounds and `rounds_spec`), and the continuation files `Forest`, `Blocks`, `Parts`, `Valid`.

## The constants (Lemma 9.4)

`K = ⌈100/q⌉`, `D₀ = ⌈1000 K/q⌉`, `H = ⌈1000 D₀/q⌉`, `δ = q/(1000 D₀)`, the round bound
`⌈1/δ⌉`, and `decompC q = K D₀ (H + 1)^⌈1/δ⌉`. In a round with scale `r`: blocks of `L = D₀ r`
edges and windows of width `s = ⌊L/K⌋`.

## Distances and shortest paths

All searches are the breadth-first rounds `reachStep` of `Found/ListGraph/Reach.lean` on an edge
list `Γ` over a vertex list `W` (for `G` itself, and for trees, `W = G.verts`):
* `ball Γ W S k`: the vertices of `W` within `k` steps of `S`;
* `ldist Γ W S y`: the number of `k < |W|` with `y ∉ ball Γ W S k`; it is the distance from `S` to
  `y`, capped at `|W|` (a capped metric, `Trees.lean`);
* `spath Γ W x y`: a shortest path from `x` to `y`, by descending the distance to `y`.

## The algorithm

1. `stree G`: a spanning tree (Kruskal's greedy with reachability tests).
2. Rounds (`rounds`, fuel `⌈1/δ⌉ + 1`): in a round with tree `T` and scale `r`,
   * `greedyZ`: a maximal set `Z` of vertices of `T` at pairwise tree distance `> H r`;
   * `span G T.E Z`: the union of the tree paths from the first vertex of `Z` to the others;
   * `shorten`: repeat `shortenStep` while `findViol` finds a violation: two vertices `x, y` of the
     tree `S` and a run (positions `i < j` of the tree path with unmarked interior) with
     `j - i > 2 d(x, y)`; the step deletes the run, joins the two sides by the part `Q*[x', y']` of
     a shortest path, and takes `span` again (Lemma 9.5);
   * if more than `δ n` edges were lost, the next round starts from `S` with scale `(H + 1) r`.
3. The final round (`Round`: `T`, `S`, `Z`, `r`): the forest `J` (multi-source search in `T` from
   `V(T) ∩ V(S)`, never entering `V(S)`), marked roots, ordinary vertices, `z`, `y`, `Y`.
4. Segments of `S` (one for each marked vertex other than the root, towards the root), blocks of
   `L` edges, near blocks (within `5r` of `Y` or of a marked root), selected blocks.
5. In each selected block: the coordinate `gC` on `V(S)`, its extension `fC`, the levels `aLev`,
   `bLev`, and the part (`partOf`).
6. The skeleton `D` (as edge indices of `G`) on `DV`, and the walks (`walkOf`).
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Constants -/

/-- `K = ⌈100/q⌉`. -/
def cK (q : ℚ) : ℕ := ⌈100 / q⌉₊

/-- `D₀ = ⌈1000 K/q⌉`. -/
def cD0 (q : ℚ) : ℕ := ⌈1000 * (cK q : ℚ) / q⌉₊

/-- `H = ⌈1000 D₀/q⌉`. -/
def cH (q : ℚ) : ℕ := ⌈1000 * (cD0 q : ℚ) / q⌉₊

/-- `δ = q/(1000 D₀)`. -/
def cδ (q : ℚ) : ℚ := q / (1000 * cD0 q)

/-- The bound `⌈1/δ⌉` on the number of rounds. -/
def cR (q : ℚ) : ℕ := ⌈1 / cδ q⌉₊

/-- The constant `C_q = K D₀ (H + 1)^⌈1/δ⌉` of Lemma 9.4. -/
def decompC (q : ℚ) : ℕ := cK q * cD0 q * (cH q + 1) ^ cR q

/-! ### Edge lists -/

/-- The edges `(l₀, l₁), (l₁, l₂), …` of a list of vertices. -/
def pathEdges (l : List ℕ) : EdgeList := l.zip l.tail

/-- Two pairs are the same edge, in either orientation. -/
def sameE (e f : ℕ × ℕ) : Bool := (e.1 == f.1 && e.2 == f.2) || (e.1 == f.2 && e.2 == f.1)

/-- A pair with its smaller end first. -/
def nrm (p : ℕ × ℕ) : ℕ × ℕ := (min p.1 p.2, max p.1 p.2)

/-- The number of distinct edges (loops ignored) of an edge list. -/
def ecount (E : EdgeList) : ℕ := ((E.filter fun p ↦ p.1 != p.2).map nrm).dedup.length

/-- The sublist `l[i..j]` (positions `i` to `j`, both included). -/
def seg (l : List ℕ) (i j : ℕ) : List ℕ := (l.drop i).take (j - i + 1)

/-- The first minimizer of `f` in `l` (`0` for an empty list). -/
def argminBy (f : ℕ → ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun b x ↦ if f x < f b then x else b) (l.headD 0)

/-! ### Distances and shortest paths -/

/-- The vertices of `W` within `k` steps of `S`, by edges of `Γ` inside `W`. -/
def ball (Γ : EdgeList) (W S : List ℕ) (k : ℕ) : List ℕ :=
  (reachStep Γ W [])^[k] (W.filter fun y ↦ S.contains y)

/-- The distance from `S` to `y`, capped at `|W|`: the number of `k < |W|` with `y` outside the
ball of radius `k` around `S`. -/
def ldist (Γ : EdgeList) (W S : List ℕ) (y : ℕ) : ℕ :=
  ((List.range W.length).filter fun k ↦ !(ball Γ W S k).contains y).length

/-- One step towards `y`: the first neighbor of `c` (in the order of `W`) one closer to `y`. -/
def nextOn (Γ : EdgeList) (W : List ℕ) (y c : ℕ) : ℕ :=
  ((nbrsIn Γ W c).find? fun w ↦ ldist Γ W [y] w + 1 == ldist Γ W [y] c).getD c

/-- `k` steps towards `y` from `c`. -/
def descend (Γ : EdgeList) (W : List ℕ) (y : ℕ) : ℕ → ℕ → List ℕ
  | 0, c => [c]
  | k + 1, c => c :: descend Γ W y k (nextOn Γ W y c)

/-- A shortest path from `x` to `y`. -/
def spath (Γ : EdgeList) (W : List ℕ) (x y : ℕ) : List ℕ := descend Γ W y (ldist Γ W [y] x) x

section Graph

variable (G : MGraph)

/-- The distance in `G`. -/
def gdist (x y : ℕ) : ℕ := ldist G.edges G.verts [x] y

/-- The distance in `G` from the set `S`. -/
def gdistS (S : List ℕ) (y : ℕ) : ℕ := ldist G.edges G.verts S y

/-- A shortest path of `G`. -/
def gpath (x y : ℕ) : List ℕ := spath G.edges G.verts x y

/-- The distance in the graph of the edge list `E` (a tree). -/
def tdist (E : EdgeList) (x y : ℕ) : ℕ := ldist E G.verts [x] y

/-- The path from `x` to `y` in the graph of the edge list `E` (the tree path in a tree). -/
def tpath (E : EdgeList) (x y : ℕ) : List ℕ := spath E G.verts x y

/-- The degree of `v` in the graph of the edge list `E`. -/
def deg (E : EdgeList) (v : ℕ) : ℕ := degIn E G.verts v

end Graph

/-! ### Trees -/

/-- A tree as data: its vertex list and its edge list. -/
structure Tr where
  V : List ℕ
  E : EdgeList

/-- One step of Kruskal's greedy: add `p` unless its ends are already linked. -/
def kruskalStep (W : List ℕ) (E : EdgeList) (p : ℕ × ℕ) : EdgeList :=
  if (reach E W [] [p.1]).contains p.2 then E else E ++ [p]

/-- The spanning tree of `G` built by Kruskal's greedy over `G.edges`. -/
def stree (G : MGraph) : Tr := ⟨G.verts, G.edges.foldl (kruskalStep G.verts) []⟩

/-- A maximal set of vertices of `T` at pairwise tree distance greater than `ρ`, chosen greedily
in the order of `T.V`. -/
def greedyZ (G : MGraph) (T : Tr) (ρ : ℕ) : List ℕ :=
  T.V.foldl (fun Z v ↦ if Z.all fun z ↦ ρ < tdist G T.E z v then Z ++ [v] else Z) []

/-- The edge `e` is an edge of the path `p` (in either orientation). -/
def onPath (p : List ℕ) (e : ℕ × ℕ) : Bool := (pathEdges p).any (sameE e)

/-- The paths of the edge list `E` from the first vertex of `Z` to every vertex of `Z`. -/
def spanPaths (G : MGraph) (E : EdgeList) (Z : List ℕ) : List (List ℕ) :=
  Z.map fun z ↦ tpath G E (Z.headD 0) z

/-- **`span E Z`** (§9.1, the smallest subtree containing `Z`): the union of the paths of
`spanPaths`; its vertices in the order of `G.verts`, its edges in the order of `E`. -/
def span (G : MGraph) (E : EdgeList) (Z : List ℕ) : Tr :=
  ⟨G.verts.filter fun v ↦ (spanPaths G E Z).any (·.contains v),
    E.filter fun e ↦ (spanPaths G E Z).any fun p ↦ onPath p e⟩

/-! ### Shortening -/

/-- `v` is **marked** in the tree with edges `E`: it is in `Z` or has degree at least three. -/
def mkd (G : MGraph) (Z : List ℕ) (E : EdgeList) (v : ℕ) : Bool :=
  Z.contains v || decide (3 ≤ deg G E v)

/-- The positions strictly between `i` and `j` of `p` hold unmarked vertices. -/
def runOK (G : MGraph) (Z : List ℕ) (E : EdgeList) (p : List ℕ) (i j : ℕ) : Bool :=
  (List.range p.length).all fun t ↦ !decide (i < t ∧ t < j) || !mkd G Z E (p.getD t 0)

/-- `c = (x, y, i, j)` is a **violation** in the tree `S` (§9.1): on the tree path `p` from `x` to
`y`, the run `p[i..j]` has unmarked interior and more than `2 d(x, y)` edges. -/
def isViol (G : MGraph) (Z : List ℕ) (S : Tr) (c : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (c.2.2.1 < c.2.2.2 ∧ c.2.2.2 < (tpath G S.E c.1 c.2.1).length ∧
      2 * gdist G c.1 c.2.1 < c.2.2.2 - c.2.2.1) &&
    runOK G Z S.E (tpath G S.E c.1 c.2.1) c.2.2.1 c.2.2.2

/-- All candidates `(x, y, i, j)`: `x, y ∈ V(S)` and positions of the tree path from `x` to `y`. -/
def candidates (G : MGraph) (S : Tr) : List (ℕ × ℕ × ℕ × ℕ) :=
  S.V.flatMap fun x ↦ S.V.flatMap fun y ↦
    (List.range (tpath G S.E x y).length).flatMap fun i ↦
      (List.range (tpath G S.E x y).length).map fun j ↦ (x, y, i, j)

/-- The first violation, by brute force. -/
def findViol (G : MGraph) (Z : List ℕ) (S : Tr) : Option (ℕ × ℕ × ℕ × ℕ) :=
  (candidates G S).find? (isViol G Z S)

/-- The last position of `l` holding a vertex with `P` (`0` if none). -/
def lastIdx (P : ℕ → Bool) (l : List ℕ) : ℕ :=
  ((List.range l.length).filter fun t ↦ P (l.getD t 0)).getLastD 0

/-- The first position after `i` of `l` holding a vertex with `P` (`0` if none). -/
def firstIdxAfter (P : ℕ → Bool) (l : List ℕ) (i : ℕ) : ℕ :=
  ((List.range l.length).find? fun t ↦ decide (i < t) && P (l.getD t 0)).getD 0

section Step

variable (G : MGraph) (Z : List ℕ) (S : Tr) (c : ℕ × ℕ × ℕ × ℕ)

/-- The tree path of the violation. -/
def stP : List ℕ := tpath G S.E c.1 c.2.1

/-- The edges of the run `p[i..j]`. -/
def stRun : EdgeList := pathEdges (seg (stP G S c) c.2.2.1 c.2.2.2)

/-- The edges of `S` off the run. -/
def stEm : EdgeList := S.E.filter fun e ↦ !(stRun G S c).any (sameE e)

/-- The side of `x` after deleting the run. -/
def stC1 : List ℕ := reach (stEm G S c) G.verts [] [c.1]

/-- The side of `y` after deleting the run. -/
def stC2 : List ℕ := reach (stEm G S c) G.verts [] [c.2.1]

/-- A shortest path `Q*` of `G` from `x` to `y`. -/
def stQ : List ℕ := gpath G c.1 c.2.1

/-- The position of `x'`: the last vertex of `Q*` on the side of `x`. -/
def stIx : ℕ := lastIdx (stC1 G S c).contains (stQ G c)

/-- The position of `y'`: the first vertex of `Q*` after `x'` on the side of `y`. -/
def stIy : ℕ := firstIdxAfter (stC2 G S c).contains (stQ G c) (stIx G S c)

/-- The edges of `Q*[x', y']`. -/
def stNew : EdgeList := pathEdges (seg (stQ G c) (stIx G S c) (stIy G S c))

/-- **One shortening step** (Lemma 9.5): delete the run, add `Q*[x', y']`, and take `span`
again. -/
def shortenStep : Tr := span G (stEm G S c ++ stNew G S c) Z

end Step

/-- **The shortening**: at most `fuel` steps, until no violation is left. -/
def shorten (G : MGraph) (Z : List ℕ) : ℕ → Tr → Tr
  | 0, S => S
  | k + 1, S =>
    match findViol G Z S with
    | none => S
    | some c => shorten G Z k (shortenStep G Z S c)

/-! ### Rounds -/

/-- The data of a round: the tree `T`, the shortened tree `S`, the set `Z`, the scale `r`. -/
structure Round where
  T : Tr
  S : Tr
  Z : List ℕ
  r : ℕ

/-- One round with tree `T` and scale `r`. -/
def roundOf (q : ℚ) (G : MGraph) (T : Tr) (r : ℕ) : Round :=
  ⟨T, shorten G (greedyZ G T (cH q * r)) G.verts.length
    (span G T.E (greedyZ G T (cH q * r))), greedyZ G T (cH q * r), r⟩

/-- The rounds, with fuel: a round losing more than `δ n` edges starts the next round from its
shortened tree with scale `(H + 1) r`; otherwise it is the final round. -/
def roundsAux (q : ℚ) (G : MGraph) : ℕ → Tr → ℕ → Round
  | 0, T, r => roundOf q G T r
  | k + 1, T, r =>
    if cδ q * G.card < (ecount T.E : ℚ) - ecount (roundOf q G T r).S.E then
      roundsAux q G k (roundOf q G T r).S ((cH q + 1) * r)
    else roundOf q G T r

/-- **The final round**: start from `stree G` with `r = 1`, fuel `⌈1/δ⌉ + 1`. -/
def rounds (q : ℚ) (G : MGraph) : Round := roundsAux q G (cR q + 1) (stree G) 1

/-! ### The final round: the forest `J`, ordinary vertices, `z`, `y`, `Y` -/

section Final

variable (G : MGraph) (R : Round)

/-- The edges of `T` searched by `J`: those with an end outside `V(S)`. -/
def jE : EdgeList := R.T.E.filter fun e ↦ !(R.S.V.contains e.1 && R.S.V.contains e.2)

/-- The roots of `J`: `V(T) ∩ V(S)`. -/
def jRoots : List ℕ := R.T.V.filter R.S.V.contains

/-- The vertices of `T` outside `S`. -/
def outS : List ℕ := R.T.V.filter fun v ↦ !R.S.V.contains v

/-- The depth of `v` in `J`. -/
def jdepth (v : ℕ) : ℕ := ldist (jE R) G.verts (jRoots R) v

/-- The parent of `v` in `J`. -/
def jpar (v : ℕ) : ℕ :=
  ((nbrsIn (jE R) G.verts v).find? fun u ↦ jdepth G R u + 1 == jdepth G R v).getD v

/-- The root of the tree of `J` containing `v`. -/
def jroot (v : ℕ) : ℕ := (jpar G R)^[jdepth G R v] v

/-- The marked roots: roots of trees of `J` with at least `r` edges. -/
def markedRoots : List ℕ :=
  (jRoots R).filter fun x ↦ decide (R.r ≤ ((outS R).filter fun v ↦ jroot G R v == x).length)

/-- The edges of the trees of `J` with marked roots. -/
def jMarkedE : EdgeList :=
  ((outS R).filter fun v ↦ (markedRoots G R).contains (jroot G R v)).map fun v ↦ (jpar G R v, v)

/-- `v` is **ordinary**: within distance `2r` of `S`. -/
def ordinary (v : ℕ) : Bool := decide (gdistS G R.S.V v ≤ 2 * R.r)

/-- `z(v)`: a nearest vertex of `S`. -/
def zOf (v : ℕ) : ℕ := argminBy (fun x ↦ gdist G x v) R.S.V

/-- `y(v)`: a nearest vertex of `T`. -/
def yOf (v : ℕ) : ℕ := argminBy (fun t ↦ gdist G t v) R.T.V

/-- `Y`: a maximal set of the vertices `y(v)` of non-ordinary `v` at pairwise tree distance
greater than `r`, chosen greedily. -/
def Yset : List ℕ :=
  ((G.verts.filter fun v ↦ !ordinary G R v).map (yOf G R)).foldl
    (fun Y y ↦ if Y.all fun w ↦ R.r < tdist G R.T.E w y then Y ++ [y] else Y) []

/-! ### Segments and blocks -/

/-- The root of `S`: the first vertex of `Z`. -/
def root : ℕ := R.Z.headD 0

/-- The prefix of `l` up to and including the first entry with `P`. -/
def takeThrough (P : ℕ → Bool) : List ℕ → List ℕ
  | [] => []
  | v :: l => if P v then [v] else v :: takeThrough P l

/-- The segment of `S` below the marked vertex `m`: the tree path from `m` towards the root, up to
the next marked vertex. -/
def segOf (m : ℕ) : List ℕ :=
  m :: takeThrough (mkd G R.Z R.S.E) (tpath G R.S.E m (root R)).tail

/-- **The segments** of `S`: one for each marked vertex other than the root. -/
def segs : List (List ℕ) :=
  (R.S.V.filter fun m ↦ mkd G R.Z R.S.E m && m != root R).map (segOf G R)

variable (q : ℚ)

/-- The block length `L = D₀ r`. -/
def cL : ℕ := cD0 q * R.r

/-- The window width `s = ⌊L/K⌋`. -/
def cs : ℕ := cL R q / cK q

/-- The number of full blocks of the segment `P`. -/
def nBlocks (P : List ℕ) : ℕ := (P.length - 1) / cL R q

/-- The block number `i` of the segment `P` (its `L + 1` vertices). -/
def blockAt (P : List ℕ) (i : ℕ) : List ℕ := (P.drop (i * cL R q)).take (cL R q + 1)

/-- The blocks that are neither the first nor the last full block of their segment. -/
def innerBlocks : List (List ℕ) :=
  (segs G R).flatMap fun P ↦
    ((List.range (nBlocks R q P)).filter fun i ↦ 0 < i && i + 1 < nBlocks R q P).map
      (blockAt R q P)

/-- The strict interior of a block. -/
def interior (P : List ℕ) : List ℕ := P.tail.dropLast

/-- A **near** block: some vertex of the block is within distance `5r` of `Y` or of a marked
root. -/
def nearYM (P : List ℕ) : Bool :=
  (Yset G R ++ markedRoots G R).any fun w ↦ P.any fun u ↦ decide (gdist G w u ≤ 5 * R.r)

/-- The ordinary vertices projecting into the strict interior of the block `P`. -/
def elig (P : List ℕ) : List ℕ :=
  G.verts.filter fun v ↦ ordinary G R v && (interior P).contains (zOf G R v)

/-- **The selected blocks**: inner blocks not left by the merged rule nor by the heavy rule
(more than `K L` projections). -/
def selected : List (List ℕ) :=
  (innerBlocks G R q).filter fun P ↦
    !nearYM G R P && decide ((elig G R P).length ≤ cK q * cL R q)

/-! ### Coordinates, levels and parts -/

/-- The vertices of `S` on the side of the first vertex of the block `P`, after deleting the
edges of `P`. -/
def side0 (P : List ℕ) : List ℕ :=
  reach (R.S.E.filter fun e ↦ !(pathEdges P).any (sameE e)) G.verts [] [P.headD 0]

/-- The coordinate `g_P` on `V(S)`: the position on the block, constant on both sides. -/
def gC (P : List ℕ) (x : ℕ) : ℕ :=
  if P.contains x then P.idxOf x else if (side0 G R P).contains x then 0 else cL R q

/-- Its extension `f_P = min(L, min_x g_P(x) + 2 d(x, ·))` (McShane). -/
def fC (P : List ℕ) (v : ℕ) : ℕ :=
  (R.S.V.map fun x ↦ gC G R q P x + 2 * gdist G x v).foldl min (cL R q)

/-- The number of eligible vertices of the block `P` at level `t`. -/
def lvlCount (P : List ℕ) (t : ℕ) : ℕ := ((elig G R P).filter fun v ↦ fC G R q P v == t).length

/-- The level `a ∈ [s, 2s]` minimizing the count at `{a, a + 1}`. -/
def aLev (P : List ℕ) : ℕ :=
  argminBy (fun t ↦ lvlCount G R q P t + lvlCount G R q P (t + 1))
    ((List.range (cs R q + 1)).map (cs R q + ·))

/-- The level `b' ∈ [L - 2s, L - s]` minimizing the count at `{b' - 1, b'}`. -/
def bLev (P : List ℕ) : ℕ :=
  argminBy (fun t ↦ lvlCount G R q P (t - 1) + lvlCount G R q P t)
    ((List.range (cs R q + 1)).map (cL R q - 2 * cs R q + ·))

/-- The part `I` of the block `P`: eligible vertices with `a ≤ f_P ≤ b'`. -/
def partI (P : List ℕ) : List ℕ :=
  (elig G R P).filter fun v ↦ decide (aLev G R q P ≤ fC G R q P v ∧ fC G R q P v ≤ bLev G R q P)

/-- **The part of the selected block `P`**, with boundaries at levels `{a, a + 1}` and
`{b' - 1, b'}`. -/
def partOf (P : List ℕ) : Part :=
  ⟨partI G R q P,
    (partI G R q P).filter fun v ↦ fC G R q P v == aLev G R q P || fC G R q P v == aLev G R q P + 1,
    (partI G R q P).filter fun v ↦ fC G R q P v + 1 == bLev G R q P || fC G R q P v == bLev G R q P⟩

/-- The deleted edges of the block `P`: those of `P[a..b']`. -/
def delE (P : List ℕ) : EdgeList := pathEdges (seg P (aLev G R q P) (bLev G R q P))

/-- The deleted vertices of the block `P`: those of `P[a+1..b'-1]`. -/
def delV (P : List ℕ) : List ℕ := interior (seg P (aLev G R q P) (bLev G R q P))

/-! ### The skeleton `D` and the walks -/

/-- The edges of `D` as pairs: `S` without the deleted edges, and the marked trees of `J`. -/
def dPairs : EdgeList :=
  (R.S.E.filter fun e ↦ !(selected G R q).any fun P ↦ (delE G R q P).any (sameE e)) ++
    jMarkedE G R

/-- The vertices `DV` of the skeleton, in the order of `G.verts`. -/
def dVerts : List ℕ :=
  G.verts.filter fun v ↦
    (R.S.V.contains v && !(selected G R q).any fun P ↦ (delV G R q P).contains v) ||
      (jMarkedE G R).any fun e ↦ e.1 == v || e.2 == v

/-- The edges of `D` as indices of `G.edges`. -/
def dIdx : List ℕ :=
  (List.range G.edges.length).filter fun i ↦ (dPairs G R q).any (sameE (G.edges.getD i (0, 0)))

/-- The interior vertices of the parts. -/
def jInt : List ℕ :=
  (selected G R q).flatMap fun P ↦
    (partOf G R q P).I.filter fun v ↦ v ∉ (partOf G R q P).Bm ∧ v ∉ (partOf G R q P).Bp

/-- The walk along the block `P` from position `i` (excluded) to position `t`. -/
def blockWalk (P : List ℕ) (i t : ℕ) : List ℕ :=
  if i < t then seg P (i + 1) t else ((P.take i).drop t).reverse

/-- The selected block of `v` and the position to walk to, if `v` is a boundary vertex or if its
projection was deleted. -/
def sideOf (v : ℕ) : Option (List ℕ × ℕ) :=
  (selected G R q).findSome? fun P ↦
    if (partOf G R q P).Bm.contains v then some (P, aLev G R q P)
    else if (partOf G R q P).Bp.contains v then some (P, bLev G R q P)
    else if (delV G R q P).contains (zOf G R v) then
      some (P, if fC G R q P v < aLev G R q P then aLev G R q P else bLev G R q P)
    else none

/-- **The walk of `v`** to its target in `DV`. -/
def walkOf (v : ℕ) : List ℕ :=
  if (jInt G R q).contains v then [v]
  else if !ordinary G R v then gpath G v (yOf G R v)
  else
    match sideOf G R q v with
    | none => gpath G v (zOf G R v)
    | some (P, t) => gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) t

/-- The decomposition built from a round. -/
def decompOf : PDec :=
  ⟨R.r, (selected G R q).map (partOf G R q), dIdx G R q, dVerts G R q,
    G.verts.map (walkOf G R q)⟩

end Final

/-- **The decomposition** of Lemma 9.4. -/
def decomp (q : ℚ) (G : MGraph) : PDec := decompOf G (rounds q G) q

end GraphicTSP.Decomp
