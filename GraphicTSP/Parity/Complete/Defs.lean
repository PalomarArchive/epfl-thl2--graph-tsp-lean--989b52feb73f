module

public import GraphicTSP.Parity.Complete.Comp
public import GraphicTSP.Found.Graph.Check

/-!
# The completion: the algorithms

The list programs of the completion (§9.2) and of the algorithms of Theorems 9.1 and 9.2, from a
decomposition `P : PDec` of `G` (`GraphicTSP/Parity/Spec.lean`). All are total, with structural
recursion only, and no choice; their polynomial-time certificates are in `Parity/CompleteAlg*`.
A multiset of edges is a list of multiplicities aligned with `G.edges` (read by
`G.mult`).

* **Parts.** `pt P j` is the `j`-th part, `interior p` its interior, `partEdges G p` the edges
  with an end in the interior (by `sealed`, the other end is in the part), `coreIdx G P` the
  edges with both ends in `R` (`G.insideIdx R`).
* **Part costs** (the table, Lemma 9.16). `vecs k` enumerates `{0,1,2}^k`; `spread` puts a vector on
  the part edges; `feasL` tests feasibility (even interior degrees, every interior vertex linked to
  the boundary by the support), `bitL` reads the parity of the degree sum on `Bm`;
  `bestPart G cap p β` is a feasible multiset of least size with bit `β`, found by enumeration when
  the part has at most `cap` edges (otherwise `none`, which never happens on valid decompositions
  with `cap = C²`). `partTable` collects both bits of every part.
* **Bits** (Lemma 9.18). `nodeSt` is the union–find of the skeleton components (keys `DV`) merged
  along the targets of the core edges; `node v` is the label of the target of `v`,
  `nodeM p`/`nodeP p` the nodes of the two boundary sides. `cheap` is the cheaper available bit,
  `togList` the parts with both bits available and two different end nodes, `nodeGraph` the node
  multigraph with one edge per such part, `joinQuery` the minimum `T`-join query (weights the cost
  differences, `T` the nodes where the cheap bits are odd), and `chooseBits J` toggles the cheap
  bits along the join returned by `J`.
* **Completion** (Lemma 9.20). `assemble` adds the chosen part witnesses to the core multiset;
  `addWalks` adds the walk of every odd vertex; `addJoin J` adds a minimum join of the odd
  vertices with unit weights on all of `G`; `connectAtPrice` (`Found`) adds a doubled spanning
  forest of the quotient by the components; `complete J C G P uc` runs the whole pipeline with
  the enumeration cap `C * C`, and falls back to the doubled tree `G.doubledTree` unless the
  result passes the tour test `isTourB`.
* **Entry points.** `repairWith J C dec` (Theorem 9.2) completes the restriction of a given
  multiset to the core edges; `transferWith J C dec S` (Theorem 9.1) runs the box `S` on
  `coreClique G P` (the subgraph induced by `R` plus a clique on the boundary vertices, the
  artificial edges after the core edges) only if it passes the test `isSimpleConnB` (`Found`),
  pulls the result back to `G` (`pull`, deleting the artificial edges) and completes it.
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

/-! ### Small list tools -/

/-- The empty part (the default entry). -/
def emptyPart : Part := ⟨[], [], []⟩

/-- The list without repetitions, keeping last occurrences. -/
def dedupL : List ℕ → List ℕ
  | [] => []
  | a :: l => if l.contains a then dedupL l else a :: dedupL l

/-- All lists of length `k` with entries in `{0, 1, 2}`. -/
def vecs : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (vecs k).flatMap fun v ↦ [0 :: v, 1 :: v, 2 :: v]

/-- The list of length `n` with the entries of `x` on the indices `pe` (in order) and `0`
elsewhere. -/
def spread (n : ℕ) (pe x : List ℕ) : List ℕ :=
  (List.range n).map fun i ↦ if i ∈ pe then x.getD (pe.idxOf i) 0 else 0

/-- The first entry of least sum, `none` for the empty list. -/
def argminSum : List (List ℕ) → Option (List ℕ)
  | [] => none
  | x :: l =>
    match argminSum l with
    | none => some x
    | some y => if x.sum ≤ y.sum then some x else some y

variable (G : MGraph) (P : PDec)

/-! ### Parts, part edges and core edges -/

/-- The `j`-th part. -/
def pt (j : ℕ) : Part := P.parts.getD j emptyPart

/-- The interior of a part: its vertices off both boundary sides. -/
def interior (p : Part) : List ℕ := p.I.filter fun v ↦ v ∉ p.Bm ∧ v ∉ p.Bp

/-- The edges of the part `p`: those with an end in its interior. -/
def partEdges (p : Part) : List ℕ :=
  (List.range G.edges.length).filter fun i ↦
    (G.edges.getD i (0, 0)).1 ∈ interior p ∨ (G.edges.getD i (0, 0)).2 ∈ interior p

/-- The core edges: both ends in `R`. -/
def coreIdx : List ℕ := G.insideIdx (P.R G)

/-! ### Part costs -/

/-- The boundary bit of a multiset on a part: the parity of its degree sum over `Bm`. -/
def bitL (p : Part) (m : List ℕ) : Bool :=
  ((p.I.filter (· ∈ p.Bm)).map (degL G m)).sum % 2 == 1

/-- Feasibility of a multiset on a part: even degree at every interior vertex, and every interior
vertex linked by the support to a boundary vertex of the part. -/
def feasL (p : Part) (m : List ℕ) : Bool :=
  let L := compSt G m
  (interior p).all (fun v ↦ degL G m v % 2 == 0) &&
    (interior p).all fun v ↦ (p.Bm ++ p.Bp).any fun w ↦ label v L == label w L

/-- The best witness of the part `p` for the bit `β`: a feasible multiset with bit `β` and
multiplicities in `{0, 1, 2}` on the part edges, of least size, when the part has at most `cap`
edges. -/
def bestPart (cap : ℕ) (p : Part) (β : Bool) : Option (List ℕ) :=
  if (partEdges G p).length ≤ cap then
    argminSum (((vecs (partEdges G p).length).map
      (spread G.edges.length (partEdges G p))).filter fun m ↦ feasL G p m && bitL G p m == β)
  else none

/-- The table of the parts: the best witnesses for the bits `false` and `true`. -/
def partTable (cap : ℕ) : List (Option (List ℕ) × Option (List ℕ)) :=
  P.parts.map fun p ↦ (bestPart G cap p false, bestPart G cap p true)

/-- The table entry of the part `j` for the bit `β`. -/
def entry (tbl : List (Option (List ℕ) × Option (List ℕ))) (j : ℕ) (β : Bool) :
    Option (List ℕ) :=
  if β then (tbl.getD j (none, none)).2 else (tbl.getD j (none, none)).1

/-! ### Nodes -/

/-- The targets of the ends of the core edges. -/
def corePairs : List (ℕ × ℕ) :=
  (coreIdx G P).map fun i ↦
    (P.tgt G (G.edges.getD i (0, 0)).1, P.tgt G (G.edges.getD i (0, 0)).2)

/-- The union–find state of the nodes: the skeleton components (keys `DV`), merged along the
targets of the core edges. -/
def nodeSt : List (ℕ × ℕ) := (mergeScan (idSt P.DV) ((P.skel G).edges ++ corePairs G P)).1

/-- The node of a vertex: the label of its target. -/
def node (v : ℕ) : ℕ := label (P.tgt G v) (nodeSt G P)

/-- The node of the side `Bm` of a part. -/
def nodeM (p : Part) : ℕ := node G P (p.Bm.headD 0)

/-- The node of the side `Bp` of a part. -/
def nodeP (p : Part) : ℕ := node G P (p.Bp.headD 0)

/-! ### Bits -/

/-- The cheaper available bit of a table entry (`false` when neither is available). -/
def cheap : Option (List ℕ) × Option (List ℕ) → Bool
  | (some m₀, some m₁) => decide (m₁.sum < m₀.sum)
  | (none, some _) => true
  | _ => false

/-- Both bits are available. -/
def bothSome (e : Option (List ℕ) × Option (List ℕ)) : Bool := e.1.isSome && e.2.isSome

/-- The difference of the costs of the two bits (`0` unless both are available). -/
def gap : Option (List ℕ) × Option (List ℕ) → ℕ
  | (some m₀, some m₁) => (m₀.sum - m₁.sum) + (m₁.sum - m₀.sum)
  | _ => 0

variable (tbl : List (Option (List ℕ) × Option (List ℕ)))

/-- The parts the join may toggle: both bits available, two different end nodes. -/
def togList : List ℕ :=
  (List.range P.parts.length).filter fun j ↦
    bothSome (tbl.getD j (none, none)) && nodeM G P (pt P j) != nodeP G P (pt P j)

/-- The number of part ends at the node `x` among the parts with bit `true`. -/
def endCount (bits : ℕ → Bool) (x : ℕ) : ℕ :=
  ((List.range P.parts.length).map fun j ↦
    if bits j then (if nodeM G P (pt P j) = x then 1 else 0) +
      (if nodeP G P (pt P j) = x then 1 else 0) else 0).sum

/-- The node multigraph: the end nodes of the parts, and one edge for each toggleable part. -/
def nodeGraph : MGraph :=
  ⟨dedupL (P.parts.flatMap fun p ↦ [nodeM G P p, nodeP G P p]),
    (togList G P tbl).map fun j ↦ (nodeM G P (pt P j), nodeP G P (pt P j))⟩

/-- The join query of the bits: the node multigraph, the nodes where the cheap bits are odd, and
the cost differences as weights. -/
def joinQuery : JoinQuery :=
  ⟨nodeGraph G P tbl,
    (nodeGraph G P tbl).verts.filter fun x ↦
      endCount G P (fun j ↦ cheap (tbl.getD j (none, none))) x % 2 == 1,
    (togList G P tbl).map fun j ↦ ((gap (tbl.getD j (none, none)) : ℕ) : ℚ), []⟩

/-- **The bits** (Lemma 9.18): the cheap bits, toggled along the join returned by `J`. -/
def chooseBits (J : JoinQuery → Option (List Bool)) : List Bool :=
  let l := (J (joinQuery G P tbl)).getD []
  (List.range P.parts.length).map fun j ↦
    xor (cheap (tbl.getD j (none, none)))
      ((togList G P tbl).contains j && l.getD ((togList G P tbl).idxOf j) false)

/-! ### Completion -/

/-- The chosen witness of the part `j` (empty if unavailable). -/
def wit (bits : List Bool) (j : ℕ) : List ℕ := (entry tbl j (bits.getD j false)).getD []

/-- **Assembling** (the multiset `U` of Lemma 9.20): the core multiset plus the chosen witnesses of
the parts. -/
def assemble (bits : List Bool) (uc : List ℕ) : List ℕ :=
  (List.range G.edges.length).map fun i ↦
    uc.getD i 0 + ((List.range P.parts.length).map fun j ↦ (wit tbl bits j).getD i 0).sum

/-- The odd vertices of a multiset, in the order of `G.verts`. -/
def oddL (m : List ℕ) : List ℕ := G.verts.filter fun v ↦ degL G m v % 2 == 1

/-- The multiset plus the walk of each of its odd vertices to its target. -/
def addWalks (u : List ℕ) : List ℕ :=
  (List.range G.edges.length).map fun i ↦
    u.getD i 0 + ((oddL G u).map fun v ↦ (walkL G (P.walkOf G v)).getD i 0).sum

/-- The query for a minimum join of the odd vertices of `w`, with unit weights. -/
def unitJoin (w : List ℕ) : JoinQuery :=
  ⟨G, oddL G w, List.replicate G.edges.length 1, []⟩

/-- The multiset plus the join returned by `J` for its odd vertices. -/
def addJoin (J : JoinQuery → Option (List Bool)) (w : List ℕ) : List ℕ :=
  let l := (J (unitJoin G w)).getD []
  (List.range G.edges.length).map fun i ↦ w.getD i 0 + if l.getD i false then 1 else 0

/-- **Finishing** (Lemma 9.20): walks to the skeleton, a join, and connection at price. -/
def finish (J : JoinQuery → Option (List Bool)) (u : List ℕ) : List ℕ :=
  connectAtPrice (G, addJoin G J (addWalks G P u))

end GraphicTSP.Parity

namespace GraphicTSP.Parity

open MGraph Tools

/-- **The completion** (§9.2, Lemma 9.20): from the core multiset `uc`, the parts solved by
enumeration (cap `C * C`), the bits chosen by one minimum join, assembly, walks, a join and
connection at price; the doubled tree if the result fails the tour test. -/
def complete (J : JoinQuery → Option (List Bool)) (C : ℕ) (G : MGraph) (P : PDec)
    (uc : List ℕ) : List ℕ :=
  let tbl := partTable G P (C * C)
  let w := finish G P J (assemble G P tbl (chooseBits G P tbl J) uc)
  if isTourB (G, w) then w else G.doubledTree

/-- The restriction of a multiset to the core edges. -/
def restrictCore (G : MGraph) (P : PDec) (u : List ℕ) : List ℕ :=
  (List.range G.edges.length).map fun i ↦
    if (G.edges.getD i (0, 0)).1 ∈ P.R G ∧ (G.edges.getD i (0, 0)).2 ∈ P.R G then u.getD i 0
    else 0

/-- **Repair** (Theorem 9.2): complete the core part of the given multiset. -/
def repairWith (J : JoinQuery → Option (List Bool)) (C : ℕ) (dec : MGraph → PDec)
    (x : MGraph × List ℕ) : List ℕ :=
  complete J C x.1 (dec x.1) (restrictCore x.1 (dec x.1) x.2)

/-! ### The core with a clique on the boundary -/

/-- The pairs `(l[i], l[j])` with `i < j`. -/
def offPairs : List ℕ → List (ℕ × ℕ)
  | [] => []
  | a :: l => l.map (fun b ↦ (a, b)) ++ offPairs l

/-- `u` and `v` are joined by an edge of `G`. -/
def adjB (G : MGraph) (u v : ℕ) : Bool :=
  G.edges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- The artificial edges: pairs of boundary vertices not adjacent in `G`. -/
def cliqueEdges (G : MGraph) (P : PDec) : List (ℕ × ℕ) :=
  (offPairs (dedupL P.B)).filter fun p ↦ !adjB G p.1 p.2

/-- **The core with a clique on the boundary** (the graph `G_∂` of §9.4): the subgraph induced by
`R` (vertex names kept, core edges in order), plus the artificial edges. -/
def coreClique (G : MGraph) (P : PDec) : MGraph :=
  (G.induce (P.R G)).addEdges (cliqueEdges G P)

/-- The box, called only on graphs passing the test `isSimpleConnB` (`Found`). -/
def boxCall (S : MGraph → List ℕ) (A : MGraph) : List ℕ := if A.isSimpleConnB then S A else []

/-- A multiset on `coreClique G P` pulled back to `G`: its core part, the artificial edges
deleted. -/
def pull (G : MGraph) (P : PDec) (F : List ℕ) : List ℕ :=
  G.liftSol (P.R G) (F.take (G.induce (P.R G)).edges.length)

/-- **Transfer** (Theorem 9.1): run the box on the core with a clique on the boundary, delete
the artificial edges, and complete. -/
def transferWith (J : JoinQuery → Option (List Bool)) (C : ℕ) (dec : MGraph → PDec)
    (S : MGraph → List ℕ) (G : MGraph) : List ℕ :=
  complete J C G (dec G) (pull G (dec G) (boxCall S (coreClique G (dec G))))

end GraphicTSP.Parity
