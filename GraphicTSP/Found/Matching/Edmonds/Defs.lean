module

public import GraphicTSP.Found.Matching.Cert
public import GraphicTSP.Found.Matching.Edmonds.ListFacts
public import Mathlib.Data.Finset.Sort

/-!
# Edmonds' weighted blossom algorithm: the definitions

The correctness proof (`Edmonds/Laminar.lean`, `Inv.lean`, the event files, `Potential.lean`,
`Final.lean`, `Correct.lean`) and the polynomial-time proof (`Edmonds/PolyTime/*.lean`) are stated
for these definitions. They were also tested with `#eval` against a brute-force minimum-weight
perfect matching (the tests are not part of the library).

The algorithm is Schrijver's version of Edmonds' weighted blossom algorithm (*A Course in
Combinatorial Optimization*, §5.3): the matching lives on the shrunk graph `G/Ω` only, a blossom
stores only its odd circuit of tight edges through its children, and internal matchings are
materialized only by an expansion and by the final expansion.

* **Instance** (`Inst`): vertices `0, …, n-1`, edges `E` (pairs of vertices; parallel edges
  allowed), doubled costs `w = 2c`, and a bound `B = 2 ∑ c`. `toInst` relabels an input multigraph
  (`relabel`: vertex `v` becomes `G.verts.idxOf v`; edge indices are kept). `Hyp I` collects what
  the correctness proof assumes of an instance.
* **State** (`State`): node ids `0, …, n-1` are the vertices, `n + k` is the `k`-th blossom ever
  created. Arrays are lists indexed by node id, read with `getD`; pointer fields store `0` for
  "none" and `j + 1` for `some j` (`ptr`).
* **Derived views**: the ancestor chain `anc` (fuel: the length of the parent array), `top`, the
  surface nodes, `endIn`, `other`, `partner`, `slack` (the reduced cost of an edge, computed from
  the two ancestor chains), `childToward`.
* **One iteration** (`step₀`): if the matching of `G/Ω` is not perfect, change the duals by
  `alpha` (`dualUpdate`), then perform one event (`event`), searched for in the fixed priority
  grow, augment/shrink, expand.
* **Loop**: `step = clampS ∘ step₀` (the clamp bounds the state for the polynomial-time proof and
  is the identity on reachable states), iterated `fuel = (2n + 1)(n + 1)` times (`run`).
* **Output**: `finalMate` expands the final state vertex by vertex along the chain of ancestors,
  and `output` is the indicator of the resulting perfect matching. `edmondsAlg` composes
  everything.
* **Ghost views** for the proofs: `vertsOf`, `omega`, `pot`, `certOf`, `certHalf`, and the
  potential `exposed`, `phi`, `measure` of the termination argument.

All algorithm functions are computable, use only list combinators (`map`, `filter`, `find?`,
`idxOf`, `take`, `drop`, `reverse`, `rotate`, `mapIdx`, `getD`, `foldl`, `zip`, `sum`) and
fuel-bounded loops (`Nat.iterate`, or structural recursion on the fuel with an `iterate` form:
`anc_eq_iterate`, `rootPath_eq_iterate`), and use no choice.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

/-! ### Pointers -/

/-- Decode a pointer field: `0` is `none`, `j + 1` is `some j`. -/
def ptr : ℕ → Option ℕ
  | 0 => none
  | j + 1 => some j

@[simp] theorem ptr_zero : ptr 0 = none := rfl

@[simp] theorem ptr_succ (j : ℕ) : ptr (j + 1) = some j := rfl

theorem ptr_eq_none_iff {k : ℕ} : ptr k = none ↔ k = 0 := by
  cases k <;> simp

theorem ptr_eq_some_iff {k j : ℕ} : ptr k = some j ↔ k = j + 1 := by
  cases k <;> simp

/-- Reading a pointer with default `0` is a predecessor (for the polynomial-time proof). -/
theorem getD_ptr (k : ℕ) : (ptr k).getD 0 = k - 1 := by
  cases k <;> rfl

/-! ### The instance -/

/-- The internal instance: vertices `0, …, n-1`, edges as pairs of vertices (aligned with the
input's edge list), doubled costs `w` (aligned with `E`), and `B = 2 ∑ c`, which bounds `w(M)` for
every edge set `M`. -/
structure Inst where
  n : ℕ
  E : List (ℕ × ℕ)
  w : List ℕ
  B : ℕ
deriving DecidableEq, Repr, Inhabited

namespace Inst

variable (I : Inst)

/-- The number of edges. -/
def m : ℕ := I.E.length

/-- The number of iterations of the main loop. -/
def fuel : ℕ := (2 * I.n + 1) * (I.n + 1)

/-- The bound on the number of node ids (vertices and blossoms). -/
def L : ℕ := I.n + I.fuel

/-- The bound on the absolute value of a dual. -/
def K : ℕ := I.fuel * I.B

/-- The internal graph on the vertices `0, …, n-1`. -/
def graph : MGraph := ⟨List.range I.n, I.E⟩

/-- The ends of the edge `j`. -/
def edge (j : ℕ) : ℕ × ℕ := I.E.getD j (0, 0)

/-- The original costs `c = w / 2`, for which the final certificate is stated. -/
def half : List ℕ := I.w.map (· / 2)

end Inst

/-- Relabel the vertices of a multigraph to `0, …, n-1` (vertex `v` becomes its position
`G.verts.idxOf v`); edge indices are unchanged. -/
def relabel (G : MGraph) : List (ℕ × ℕ) :=
  G.edges.map fun p ↦ (G.verts.idxOf p.1, G.verts.idxOf p.2)

/-- The internal instance of an input `(G, c)`: relabeled vertices, doubled costs (aligned with
the edges), and `B = 2 ∑ c`. -/
def toInst (x : MGraph × List ℕ) : Inst :=
  ⟨x.1.verts.length, relabel x.1, (List.range x.1.edges.length).map fun j ↦ 2 * x.2.getD j 0,
    2 * x.2.sum⟩

/-- What the correctness proof assumes of an instance: a well-formed graph, even costs aligned
with the edges whose sum is at most `B`, and a perfect matching. (`toInst` of a well-formed input
with a perfect matching satisfies it: `hyp_toInst`, `Edmonds/Relabel.lean`.) -/
structure Hyp (I : Inst) : Prop where
  wf : I.graph.WF
  len : I.w.length = I.m
  even : ∀ j, Even (I.w.getD j 0)
  sum_le : I.w.sum ≤ I.B
  pm : ∃ M, IsPerfectMatching I.graph M

/-! ### The state -/

/-- The state of the algorithm. Node ids: `0, …, n-1` are the vertices (the singletons of `Ω`), the
`k`-th blossom ever created has id `n + k`. All arrays are indexed by node id (read with `getD`);
only the entries of surface nodes are meaningful in `mate`, `label` and `tedge`. -/
structure State where
  /-- The number of blossoms created; node ids are `0, …, n + nb - 1`. -/
  nb : ℕ
  /-- `0`: surface node (or expanded blossom); `p + 1`: child of the blossom `p`. -/
  parent : List ℕ
  /-- The children of a blossom, in circuit order (`[]` for vertices). -/
  kids : List (List ℕ)
  /-- The circuit edges of a blossom: entry `i` joins the children `i` and `i + 1 mod len`. -/
  circ : List (List ℕ)
  /-- Membership in `Ω` (vertices are always alive; expanded blossoms are dead). -/
  alive : List Bool
  /-- The duals `π` (for the doubled costs). -/
  dual : List ℤ
  /-- Surface nodes: `0` exposed, `j + 1` matched by the edge `j`. -/
  mate : List ℕ
  /-- Surface nodes: `0` free, `1` even, `2` odd. -/
  label : List ℕ
  /-- Odd surface nodes: `j + 1`, the tree edge `j` to the even parent. -/
  tedge : List ℕ
deriving DecidableEq, Repr, Inhabited

namespace State

variable (s : State)

/-- The blossom containing `x` as a child, if any. -/
def par (x : ℕ) : Option ℕ := ptr (s.parent.getD x 0)

/-- The matching edge of a surface node, if any. -/
def mateE (x : ℕ) : Option ℕ := ptr (s.mate.getD x 0)

/-- The tree edge of an odd surface node. -/
def tedgeE (x : ℕ) : Option ℕ := ptr (s.tedge.getD x 0)

/-- The label of a surface node: `0` free, `1` even, `2` odd. -/
def lab (x : ℕ) : ℕ := s.label.getD x 0

/-- The dual of a node. -/
def pi (x : ℕ) : ℤ := s.dual.getD x 0

/-- The children of a blossom, in circuit order. -/
def kidsOf (U : ℕ) : List ℕ := s.kids.getD U []

/-- The circuit edges of a blossom. -/
def circOf (U : ℕ) : List ℕ := s.circ.getD U []

/-- Membership in `Ω`. -/
def isAlive (U : ℕ) : Bool := s.alive.getD U false

/-- The number of node ids. -/
def size (I : Inst) (s : State) : ℕ := I.n + s.nb

/-- `X` is a surface node (a node of `G/Ω`): an alive node id without a parent. -/
def isSurf (I : Inst) (s : State) (X : ℕ) : Prop :=
  X < s.size I ∧ s.isAlive X = true ∧ s.par X = none

instance (I : Inst) (s : State) (X : ℕ) : Decidable (s.isSurf I X) := by
  unfold isSurf; infer_instance

/-- The surface nodes, in increasing order. -/
def surface (I : Inst) (s : State) : List ℕ :=
  (List.range (s.size I)).filter fun X ↦ s.isSurf I X

/-- The ancestor chain `[x, parent x, …]` with fuel `k`. -/
def ancAux : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | k + 1, x => x :: match s.par x with
    | none => []
    | some p => ancAux k p

/-- The ancestor chain `[x, parent x, …, top x]` (fuel: the length of the parent array, which
bounds the length of every chain of increasing node ids). -/
def anc (x : ℕ) : List ℕ := s.ancAux s.parent.length x

/-- The surface node containing `x`: the last entry of its ancestor chain. -/
def top (x : ℕ) : ℕ := (s.anc x).getLast?.getD x

/-- One round of the ancestor loop on `(current node, chain so far)`. -/
def ancStep (p : ℕ × List ℕ) : ℕ × List ℕ :=
  match s.par p.1 with
  | none => p
  | some q => (q, p.2 ++ [q])

theorem ancAux_of_par_eq_none {x : ℕ} (h : s.par x = none) (k : ℕ) : s.ancAux k x = [x] := by
  cases k <;> simp [ancAux, h]

theorem ancAux_eq_cons (k x : ℕ) : s.ancAux k x = x :: (s.ancAux k x).tail := by
  cases k <;> rfl

/-- The ancestor chain as a loop (for the polynomial-time proof). -/
theorem iterate_ancStep (k x : ℕ) (acc : List ℕ) :
    s.ancStep^[k] (x, acc) = ((s.ancAux k x).getLast?.getD x, acc ++ (s.ancAux k x).tail) := by
  induction k generalizing x acc with
  | zero => simp [ancAux]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases h : s.par x with
    | none => simp [ancStep, h, ih, ancAux_of_par_eq_none]
    | some p =>
      simp only [ancStep, h, ih, ancAux, List.tail_cons]
      rw [ancAux_eq_cons s k p]
      simp [List.getLast?_cons]

theorem anc_eq_iterate (x : ℕ) : s.anc x = (s.ancStep^[s.parent.length] (x, [x])).2 := by
  rw [iterate_ancStep, anc, ancAux_eq_cons s _ x]
  simp

theorem top_eq_iterate (x : ℕ) : s.top x = (s.ancStep^[s.parent.length] (x, [x])).1 := by
  rw [iterate_ancStep]
  rfl

end State

/-! ### Edges in the shrunk graph -/

section Views

variable (I : Inst) (s : State)

/-- The end of the edge `j` whose ancestor chain contains `X` (the first end if neither does). -/
def endIn (j X : ℕ) : ℕ :=
  if X ∈ s.anc (I.edge j).1 then (I.edge j).1 else (I.edge j).2

/-- The surface node at the other end of the edge `j`, seen from the node `X`. -/
def other (j X : ℕ) : ℕ :=
  if X ∈ s.anc (I.edge j).1 then s.top (I.edge j).2 else s.top (I.edge j).1

/-- The surface node matched to `X`. -/
def partner (X : ℕ) : ℕ := other I s ((s.mateE X).getD 0) X

/-- The even parent of the odd node `Z` in the forest: the other end of its tree edge. -/
def treeParent (Z : ℕ) : ℕ := other I s ((s.tedgeE Z).getD 0) Z

/-- The **slack** (reduced cost) `w_π(j) = w_j − ∑_{U ∈ Ω, j ∈ δ(U)} π(U)` of the edge `j`: the
nodes containing exactly one end are those on exactly one of the two ancestor chains. -/
def slack (j : ℕ) : ℤ :=
  (I.w.getD j 0 : ℤ) -
    (((s.anc (I.edge j).1).filter (· ∉ s.anc (I.edge j).2)).map s.pi).sum -
    (((s.anc (I.edge j).2).filter (· ∉ s.anc (I.edge j).1)).map s.pi).sum

/-- The child of the blossom `X` on the ancestor chain of `z` (`z` if there is none). -/
def childToward (X z : ℕ) : ℕ :=
  ((s.anc z).find? fun y ↦ s.par y = some X).getD z

/-- The edge `j` joins an even surface node and a free one. -/
def evenFree (j : ℕ) : Prop :=
  s.top (I.edge j).1 ≠ s.top (I.edge j).2 ∧
    ((s.lab (s.top (I.edge j).1) = 1 ∧ s.lab (s.top (I.edge j).2) = 0) ∨
      (s.lab (s.top (I.edge j).1) = 0 ∧ s.lab (s.top (I.edge j).2) = 1))

instance (j : ℕ) : Decidable (evenFree I s j) := by
  unfold evenFree; infer_instance

/-- The edge `j` joins two distinct even surface nodes. -/
def evenEven (j : ℕ) : Prop :=
  s.top (I.edge j).1 ≠ s.top (I.edge j).2 ∧ s.lab (s.top (I.edge j).1) = 1 ∧
    s.lab (s.top (I.edge j).2) = 1

instance (j : ℕ) : Decidable (evenEven I s j) := by
  unfold evenEven; infer_instance

end Views

/-! ### The dual change -/

section Dual

variable (I : Inst) (s : State)

/-- The matching of `G/Ω` is perfect: every surface node is matched. -/
def isPerfect : Bool := (s.surface I).all fun X ↦ s.mate.getD X 0 ≠ 0

/-- The candidate values of the dual step: the duals of odd blossoms, the slacks of even–free
edges, and half the slacks of even–even edges. -/
def candidates : List ℤ :=
  ((s.surface I).filter fun X ↦ I.n ≤ X ∧ s.lab X = 2).map s.pi ++
    ((List.range I.m).filter fun j ↦ evenFree I s j).map (slack I s) ++
    ((List.range I.m).filter fun j ↦ evenEven I s j).map fun j ↦ slack I s j / 2

/-- The dual step `α`: the least candidate, clamped by `B` (the clamp never fires under the
invariant: weak duality). -/
def alpha : ℤ := min (I.B : ℤ) ((candidates I s).min?.getD I.B)

/-- The dual change: `π += α` on even surface nodes, `π −= α` on odd ones. -/
def dualUpdate (α : ℤ) : State :=
  { s with dual := s.dual.mapIdx fun x d ↦
      if s.isSurf I x then (if s.lab x = 1 then d + α else if s.lab x = 2 then d - α else d)
      else d }

end Dual

/-! ### The events -/

section Events

variable (I : Inst) (s : State)

/-- The root path with fuel `k`: the nodes `[X, Z₁, X₁, …, root]` (alternately even and odd) and
the edges `[mate X, tedge Z₁, mate X₁, …]` between consecutive nodes. -/
def rootPathAux : ℕ → ℕ → List ℕ × List ℕ
  | 0, X => ([X], [])
  | k + 1, X => match s.mateE X with
    | none => ([X], [])
    | some e =>
      let r := rootPathAux k (treeParent I s (partner I s X))
      (X :: partner I s X :: r.1, e :: (s.tedgeE (partner I s X)).getD 0 :: r.2)

/-- The path from the even node `X` to the root of its tree (fuel `n`): its nodes and its edges.
-/
def rootPath (X : ℕ) : List ℕ × List ℕ := rootPathAux I s I.n X

/-- One round of the root path loop on `(current node, nodes so far, edges so far)`. -/
def rootStep (p : ℕ × List ℕ × List ℕ) : ℕ × List ℕ × List ℕ :=
  match s.mateE p.1 with
  | none => p
  | some e => (treeParent I s (partner I s p.1), p.2.1 ++ [partner I s p.1,
      treeParent I s (partner I s p.1)], p.2.2 ++ [e, (s.tedgeE (partner I s p.1)).getD 0])

theorem rootPathAux_of_mateE_eq_none {X : ℕ} (h : s.mateE X = none) (k : ℕ) :
    rootPathAux I s k X = ([X], []) := by
  cases k <;> simp [rootPathAux, h]

theorem rootPathAux_fst_eq_cons (k X : ℕ) :
    (rootPathAux I s k X).1 = X :: (rootPathAux I s k X).1.tail := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [rootPathAux]
    split <;> rfl

/-- The root path as a loop (for the polynomial-time proof). -/
theorem iterate_rootStep (k X : ℕ) (P Es : List ℕ) :
    (rootStep I s)^[k] (X, P, Es) = ((rootPathAux I s k X).1.getLast?.getD X,
      P ++ (rootPathAux I s k X).1.tail, Es ++ (rootPathAux I s k X).2) := by
  induction k generalizing X P Es with
  | zero => simp [rootPathAux]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases h : s.mateE X with
    | none => simp [rootStep, h, ih, rootPathAux_of_mateE_eq_none]
    | some e =>
      simp only [rootStep, h, ih, rootPathAux, List.tail_cons]
      rw [rootPathAux_fst_eq_cons I s k]
      simp [List.getLast?_cons]

theorem rootPath_eq_iterate (X : ℕ) :
    rootPath I s X = (((rootStep I s)^[I.n] (X, [X], [])).2.1,
      ((rootStep I s)^[I.n] (X, [X], [])).2.2) := by
  simp only [iterate_rootStep, rootPath, List.singleton_append, List.nil_append]
  exact Prod.ext (rootPathAux_fst_eq_cons I s _ X) rfl

/-- The ends of the edge `j` lie in trees with the same root. -/
def sameTree (j : ℕ) : Bool :=
  decide ((rootPath I s (s.top (I.edge j).1)).1.getLast? =
    (rootPath I s (s.top (I.edge j).2)).1.getLast?)

/-- **Grow** along the even–free edge `j`: its free end `Y` becomes odd with tree edge `j`, and
the mate of `Y` becomes even. -/
def grow (j : ℕ) : State :=
  let Y := if s.lab (s.top (I.edge j).1) = 1 then s.top (I.edge j).2 else s.top (I.edge j).1
  { s with
    label := (s.label.set Y 2).set (partner I s Y) 1
    tedge := s.tedge.set Y (j + 1) }

/-- The mates after flipping along the root path `P = (nodes, edges)` with the edge `j` attached
at its head: the node at position `i` gets the edge at position `i + i % 2` of `j :: edges`. -/
def flipMates (j : ℕ) (P : List ℕ × List ℕ) (mate : List ℕ) : List ℕ :=
  mate.mapIdx fun x e ↦
    if x ∈ P.1 then (j :: P.2).getD (P.1.idxOf x + P.1.idxOf x % 2) 0 + 1 else e

/-- **Augment** along the even–even edge `j` between different trees: flip the matching along
both root paths (computed in the current state), then reset the forest to the matching (exposed
nodes even, all others free). -/
def augment (j : ℕ) : State :=
  let mate' := flipMates j (rootPath I s (s.top (I.edge j).2))
    (flipMates j (rootPath I s (s.top (I.edge j).1)) s.mate)
  { s with
    mate := mate'
    label := mate'.map fun e ↦ if e = 0 then 1 else 0
    tedge := s.tedge.map fun _ ↦ 0 }

/-- **Shrink** along the even–even edge `j` inside one tree: the circuit of the forest plus `j`
through the first common node `b` of the two root paths becomes a new even blossom `U = n + nb`
with dual `0` and the mate of `b`. Its children are `b, …, X, Y, …` (`X`, `Y` the ends of `j`);
circuit edge `i` joins children `i` and `i + 1`. -/
def shrink (j : ℕ) : State :=
  let PX := rootPath I s (s.top (I.edge j).1)
  let PY := rootPath I s (s.top (I.edge j).2)
  let b := (PX.1.find? (· ∈ PY.1)).getD (s.top (I.edge j).1)
  let ks := (PX.1.take (PX.1.idxOf b + 1)).reverse ++ PY.1.take (PY.1.idxOf b)
  let cs := (PX.2.take (PX.1.idxOf b)).reverse ++ [j] ++ PY.2.take (PY.1.idxOf b)
  { nb := s.nb + 1
    parent := (s.parent.mapIdx fun x p ↦ if x ∈ ks then I.n + s.nb + 1 else p) ++ [0]
    kids := s.kids ++ [ks]
    circ := s.circ ++ [cs]
    alive := s.alive ++ [true]
    dual := s.dual ++ [0]
    mate := s.mate ++ [s.mate.getD b 0]
    label := s.label ++ [1]
    tedge := s.tedge ++ [0] }

/-- The label of the child at position `i` of an expanded blossom whose children are oriented so
that the child entered by the tree edge is at `0` and the child entered by the mate edge at the
even position `q`: odd, even, …, odd on the path `0, …, q`, free beyond. -/
def expLabel (q i : ℕ) : ℕ := if i ≤ q then (if i % 2 = 0 then 2 else 1) else 0

/-- The tree edge (pointer) of the child at position `i` of an expanded blossom (see `expLabel`):
the blossom's tree edge `t` at `0`, the circuit edge `i - 1` at the other odd path positions. -/
def expTedge (t : ℕ) (C : List ℕ) (q i : ℕ) : ℕ :=
  if i = 0 then t + 1 else if i ≤ q ∧ i % 2 = 0 then C.getD (i - 1) 0 + 1 else 0

/-- The mate (pointer) of the child at position `i` of an expanded blossom (see `expLabel`): the
blossom's mate edge `mm` at `q`; the pairs `(0, 1), (2, 3), …, (q - 2, q - 1)` and
`(q + 1, q + 2), …` are matched by the circuit edges between them. -/
def expMate (mm : ℕ) (C : List ℕ) (q i : ℕ) : ℕ :=
  if i = q then mm + 1 else if i < q then C.getD (i - i % 2) 0 + 1
  else C.getD (i - 1 + i % 2) 0 + 1

/-- **Expand** the odd blossom `U` (with dual `0`): its children become surface nodes. Orient the
circuit so that the child `ct` entered by the tree edge is at position `0` and the child `cm`
entered by the mate edge is at an even position `q`; the path `0, …, q` joins the forest
(labels odd, even, …, odd), the remaining children are paired along the circuit and free. -/
def expand (U : ℕ) : State :=
  let t := (s.tedgeE U).getD 0
  let mm := (s.mateE U).getD 0
  let ct := childToward s U (endIn I s t U)
  let cm := childToward s U (endIn I s mm U)
  let i₀ := (s.kidsOf U).idxOf ct
  let rev := decide (((s.kidsOf U).rotate i₀).idxOf cm % 2 = 1)
  let K := orientNodes (s.kidsOf U) i₀ rev
  let C := orientEdges (s.circOf U) i₀ rev
  { s with
    parent := s.parent.mapIdx fun x p ↦ if x ∈ s.kidsOf U then 0 else p
    alive := s.alive.set U false
    label := s.label.mapIdx fun x l ↦
      if x ∈ s.kidsOf U then expLabel (K.idxOf cm) (K.idxOf x) else l
    tedge := s.tedge.mapIdx fun x e ↦
      if x ∈ s.kidsOf U then expTedge t C (K.idxOf cm) (K.idxOf x) else e
    mate := s.mate.mapIdx fun x e ↦
      if x ∈ s.kidsOf U then expMate mm C (K.idxOf cm) (K.idxOf x) else e }

/-- **One event**, in the fixed priority: grow along a tight even–free edge; else shrink or
augment along a tight even–even edge; else expand an odd blossom with dual `0`. -/
def event : State :=
  match (List.range I.m).find? (fun j ↦ evenFree I s j ∧ slack I s j = 0) with
  | some j => grow I s j
  | none =>
    match (List.range I.m).find? (fun j ↦ evenEven I s j ∧ slack I s j = 0) with
    | some j => if sameTree I s j then shrink I s j else augment I s j
    | none =>
      match (s.surface I).find? (fun U ↦ I.n ≤ U ∧ s.lab U = 2 ∧ s.pi U = 0) with
      | some U => expand I s U
      | none => s

end Events

/-! ### The loop -/

section Loop

variable (I : Inst) (s : State)

/-- The initial state: all vertices are exposed even roots with dual `0`. -/
def init : State where
  nb := 0
  parent := List.replicate I.n 0
  kids := List.replicate I.n []
  circ := List.replicate I.n []
  alive := List.replicate I.n true
  dual := List.replicate I.n 0
  mate := List.replicate I.n 0
  label := List.replicate I.n 1
  tedge := List.replicate I.n 0

/-- One iteration (Schrijver's (21)): the identity once the matching of `G/Ω` is perfect. -/
def step₀ : State := if isPerfect I s then s else event I (dualUpdate I s (alpha I s))

/-- Clamp a list of naturals: at most `L` entries, each at most `b`. -/
def clampList (L b : ℕ) (l : List ℕ) : List ℕ := (l.take L).map (min · b)

/-- Clamp a state to the bounds of reachable states (`nb ≤ L`, arrays of length `≤ L`, natural
entries `≤ L + m`, duals in `[-K, K]`); the identity on reachable states. -/
def clampS : State where
  nb := min s.nb I.L
  parent := clampList I.L (I.L + I.m) s.parent
  kids := (s.kids.take I.L).map (clampList I.L (I.L + I.m))
  circ := (s.circ.take I.L).map (clampList I.L (I.L + I.m))
  alive := s.alive.take I.L
  dual := (s.dual.take I.L).map fun z ↦ max (-(I.K : ℤ)) (min (I.K : ℤ) z)
  mate := clampList I.L (I.L + I.m) s.mate
  label := clampList I.L (I.L + I.m) s.label
  tedge := clampList I.L (I.L + I.m) s.tedge

/-- One clamped iteration. -/
def step : State := clampS I (step₀ I s)

/-- The main loop: `fuel` iterations from the initial state. -/
def run : State := (step I)^[I.fuel] (init I)

end Loop

/-! ### The final expansion and the output -/

section Output

variable (I : Inst) (s : State)

/-- From the edge `e` reaching the blossom `X` (one end inside `X`), the edge reaching its child
`d`: `e` itself if `d` contains that end, otherwise the circuit edge pairing `d` with a neighbor,
when the children after the one entered by `e` are paired along the circuit. -/
def descend (e X d : ℕ) : ℕ :=
  let K := s.kidsOf X
  let i₀ := K.idxOf (childToward s X (endIn I s e X))
  let k := (K.idxOf d + K.length - i₀) % K.length
  if k = 0 then e else (s.circOf X).getD ((i₀ + pairPos k) % K.length) 0

/-- The edge matching the vertex `v` in the final perfect matching: walk down the chain of
ancestors from `top v` to `v`, starting with the mate edge of `top v`. -/
def finalMate (v : ℕ) : ℕ :=
  ((s.anc v).reverse.zip (s.anc v).reverse.tail).foldl (fun e p ↦ descend I s e p.1 p.2)
    ((s.mateE (s.top v)).getD 0)

/-- The output: the indicator (aligned with the edges) of the final perfect matching. -/
def output : List Bool :=
  (List.range I.m).map fun j ↦ (List.range I.n).any fun v ↦ finalMate I s v = j

end Output

/-- **Edmonds' weighted blossom algorithm**: relabel, run, expand. -/
def _root_.GraphicTSP.Matching.edmondsAlg (x : MGraph × List ℕ) : List Bool :=
  output (toInst x) (run (toInst x))

/-! ### Ghost views (for the proofs) -/

section Ghost

variable (I : Inst) (s : State)

/-- The vertex set of the node `x`: the vertices whose ancestor chain contains `x`. -/
def State.vertsOf (x : ℕ) : Finset ℕ := (Finset.range I.n).filter fun v ↦ x ∈ s.anc v

/-- The family `Ω`: the alive node ids. -/
def State.omega : List ℕ := (List.range (s.size I)).filter fun x ↦ s.isAlive x

/-- The potential `p(v) = ∑_{U ∋ v} π(U)` of a vertex. -/
def State.pot (v : ℕ) : ℤ := ((s.anc v).map s.pi).sum

/-- The dual solution of a state, for the doubled costs `w`. -/
def certOf : Cert := (s.omega I).map fun x ↦ ((s.vertsOf I x).sort, (s.pi x : ℚ))

/-- The dual solution of a state, for the original costs `c = w / 2`. -/
def certHalf : Cert := (certOf I s).map fun p ↦ (p.1, p.2 / 2)

/-- The number of exposed surface nodes. -/
def exposed : ℕ := ((s.surface I).filter fun X ↦ s.mateE X = none).length

/-- Schrijver's potential `2 |V_even| + |Ω₀|`: twice the number of vertices in even surface
nodes plus the number of surface nodes that are not even. -/
def phi : ℕ := 2 * ((List.range I.n).filter fun v ↦ s.lab (s.top v) = 1).length +
  ((s.surface I).filter fun X ↦ s.lab X ≠ 1).length

/-- The termination measure: it decreases strictly in every iteration on a non-perfect state. -/
def measure : ℕ := exposed I s * (2 * I.n + 1) + (2 * I.n - phi I s)

end Ghost

end GraphicTSP.Matching.Edmonds
