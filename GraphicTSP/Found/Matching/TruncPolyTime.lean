module

public import GraphicTSP.Found.Matching.TruncDefs
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold

/-!
# Polynomial-time certificates for the truncation

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
glue code of `Found/Matching/TruncDefs.lean`: the truncation `trunc` of a multigraph, the two
matching instances `truncInput` and `bsssInput`, and the two algorithms `joinVia A` and
`bsssVia A` built from a polynomial-time matching algorithm `A`. Vertex numbers, costs and counts
are unary, as in `encMGraph` and `encWeighted`.

* Multigraphs: `verts'`, `edges'`, `mk'` move between `MGraph` and its pair of lists (the
  encodings agree by definition).
* The pieces: `ports_polytime`, `portVertex_polytime` (unary division and remainder by `2`),
  `portsAt_polytime`, `triangle_polytime`, `portEdges_polytime`, `triangleEdges_polytime`,
  `trunc_polytime`, and `sum_polytime` (the sum of a unary list is the length of the concatenated
  unary words), each with a composable `@[fun_prop]` form.
* Main results: `truncInput_polytime`, `bsssInput_polytime`, `joinVia_polytime`,
  `bsssVia_polytime`.
-/

@[expose] public section

namespace GraphicTSP.Matching

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Edge lists, with vertex numbers in unary. -/
abbrev encEdges : List (ℕ × ℕ) ↪ List Bool := encList (encPair encUnary encUnary)

/-- A multigraph as its pair of lists (the same encoding). -/
theorem toPair_polytime : ComputableInPolyTime MGraph.toPair encMGraph
    (encPair (encList encUnary) encEdges) :=
  .of_eq fun _ ↦ rfl

/-- The vertex list of a computed multigraph. -/
@[fun_prop]
theorem verts' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).verts) input (encList encUnary) :=
  ((fst _ _).comp toPair_polytime).comp hf

/-- The edge list of a computed multigraph. -/
@[fun_prop]
theorem edges' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).edges) input encEdges :=
  ((snd _ _).comp toPair_polytime).comp hf

/-- A multigraph from its pair of lists (the same encoding). -/
theorem mk_polytime : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℕ) ↦ MGraph.mk p.1 p.2)
    (encPair (encList encUnary) encEdges) encMGraph :=
  .of_eq fun _ ↦ rfl

/-- A multigraph built from computed lists. -/
@[fun_prop]
theorem mk' {f : α → List ℕ} {g : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input (encList encUnary))
    (hg : ComputableInPolyTime g input encEdges) :
    ComputableInPolyTime (fun a ↦ MGraph.mk (f a) (g a)) input encMGraph :=
  mk_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The ports of a multigraph. -/
theorem ports_polytime : ComputableInPolyTime ports encMGraph (encList encUnary) := by
  unfold ports
  polytime

/-- The edge of a port (with the fallback `(0, 0)`). -/
theorem edgeAt_polytime : ComputableInPolyTime
    (fun p : MGraph × ℕ ↦ p.1.edges.getD (p.2 / 2) (0, 0))
    (encPair encMGraph encUnary) (encPair encUnary encUnary) :=
  listGetDWithInput (edges' (fst _ _)) (by polytime) (0, 0)

/-- Whether a port is the first end of its edge. -/
theorem even_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ decide (p.2 % 2 = 0))
    (encPair encMGraph encUnary) encBool := by
  polytime

/-- The vertex at a port. -/
theorem portVertex_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ portVertex p.1 p.2)
    (encPair encMGraph encUnary) encUnary := by
  unfold portVertex
  exact (ComputableInPolyTime.ite_decide even_polytime
    ((fst _ _).comp edgeAt_polytime) ((snd _ _).comp edgeAt_polytime))

/-- Composable form of `ports`. -/
@[fun_prop]
theorem ports' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ ports (f a)) input (encList encUnary) :=
  ports_polytime.comp hf

/-- Composable form of `portVertex`. -/
@[fun_prop]
theorem portVertex' {f : α → MGraph} {g : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ portVertex (f a) (g a)) input encUnary :=
  portVertex_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The ports at a vertex. -/
theorem portsAt_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ portsAt p.1 p.2)
    (encPair encMGraph encUnary) (encList encUnary) := by
  unfold portsAt
  polytime

/-- Composable form of `portsAt`. -/
@[fun_prop]
theorem portsAt' {f : α → MGraph} {g : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ portsAt (f a) (g a)) input (encList encUnary) :=
  portsAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The triangle on the first three entries of a list. -/
theorem triangle_polytime : ComputableInPolyTime triangle (encList encUnary) encEdges := by
  unfold triangle
  polytime

/-- Composable form of `triangle`. -/
@[fun_prop]
theorem triangle' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ triangle (f a)) input encEdges :=
  triangle_polytime.comp hf

/-- The port edges of the truncation. -/
theorem portEdges_polytime : ComputableInPolyTime portEdges encMGraph encEdges := by
  unfold portEdges
  polytime

/-- The triangle edges of the truncation. -/
theorem triangleEdges_polytime : ComputableInPolyTime triangleEdges encMGraph encEdges := by
  unfold triangleEdges
  polytime

/-- **The truncation** is computed in polynomial time. -/
theorem trunc_polytime : ComputableInPolyTime trunc encMGraph encMGraph := by
  unfold trunc
  have h1 := portEdges_polytime
  have h2 := triangleEdges_polytime
  polytime

/-- Composable form of `trunc`. -/
@[fun_prop]
theorem trunc' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ trunc (f a)) input encMGraph :=
  trunc_polytime.comp hf

/-- The sum of a list of naturals is the length of the concatenated unary words. -/
theorem sum_eq_length_flatMap (l : List ℕ) :
    l.sum = (l.flatMap fun n ↦ List.replicate n true).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, List.sum_cons, ih]

/-- The sum of a list of unary naturals. -/
theorem sum_polytime : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
  have h : (List.sum : List ℕ → ℕ) = fun l ↦ (l.flatMap fun n ↦ List.replicate n true).length :=
    funext sum_eq_length_flatMap
  rw [h]
  exact (length_list encBool).comp (flatMapWithInput (f := fun _ n ↦ List.replicate n true)
    id' (replicate (snd _ _) (const true)))

/-- Composable form of `sum`. -/
@[fun_prop]
theorem sum' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).sum) input encUnary :=
  sum_polytime.comp hf

/-- `encWeighted`, unfolded. -/
theorem encWeighted_eq : encWeighted = encPair encMGraph (encList encUnary) := rfl

/-- The matching instance of a minimum `V(K)`-join is computed in polynomial time. -/
theorem truncInput_polytime : ComputableInPolyTime truncInput encWeighted encWeighted := by
  rw [encWeighted_eq]
  unfold truncInput truncCost
  polytime

/-- The matching instance of the Boyd–Sitters–van der Ster–Stougie step is computed in
polynomial time. -/
theorem bsssInput_polytime : ComputableInPolyTime bsssInput encWeighted encWeighted := by
  rw [encWeighted_eq]
  unfold bsssInput truncCost
  polytime

/-- `joinVia A` runs in polynomial time when `A` does. -/
theorem joinVia_polytime {A : MGraph × List ℕ → List Bool}
    (hA : ComputableInPolyTime A encWeighted encBoolList) :
    ComputableInPolyTime (joinVia A) encWeighted encBoolList := by
  have h : ComputableInPolyTime (fun x ↦ A (truncInput x)) encWeighted (encList encBool) :=
    hA.comp truncInput_polytime
  rw [encWeighted_eq] at h ⊢
  unfold joinVia
  have hm : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ x.1.edges.length)
      (encPair encMGraph (encList encUnary)) encUnary := by
    polytime
  exact (ComputableInPolyTime.listTakeWithInput h hm)

/-- `bsssVia A` runs in polynomial time when `A` does. -/
theorem bsssVia_polytime {A : MGraph × List ℕ → List Bool}
    (hA : ComputableInPolyTime A encWeighted encBoolList) :
    ComputableInPolyTime (bsssVia A) encWeighted encBoolList := by
  have h : ComputableInPolyTime (fun x ↦ A (bsssInput x)) encWeighted (encList encBool) :=
    hA.comp bsssInput_polytime
  rw [encWeighted_eq] at h ⊢
  unfold bsssVia
  have hm : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ x.1.edges.length)
      (encPair encMGraph (encList encUnary)) encUnary := by
    polytime
  exact (ComputableInPolyTime.listTakeWithInput h hm)

end GraphicTSP.Matching
