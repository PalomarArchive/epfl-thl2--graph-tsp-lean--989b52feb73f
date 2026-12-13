module

public import GraphicTSP.Found.Graph.Ops
public import GraphicTSP.Found.Sol.PolyTime

/-!
# Polynomial-time certificates: graph operations

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
graph operations of `Found/Spec.lean` (lemmas in `Found/Graph/Ops.lean`). Vertex numbers, edge
indices and multiplicities are unary (`encMGraph`, `encUnaryList`).

* **Main results**: `insideIdx_polytime`, `induce_polytime`, `liftSol_polytime`,
  `restrictSol_polytime`, `sub_polytime`, `addEdges_polytime`, `bdry_polytime`, each with a
  composable `@[fun_prop]` form (`insideIdx'`, `induce'`, `liftSol'`, `restrictSol'`, `sub'`,
  `addEdges'`, `bdry'`).
* Edge lists are read with `MGraph.endsN` (`getD_edges_eq_endsN`), which has a rule of its own.
-/

@[expose] public section

namespace GraphicTSP.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- A graph with a list of numbers (vertices or multiplicities). -/
abbrev encGL : MGraph × List ℕ ↪ List Bool := encPair encMGraph (encList encUnary)

/-- A graph with two lists of numbers. -/
abbrev encGLL : MGraph × List ℕ × List ℕ ↪ List Bool :=
  encPair encMGraph (encPair (encList encUnary) (encList encUnary))

theorem getD_edges_eq_endsN (G : MGraph) (i : ℕ) : G.edges.getD i (0, 0) = G.endsN i := rfl

/-! ### Inside edges and induced subgraphs -/

theorem insideIdx_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.insideIdx p.2) encGL
      (encList encUnary) := by
  unfold MGraph.insideIdx
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem insideIdx' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).insideIdx (g a)) input (encList encUnary) :=
  insideIdx_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **The induced subgraph** is computed in polynomial time. -/
theorem induce_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.induce p.2) encGL encMGraph := by
  unfold MGraph.induce
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem induce' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).induce (g a)) input encMGraph :=
  induce_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **The lift of a solution** of `G.induce U` is computed in polynomial time. -/
theorem liftSol_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦ p.1.liftSol p.2.1 p.2.2) encGLL
      (encList encUnary) := by
  unfold MGraph.liftSol
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem liftSol' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).liftSol (g a) (h a)) input (encList encUnary) :=
  liftSol_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-- **The restriction of a solution** to `G.induce U` is computed in polynomial time. -/
theorem restrictSol_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦ p.1.restrictSol p.2.1 p.2.2) encGLL
      (encList encUnary) := by
  unfold MGraph.restrictSol
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem restrictSol' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).restrictSol (g a) (h a)) input (encList encUnary) :=
  restrictSol_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-! ### Subgraphs, added edges, boundaries -/

/-- **The subgraph from vertex and edge lists** is computed in polynomial time. -/
theorem sub_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦ p.1.sub p.2.1 p.2.2) encGLL
      encMGraph := by
  unfold MGraph.sub
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem sub' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).sub (g a) (h a)) input encMGraph :=
  sub_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-- **Adding edges** is computed in polynomial time. -/
theorem addEdges_polytime :
    ComputableInPolyTime (fun p : MGraph × List (ℕ × ℕ) ↦ p.1.addEdges p.2)
      (encPair encMGraph (encList encDart)) encMGraph := by
  unfold MGraph.addEdges
  polytime

@[fun_prop]
theorem addEdges' {f : α → MGraph} {g : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ (f a).addEdges (g a)) input encMGraph :=
  addEdges_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **The boundary** is computed in polynomial time. -/
theorem bdry_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.bdry p.2) encGL (encList encUnary) := by
  unfold MGraph.bdry
  polytime

@[fun_prop]
theorem bdry' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).bdry (g a)) input (encList encUnary) :=
  bdry_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

end GraphicTSP.PolyTime
