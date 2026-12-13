module

public import GraphicTSP.Found.Spec

/-!
# Reductions: reduced graphs and the reduction (§3, Definition 3.3 and Lemma 3.5)

The interface of `Reduce`.

* `ellW`, `uW`: the prices `ℓ(W)` and `u(W)` of Definition 3.1 (with `MGraph.cW`, `c_W(X)`, from
  `Found/Spec.lean`).
* `ReducedProps K G` (Definition 3.3): exactly the properties of reduced graphs that the later
  sections use: simple and connected with more than `3K + 10` vertices, no cut vertex, small
  boundaries (with the constant `30` only, Lemma 3.12), and no cheap contraction.
* `ReduceSpec`: Lemma 3.5 as a transformer of solvers. A polynomial-time solver with the box
  guarantee on reduced graphs becomes one with a slightly weaker box guarantee on every simple
  connected graph. The reduction has no cut-vertex move, splits into induced sides, solves graphs
  with up to `3K + 10` vertices exactly, and recurses through `Tree.evalTree`.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

namespace MGraph

variable (G : MGraph)

/-- `ℓ(W)` (Definition 3.1): the least size of a multiset of edges inside `W` whose odd vertices
are in `∂W` and every vertex of which is linked to `∂W`. -/
noncomputable def ellW (W : List ℕ) : ℕ :=
  sInf {k | ∃ m : G.Edge → ℕ, G.InsideOn m W ∧
    (∀ v ∈ W, G.degOf m v % 2 = 1 → v ∈ G.bdry W) ∧
    (∀ v ∈ W, ∃ b ∈ G.bdry W, G.Linked (fun e ↦ 0 < m e) v b) ∧ G.size m = k}

/-- `u(W)` (Definition 3.1): the largest exact cost `c_W(X)` over even subsets `X` of `∂W`. -/
noncomputable def uW (W : List ℕ) : ℕ :=
  sSup {k | ∃ X : List ℕ, X.Nodup ∧ X ⊆ G.bdry W ∧ Even X.length ∧ G.cW W X = k}

end MGraph

/-- The properties of **reduced graphs** used downstream ((R1)–(R4) of Definition 3.3), for the
parameter `K ≥ 30`. -/
structure ReducedProps (K : ℕ) (G : MGraph) : Prop where
  /-- Simple, connected, at least two vertices (R1). -/
  simpleConn : G.IsSimpleConn
  /-- More than `3K + 10` vertices (R1): smaller graphs are solved exactly by the reduction. -/
  large : 3 * K + 10 < G.card
  /-- No cut vertex (R2). -/
  twoConn : ∀ v ∈ G.verts, (G.induce (G.verts.erase v)).IsConnected
  /-- Small boundaries (R3, Lemma 3.12): a connected `W` with at most half of the vertices
  whose boundary lies in a connected set of at most five of its vertices has at most 30 vertices. -/
  smallBdry : ∀ W S : List ℕ, W.Nodup → W ⊆ G.verts → G.ConnSet W → 2 * W.length ≤ G.card →
    S ⊆ W → G.ConnSet S → S.length ≤ 5 → G.bdry W ⊆ S → W.length ≤ 30
  /-- No cheap contraction (R4): `131 ℓ(W) < 100 u(W)` for connected proper `W` with
  `2 ≤ |W| ≤ 30`. -/
  noCheap : ∀ W : List ℕ, W.Nodup → W ⊆ G.verts → G.ConnSet W → 2 ≤ W.length →
    W.length ≤ 30 → (∃ v ∈ G.verts, v ∉ W) → 131 * G.ellW W < 100 * G.uW W

/-- **Lemma 3.5**. For every `K ≥ 30` there is a transformer `RS` of solvers that keeps
polynomial time, such that for `131/100 ≤ α ≤ 2` and `τ ≥ 0`, if `S` has the box guarantee
`(α, τ)` on reduced graphs, then `RS S` has the box guarantee `(α, 2τ + 64/(K − 10))` on every
simple connected graph. (The bounds `τ (2n − K)₊` and `β (2n − K)₊` of Lemma 3.16, with
`β = max(τ, 32/(K − 10))`, are bounded by `2τn` and `(2τ + 64/(K − 10)) n`.) -/
def ReduceSpec : Prop :=
  ∀ K : ℕ, 30 ≤ K → ∃ RS : (MGraph → List ℕ) → MGraph → List ℕ,
    (∀ S, ComputableInPolyTime S encMGraph encSol → ComputableInPolyTime (RS S) encMGraph encSol) ∧
      ∀ (α τ : ℚ) (S : MGraph → List ℕ), 131 / 100 ≤ α → α ≤ 2 → 0 ≤ τ →
        (∀ G, ReducedProps K G → BoxGuarantee α τ G (G.mult (S G))) →
        ∀ G : MGraph, G.IsSimpleConn →
          BoxGuarantee α (2 * τ + 64 / ((K : ℚ) - 10)) G (G.mult (RS S G))

end GraphicTSP
