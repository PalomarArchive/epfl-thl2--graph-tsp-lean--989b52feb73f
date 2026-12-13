module

public import GraphicTSP.Found.Spec
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Basic.Real.Basic

/-!
# Six: paths through six-cycles (§10)

The statements of §10.

* `IsSixFamily G cyc`: vertex-disjoint six-cycles of `G`.
* `SixSpec` (Theorem 10.1, used by `Main`): some `t, σ > 0`, `n₀` and a polynomial-time `S` that
  always returns a tour of a simple connected graph, of size at most `(4/3 − σ) n` when `n > n₀`,
  the family is valid, `tsp ≤ (1 + t) n` and the six-cycles cover at least `(1 − t) n` vertices.
  `Main` solves graphs with at most `n₀` vertices otherwise: its reduced graphs have more than
  `3K + 10 ≥ n₀` vertices.
* `PartitionCor`: the partition corollary (Corollary 10.15) of the path lemma (Lemma 10.3), the
  only consequence of the path lemma that the proof of Theorem 10.1 uses.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM

/-- `cyc` is a family of vertex-disjoint six-cycles of `G` (vertex lists in cyclic order). -/
def IsSixFamily (G : MGraph) (cyc : List (List ℕ)) : Prop :=
  (∀ c ∈ cyc, c.length = 6 ∧ (c ++ c.take 1).IsChain G.Adj) ∧ cyc.flatten.Nodup ∧
    cyc.flatten ⊆ G.verts

/-- **Theorem 10.1** (graphs almost covered by six-cycles). -/
def SixSpec : Prop :=
  ∃ t σ : ℚ, 0 < t ∧ 0 < σ ∧ ∃ n₀ : ℕ, ∃ S : MGraph × List (List ℕ) → List ℕ,
    ComputableInPolyTime S (encPair encMGraph encNatLists) encSol ∧
      ∀ (G : MGraph) (cyc : List (List ℕ)), G.IsSimpleConn →
        G.IsTour (G.mult (S (G, cyc))) ∧
          (n₀ < G.card → IsSixFamily G cyc → (G.tsp : ℚ) ≤ (1 + t) * G.card →
            (1 - t) * G.card ≤ 6 * cyc.length →
            (G.size (G.mult (S (G, cyc))) : ℚ) ≤ (4 / 3 - σ) * G.card)

/-! ### The partition corollary (Corollary 10.15) -/

/-- The turn `x → y → z` is good for the labels `lab` (labels of the edge `yx` and `yz` at `y`
differ by other than three). -/
def goodTurn {V : Type} (lab : V → V → ZMod 6) (x y z : V) : Prop := lab y x - lab y z ≠ 3

open Classical in
/-- The number of good turns of the path `p` (Definition 10.2). -/
noncomputable def goodTurns {V : Type} (lab : V → V → ZMod 6) (p : List V) : ℕ :=
  ((List.range p.length).filter fun i ↦ decide (0 < i ∧ i + 1 < p.length ∧ ∃ x y z : V,
    p[i - 1]? = some x ∧ p[i]? = some y ∧ p[i + 1]? = some z ∧ goodTurn lab x y z)).length

/-- **The partition corollary** (Corollary 10.15): for maximum degree `D` and density `d > 0` there
are `γ > 0` and `L₀` such that for every `L ≥ L₀` some `K` works: in every labeled graph and active
set `W` of maximum degree at most `D`, either some path inside `W` with at most `L + 1` vertices has
at least `γ L` good turns, or `W` splits into classes of at most `K` vertices with at most `d |W|`
edges of `Q[W]` between different classes. -/
def PartitionCor : Prop :=
  ∀ (D : ℕ) (d : ℝ), 0 < d → ∃ γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ K : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
      (lab : V → V → ZMod 6) (W : Finset V),
      (∀ x ∈ W, (W.filter (Q.Adj x)).card ≤ D) →
      (∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain Q.Adj ∧ (∀ x ∈ p, x ∈ W) ∧
          p.length ≤ L + 1 ∧ γ * L ≤ goodTurns lab p) ∨
      ∃ part : V → ℕ, (∀ i, (W.filter fun x ↦ part x = i).card ≤ K) ∧
        (((W ×ˢ W).filter fun xy ↦ Q.Adj xy.1 xy.2 ∧ part xy.1 ≠ part xy.2).card : ℝ) ≤
          2 * d * W.card

end GraphicTSP
