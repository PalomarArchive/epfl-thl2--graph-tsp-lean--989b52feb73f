module

public import GraphicTSP.Main.Reduced
public import GraphicTSP.Reduce.Spec
public import GraphicTSP.Found.PolyTime.Euler
public import GraphicTSP.Found.Input.PolyTime
public import GraphicTSP.PolyTime

/-!
# The final combination (§11)

The statement of `GraphicTSP.Challenge.approximation` (Theorem 11.1) from the contracts of the
parts (`approximation_of_specs`): a polynomial-time `(4/3 − ε)`-approximation for graphic TSP on
every connected simple graph, given `FoundSpec`, `ReduceSpec`, `CoversSpec`, `MassSpec`,
`ParitySpec` and `SixSpec`. `Solution.lean` applies it to the parts' theorems.

* **The constants** (§11.1, `Main/Constants.lean`) are obtained in order: `t₀, σ, n₀`
  from `SixSpec`; `q = g / 200` and the repair constant `C` from `RepairSpec q`; `δ, ν`,
  `α = 4/3 − ν/2` and `ξ = ν/4`; `η_A` from `TransferSpec ξ`; `η = η_A / 4`, `ζ = η / 44` and
  `K = max(30, ⌈10 + 128/η_A⌉, n₀)`; the transformer `RS` of `ReduceSpec K`; the covers at `ζ` and
  `δ`; the rounding. Finally `ε = ν / 4`.
* **The reduced solver** (`Main/Reduced.lean`, §11.2) has the box guarantee `(α, η)` on reduced
  graphs (`Main.SolverAlgs.boxGuarantee_reducedSolver`, Proposition 11.6); Lemma 3.5
  (`ReduceSpec`) lifts it to the box guarantee `(α, 2η + 64/(K − 10)) ≤ (α, η_A)` on every simple
  connected graph; Theorem 9.1 (`TransferSpec`) turns it into a tour of size at most
  `(α + ξ) tsp = (4/3 − ε) tsp` (§11.3).
* **The final algorithm** `Main.finalAlg` decodes the input (`Input.mgraphOfInput`), runs the
  transformed solver, and turns the tour into a closed walk (`eulerWalk`). On the input of a
  connected simple graph `G` with `n ≥ 2` the decoded multigraph is `ofSimpleGraph G`, simple and
  connected (`isSimpleConn_ofSimpleGraph`), and the walk is a tour of `G` of the same length
  (`Main.finalAlg_spec`). Polynomial time: `Main.finalAlg_polytime` and
  `runsInPolyTime_of_computableInPolyTime`.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime MGraph

namespace Main

/-! ### The final algorithm -/

/-- **The final algorithm** (§11.3): decode the input, run the tour algorithm `PT` of
Theorem 9.1 around the box `RS S` of Lemma 3.5 around the reduced solver `S`, and turn the tour
into a closed walk. -/
def finalAlg (PT RS : (MGraph → List ℕ) → MGraph → List ℕ) (S : MGraph → List ℕ)
    (x : GraphInput) : List ℕ :=
  (Input.mgraphOfInput x).eulerWalk (PT (RS S) (Input.mgraphOfInput x))

/-- **The final algorithm runs in polynomial time** when the transformed solver does. -/
theorem finalAlg_polytime {PT RS : (MGraph → List ℕ) → MGraph → List ℕ} {S : MGraph → List ℕ}
    (h : ComputableInPolyTime (PT (RS S)) encMGraph encSol) :
    ComputableInPolyTime (finalAlg PT RS S) encGraphInput encVertexList :=
  PolyTime.eulerWalk_polytime_binary.comp
    (g := fun x ↦ (Input.mgraphOfInput x, PT (RS S) (Input.mgraphOfInput x)))
    (Input.mgraphOfInput_polytime.prod (h.comp Input.mgraphOfInput_polytime))

/-- **The output of the final algorithm** on the input of a connected simple graph `G` with
`n ≥ 2` is a tour of `G` of length at most `(α + ξ) tsp G`, as soon as the transformed solver
returns, on every simple connected multigraph, a tour within `(α + ξ) tsp`. -/
theorem finalAlg_spec {PT RS : (MGraph → List ℕ) → MGraph → List ℕ} {S : MGraph → List ℕ}
    {β : ℚ} (h : ∀ G : MGraph, G.IsSimpleConn →
      G.IsTour (G.mult (PT (RS S) G)) ∧ (G.size (G.mult (PT (RS S) G)) : ℚ) ≤ β * G.tsp)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n) (hc : G.Connected) :
    IsTourOutput G (finalAlg PT RS S (graphInput G)) ∧
      ((finalAlg PT RS S (graphInput G)).length : ℚ) ≤ β * tsp G := by
  rw [finalAlg, Input.mgraphOfInput_graphInput G]
  have hWF := wf_ofSimpleGraph G
  have hcard : 2 ≤ (ofSimpleGraph G).card := by rwa [card_ofSimpleGraph]
  obtain ⟨ht, hs⟩ := h _ (isSimpleConn_ofSimpleGraph hn hc)
  refine ⟨(isTourOutput_iff_isTourWalk G).2 (isTourWalk_eulerWalk hWF hcard ht), ?_⟩
  rw [length_eulerWalk hWF hcard ht, ← tsp_ofSimpleGraph G]
  exact hs

/-! ### Numeric facts of the assembly -/

/-- The threshold `η` of the runtime check as a fraction of natural numbers. -/
theorem num_div_den {η : ℚ} (hη : 0 < η) : ((η.num.toNat : ℕ) : ℚ) / (η.den : ℕ) = η := by
  have h : ((η.num.toNat : ℕ) : ℤ) = η.num := Int.toNat_of_nonneg (Rat.num_pos.2 hη).le
  have h' : ((η.num.toNat : ℕ) : ℚ) = (η.num : ℚ) := by exact_mod_cast h
  rw [h', Rat.num_div_den]

/-- `64 / (K − 10) ≤ η_A / 2` for `K ≥ 10 + 128 / η_A` (§11.3). -/
theorem reduce_err_le {ηA : ℚ} (hηA : 0 < ηA) {K : ℕ} (hK : ⌈10 + 128 / ηA⌉₊ ≤ K) :
    2 * (ηA / 4) + 64 / ((K : ℚ) - 10) ≤ ηA := by
  have h1 : 10 + 128 / ηA ≤ (K : ℚ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hK)
  have h128 : 0 < 128 / ηA := by positivity
  have hpos : 0 < (K : ℚ) - 10 := by linarith
  have h2 : 64 / ((K : ℚ) - 10) ≤ ηA / 2 := by
    rw [div_le_iff₀ hpos]
    have h3 : ηA / 2 * (128 / ηA) ≤ ηA / 2 * ((K : ℚ) - 10) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : ηA / 2 * (128 / ηA) = 64 := by
      field_simp
      ring
    linarith
  linarith

end Main

open Main

/-- **Graphic TSP below `4/3`, from the contracts of the parts** (Theorem 11.1): for some
constant `ε > 0`, a polynomial-time algorithm that outputs, on every connected simple graph `G`
with at least two vertices, a tour of `G` of length at most `(4/3 − ε) tsp G`. This is the
statement of `Challenge.approximation`. The hypothesis `FoundSpec` (the statements of §2) is not
used: the other parts and this file use the theorems of the foundation directly. -/
theorem approximation_of_specs (_hF : FoundSpec) (hR : ReduceSpec) (hC : CoversSpec)
    (hM : MassSpec) (hP : ParitySpec) (hS : SixSpec) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ A : GraphInput → List ℕ, RunsInPolyTime encGraphInput encVertexList A ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 2 ≤ n → G.Connected →
        IsTourOutput G (A (graphInput G)) ∧
          ((A (graphInput G)).length : ℝ) ≤ (4 / 3 - ε) * tsp G := by
  obtain ⟨hT, hRep⟩ := hP
  -- step (1) of §11.1: `t₀, σ, n₀` and the six-cycle algorithm (Theorem 10.1)
  obtain ⟨t₀, σ, ht₀, hσ, n₀, six, hsixP, hsix⟩ := hS
  -- step (2): the repair at `q` (Theorem 9.2), with its constant `C`
  obtain ⟨C, -, rep, hrepP, hrep⟩ := hRep (qC t₀) (q_pos ht₀) (q_lt t₀)
  -- step (2): `ν`, `α = 4/3 − ν/2`, `ξ = ν/4`
  have hν := nu_pos ht₀ hσ C
  -- step (3): the transfer at `ξ` (Theorem 9.1)
  obtain ⟨ηA, hηA, PT, hPTP, hPT⟩ := hT (νC t₀ σ C / 4) (by positivity)
  -- step (3): `η = η_A / 4`, `ζ = η / 44`, `K`
  have hη : 0 < ηA / 4 := by positivity
  have hK30 : 30 ≤ max 30 (max ⌈10 + 128 / ηA⌉₊ n₀) := le_max_left _ _
  -- step (4): the reduction at `K`, the covers, the rounding
  obtain ⟨RS, hRSP, hRS⟩ := hR _ hK30
  obtain ⟨hwc, hsq, ⟨cc, hccP, hcc⟩, htoSolP, htoSol, -⟩ := hC
  obtain ⟨wc, hwcP, hwc⟩ := hwc (ηA / 4 / 44) (by positivity)
  obtain ⟨sq, hsqP, hsq⟩ := hsq (δC t₀ C) (δC_pos ht₀ C)
  obtain ⟨rnd, hrnd⟩ := hM
  -- the six-cycle contract at `t = min(t₀, 1/1000) ≤ t₀`
  have hsix' : ∀ (G : MGraph) (cyc : List (List ℕ)), G.IsSimpleConn →
      G.IsTour (G.mult (six (G, cyc))) ∧
        (n₀ < G.card → IsSixFamily G cyc → (G.tsp : ℚ) ≤ (1 + tC t₀) * G.card →
          (1 - tC t₀) * G.card ≤ 6 * cyc.length →
          (G.size (G.mult (six (G, cyc))) : ℚ) ≤ (4 / 3 - σ) * G.card) := by
    intro G cyc hG
    refine ⟨(hsix G cyc hG).1, fun h1 h2 h3 h4 ↦ (hsix G cyc hG).2 h1 h2 ?_ ?_⟩
    · have := mul_le_mul_of_nonneg_right (min_le_left t₀ (1 / 1000)) (Nat.cast_nonneg G.card)
      unfold tC at h3
      linarith
    · have := mul_le_mul_of_nonneg_right (min_le_left t₀ (1 / 1000)) (Nat.cast_nonneg G.card)
      unfold tC at h4
      linarith
  -- the reduced solver and its box guarantee on reduced graphs
  let P : SolverAlgs := ⟨wc, sq, cc, rnd, rep, six, (ηA / 4).num.toNat, (ηA / 4).den⟩
  have hPpoly : P.PolyTime := ⟨hwcP, hsqP, hccP, hrnd.1, hrepP, hsixP, htoSolP⟩
  have hgood : P.Good (max 30 (max ⌈10 + 128 / ηA⌉₊ n₀)) n₀ C (qC t₀) (tC t₀) σ (δC t₀ C)
      (ηA / 4) (ηA / 4 / 44) :=
    ⟨Rat.den_pos _, num_div_den hη, hwc, hsq, hcc, htoSol, hrnd, hrep, hsix', hK30,
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have hbox := SolverAlgs.boxGuarantee_reducedSolver hgood (chain ht₀ hσ C hη)
  -- Lemma 3.5: the box guarantee `(α, η_A)` on every simple connected graph
  have hbox' : ∀ G : MGraph, G.IsSimpleConn →
      BoxGuarantee (αC t₀ σ C) ηA G (G.mult (RS P.reducedSolver G)) := fun G hG ↦
    (hRS (αC t₀ σ C) (ηA / 4) P.reducedSolver (alpha_ge t₀ σ C) (alpha_le ht₀ hσ C) hη.le hbox G
      hG).mono (reduce_err_le hηA ((le_max_left _ _).trans (le_max_right _ _)))
  -- Theorem 9.1: a tour within `(α + ξ) tsp`
  have hfin := hPT (αC t₀ σ C) (RS P.reducedSolver) (one_le_alpha t₀ σ C) (alpha_le ht₀ hσ C) hbox'
  refine ⟨((νC t₀ σ C / 4 : ℚ) : ℝ), by exact_mod_cast (by positivity : (0 : ℚ) < νC t₀ σ C / 4),
    finalAlg PT RS P.reducedSolver,
    runsInPolyTime_of_computableInPolyTime
      (finalAlg_polytime (hPTP _ (hRSP _ (SolverAlgs.reducedSolver_polytime hPpoly)))),
    fun n G hn hc ↦ ?_⟩
  obtain ⟨hout, hlen⟩ := finalAlg_spec hfin G hn hc
  refine ⟨hout, ?_⟩
  have hβ : αC t₀ σ C + νC t₀ σ C / 4 = 4 / 3 - νC t₀ σ C / 4 := by
    unfold αC
    ring
  rw [hβ] at hlen
  have h := (Rat.cast_le (K := ℝ)).2 hlen
  push_cast at h ⊢
  exact h

end GraphicTSP
