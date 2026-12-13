module

public import GraphicTSP.Main.Select
public import GraphicTSP.Main.Counting
public import GraphicTSP.Main.Constants
public import GraphicTSP.Mass.Spec
public import GraphicTSP.Parity.Spec

/-!
# The solver on reduced graphs (§11.2)

The reduced solver (Definition 11.2) combines the parts' algorithms (gathered in `SolverAlgs`): on a
graph `H` it computes a square-free 2-matching `M` and four candidates,

* `c₀`: the rounding (Theorem 7.1) of the walk cover (Proposition 4.13),
* `c₁`: the repair (Theorem 9.2) of the rounding of the cycle cover of `M` (Lemma 4.21),
* `c₂`: the repair of `M` itself,
* `c₃`: the tour through the six-cycles of `M` (Theorem 10.1),

and keeps the cheapest candidate that passes the runtime check (partial, at most `η n` odd
vertices), with the doubled tree as fallback (`Main.pickBest`). The algorithm makes no case
distinction; only its analysis does.

* `SolverAlgs.reducedSolver`: the solver. `SolverAlgs.reducedSolver_polytime`: it is
  polynomial-time on every input when the parts' algorithms are (`SolverAlgs.PolyTime`).
* `SolverAlgs.Good`: the parts' contracts, specialized to the constants of §11.1.
* **Main result**: `SolverAlgs.boxGuarantee_reducedSolver` (Proposition 11.6). On every reduced
  graph (`ReducedProps K`, Definition 3.3), the solver has the box guarantee `(α, η)`, by the case
  analysis on `D = tsp − n`: `D ≥ δ n` (candidate `c₀`); `D < δ n` and `p ≥ a n` pentagons
  (`c₁`); `D < δ n`, `p < a n` and `Y + v₀ ≥ 2 a n` (`c₂`); otherwise the six-cycles cover all
  but `t n` vertices (`c₃`).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime MGraph

namespace Main

/-! ### The algorithms -/

/-- The algorithms that the reduced solver combines (§11.2), and the odd-count threshold
`num / den` of its runtime check. -/
structure SolverAlgs where
  /-- The walk cover (Proposition 4.13). -/
  wc : MGraph → Cover
  /-- The square-free 2-matching (Proposition 4.20). -/
  sq : MGraph → TwoMatching
  /-- The cycle cover of a 2-matching (Lemma 4.21). -/
  cc : MGraph × TwoMatching → Cover
  /-- The rounding of a cover (Theorem 7.1). -/
  rnd : Bool × MGraph × Cover → List ℕ
  /-- The repair of a multiset into a tour (Theorem 9.2). -/
  rep : MGraph × List ℕ → List ℕ
  /-- The tour through six-cycles (Theorem 10.1). -/
  six : MGraph × List (List ℕ) → List ℕ
  /-- The numerator of the odd-count threshold. -/
  num : ℕ
  /-- The denominator of the odd-count threshold. -/
  den : ℕ

namespace SolverAlgs

variable (P : SolverAlgs)

/-- The four candidates on `H` (Definition 11.2). -/
def cands (H : MGraph) : List (List ℕ) :=
  [P.rnd (true, H, P.wc H),
    P.rep (H, P.rnd (false, H, P.cc (H, P.sq H))),
    P.rep (H, (P.sq H).toSol H),
    P.six (H, hexes (P.sq H))]

/-- **The reduced solver** (Definition 11.2): the cheapest candidate passing the runtime check, and
the doubled tree if none passes. -/
def reducedSolver (H : MGraph) : List ℕ := pickBest H P.num P.den (P.cands H)

/-! ### Polynomial time -/

/-- The parts' algorithms are polynomial-time, with the encodings of their contracts. -/
structure PolyTime : Prop where
  wc : ComputableInPolyTime P.wc encMGraph encCover
  sq : ComputableInPolyTime P.sq encMGraph encTwoMatching
  cc : ComputableInPolyTime P.cc (encPair encMGraph encTwoMatching) encCover
  rnd : ComputableInPolyTime P.rnd (encPair encBool (encPair encMGraph encCover)) encSol
  rep : ComputableInPolyTime P.rep encGraphSol encSol
  six : ComputableInPolyTime P.six (encPair encMGraph encNatLists) encSol
  toSol : ComputableInPolyTime (fun x : MGraph × TwoMatching ↦ x.2.toSol x.1)
    (encPair encMGraph encTwoMatching) encSol

variable {P}

/-- **The reduced solver runs in polynomial time** when the parts' algorithms do. -/
theorem reducedSolver_polytime (h : P.PolyTime) :
    ComputableInPolyTime P.reducedSolver encMGraph encSol := by
  have hH : ComputableInPolyTime (fun H : MGraph ↦ H) encMGraph encMGraph := id'
  have hsq : ComputableInPolyTime (fun H : MGraph ↦ P.sq H) encMGraph encTwoMatching := h.sq
  have c₀ : ComputableInPolyTime (fun H : MGraph ↦ P.rnd (true, H, P.wc H)) encMGraph
      (encList encUnary) :=
    h.rnd.comp ((const true).prod (hH.prod h.wc))
  have hu : ComputableInPolyTime (fun H : MGraph ↦ P.rnd (false, H, P.cc (H, P.sq H))) encMGraph
      (encList encUnary) :=
    h.rnd.comp ((const false).prod (hH.prod (h.cc.comp (hH.prod hsq))))
  have c₁ : ComputableInPolyTime (fun H : MGraph ↦ P.rep (H, P.rnd (false, H, P.cc (H, P.sq H))))
      encMGraph (encList encUnary) :=
    h.rep.comp (hH.prod hu)
  have hts : ComputableInPolyTime (fun H : MGraph ↦ (P.sq H).toSol H) encMGraph
      (encList encUnary) :=
    h.toSol.comp (g := fun H : MGraph ↦ (H, P.sq H)) (hH.prod hsq)
  have c₂ : ComputableInPolyTime (fun H : MGraph ↦ P.rep (H, (P.sq H).toSol H)) encMGraph
      (encList encUnary) :=
    h.rep.comp (hH.prod hts)
  have hhex : ComputableInPolyTime (fun H : MGraph ↦ hexes (P.sq H)) encMGraph encNatLists := by
    unfold hexes
    polytime
  have c₃ : ComputableInPolyTime (fun H : MGraph ↦ P.six (H, hexes (P.sq H))) encMGraph
      (encList encUnary) :=
    h.six.comp (hH.prod hhex)
  have hc : ComputableInPolyTime P.cands encMGraph (encList (encList encUnary)) :=
    cons' c₀ (cons' c₁ (cons' c₂ (cons' c₃ (const []))))
  exact pickBest' P.num P.den hH hc

/-! ### The contracts -/

/-- **The parts' contracts** for the algorithms of `P`, at the constants of §11.1: the walk
cover at `ζ`, the square-free 2-matching at `δ`, the cycle cover and the price of a 2-matching
(`CoversSpec`), the rounding (`MassSpec`), the repair at `q` with constant `C` (`RepairSpec`), the
six-cycles with `t, σ, n₀` (`SixSpec`), and the threshold `num / den = η` of the check. -/
structure Good (K n₀ C : ℕ) (q t σ δ η ζ : ℚ) : Prop where
  den_pos : 0 < P.den
  thr : (P.num : ℚ) / P.den = η
  wc : ∀ G : MGraph, G.IsSimpleConn → 5 ≤ G.card →
    WalkCaseOK G (P.wc G) ∧ ((P.wc G).h : ℚ) ≤ ζ * G.card ∧
      ((P.wc G).L : ℚ) ≤ G.tsp + ζ * G.card
  sq : ∀ G : MGraph, G.IsSimpleConn → 5 ≤ G.card →
    (P.sq G).Valid G ∧ ((P.sq G).paths.length : ℚ) ≤ ((G.tsp : ℚ) - G.card) + δ * G.card
  cc : ∀ (G : MGraph) (M : TwoMatching), G.IsSimpleConn → 5 ≤ G.card → M.Valid G →
    CycleCaseOK G (P.cc (G, M)) ∧ (P.cc (G, M)).h = M.paths.length ∧
      (P.cc (G, M)).L ≤ G.card + 3 * M.paths.length ∧
      (P.cc (G, M)).pent = (M.cycles.filter (·.length = 5)).length
  toSol : ∀ (G : MGraph) (M : TwoMatching), G.IsSimpleConn → M.Valid G →
    G.price (G.mult (M.toSol G)) + M.paths.length + 2 =
        G.card + 2 * (M.cycles.length + M.paths.length) ∧
      G.oddCount (G.mult (M.toSol G)) ≤ 2 * M.paths.length
  rnd : IsRoundAlg P.rnd
  rep : ∀ (G : MGraph) (u : List ℕ), G.IsSimpleConn →
    G.IsTour (G.mult (P.rep (G, u))) ∧
      (G.size (G.mult (P.rep (G, u))) : ℚ) ≤ G.price (G.mult u) + ((G.tsp : ℚ) - G.card) +
        35 * q * G.card + 10 * C * G.oddCount (G.mult u)
  six : ∀ (G : MGraph) (cyc : List (List ℕ)), G.IsSimpleConn →
    G.IsTour (G.mult (P.six (G, cyc))) ∧
      (n₀ < G.card → IsSixFamily G cyc → (G.tsp : ℚ) ≤ (1 + t) * G.card →
        (1 - t) * G.card ≤ 6 * cyc.length →
        (G.size (G.mult (P.six (G, cyc))) : ℚ) ≤ (4 / 3 - σ) * G.card)
  K_ge : 30 ≤ K
  n₀_le : n₀ ≤ K

/-! ### The case analysis -/

/-- The last step of every case (Lemma 11.4): a size at most `4/3 tsp − ν n + η n` is within
`α tsp + η n` for `α = 4/3 − ν/2`, since `tsp ≤ 2n`. -/
theorem le_alpha {α ν η n T X : ℚ} (hα : α = 4 / 3 - ν / 2) (hν : 0 ≤ ν) (hT : T ≤ 2 * n)
    (h : X ≤ 4 / 3 * T - ν * n + η * n) : X ≤ α * T + η * n := by
  have := mul_le_mul_of_nonneg_left hT hν
  subst hα
  linarith

/-- A tour is partial and has no odd vertex. -/
theorem tour_facts {G : MGraph} {m : G.Edge → ℕ} (h : G.IsTour m) {η : ℚ} (hη : 0 ≤ η) :
    G.IsPartial m ∧ (G.oddCount m : ℚ) ≤ η * G.card := by
  refine ⟨h.isPartial, ?_⟩
  rw [h.oddCount_eq_zero, Nat.cast_zero]
  exact mul_nonneg hη (Nat.cast_nonneg _)

variable {K n₀ C : ℕ} {t a g q δ ν α σ η ζ : ℚ}

/-- **The reduced solver has the box guarantee `(α, η)` on every reduced graph**
(Proposition 11.6). -/
theorem boxGuarantee_reducedSolver (hP : P.Good K n₀ C q t σ δ η ζ)
    (hc : Chain t a g q δ ν α σ η ζ C) (H : MGraph) (hH : ReducedProps K H) :
    BoxGuarantee α η H (H.mult (P.reducedSolver H)) := by
  have hsc := hH.simpleConn
  have hWF := hsc.wf
  have hK := hP.K_ge
  have hlarge := hH.large
  have h5 : 5 ≤ H.card := by omega
  -- the basic bounds on `n` and `T = tsp`
  have hn0 : (0 : ℚ) ≤ H.card := Nat.cast_nonneg _
  have hTn : (H.card : ℚ) ≤ H.tsp := by exact_mod_cast hsc.card_le_tsp
  have hT2 : (H.tsp : ℚ) ≤ 2 * H.card := by
    have := tsp_le_two_mul hWF hsc.isConnected
    have : H.tsp ≤ 2 * H.card := by omega
    exact_mod_cast this
  have hC0 : (0 : ℚ) ≤ C := Nat.cast_nonneg C
  have hνn : ν * H.card ≤ g / 2 * H.card := mul_le_mul_of_nonneg_right hc.ν_g hn0
  have hηn : 0 ≤ η * H.card := mul_nonneg hc.η_pos.le hn0
  have hn1 : (0 : ℚ) < H.card := by
    have : 0 < H.card := by omega
    exact_mod_cast this
  have hδn : 0 < δ * H.card := mul_pos hc.δ_pos hn1
  have hgn : g * H.card = 4 * ((84 + 320 * C) * δ * H.card) := by
    rw [hc.δ_eq]; ring
  have hqn : 35 * q * H.card ≤ g / 4 * H.card := mul_le_mul_of_nonneg_right hc.q_le hn0
  have hCδn : 0 ≤ C * δ * H.card := mul_nonneg (mul_nonneg hC0 hc.δ_pos.le) hn0
  -- the four candidates
  have mem₀ : P.rnd (true, H, P.wc H) ∈ P.cands H := by simp [cands]
  have mem₁ : P.rep (H, P.rnd (false, H, P.cc (H, P.sq H))) ∈ P.cands H := by simp [cands]
  have mem₂ : P.rep (H, (P.sq H).toSol H) ∈ P.cands H := by simp [cands]
  have mem₃ : P.six (H, hexes (P.sq H)) ∈ P.cands H := by simp [cands]
  by_cases hD : δ * H.card ≤ (H.tsp : ℚ) - H.card
  · -- `D ≥ δ n`: the walk cover, rounded
    obtain ⟨hwalk, hh, hL⟩ := hP.wc H hsc h5
    obtain ⟨hpart, hodd, hsize⟩ := (hP.rnd.2 K H (P.wc H) hK hH).1 hwalk
    refine boxGuarantee_pickBest hWF hP.den_pos hP.thr mem₀ hpart ?_ ?_
    · have hodd' : (H.oddCount (H.mult (P.rnd (true, H, P.wc H))) : ℚ) ≤ 16 * (P.wc H).h := by
        exact_mod_cast hodd
      have := mul_le_mul_of_nonneg_right (show 16 * ζ ≤ η by linarith [hc.ζ_le, hc.ζ_pos]) hn0
      linarith
    · have h1 := mul_le_mul_of_nonneg_right hc.ν_δ hn0
      have h2 := mul_le_mul_of_nonneg_right hc.ζ_le hn0
      refine le_alpha hc.α_eq hc.ν_pos.le hT2 ?_
      linarith
  · -- `D < δ n`: the square-free 2-matching
    replace hD := lt_of_not_ge hD
    set M := P.sq H
    obtain ⟨hMv, hpaths⟩ := hP.sq H hsc h5
    have hh2 : (M.paths.length : ℚ) ≤ 2 * (δ * H.card) := by linarith
    have hcv := cycleVerts_add_pent (five_le_length hMv)
    have hcp := cycleVerts_add_pathVerts hMv
    have hcle := cycleVerts_le (five_le_length hMv)
    have hag : a * H.card = 54 * (g * H.card) := by rw [hc.a_eq]; ring
    by_cases hp : a * H.card ≤ pent M
    · -- `p ≥ a n`: the cycle cover of `M`, rounded, then repaired
      obtain ⟨hcyc, hCh, hCL, hCp⟩ := hP.cc H M hsc h5 hMv
      obtain ⟨hupart, huodd, husize⟩ := (hP.rnd.2 K H (P.cc (H, M)) hK hH).2 hcyc
      obtain ⟨hrt, hrsize⟩ := hP.rep H (P.rnd (false, H, P.cc (H, M))) hsc
      obtain ⟨hrp, hro⟩ := tour_facts hrt hc.η_pos.le
      refine boxGuarantee_pickBest hWF hP.den_pos hP.thr mem₁ hrp hro ?_
      rw [hupart.price_eq_size] at hrsize
      have hpent : ((P.cc (H, M)).pent : ℚ) = pent M := by rw [hCp]; rfl
      have hCh' : ((P.cc (H, M)).h : ℚ) = M.paths.length := by rw [hCh]
      have hL' : ((P.cc (H, M)).L : ℚ) ≤ H.card + 3 * M.paths.length := by exact_mod_cast hCL
      have huodd' : (H.oddCount (H.mult (P.rnd (false, H, P.cc (H, M)))) : ℚ) ≤
          16 * M.paths.length := by
        rw [← hCh']
        exact_mod_cast huodd
      have h1 := mul_le_mul_of_nonneg_left huodd' (by positivity : (0 : ℚ) ≤ 10 * C)
      have h2 := mul_le_mul_of_nonneg_left hh2 (by positivity : (0 : ℚ) ≤ 160 * C)
      refine le_alpha hc.α_eq hc.ν_pos.le hT2 ?_
      rw [hpent, hCh'] at husize
      linarith
    · replace hp := lt_of_not_ge hp
      by_cases hY : 2 * a * H.card ≤ excess M + pathVerts M
      · -- `p < a n` and `Y + v₀ ≥ 2 a n`: the 2-matching, repaired
        obtain ⟨hprice, hodd⟩ := hP.toSol H M hsc hMv
        obtain ⟨hrt, hrsize⟩ := hP.rep H (M.toSol H) hsc
        obtain ⟨hrp, hro⟩ := tour_facts hrt hc.η_pos.le
        refine boxGuarantee_pickBest hWF hP.den_pos hP.thr mem₂ hrp hro ?_
        have hprice' : (H.price (H.mult (M.toSol H)) : ℚ) + M.paths.length + 2 =
            H.card + 2 * (M.cycles.length + M.paths.length) := by exact_mod_cast hprice
        have hodd' : (H.oddCount (H.mult (M.toSol H)) : ℚ) ≤ 2 * M.paths.length := by
          exact_mod_cast hodd
        have hcv' : (cycleVerts M : ℚ) + pent M = 6 * M.cycles.length + excess M := by
          exact_mod_cast hcv
        have hcp' : (cycleVerts M : ℚ) + pathVerts M = H.card := by exact_mod_cast hcp
        have h1 := mul_le_mul_of_nonneg_left hodd' (by positivity : (0 : ℚ) ≤ 10 * C)
        have h2 := mul_le_mul_of_nonneg_left hh2 (by positivity : (0 : ℚ) ≤ 20 * C)
        refine le_alpha hc.α_eq hc.ν_pos.le hT2 ?_
        linarith
      · -- otherwise the six-cycles of `M` cover all but `t n` vertices
        replace hY := lt_of_not_ge hY
        obtain ⟨hrt, hrsize⟩ := hP.six H (hexes M) hsc
        obtain ⟨hrp, hro⟩ := tour_facts hrt hc.η_pos.le
        refine boxGuarantee_pickBest hWF hP.den_pos hP.thr mem₃ hrp hro ?_
        have hn₀ : n₀ < H.card := by
          have := hP.n₀_le
          omega
        have hcle' : (cycleVerts M : ℚ) ≤ 6 * (hexes M).length + 5 * pent M + 7 * excess M := by
          exact_mod_cast hcle
        have hcp' : (cycleVerts M : ℚ) + pathVerts M = H.card := by exact_mod_cast hcp
        have hv0 : (0 : ℚ) ≤ pathVerts M := Nat.cast_nonneg _
        have htn : 19 * a * H.card ≤ t * H.card := mul_le_mul_of_nonneg_right hc.a_le hn0
        have hδt : δ * H.card ≤ t * H.card := mul_le_mul_of_nonneg_right hc.δ_le hn0
        have hσn : ν * H.card ≤ σ * H.card := mul_le_mul_of_nonneg_right hc.ν_σ hn0
        have hsix := hrsize hn₀ (isSixFamily_hexes hWF.1 hMv) (by linarith) (by linarith)
        refine le_alpha hc.α_eq hc.ν_pos.le hT2 ?_
        linarith

end SolverAlgs

end Main

end GraphicTSP
