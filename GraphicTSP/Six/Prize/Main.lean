module

public import GraphicTSP.Six.Prize.FewPaths

/-!
# Graphs almost covered by six-cycles (Theorem 10.1)

`six_main`: from `RepairSpec` and `PartitionCor`, some `t, σ > 0`, `n₀`, parameters and two
polynomial-time repairs `R₀, R₁` make `sixAlg` return a tour of every simple connected graph, of
size at most `(4/3 − σ) n` when `n > n₀`, the family is valid, `tsp ≤ (1 + t) n` and the six-cycles
cover at least `(1 − t) n` vertices.

Constants (§10.8): `q₀ = 10⁻⁶` gives `C₀, R₀`; `κ = 40 C₀` (`uNum = 1`, `uDen = κ`);
`d = 1 / (10⁴ κ)` (also the threshold on the selected cycles); `PartitionCor 12 d` gives `γ, L₀`;
`q₁ < min (γ d / 10⁴, 1/10)` gives `C₁, R₁`; `L = L₀ + ⌈40 C₁ / γ⌉ + 1` gives `K`;
`G₀ = ⌈γ L⌉ ≥ 40 C₁`; `t < min (γ d / 1000, d / 10)`, `σ < min (1/1000, γ d / 56)`, `n₀ = 700 κ`.

* Many paths (at least `d N` selected cycles, `many_arith`): with `T` good turns,
  `size ≤ 2n − 4N − T/2 + tn + 35 q₁ n` and `γ d N ≤ 2T`.
* Few paths (`few_arith`, `few_final`): `few_core` and `n > 700 κ` force `N ≤ 50 |cov|`, so
  `size ≤ 2n − 4N − N/100 + tn + 35 q₀ n`.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph Turing.MultiTapeTM

variable {G : MGraph} {cyc : List (List ℕ)} {prm : SixParams} {R₀ R₁ : MGraph × List ℕ → List ℕ}

/-! ### The output of the algorithm -/

/-- The output is one of the two repaired candidates. -/
theorem sixAlg_cases :
    sixAlg prm R₀ R₁ (G, cyc) = R₁ (G, walksSol G (manyWalks G (validate G cyc) prm)) ∨
      sixAlg prm R₀ R₁ (G, cyc) = R₀ (G, walksSol G (fewWalks G (validate G cyc) prm)) := by
  unfold sixAlg
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The output is the shorter of the two repaired candidates. -/
theorem size_sixAlg_le :
    G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) ≤
        G.size (G.mult (R₁ (G, walksSol G (manyWalks G (validate G cyc) prm)))) ∧
      G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) ≤
        G.size (G.mult (R₀ (G, walksSol G (fewWalks G (validate G cyc) prm)))) := by
  simp only [← solSize_eq]
  unfold sixAlg
  dsimp only
  split_ifs with h
  · exact ⟨le_rfl, h⟩
  · exact ⟨by omega, le_rfl⟩

/-! ### Arithmetic -/

/-- **Many paths, arithmetic.** -/
theorem many_arith {n N T P odd sel tsp size price t q σ C γ d L G₀ : ℝ}
    (hn0 : 0 ≤ n) (hP0 : 0 ≤ P) (hγ : 0 < γ) (hd : 0 < d) (hL1 : 1 ≤ L) (hC0 : 0 ≤ C)
    (hsize : size ≤ price + (tsp - n) + 35 * q * n + 10 * C * odd)
    (hprice : price + T + 4 * N ≤ 2 * n) (hodd : odd ≤ 2 * P) (hG₀P : G₀ * P ≤ T)
    (hsel : G₀ * sel ≤ (L + 1) * T) (h40 : 40 * C ≤ G₀) (hγL : γ * L ≤ G₀)
    (hseld : d * N ≤ sel) (hsel0 : 0 ≤ sel) (htsp : tsp ≤ (1 + t) * n)
    (hN6 : (1 - t) * n ≤ 6 * N) (ht1 : t ≤ 1 / 10) (htg : t ≤ γ * d / 1000)
    (hqg : q ≤ γ * d / 10000) (hσg : σ ≤ γ * d / 56) :
    size ≤ (4 / 3 - σ) * n := by
  have hT0 : 0 ≤ T := le_trans (mul_nonneg (by linarith) hP0) hG₀P
  have hγd : 0 < γ * d := mul_pos hγ hd
  -- odd vertices cost at most half of the good turns
  have h1a := mul_le_mul_of_nonneg_left hodd (by linarith : (0 : ℝ) ≤ 10 * C)
  have h1b := mul_le_mul_of_nonneg_right h40 hP0
  -- the good turns
  have hγL0 : 0 ≤ γ * L := by positivity
  have a1 := mul_le_mul_of_nonneg_left hseld hγL0
  have a2 := mul_le_mul_of_nonneg_right hγL hsel0
  have a3 : (L + 1) * T ≤ 2 * L * T := by nlinarith
  have h2' : L * (γ * d * N) ≤ L * (2 * T) := by linarith
  have h2 : γ * d * N ≤ 2 * T := le_of_mul_le_mul_left h2' (by linarith)
  -- the six-cycles cover almost all vertices
  have h3 := mul_le_mul_of_nonneg_left hN6 (by positivity : (0 : ℝ) ≤ (4 + γ * d / 4) / 6)
  have h4a := mul_le_mul_of_nonneg_left ht1 (by positivity : (0 : ℝ) ≤ γ * d)
  have h4 : 5 / 3 * t + 35 * q + σ - γ * d / 24 * (1 - t) ≤ 0 := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hn0
  linarith

/-- **Few paths, the contradiction**: the analysis forces `N ≤ 50 |cov|`. -/
theorem few_arith {n N A w x cov κ t d tsp : ℝ} (hκ : 1 ≤ κ) (hκd : κ * d = 1 / 10000)
    (hd0 : 0 ≤ d) (htd : t ≤ d / 10) (hn : 700 * κ < n) (hN6 : (1 - t) * n ≤ 6 * N)
    (hA : (1 - d) * N < A) (hw : A + n ≤ w + tsp) (htsp : tsp ≤ (1 + t) * n)
    (hx : x + 6 * w = tsp) (hmain : w ≤ 8 * cov + κ * (1 + x + 12 * d * w)) (hN0 : 0 ≤ N) :
    N ≤ 50 * cov := by
  by_contra hc
  rw [not_le] at hc
  have hd1 : d ≤ 1 / 10000 := by
    have := mul_le_mul_of_nonneg_right hκ hd0
    linarith
  have hn0 : 0 ≤ n := by linarith
  have hκt : κ * t ≤ 1 / 100000 := by
    have := mul_le_mul_of_nonneg_left htd (by linarith : (0 : ℝ) ≤ κ)
    linarith
  have ht1 : t ≤ 1 / 100000 := by
    have := mul_le_mul_of_nonneg_right hκ (by linarith : (0 : ℝ) ≤ 1 / 100000 - t)
    nlinarith
  have htn := mul_le_mul_of_nonneg_right ht1 hn0
  have hdN := mul_le_mul_of_nonneg_right hd1 hN0
  have hx_le : x ≤ 8 * (t * n) + 6 * (d * N) := by linarith
  have hκx := mul_le_mul_of_nonneg_left hx_le (by linarith : (0 : ℝ) ≤ κ)
  have hκtn := mul_le_mul_of_nonneg_right hκt hn0
  have hκdN : κ * d * N = N / 10000 := by rw [hκd]; ring
  have hκdw : κ * d * w = w / 10000 := by rw [hκd]; ring
  linarith

/-- **Few paths, arithmetic.** -/
theorem few_final {n N s cov odd tsp size price t σ C κ : ℝ}
    (hsize : size ≤ price + (tsp - n) + 35 * (1 / 1000000) * n + 10 * C * odd)
    (hprice : price + s + 4 * N ≤ 2 * n) (hodd : κ * odd ≤ 2 * s) (hκ : κ = 40 * C)
    (hcov : cov ≤ s) (hN : N ≤ 50 * cov) (htsp : tsp ≤ (1 + t) * n)
    (hN6 : (1 - t) * n ≤ 6 * N) (hn0 : 0 ≤ n) (ht1 : t ≤ 1 / 100000) (hσ : σ ≤ 1 / 1000) :
    size ≤ (4 / 3 - σ) * n := by
  subst hκ
  have htn := mul_le_mul_of_nonneg_right ht1 hn0
  have hσn := mul_le_mul_of_nonneg_right hσ hn0
  linarith

/-! ### The theorem -/

/-- **Theorem 10.1** from the repair theorem and the partition corollary. -/
theorem six_main (hR : RepairSpec) (hP : PartitionCor) :
    ∃ t σ : ℚ, 0 < t ∧ 0 < σ ∧ ∃ (n₀ : ℕ) (prm : SixParams) (R₀ R₁ : MGraph × List ℕ → List ℕ),
      ComputableInPolyTime R₀ encGraphSol encSol ∧ ComputableInPolyTime R₁ encGraphSol encSol ∧
      ∀ (G : MGraph) (cyc : List (List ℕ)), G.IsSimpleConn →
        G.IsTour (G.mult (sixAlg prm R₀ R₁ (G, cyc))) ∧
        (n₀ < G.card → IsSixFamily G cyc → (G.tsp : ℚ) ≤ (1 + t) * G.card →
          (1 - t) * G.card ≤ 6 * cyc.length →
          (G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) : ℚ) ≤ (4 / 3 - σ) * G.card) := by
  -- the first repair and the weight `κ`
  obtain ⟨C₀, hC₀, R₀, hR₀poly, hR₀⟩ := hR (1 / 1000000) (by norm_num) (by norm_num)
  have hκpos : (0 : ℝ) < ((40 * C₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 40 * C₀)
  set d : ℝ := 1 / (10000 * ((40 * C₀ : ℕ) : ℝ)) with hd
  have hd0 : 0 < d := by positivity
  have hκd : ((40 * C₀ : ℕ) : ℝ) * d = 1 / 10000 := by
    rw [hd]
    field_simp
  -- the partition corollary
  obtain ⟨γ, hγ, L₀, hL₀⟩ := hP 12 d hd0
  have hγd : 0 < γ * d := mul_pos hγ hd0
  -- the second repair
  obtain ⟨q₁, hq₁0, hq₁⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (γ * d / 10000) (1 / 10) by positivity)
  have hq₁1 : q₁ < 1 / 10 := by
    have h := hq₁.trans_le (min_le_right _ _)
    have h' : ((q₁ : ℚ) : ℝ) < ((1 / 10 : ℚ) : ℝ) := by push_cast; exact h
    exact Rat.cast_lt.1 h'
  obtain ⟨C₁, hC₁, R₁, hR₁poly, hR₁⟩ := hR q₁ (by exact_mod_cast hq₁0) hq₁1
  -- the path length and the number of good turns
  obtain ⟨K, hK⟩ := hL₀ (L₀ + ⌈40 * (C₁ : ℝ) / γ⌉₊ + 1) (by omega)
  set L : ℕ := L₀ + ⌈40 * (C₁ : ℝ) / γ⌉₊ + 1 with hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h40 : 40 * (C₁ : ℝ) ≤ γ * L := by
    have h1 : 40 * (C₁ : ℝ) / γ ≤ L := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (by omega : ⌈40 * (C₁ : ℝ) / γ⌉₊ ≤ L)
    rw [div_le_iff₀ hγ] at h1
    linarith
  have hG₀ : γ * L ≤ (⌈γ * L⌉₊ : ℝ) := Nat.le_ceil _
  -- `t` and `σ`
  obtain ⟨t, ht0, ht⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (γ * d / 1000) (d / 10) by positivity)
  obtain ⟨σ, hσ0, hσ⟩ := exists_rat_btwn
    (show (0 : ℝ) < min (1 / 1000) (γ * d / 56) by positivity)
  have htg : (t : ℝ) ≤ γ * d / 1000 := (ht.trans_le (min_le_left _ _)).le
  have htd : (t : ℝ) ≤ d / 10 := (ht.trans_le (min_le_right _ _)).le
  have hσ1 : (σ : ℝ) ≤ 1 / 1000 := (hσ.trans_le (min_le_left _ _)).le
  have hσg : (σ : ℝ) ≤ γ * d / 56 := (hσ.trans_le (min_le_right _ _)).le
  have hqg : (q₁ : ℝ) ≤ γ * d / 10000 := (hq₁.trans_le (min_le_left _ _)).le
  have hd1 : d ≤ 1 / 10000 := by
    have := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ ((40 * C₀ : ℕ) : ℝ) by exact_mod_cast (by omega : 1 ≤ 40 * C₀)) hd0.le
    linarith
  refine ⟨t, σ, by exact_mod_cast ht0, by exact_mod_cast hσ0, 700 * (40 * C₀),
    ⟨L, K, ⌈γ * L⌉₊, 1, 40 * C₀⟩, R₀, R₁, hR₀poly, hR₁poly, ?_⟩
  intro G cyc hG
  set prm : SixParams := ⟨L, K, ⌈γ * L⌉₊, 1, 40 * C₀⟩ with hprm
  have hWF : G.WF := hG.1.1
  obtain ⟨hT₁, hS₁⟩ := hR₁ G (walksSol G (manyWalks G (validate G cyc) prm)) hG
  obtain ⟨hT₀, hS₀⟩ := hR₀ G (walksSol G (fewWalks G (validate G cyc) prm)) hG
  obtain ⟨hle₁, hle₀⟩ := size_sixAlg_le (prm := prm) (R₀ := R₀) (R₁ := R₁) (G := G) (cyc := cyc)
  refine ⟨?_, fun hn hcyc htsp hcov ↦ ?_⟩
  · rcases sixAlg_cases (prm := prm) (R₀ := R₀) (R₁ := R₁) (G := G) (cyc := cyc) with h | h <;>
      rw [h] <;> assumption
  rw [validate_eq hcyc] at hS₀ hS₁ hle₀ hle₁
  rw [mult_walksSol] at hS₀ hS₁
  -- the hypotheses over the reals
  have htspR : (G.tsp : ℝ) ≤ (1 + t) * G.card := by exact_mod_cast htsp
  have hcovR : (1 - (t : ℝ)) * G.card ≤ 6 * cyc.length := by exact_mod_cast hcov
  have hnR : (700 * ((40 * C₀ : ℕ) : ℝ)) < G.card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ G.card := Nat.cast_nonneg _
  have ht1 : (t : ℝ) ≤ 1 / 10 := by linarith
  -- the case split on the number of selected cycles
  by_cases hmany : ((greedyPaths G cyc prm).1.length : ℝ) ≤ (1 - d) * cyc.length
  · obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := many_bound (prm := prm) hWF hcyc
      (by exact_mod_cast (show (1 : ℝ) ≤ ⌈γ * L⌉₊ by
        have : (1 : ℝ) ≤ C₁ := by exact_mod_cast hC₁
        linarith))
    have hS₁R : (G.size (G.mult (R₁ (G, walksSol G (manyWalks G cyc prm)))) : ℝ) ≤
        G.price (wsMult G (manyWalks G cyc prm)) + ((G.tsp : ℝ) - G.card) + 35 * q₁ * G.card +
          10 * C₁ * G.oddCount (wsMult G (manyWalks G cyc prm)) := by
      exact_mod_cast hS₁
    have hle₁R : (G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) : ℝ) ≤
        G.size (G.mult (R₁ (G, walksSol G (manyWalks G cyc prm)))) := by exact_mod_cast hle₁
    have hb1R : (G.price (wsMult G (manyWalks G cyc prm)) : ℝ) +
        (((greedyPaths G cyc prm).2.map (gtCount G cyc)).sum : ℕ) + 4 * cyc.length ≤
        2 * G.card := by exact_mod_cast hb1
    have hb2R : (G.oddCount (wsMult G (manyWalks G cyc prm)) : ℝ) ≤
        2 * (greedyPaths G cyc prm).2.length := by exact_mod_cast hb2
    have hb3R : (⌈γ * L⌉₊ : ℝ) * (greedyPaths G cyc prm).2.length ≤
        (((greedyPaths G cyc prm).2.map (gtCount G cyc)).sum : ℕ) := by exact_mod_cast hb3
    have hb4R : (⌈γ * L⌉₊ : ℝ) * (((greedyPaths G cyc prm).2.map List.length).sum : ℕ) ≤
        ((L : ℝ) + 1) * (((greedyPaths G cyc prm).2.map (gtCount G cyc)).sum : ℕ) := by
      exact_mod_cast hb4
    have hb5R : ((((greedyPaths G cyc prm).2.map List.length).sum : ℕ) : ℝ) +
        (greedyPaths G cyc prm).1.length = cyc.length := by exact_mod_cast hb5
    have hres := many_arith hn0 (Nat.cast_nonneg _) hγ hd0 hL1 (Nat.cast_nonneg C₁) hS₁R hb1R
      hb2R hb3R hb4R (h40.trans hG₀) hG₀ (by linarith) (Nat.cast_nonneg _) htspR hcovR ht1 htg
      hqg hσg
    have h' : ((G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) : ℚ) : ℝ) ≤
        (((4 / 3 - σ) * G.card : ℚ) : ℝ) := by
      push_cast
      exact hle₁R.trans hres
    exact Rat.cast_le.1 h'
  · rw [not_le] at hmany
    obtain ⟨w, x, hw, hx, hmain⟩ := few_core (prm := prm) hG hcyc rfl
      (by simp only [hprm]; omega) rfl hK
    obtain ⟨hf1, hf2, hf3⟩ := few_bound (prm := prm) hWF hcyc rfl
    have hwR : ((greedyPaths G cyc prm).1.length : ℝ) + G.card ≤ w + G.tsp := by
      exact_mod_cast hw
    have hxR : (x : ℝ) + 6 * w = G.tsp := by exact_mod_cast hx
    have hcov50 := few_arith (κ := ((40 * C₀ : ℕ) : ℝ))
      (by exact_mod_cast (by omega : 1 ≤ 40 * C₀)) hκd hd0.le htd hnR hcovR hmany hwR htspR hxR
      hmain (Nat.cast_nonneg _)
    have hS₀R : (G.size (G.mult (R₀ (G, walksSol G (fewWalks G cyc prm)))) : ℝ) ≤
        G.price (wsMult G (fewWalks G cyc prm)) + ((G.tsp : ℝ) - G.card) +
          35 * (1 / 1000000) * G.card +
          10 * C₀ * G.oddCount (wsMult G (fewWalks G cyc prm)) := by
      have h' := (Rat.cast_le (K := ℝ)).2 hS₀
      push_cast at h'
      exact h'
    have hle₀R : (G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) : ℝ) ≤
        G.size (G.mult (R₀ (G, walksSol G (fewWalks G cyc prm)))) := by exact_mod_cast hle₀
    have hf1R : (G.price (wsMult G (fewWalks G cyc prm)) : ℝ) +
        (((greedyRepl G cyc prm).2.map fun c ↦ c.1.length).sum : ℕ) + 4 * cyc.length ≤
        2 * G.card := by exact_mod_cast hf1
    have hf2R : ((40 * C₀ : ℕ) : ℝ) * G.oddCount (wsMult G (fewWalks G cyc prm)) ≤
        2 * (((greedyRepl G cyc prm).2.map fun c ↦ c.1.length).sum : ℕ) := by
      exact_mod_cast hf2
    have hf3R : ((greedyRepl G cyc prm).1.length : ℝ) ≤
        (((greedyRepl G cyc prm).2.map fun c ↦ c.1.length).sum : ℕ) := by exact_mod_cast hf3
    have ht5 : (t : ℝ) ≤ 1 / 100000 := by linarith
    have hres := few_final hS₀R hf1R hf2R (by push_cast; ring) hf3R hcov50 htspR hcovR hn0 ht5
      hσ1
    have h' : ((G.size (G.mult (sixAlg prm R₀ R₁ (G, cyc))) : ℚ) : ℝ) ≤
        (((4 / 3 - σ) * G.card : ℚ) : ℝ) := by
      push_cast
      exact hle₀R.trans hres
    exact Rat.cast_le.1 h'

end SixPrize

end GraphicTSP
