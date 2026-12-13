module

public import GraphicTSP.Six.Prize.Analysis

/-!
# Few paths: the analysis (Lemma 10.19)

Let `l` be a shortest closed walk and `W` the alive single cycles (`Single`). The partition
corollary (`Dichotomy`, the conclusion of `PartitionCor` for `D = 12`) applies to the graph `Q`
of steps of `l` between cycles (`degree_le`). Its path alternative is excluded by the exhaustion
of the first greedy (`no_path`). In its partition alternative every part `S` satisfies
`|S| ≤ uDen · #runs(S) + 8 |S ∩ cov|` (`part_bound`), and summing over the parts:

* the runs number at most `1 + (|l| − 6 |W|) + 6 · #crossing` (`sum_headIn_le`, `sum_ups_le`):
  a run starts at the head of `l` or after a step entering its part, from outside the cycles of
  `W` or from another part;
* the parts meet `cov` in at most `|cov|` cycles (`sum_cov_le`).

`few_core` collects: with `w = |W|` and `x = tsp − 6w`, the alive cycles number at most
`w + (tsp − n)` (the others are visited twice, `card_rep_add_le`) and
`w ≤ 8 |cov| + uDen (1 + x + 12 d w)`.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph} {cyc : List (List ℕ)} {prm : SixParams} {l : List ℕ}

/-- The conclusion of the partition corollary `PartitionCor` for maximum degree `12`, at
`γ, d, L, K`. -/
def Dichotomy (γ d : ℝ) (L K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (Q : SimpleGraph V) [DecidableRel Q.Adj]
    (lab : V → V → ZMod 6) (W : Finset V),
    (∀ x ∈ W, (W.filter (Q.Adj x)).card ≤ 12) →
    (∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.IsChain Q.Adj ∧ (∀ x ∈ p, x ∈ W) ∧
        p.length ≤ L + 1 ∧ γ * L ≤ goodTurns lab p) ∨
    ∃ part : V → ℕ, (∀ i, (W.filter fun x ↦ part x = i).card ≤ K) ∧
      (((W ×ˢ W).filter fun xy ↦ Q.Adj xy.1 xy.2 ∧ part xy.1 ≠ part xy.2).card : ℝ) ≤
        2 * d * W.card

/-! ### Counting lemmas -/

/-- A sum of indicators is at most one when at most one label satisfies the test. -/
theorem sum_ite_le_one {ι : Type} (Λ : Finset ι) (P : ι → Bool)
    (h : ∀ a ∈ Λ, ∀ b ∈ Λ, P a = true → P b = true → a = b) :
    ∑ a ∈ Λ, (if P a = true then 1 else 0) ≤ 1 := by
  rw [← Finset.card_filter]
  refine Finset.card_le_one.2 fun a ha b hb ↦ ?_
  rw [Finset.mem_filter] at ha hb
  exact h a ha.1 b hb.1 ha.2 hb.2

/-- A count bounded by a sum of counts: every counted entry is counted by some label. -/
theorem countP_le_sum {α ι : Type} (L : List α) (p : α → Bool) (T : Finset ι)
    (f : ι → α → Bool) (h : ∀ x ∈ L, p x = true → ∃ e ∈ T, f e x = true) :
    L.countP p ≤ ∑ e ∈ T, L.countP (f e) := by
  rw [sum_countP, countP_eq_sum_map]
  refine List.sum_le_sum fun x hx ↦ ?_
  split_ifs with hp
  · obtain ⟨e, he, hfe⟩ := h x hx hp
    have := Finset.single_le_sum (f := fun e ↦ if f e x = true then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) he
    simpa [hfe] using this
  · exact Nat.zero_le _

/-! ### The parts -/

section Parts

variable {W : Finset (Fin cyc.length)} {part : Fin cyc.length → ℕ}

/-- The cycles of the part `a`, as a list of indices. -/
noncomputable def partList (W : Finset (Fin cyc.length)) (part : Fin cyc.length → ℕ) (a : ℕ) :
    List ℕ :=
  (W.filter fun i ↦ part i = a).toList.map Fin.val

theorem mem_partList {a i : ℕ} : i ∈ partList W part a ↔ ∃ j ∈ W, part j = a ∧ (j : ℕ) = i := by
  simp [partList, and_assoc]

theorem nodup_partList {a : ℕ} : (partList W part a).Nodup :=
  (Finset.nodup_toList _).map Fin.val_injective

theorem length_partList {a : ℕ} :
    (partList W part a).length = (W.filter fun i ↦ part i = a).card := by
  simp [partList]

theorem mem_cycVerts_partList {a v : ℕ} :
    v ∈ cycVerts cyc (partList W part a) ↔ ∃ j ∈ W, part j = a ∧ v ∈ cycAt cyc j := by
  simp only [cycVerts, List.mem_flatMap, mem_partList]
  constructor
  · rintro ⟨i, ⟨j, hj, hja, rfl⟩, hv⟩
    exact ⟨j, hj, hja, hv⟩
  · rintro ⟨j, hj, hja, hv⟩
    exact ⟨j, ⟨j, hj, hja, rfl⟩, hv⟩

theorem mem_cycVerts_toList {v : ℕ} :
    v ∈ cycVerts cyc (W.toList.map Fin.val) ↔ ∃ j ∈ W, v ∈ cycAt cyc j := by
  simp only [cycVerts, List.mem_flatMap, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨i, ⟨j, hj, rfl⟩, hv⟩
    exact ⟨j, hj, hv⟩
  · rintro ⟨j, hj, hv⟩
    exact ⟨j, ⟨j, hj, rfl⟩, hv⟩

/-- The parts meet `cov` in at most `|cov|` cycles. -/
theorem sum_cov_le (cov : List ℕ) (Λ : Finset ℕ) :
    ∑ a ∈ Λ, ((partList W part a).filter fun i ↦ cov.contains i).length ≤ cov.length := by
  have h1 : ∀ a, ((partList W part a).filter fun i ↦ cov.contains i).length ≤
      cov.countP fun i ↦ decide (i ∈ partList W part a) := by
    intro a
    rw [List.countP_eq_length_filter]
    refine ((nodup_partList.filter _).subperm fun i hi ↦ ?_).length_le
    rw [List.mem_filter] at hi ⊢
    exact ⟨by simpa using hi.2, by simpa using hi.1⟩
  have h2 : ∀ i ∈ cov, ∑ a ∈ Λ, (if decide (i ∈ partList W part a) = true then 1 else 0) ≤ 1 := by
    intro i _
    refine sum_ite_le_one Λ _ fun a _ b _ ha hb ↦ ?_
    simp only [decide_eq_true_eq, mem_partList] at ha hb
    obtain ⟨j, hj, hja, rfl⟩ := ha
    obtain ⟨j', hj', hjb, hjj⟩ := hb
    subst hja hjb
    rw [Fin.ext hjj]
  refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
  rw [sum_countP]
  calc _ ≤ (cov.map fun _ ↦ 1).sum := List.sum_le_sum h2
    _ = cov.length := by simp

variable (hcyc : IsSixFamily G cyc)
include hcyc

/-- The runs start at the head of `l` at most once in total. -/
theorem sum_headIn_le (Λ : Finset ℕ) :
    ∑ a ∈ Λ, headIn (fun v ↦ decide (v ∈ cycVerts cyc (partList W part a))) l ≤ 1 := by
  cases l with
  | nil => simp [headIn]
  | cons v t =>
    simp only [headIn_cons]
    refine sum_ite_le_one Λ _ fun a _ b _ ha hb ↦ ?_
    simp only [decide_eq_true_eq] at ha hb
    obtain ⟨j, hj, hja, hvj⟩ := mem_cycVerts_partList.1 ha
    obtain ⟨j', hj', hjb, hvj'⟩ := mem_cycVerts_partList.1 hb
    subst hja hjb
    rw [Fin.ext (eq_of_mem_cycAt hcyc j.isLt j'.isLt hvj hvj')]

/-- A step enters at most one part, and only from outside the cycles of `W` or from another
part. -/
theorem sum_step_le (e : ℕ × ℕ) (Λ : Finset ℕ) :
    ∑ a ∈ Λ, (if (!decide (e.1 ∈ cycVerts cyc (partList W part a)) &&
        decide (e.2 ∈ cycVerts cyc (partList W part a))) = true then 1 else 0) ≤
      (if (!decide (e.1 ∈ cycVerts cyc (W.toList.map Fin.val))) = true then 1 else 0) +
      (if decide (∃ i ∈ W, ∃ j ∈ W, e.1 ∈ cycAt cyc i ∧ e.2 ∈ cycAt cyc j ∧ part i ≠ part j) =
        true then 1 else 0) := by
  have hle : ∑ a ∈ Λ, (if (!decide (e.1 ∈ cycVerts cyc (partList W part a)) &&
      decide (e.2 ∈ cycVerts cyc (partList W part a))) = true then 1 else 0) ≤ 1 := by
    refine sum_ite_le_one Λ _ fun a _ b _ ha hb ↦ ?_
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at ha hb
    obtain ⟨j, hj, hja, hyj⟩ := mem_cycVerts_partList.1 ha.2
    obtain ⟨j', hj', hjb, hyj'⟩ := mem_cycVerts_partList.1 hb.2
    subst hja hjb
    rw [Fin.ext (eq_of_mem_cycAt hcyc j.isLt j'.isLt hyj hyj')]
  by_cases h1 : e.1 ∈ cycVerts cyc (W.toList.map Fin.val)
  · by_cases h2 : ∃ i ∈ W, ∃ j ∈ W, e.1 ∈ cycAt cyc i ∧ e.2 ∈ cycAt cyc j ∧ part i ≠ part j
    · simp only [h2, decide_true, ite_true]
      omega
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).trans_le (Nat.zero_le _)
      rw [ite_eq_right_iff]
      intro h
      exfalso
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at h
      obtain ⟨j, hj, hja, hyj⟩ := mem_cycVerts_partList.1 h.2
      obtain ⟨i, hi, hxi⟩ := mem_cycVerts_toList.1 h1
      have hia : part i = a := by
        by_contra hne
        exact h2 ⟨i, hi, j, hj, hxi, hyj, by rw [hja]; exact hne⟩
      exact h.1 (mem_cycVerts_partList.2 ⟨i, hi, hia, hxi⟩)
  · simp only [h1, decide_false, Bool.not_false, ite_true]
    omega

/-- **The steps entering the parts**: at most the entries of `l` outside the cycles of `W` plus six
per crossing pair `F` of the partition. -/
theorem sum_ups_le (hWs : ∀ i ∈ W, Single cyc l i) (Λ : Finset ℕ)
    (F : Finset (Fin cyc.length × Fin cyc.length)) (hFW : ∀ c ∈ F, c.1 ∈ W)
    (hF : ∀ i ∈ W, ∀ j ∈ W, (stepGraph cyc l).Adj i j → part i ≠ part j → (i, j) ∈ F) :
    ∑ a ∈ Λ, ups (fun v ↦ decide (v ∈ cycVerts cyc (partList W part a))) l ≤
      (l.length - 6 * W.card) + 6 * F.card := by
  set CW := cycVerts cyc (W.toList.map Fin.val) with hCW
  set pc : ℕ × ℕ → Bool := fun e ↦
    decide (∃ i ∈ W, ∃ j ∈ W, e.1 ∈ cycAt cyc i ∧ e.2 ∈ cycAt cyc j ∧ part i ≠ part j) with hpc
  -- the entries in the cycles of `W`
  have hSWnd : (W.toList.map Fin.val).Nodup := (Finset.nodup_toList W).map Fin.val_injective
  have hin : l.countP (fun v ↦ decide (v ∈ CW)) = 6 * W.card := by
    rw [hCW, countP_cycVerts hcyc hSWnd, List.length_map, Finset.length_toList]
    · intro i hi
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact j.isLt
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      exact hWs j (Finset.mem_toList.1 hj)
  have hsplit := List.length_eq_length_filter_add (l := l) (fun v ↦ decide (v ∈ CW))
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter] at hsplit
  have hout : (pairs l).countP (fun e ↦ !decide (e.1 ∈ CW)) ≤
      l.countP (fun v ↦ !decide (v ∈ CW)) :=
    countP_pairs_fst_le l (fun v ↦ !decide (v ∈ CW))
  -- the crossing steps
  have hcross : (pairs l).countP pc ≤ 6 * F.card := by
    refine (countP_le_sum (pairs l) pc F (fun c e ↦ decide (e.1 ∈ cycAt cyc c.1))
      fun e he hc ↦ ?_).trans ?_
    · simp only [hpc, decide_eq_true_eq] at hc
      obtain ⟨i, hi, j, hj, hxi, hyj, hne⟩ := hc
      refine ⟨(i, j), hF i hi j hj ?_ hne, by simpa using hxi⟩
      rw [stepGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h ↦ hne (congrArg part h), Or.inl ⟨e, he, hxi, hyj⟩⟩
    · calc ∑ c ∈ F, (pairs l).countP (fun e ↦ decide (e.1 ∈ cycAt cyc c.1))
          ≤ ∑ _c ∈ F, 6 := Finset.sum_le_sum fun c hc ↦
            (countP_pairs_fst_le l (fun v ↦ decide (v ∈ cycAt cyc c.1))).trans
              (countP_cycAt hcyc c.1.isLt (hWs _ (hFW c hc))).le
        _ = 6 * F.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  -- per step
  unfold ups
  rw [sum_countP]
  refine (List.sum_le_sum fun e _ ↦ sum_step_le hcyc e Λ).trans ?_
  have e1 := countP_eq_sum_map (pairs l) (fun e ↦ !decide (e.1 ∈ CW))
  have e2 := countP_eq_sum_map (pairs l) pc
  rw [List.sum_map_add, ← hCW]
  have : ((pairs l).map fun e ↦ if (!decide (e.1 ∈ CW)) = true then 1 else 0).sum +
      ((pairs l).map fun e ↦ if pc e = true then 1 else 0).sum ≤
      (l.length - 6 * W.card) + 6 * F.card := by
    rw [← e1, ← e2]
    omega
  exact this

end Parts

/-! ### The analysis -/

/-- **Few paths, the analysis** (Lemma 10.19): with `w` alive single cycles and `x = tsp − 6w`, the
alive cycles number at most `w + (tsp − n)` and `w ≤ 8 |cov| + uDen (1 + x + 12 d w)`. -/
theorem few_core (hG : G.IsSimpleConn) (hcyc : IsSixFamily G cyc) (hu : prm.uNum = 1)
    (hκ : 1 ≤ prm.uDen) {γ d : ℝ} (hG₀ : prm.G₀ = ⌈γ * prm.L⌉₊)
    (hdich : Dichotomy γ d prm.L prm.K) :
    ∃ w x : ℕ, (greedyPaths G cyc prm).1.length + G.card ≤ w + G.tsp ∧ x + 6 * w = G.tsp ∧
      (w : ℝ) ≤ 8 * (greedyRepl G cyc prm).1.length + prm.uDen * (1 + x + 12 * d * w) := by
  classical
  have hWF : G.WF := hG.1.1
  obtain ⟨l, hl, hlen⟩ := exists_opt_walk hG
  have hch := IsTourWalk.isChain' hl
  obtain ⟨halive_lt, -, -, -⟩ := greedyPaths_mem (G := G) (cyc := cyc) (prm := prm)
  have hnd : (greedyPaths G cyc prm).1.Nodup :=
    ((pathsInv_greedyPaths G cyc prm).1.nodup_iff.2 List.nodup_range).of_append_left
  set alive := (greedyPaths G cyc prm).1 with halive
  set cov := (greedyRepl G cyc prm).1 with hcov
  set W : Finset (Fin cyc.length) :=
    Finset.univ.filter fun i ↦ (i : ℕ) ∈ alive ∧ Single cyc l i with hW
  have hWs : ∀ i ∈ W, Single cyc l i := fun i hi ↦ (Finset.mem_filter.1 hi).2.2
  have hdeg : ∀ x ∈ W, (W.filter ((stepGraph cyc l).Adj x)).card ≤ 12 :=
    fun x hx ↦ degree_le hcyc W (hWs x hx)
  rcases hdich (Fin cyc.length) (stepGraph cyc l) (fun i j ↦ lab G cyc i j) W hdeg with
    hp | ⟨part, hpart, hcross⟩
  · exact absurd hp (no_path hcyc hch hG₀ W fun i hi ↦ (Finset.mem_filter.1 hi).2.1)
  -- the cycles of `W` have `6 |W|` entries in `l`
  have hSWnd : (W.toList.map Fin.val).Nodup := (Finset.nodup_toList W).map Fin.val_injective
  have hCW : l.countP (fun v ↦ decide (v ∈ cycVerts cyc (W.toList.map Fin.val))) =
      6 * W.card := by
    rw [countP_cycVerts hcyc hSWnd, List.length_map, Finset.length_toList]
    · intro i hi
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      exact j.isLt
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      exact hWs j (Finset.mem_toList.1 hj)
  have h6 : 6 * W.card ≤ l.length := hCW ▸ List.countP_le_length
  refine ⟨W.card, l.length - 6 * W.card, ?_, by omega, ?_⟩
  · -- the alive cycles that are not single are visited twice
    set R := (Finset.range cyc.length).filter fun i ↦ ¬ Single cyc l i with hR
    have hRb := card_rep_add_le hWF hcyc hl R
      (fun i hi ↦ Finset.mem_range.1 (Finset.mem_filter.1 hi).1) fun i hi ↦ by
        have h := (Finset.mem_filter.1 hi).2
        by_contra hc
        exact h fun v hv ↦ by_contra fun hne ↦ hc ⟨v, hv, hne⟩
    have hsub : alive.toFinset ⊆ W.image Fin.val ∪ R := by
      intro i hi
      rw [List.mem_toFinset] at hi
      have hlt := halive_lt i hi
      by_cases hs : Single cyc l i
      · exact Finset.mem_union_left _ (Finset.mem_image.2
          ⟨⟨i, hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hs⟩, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hs⟩)
    have h1 : alive.length ≤ W.card + R.card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right Finset.card_image_le _))
    omega
  · -- summing over the parts
    set Λ := W.image part with hΛ
    obtain ⟨F, hFW, hF, hFcard⟩ : ∃ F : Finset (Fin cyc.length × Fin cyc.length),
        (∀ c ∈ F, c.1 ∈ W) ∧
        (∀ i ∈ W, ∀ j ∈ W, (stepGraph cyc l).Adj i j → part i ≠ part j → (i, j) ∈ F) ∧
        (F.card : ℝ) ≤ 2 * d * W.card := by
      refine ⟨_, ?_, ?_, hcross⟩
      · intro c hc
        exact (Finset.mem_product.1 (Finset.mem_filter.1 hc).1).1
      · intro i hi j hj hadj hne
        exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hi, hj⟩, hadj, hne⟩
    have hparts : ∀ a, (W.filter fun i ↦ part i = a).card ≤
        prm.uDen * (runsOf (fun v ↦ decide (v ∈ cycVerts cyc (partList W part a))) l).length +
          8 * ((partList W part a).filter fun i ↦ cov.contains i).length := by
      intro a
      have h := part_bound (prm := prm) hcyc hch hu hκ (S := partList W part a) nodup_partList
        (fun i hi ↦ by
          obtain ⟨j, -, -, rfl⟩ := mem_partList.1 hi
          exact j.isLt)
        (fun i hi ↦ by
          obtain ⟨j, hj, -, rfl⟩ := mem_partList.1 hi
          exact hWs j hj)
        (by rw [length_partList]; exact hpart a)
      rwa [length_partList] at h
    have hw : W.card = ∑ a ∈ Λ, (W.filter fun i ↦ part i = a).card :=
      Finset.card_eq_sum_card_image part W
    have hruns : ∑ a ∈ Λ,
        (runsOf (fun v ↦ decide (v ∈ cycVerts cyc (partList W part a))) l).length ≤
        1 + (l.length - 6 * W.card) + 6 * F.card := by
      refine (Finset.sum_le_sum fun a _ ↦ length_runsOf_le l).trans ?_
      rw [Finset.sum_add_distrib]
      have := sum_headIn_le (l := l) (part := part) (W := W) hcyc Λ
      have := sum_ups_le (l := l) (part := part) hcyc hWs Λ F hFW hF
      omega
    have hcovs := sum_cov_le (W := W) (part := part) cov Λ
    have hnat : W.card ≤ prm.uDen * (1 + (l.length - 6 * W.card) + 6 * F.card) +
        8 * cov.length := by
      refine hw.trans_le ((Finset.sum_le_sum fun a _ ↦ hparts a).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hruns) (Nat.mul_le_mul_left _ hcovs)
    have hnatR : (W.card : ℝ) ≤ prm.uDen * (1 + ((l.length - 6 * W.card : ℕ) : ℝ) +
        6 * F.card) + 8 * cov.length := by
      exact_mod_cast hnat
    have hκ0 : (0 : ℝ) ≤ prm.uDen := Nat.cast_nonneg _
    have hcr : (6 : ℝ) * F.card ≤ 12 * d * W.card := by linarith
    have := mul_le_mul_of_nonneg_left hcr hκ0
    nlinarith

end SixPrize

end GraphicTSP
