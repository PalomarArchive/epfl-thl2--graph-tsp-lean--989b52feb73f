module

public import GraphicTSP.Mass.PendantBase

/-!
# The doubled pendant edge with a group linked at the pendant vertex and elsewhere

Case (b) of the doubled pendant edge `xz` (`z` off the long cycle `C` of length `j = k − 2`),
when some variable group has links at `z` and at another actual vertex. The pendant vertex is
kept apart: the network `bNet` is the circle of `C` and one auxiliary edge `xz` of coefficient
`−1` (constant `2`: the doubled edge once when the edge is selected, twice otherwise), of value
`4j/3 = 4k/3 − 8/3`.

* `wf_bNet`, `sound_bNet`: the network is valid; soundness is reduced to that of the pendant
  split walk (`swNet` over `pendantD c C`) at the selection with the second copy of the doubled
  edge unselected (`pendSel`), and the size bound is computed directly.
* `value_bNet`.
* `isBridgeless_combine_bUnit`: combined with the groups, the network is bridgeless when a
  variable group is linked at the pendant vertex and at a vertex of `C` (the copy of the doubled
  edge is parallel to a path through the group, `isBridgeless_erase_parallel`).
* The guard: the pendant vertex `zOf c C` and `mixedB` (`mixedB_iff`, `pendant_shape`).
* `bRes`, the closed result of the combined network: `valid_bRes`, `value_bRes`
  (`4k/3 − 8/3 + F`), `reqTop_bRes`.
-/

@[expose] public section

namespace GraphicTSP.Mass.Pend

open MGraph Nets Finset

variable {Gx : MGraph}

section BNet

/-- The doubled edge as one step `c₀ → c₁`. -/
def cStep (c : List ℕ × List ℕ) : ℕ × ℕ := (c.1.getD 0 0, c.1.getD 1 0)

/-- **The pendant network with one edge at the pendant vertex**: the circle of the long cycle
`C`, and one auxiliary edge for the doubled edge `c`, of coefficient `−1` (the doubled edge once
when selected, twice otherwise). -/
def bNet (vs : List ℕ) (c C : List ℕ × List ℕ) (inc : List Inc) (t : ℕ) : Net where
  H := ⟨vs, [C].flatMap swSteps ++ [cStep c]⟩
  aux := swNames t 0 [C] ++ [freshName t C.1.length]
  inc := inc
  att := inc.map Inc.port
  ext := inc.map fun j ↦ extName j.edge
  c0 := ([C].map swConst).sum + 2
  cAux := ([C].flatMap fun c ↦ List.replicate c.1.length (swCoef c)) ++ [-1]
  cExt := inc.map fun _ ↦ 0
  rules := swRules t 0 [C] ++ [Rule.const [(c.2.getD 0 0, 1)],
    Rule.when (freshName t C.1.length) false [(c.2.getD 1 0, 1)]]

variable {vs : List ℕ} {c C : List ℕ × List ℕ} {inc : List Inc} {t : ℕ}

theorem swSteps_two (hc : c.1.length = 2) :
    swSteps c = [cStep c, (c.1.getD 1 0, c.1.getD 0 0)] := by
  simp [swSteps, hc, List.range_succ, Circle.pos, cStep]

theorem pend_edges (hc : c.1.length = 2) :
    (swNet vs (pendantD c C) inc t).H.edges =
      [C].flatMap swSteps ++ [cStep c, (c.1.getD 1 0, c.1.getD 0 0)] := by
  simp [swNet, pendantD, swSteps_two hc]

theorem pend_aux (hc : c.1.length = 2) :
    (swNet vs (pendantD c C) inc t).aux =
      swNames t 0 [C] ++ [freshName t C.1.length, freshName t (C.1.length + 1)] := by
  simp [swNet, pendantD, swNames, Circle.names, Circle.name, hc, List.range_succ]

/-- **The network is well formed.** -/
theorem wf_bNet (hD : SWOK Gx vs (pendantD c C)) (hc : c.1.length = 2) (hG : Gx.WF)
    (hinc : IncOK Gx vs inc) : (bNet vs c C inc t).WF := by
  obtain ⟨⟨hnd, hE⟩, h2, h3, h4, h5, h6, h7, h8⟩ := wf_swNet (t := t) hD hG hinc
  rw [pend_edges hc] at hE
  rw [pend_aux hc] at h8
  refine ⟨⟨hnd, fun p hp ↦ hE p ?_⟩, ?_, ?_, h4, h5, h6, h7, ?_⟩
  · change p ∈ [C].flatMap swSteps ++ [cStep c] at hp
    rcases List.mem_append.1 hp with hp | hp
    · exact List.mem_append_left _ hp
    · rw [List.mem_singleton.1 hp]
      simp
  · simp [bNet, length_swNames, swLen, length_swSteps]
  · simp [bNet, length_swSteps]
  · refine h8.sublist ?_
    change List.Sublist ((swNames t 0 [C] ++ [freshName t C.1.length]) ++
      (inc.map fun j ↦ extName j.edge)) _
    exact List.Sublist.append (by simp) (List.Sublist.refl _)

/-- The selection of the pendant split walk matching a selection of `bNet`: the second copy of
the doubled edge unselected. -/
def pendSel (t j : ℕ) (σ : ℕ → Bool) (s : ℕ) : Bool :=
  if s = freshName t (j + 1) then false else σ s

theorem pendSel_of_ne {j : ℕ} {σ : ℕ → Bool} {s : ℕ} (h : s ≠ freshName t (j + 1)) :
    pendSel t j σ s = σ s := by
  simp [pendSel, h]

theorem pendSel_fresh_lt {j : ℕ} {σ : ℕ → Bool} {l : ℕ} (hl : l ≤ j) :
    pendSel t j σ (freshName t l) = σ (freshName t l) :=
  pendSel_of_ne fun h ↦ by have := freshName_injective t h; omega

theorem pendSel_ext {j : ℕ} {σ : ℕ → Bool} (e : ℕ) :
    pendSel t j σ (extName e) = σ (extName e) :=
  pendSel_of_ne fun h ↦ freshName_ne_extName t (j + 1) e h.symm

theorem mult_congr {k : ℕ} {y y' : ℕ → Bool} (h : ∀ i < k, y i = y' i) {i : ℕ} (hi : i < k) :
    Circle.mult k y i = Circle.mult k y' i := by
  have h1 : (List.range k).countP y = (List.range k).countP y' :=
    List.countP_congr fun l hl ↦ by rw [h l (List.mem_range.1 hl)]
  have h2 : (List.range i).all y = (List.range i).all y' := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun l hl ↦ by rw [h l (by have := List.mem_range.1 hl; omega)]
  have h3 : (List.range i).all (fun l ↦ !y l) = (List.range i).all (fun l ↦ !y' l) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun l hl ↦ by rw [h l (by have := List.mem_range.1 hl; omega)]
  unfold Circle.mult
  rw [h1, h2, h3, h i hi]

theorem sel_pendSel {j : ℕ} (σ : ℕ → Bool) {l : ℕ} (hl : l < j) :
    Circle.sel t 0 (pendSel t j σ) l = Circle.sel t 0 σ l := by
  simp only [Circle.sel, Circle.name]
  exact pendSel_fresh_lt (by omega)

theorem mult_two {y : ℕ → Bool} (h1 : y 1 = false) :
    Circle.mult 2 y 0 = 1 ∧ Circle.mult 2 y 1 = if y 0 then 0 else 1 := by
  cases h0 : y 0
  · simp [Circle.mult, List.range_succ, h0, h1]
  · simp [Circle.mult, List.range_succ, h0, h1]

theorem swN_C_pendSel (σ : ℕ → Bool) (i : ℕ) :
    swN t (pendSel t C.1.length σ) 0 [C] i = swN t σ 0 [C] i := by
  simp only [swN]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.mem_range.1 hp
  rw [mult_congr (fun l hl ↦ sel_pendSel σ hl) hp']

/-- The realization of `bNet` is that of the pendant split walk at `pendSel`. -/
theorem realize_bNet (hc : c.1.length = 2) (hC : 0 < C.1.length) (σ : ℕ → Bool) (i : ℕ) :
    (bNet vs c C inc t).realize σ i =
      (swNet vs (pendantD c C) inc t).realize (pendSel t C.1.length σ) i := by
  have hD : ∀ c' ∈ pendantD c C, 0 < c'.1.length := by
    simp only [pendantD, List.mem_cons, List.not_mem_nil, or_false]
    rintro c' (rfl | rfl) <;> omega
  simp only [Net.realize, swNet, bNet]
  rw [evalRules_swRules _ i 0 _ hD, evalRules_append,
    evalRules_swRules _ i 0 [C] (by simpa using hC)]
  rw [show [Rule.const [(c.2.getD 0 0, 1)], Rule.when (freshName t C.1.length) false
      [(c.2.getD 1 0, 1)]] = [Rule.const [(c.2.getD 0 0, 1)]] ++
      [Rule.when (freshName t C.1.length) false [(c.2.getD 1 0, 1)]] from rfl,
    evalRules_append, evalRules_const, evalRules_when, deltaAt_singleton, deltaAt_singleton]
  have hs : swN t (pendSel t C.1.length σ) 0 (pendantD c C) i =
      swN t (pendSel t C.1.length σ) 0 [C] i + ∑ p ∈ range c.1.length,
        if c.2.getD p 0 = i then Circle.mult c.1.length
          (Circle.sel t C.1.length (pendSel t C.1.length σ)) p else 0 := by
    simp [pendantD, swN]
  rw [hs, swN_C_pendSel, hc, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  have hy1 : Circle.sel t C.1.length (pendSel t C.1.length σ) 1 = false := by
    simp [Circle.sel, Circle.name, pendSel]
  have hy0 : Circle.sel t C.1.length (pendSel t C.1.length σ) 0 = σ (freshName t C.1.length) := by
    simp only [Circle.sel, Circle.name, Nat.add_zero]
    exact pendSel_fresh_lt le_rfl
  obtain ⟨m0, m1⟩ := mult_two hy1
  rw [m0, m1, hy0]
  cases σ (freshName t C.1.length) <;> push_cast <;> split_ifs <;> simp_all

/-- Even selections of `bNet` give even selections of the pendant split walk. -/
theorem evenSel_pendSel (hc : c.1.length = 2) {σ : ℕ → Bool}
    (hσ : (bNet vs c C inc t).EvenSel σ) :
    (swNet vs (pendantD c C) inc t).EvenSel (pendSel t C.1.length σ) := by
  intro x hx
  have h := hσ x hx
  rw [pend_edges hc, pend_aux hc]
  change Even ((((([C].flatMap swSteps ++ [cStep c]).zip
    (swNames t 0 [C] ++ [freshName t C.1.length])).filter _).length + _)) at h
  have hlen : ([C].flatMap swSteps).length = (swNames t 0 [C]).length := by
    rw [length_flatMap_swSteps, length_swNames]
  rw [List.zip_append hlen, List.filter_append, List.length_append] at h ⊢
  have e1 : ((([C].flatMap swSteps).zip (swNames t 0 [C])).filter fun p ↦
      (p.1.1 == x || p.1.2 == x) && pendSel t C.1.length σ p.2) =
      ((([C].flatMap swSteps).zip (swNames t 0 [C])).filter fun p ↦
      (p.1.1 == x || p.1.2 == x) && σ p.2) := by
    refine List.filter_congr fun p hp ↦ ?_
    have hn := (List.of_mem_zip hp).2
    rw [swNames_eq] at hn
    obtain ⟨l, hl, hle⟩ := List.mem_map.1 hn
    rw [List.mem_range'_1] at hl
    rw [← hle, pendSel_fresh_lt (by simp [swLen] at hl; omega)]
  have e2 : ((((swNet vs (pendantD c C) inc t).att).zip (swNet vs (pendantD c C) inc t).ext).filter
      fun p ↦ p.1 == x && pendSel t C.1.length σ p.2) =
      (((bNet vs c C inc t).att.zip (bNet vs c C inc t).ext).filter
      fun p ↦ p.1 == x && σ p.2) := by
    refine List.filter_congr fun p hp ↦ ?_
    have hn := (List.of_mem_zip hp).2
    change p.2 ∈ inc.map fun j ↦ extName j.edge at hn
    obtain ⟨j, -, hj⟩ := List.mem_map.1 hn
    rw [← hj, pendSel_ext]
  have hs1 : pendSel t C.1.length σ (freshName t C.1.length) = σ (freshName t C.1.length) :=
    pendSel_fresh_lt le_rfl
  have hs2 : pendSel t C.1.length σ (freshName t (C.1.length + 1)) = false := by simp [pendSel]
  have e3 : (([cStep c, (c.1.getD 1 0, c.1.getD 0 0)].zip
      [freshName t C.1.length, freshName t (C.1.length + 1)]).filter fun p ↦
      (p.1.1 == x || p.1.2 == x) && pendSel t C.1.length σ p.2).length =
      (([cStep c].zip [freshName t C.1.length]).filter fun p ↦
      (p.1.1 == x || p.1.2 == x) && σ p.2).length := by
    simp [List.filter_cons, hs1, hs2]
  rw [e1, e2, e3]
  exact h

/-- The cost of `bNet`: the circle's, plus `2`, minus one when the doubled edge is selected. -/
theorem cost_bNet (σ : ℕ → Bool) : (bNet vs c C inc t).cost σ =
    swCost t σ 0 [C] + 2 + (if σ (freshName t C.1.length) then -1 else 0) := by
  have hc := cost_aux_swNames (t := t) σ 0 [C]
  simp only [Net.cost, bNet]
  have hlen : (swNames t 0 [C]).length =
      ([C].flatMap fun c ↦ List.replicate c.1.length (swCoef c)).length := by
    rw [length_swNames, length_cAux]
  have h0 : (((inc.map fun j ↦ extName j.edge).zip (inc.map fun _ ↦ (0 : ℚ))).map
      fun p ↦ if σ p.1 = true then p.2 else 0).sum = 0 := by
    rw [zip_map_map]
    simp [Function.comp_def]
  rw [h0, List.zip_append hlen, List.map_append, List.sum_append]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at hc ⊢
  split_ifs <;> linarith

/-- **The network is sound** on the actual vertices. -/
theorem sound_bNet (hD : SWOK Gx vs (pendantD c C)) (hc : c.1.length = 2)
    (hC : 4 ≤ C.1.length) (hG : Gx.WF) : (bNet vs c C inc t).Sound Gx vs := by
  intro σ hσ
  have hσ' := evenSel_pendSel hc hσ
  have hreal := realize_bNet (vs := vs) (inc := inc) (t := t) (C := C) hc (by omega) σ
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := sound_swNet (inc := inc) (t := t) hD hG _ hσ'
  have hon : (bNet vs c C inc t).realizeOn Gx σ =
      (swNet vs (pendantD c C) inc t).realizeOn Gx (pendSel t C.1.length σ) := by
    funext e
    simp only [Net.realizeOn, hreal]
  have hodd : ∀ v, (bNet vs c C inc t).OddAt σ v ↔
      (swNet vs (pendantD c C) inc t).OddAt (pendSel t C.1.length σ) v := by
    intro v
    rw [Net.oddAt_iff_countP rfl, Net.oddAt_iff_countP rfl]
    have : (fun j : Inc ↦ j.port == v && pendSel t C.1.length σ (extName j.edge)) =
        fun j ↦ j.port == v && σ (extName j.edge) := funext fun j ↦ by rw [pendSel_ext]
    change inc.countP _ % 2 = 1 ↔ inc.countP _ % 2 = 1
    rw [this]
  refine ⟨fun i ↦ hreal i ▸ h1 i, fun i hi ↦ hreal i ▸ h2 i hi, hon ▸ h3, hon ▸ h4,
    fun v hv ↦ (hon ▸ h5 v hv).trans (hodd v).symm, ?_⟩
  -- the size
  have hD' : ∀ c' ∈ pendantD c C, 0 < c'.1.length := fun c' hc' ↦ (hD.cyc c' hc').k_pos
  have hcC : CycOK Gx C.1 C.2 := hD.cyc C (by simp [pendantD])
  have hcc : CycOK Gx c.1 c.2 := hD.cyc c (by simp [pendantD])
  rw [hon, realizeOn_swNet hD', pendantD, swMult_cons, swMult_cons, swMult_nil, add_zero,
    MGraph.size_add, hcC.size_lift, hcc.size_lift, cost_bNet, hc]
  simp only [Nat.zero_add]
  have hy1 : Circle.sel t C.1.length (pendSel t C.1.length σ) 1 = false := by
    simp [Circle.sel, Circle.name, pendSel]
  have hy0 : Circle.sel t C.1.length (pendSel t C.1.length σ) 0 = σ (freshName t C.1.length) := by
    simp only [Circle.sel, Circle.name, Nat.add_zero]
    exact pendSel_fresh_lt le_rfl
  obtain ⟨m0, m1⟩ := mult_two hy1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, m0, m1, hy0]
  have hCm : ((∑ p ∈ range C.1.length, Circle.mult C.1.length
      (Circle.sel t 0 (pendSel t C.1.length σ)) p : ℕ) : ℚ) ≤
      swConst C + swCoef C * swCnt t 0 σ C := by
    have := Circle.sum_mult_le hC (Circle.sel t 0 (pendSel t C.1.length σ))
    have hcnt : (List.range C.1.length).countP (Circle.sel t 0 (pendSel t C.1.length σ)) =
        swCnt t 0 σ C := by
      simp only [swCnt]
      exact List.countP_congr fun l hl ↦ by rw [sel_pendSel σ (List.mem_range.1 hl)]
    rw [hcnt] at this
    unfold swConst swCoef
    simp only [hC, ↓reduceIte]
    exact this
  have hsw : swCost t σ 0 [C] = swConst C + swCoef C * swCnt t 0 σ C := by
    simp [swCost]
  rw [hsw, Nat.cast_add]
  generalize (∑ p ∈ range C.1.length, Circle.mult C.1.length
      (Circle.sel t 0 (pendSel t C.1.length σ)) p) = S at hCm ⊢
  cases σ (freshName t C.1.length) <;> simp <;> linarith

/-- **The value** of the network: `4j/3`. -/
theorem value_bNet (hC : 4 ≤ C.1.length) :
    (bNet vs c C inc t).value = 4 / 3 * (C.1.length : ℚ) := by
  have h1 := swVal_eq C (by omega)
  simp only [swVal, hC, ↓reduceIte] at h1
  simp only [Net.value, bNet]
  have h0 : (inc.map fun _ ↦ (0 : ℚ)).sum = 0 := by simp
  rw [h0]
  simp [List.sum_replicate]
  linarith

end BNet

/-! ### The combined network is bridgeless -/

section Bridge

/-- **Removing one of two parallel edges** keeps a bridgeless graph bridgeless when their ends
stay linked without both. -/
theorem isBridgeless_erase_parallel {V : List ℕ} {A R : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (hb : (⟨V, A ++ p :: p.swap :: R⟩ : MGraph).IsBridgeless) (hl : LinkedL (A ++ R) p.1 p.2) :
    (⟨V, A ++ p :: R⟩ : MGraph).IsBridgeless := by
  rw [isBridgeless_iff] at hb ⊢
  obtain ⟨hc, he⟩ := hb
  have tr : ∀ {E F : List (ℕ × ℕ)}, ConnL V E → (∀ e ∈ E, LinkedL F e.1 e.2) → ConnL V F :=
    fun hE hEF u hu v hv ↦ (hE u hu v hv).mono' hEF
  have key : ∀ {A' R' : List (ℕ × ℕ)}, (∀ e ∈ A', e ∈ A' ++ p :: R') →
      ConnL V (A' ++ p :: p.swap :: R') → ConnL V (A' ++ p :: R') := by
    intro A' R' _ h'
    refine tr h' fun e he' ↦ ?_
    simp only [List.mem_append, List.mem_cons] at he'
    rcases he' with h | rfl | rfl | h
    · exact LinkedL.of_mem (by simp [h])
    · exact LinkedL.of_mem (by simp)
    · exact (LinkedL.of_mem (E := A' ++ p :: R') (u := p.1) (v := p.2) (by simp)).symm
    · exact LinkedL.of_mem (by simp [h])
  refine ⟨key (fun e he ↦ by simp [he]) hc, fun i hi ↦ ?_⟩
  simp only [List.length_append, List.length_cons] at hi
  rcases lt_trichotomy i A.length with h1 | rfl | h1
  · have h' := he i (by simp; omega)
    simp only at h' ⊢
    rw [List.eraseIdx_append_of_lt_length h1] at h' ⊢
    exact key (fun e he ↦ by simp [he]) h'
  · have h' := he A.length (by simp)
    simp only at h' ⊢
    rw [List.eraseIdx_append_of_length_le le_rfl] at h' ⊢
    simp only [Nat.sub_self, List.eraseIdx_cons_zero] at h' ⊢
    refine tr h' fun e he' ↦ ?_
    simp only [List.mem_append, List.mem_cons] at he'
    rcases he' with h | rfl | h
    · exact LinkedL.of_mem (by simp [h])
    · exact hl.symm
    · exact LinkedL.of_mem (by simp [h])
  · have h' := he (i + 1) (by simp; omega)
    simp only at h' ⊢
    rw [List.eraseIdx_append_of_length_le (by omega)] at h' ⊢
    obtain ⟨m, hm⟩ : ∃ m, i - A.length = m + 1 := ⟨i - A.length - 1, by omega⟩
    rw [show i + 1 - A.length = m + 1 + 1 by omega] at h'
    rw [hm]
    simp only [List.eraseIdx_cons_succ] at h' ⊢
    exact key (fun e he ↦ by simp [he]) h'

/-- The attachments of an incidence of an owned unit network: the renamed port. -/
theorem attsOf_own0 {N₀ : Net} (hwf : N₀.WF) {L : List Inc} (hinc : N₀.inc = L)
    (hatt : N₀.att = L.map Inc.port) {j : Inc} (hj : j ∈ L) :
    (own0 N₀).attsOf (extName j.edge) = [Nat.pair j.port 0] := by
  have hwf' : (own0 N₀).WF := wf_relabelNet hwf (injV_pair0 _)
  set N := own0 N₀ with hN
  have hNinc : N.inc = L := hinc
  have hNatt : N.att = L.map fun i ↦ Nat.pair i.port 0 := by
    simp [N, own0, hatt, List.map_map, Function.comp_def]
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hj
  have ht' : t < N.inc.length := hNinc ▸ ht
  have hmem := att_mem_attsOf hwf' ht'
  have he : N.inc[t] = L[t] := List.getElem_of_eq hNinc ht'
  rw [he] at hmem
  have hatt_t : N.att.getD t 0 = Nat.pair L[t].port 0 := by
    rw [hNatt, List.getD_eq_getElem _ _ (by simpa using ht)]
    simp
  rw [hatt_t] at hmem
  have hlen : (N.attsOf (extName L[t].edge)).length = 1 := by
    rw [Net.length_attsOf hwf'.aligned]
    refine List.count_eq_one_of_mem hwf'.nodup_ext ?_
    rw [hwf'.ext_eq, hNinc]
    exact List.mem_map_of_mem (List.getElem_mem ht)
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 hlen
  rw [hb] at hmem ⊢
  rw [List.mem_singleton.1 hmem]

end Bridge

/-! ### The unit network of case (b) -/

section BUnit

variable {V : List ℕ} {gs : List Group} {c C : List ℕ × List ℕ} {inc : List Inc} {t : ℕ}

/-- **The owned unit network of case (b)**, with the outer incidences and the reversed links. -/
def bUnit (V : List ℕ) (c C : List ℕ × List ℕ) (gs : List Group) (inc : List Inc) (t : ℕ) :
    Net :=
  own0 (bNet V c C (inc ++ linkIncs gs) t)

theorem combOK_bUnit (h : UnitOK Gx V gs inc t) (hD : SWOK Gx V (pendantD c C))
    (hc : c.1.length = 2) (hC : 4 ≤ C.1.length) : CombOK Gx V (bUnit V c C gs inc t) gs :=
  h.combOK_own0 (wf_bNet hD hc h.wf h.incOK_unit) (sound_bNet hD hc hC h.wf) rfl rfl
    fun s hs ↦ by
      change s ∈ swNames t 0 [C] ++ [freshName t C.1.length] at hs
      rcases List.mem_append.1 hs with hs | hs
      · exact mem_swNames hs
      · exact ⟨_, List.mem_singleton.1 hs⟩

theorem combine_H_verts (X : Net) : (combine X gs).H.verts =
    X.H.verts ++ ((gs.filter (·.var)).map fun g ↦ (g.net, g.U)).flatMap fun q ↦ q.1.H.verts := by
  rw [combine_eq [], withFixed_H, glue_verts]
  simp [combParts, List.flatMap_map]

theorem combine_H_edges (X : Net) : (combine X gs).H.edges =
    (X.H.edges ++ ((gs.filter (·.var)).map fun g ↦ (g.net, g.U)).flatMap fun q ↦ q.1.H.edges) ++
      (Net.onceGlue (linkEdges gs) (desLinks gs)).map fun g ↦
        (Net.sum ((combParts V X gs).map Prod.fst)).glueEdge g.1 := by
  rw [combine_eq V, withFixed_H, glue_edges]
  simp [combParts, List.flatMap_map]

/-- **The combined network of case (b) is bridgeless** when a variable group is linked at the
pendant vertex (`j₁`) and at a vertex of the long cycle (`j₂`). -/
theorem isBridgeless_combine_bUnit (h : UnitOK Gx V gs inc t) (hD : SWOK Gx V (pendantD c C))
    (hc : c.1.length = 2) {g : Group} (hg : g ∈ gs) (hv : g.var = true) {j₁ j₂ : Inc}
    (hj₁ : j₁ ∈ g.net.inc) (hj₂ : j₂ ∈ g.net.inc) (hw : j₂.far ∈ C.1)
    (hz : (c.1.getD 0 0 ∈ C.1 ∧ c.1.getD 1 0 = j₁.far) ∨
      (c.1.getD 1 0 ∈ C.1 ∧ c.1.getD 0 0 = j₁.far)) :
    (combine (bUnit V c C gs inc t) gs).H.IsBridgeless := by
  set f : ℕ → ℕ := fun v ↦ Nat.pair v 0 with hf
  have hcP := h.combOK_unitNet (t := t) hD
  have hbP := hcP.isBridgeless_combine (isBridgeless_unitNet hD)
  set gl := Net.onceGlue (linkEdges gs) (desLinks gs) with hgl
  set Q := (gs.filter (·.var)).map fun g ↦ (g.net, g.U) with hQ
  set EQ := Q.flatMap fun q ↦ q.1.H.edges with hEQ
  set SP := Net.sum ((combParts V (unitNet V (pendantD c C) gs inc t) gs).map Prod.fst)
    with hSP
  set Eg := gl.map fun g ↦ SP.glueEdge g.1 with hEg
  set A := ([C].flatMap swSteps).map (Prod.map f f) with hA
  set p := Prod.map f f (cStep c) with hp
  have eS : ∀ e, (Net.sum ((combParts V (bUnit V c C gs inc t) gs).map Prod.fst)).glueEdge e =
      SP.glueEdge e := fun e ↦ rfl
  have hBH : (combine (bUnit V c C gs inc t) gs).H =
      ⟨V.map f ++ Q.flatMap fun q ↦ q.1.H.verts, A ++ p :: (EQ ++ Eg)⟩ := by
    change (⟨(combine (bUnit V c C gs inc t) gs).H.verts,
      (combine (bUnit V c C gs inc t) gs).H.edges⟩ : MGraph) = _
    rw [combine_H_verts, combine_H_edges (V := V)]
    simp only [eS]
    change (⟨V.map f ++ _, ((([C].flatMap swSteps ++ [cStep c]).map (Prod.map f f) ++ EQ) ++
      Eg)⟩ : MGraph) = _
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append]
    rfl
  have hPH : (combine (unitNet V (pendantD c C) gs inc t) gs).H =
      ⟨V.map f ++ Q.flatMap fun q ↦ q.1.H.verts, A ++ p :: p.swap :: (EQ ++ Eg)⟩ := by
    change (⟨(combine (unitNet V (pendantD c C) gs inc t) gs).H.verts,
      (combine (unitNet V (pendantD c C) gs inc t) gs).H.edges⟩ : MGraph) = _
    rw [combine_H_verts, combine_H_edges (V := V)]
    have he : (unitNet V (pendantD c C) gs inc t).H.edges =
        ([C].flatMap swSteps ++ [cStep c, (c.1.getD 1 0, c.1.getD 0 0)]).map (Prod.map f f) := by
      rw [← pend_edges (vs := V) (inc := inc ++ linkIncs gs) (t := t) hc]
      rfl
    rw [he]
    change (⟨V.map f ++ _, _⟩ : MGraph) = _
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append]
    rfl
  rw [hPH] at hbP
  rw [hBH]
  refine isBridgeless_erase_parallel hbP ?_
  -- the ends of the doubled edge are linked without it
  set E := A ++ (EQ ++ Eg) with hE
  have hglue := hcP.glueOK
  rw [combParts] at hglue
  have hgv : g ∈ gs.filter (·.var) := List.mem_filter.2 ⟨hg, by simpa using hv⟩
  have hq : (g.net, g.U) ∈ Q := List.mem_map.2 ⟨g, hgv, rfl⟩
  obtain ⟨-, hwf, -, -, -, hfar, -, hconn⟩ := h.var_valid hgv
  -- the glued edge of a link of `g`
  have hlink : ∀ j ∈ g.net.inc, ∃ a ∈ g.net.H.verts, (f j.far, a) ∈ Eg := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hj
    have hle : g.net.inc[k].edge ∈ linkEdges gs := mem_linkEdges hgv hj
    have hgl' : g.net.inc[k].edge ∈ gl.map Prod.fst := by rw [hgl, Net.onceGlue_fst]; exact hle
    have h0 : g.net.inc[k].edge ∈ (unitNet V (pendantD c C) gs inc t).inc.map Inc.edge := by
      change _ ∈ (inc ++ linkIncs gs).map Inc.edge
      rw [List.map_append, linkIncs_edges]
      exact List.mem_append_right _ hle
    obtain ⟨b, -, hbe⟩ := glueEdge_link hglue hq hk hgl' h0
    have hbe' : SP.glueEdge g.net.inc[k].edge = (b, g.net.att.getD k 0) := hbe
    have hatts : (unitNet V (pendantD c C) gs inc t).attsOf (extName g.net.inc[k].edge) =
        [f g.net.inc[k].far] := by
      have hr : revInc g.net.inc[k] ∈ inc ++ linkIncs gs :=
        List.mem_append_right _ (mem_linkIncs.2 ⟨g, hgv, _, hj, rfl⟩)
      exact attsOf_own0 (L := inc ++ linkIncs gs) (wf_swNet hD h.wf h.incOK_unit) rfl rfl hr
    have hb1 : (SP.glueEdge g.net.inc[k].edge).1 = f g.net.inc[k].far := by
      change (SP.attsOf (extName g.net.inc[k].edge)).getD 0 0 = _
      have hs := Net.attsOf_sum hglue.aligned (extName g.net.inc[k].edge)
      rw [show SP = Net.sum (List.map Prod.fst ((unitNet V (pendantD c C) gs inc t, V) ::
        List.map (fun g ↦ (g.net, g.U)) (List.filter (fun x ↦ x.var) gs))) from rfl, hs,
        List.map_cons, List.flatMap_cons, hatts]
      rfl
    have hb : b = f g.net.inc[k].far := by rw [← hb1, hbe']
    have hatt : g.net.att.getD k 0 ∈ g.net.H.verts := by
      have hk' : k < g.net.att.length := by rw [hwf.aligned.2.2.1]; exact hk
      rw [List.getD_eq_getElem _ _ hk']
      exact hwf.local.2 _ (List.getElem_mem _)
    refine ⟨g.net.att.getD k 0, hatt, ?_⟩
    obtain ⟨g', hg', hge⟩ := List.mem_map.1 hgl'
    have := List.mem_map_of_mem (f := fun g ↦ SP.glueEdge g.1) hg'
    simp only [hge, hbe'] at this
    rw [← hb]
    exact this
  -- inside the group
  have hgE : ∀ e ∈ g.net.H.edges, e ∈ E := fun e he ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, hq, he⟩))
  have hgC := (isConnected_iff _).1 hconn
  obtain ⟨a₁, ha₁, he₁⟩ := hlink j₁ hj₁
  obtain ⟨a₂, ha₂, he₂⟩ := hlink j₂ hj₂
  have hEg : ∀ e ∈ Eg, e ∈ E := fun e he ↦ List.mem_append_right _ (List.mem_append_right _ he)
  have h12 : LinkedL E (f j₁.far) (f j₂.far) :=
    ((LinkedL.of_mem (hEg _ he₁)).trans ((hgC a₁ ha₁ a₂ ha₂).mono hgE)).trans
      (LinkedL.of_mem (hEg _ he₂)).symm
  -- along the long cycle
  have hCl : ∀ u ∈ C.1, LinkedL E (f u) (f j₂.far) := by
    intro u hu
    have hS : ∀ i < C.1.length, (C.1.getD i 0, C.1.getD ((i + 1) % C.1.length) 0) ∈
        swSteps C := fun i hi ↦ mem_swSteps_getD hi
    have hl := linked_walk hS u hu _ hw
    refine LinkedL.hom (φ := f) (fun q hq' ↦ LinkedL.of_mem ?_) hl
    exact List.mem_append_left _ (List.mem_map.2 ⟨q, by simpa using hq', rfl⟩)
  rcases hz with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · change LinkedL E (f (c.1.getD 0 0)) (f (c.1.getD 1 0))
    rw [h1]
    exact (hCl _ h0).trans h12.symm
  · change LinkedL E (f (c.1.getD 0 0)) (f (c.1.getD 1 0))
    rw [h0]
    exact h12.trans (hCl _ h1).symm

end BUnit

/-! ### The pendant vertex and the guard of case (b) -/

section Guard

/-- The pendant vertex: the vertex of the doubled edge off the long cycle. -/
def zOf (c C : List ℕ × List ℕ) : ℕ :=
  if C.1.contains (c.1.getD 0 0) then c.1.getD 1 0 else c.1.getD 0 0

/-- **The guard of case (b)**: some variable group has a link at `z` and a link elsewhere. -/
def mixedB (z : ℕ) (gs : List Group) : Bool :=
  gs.any fun g ↦ g.var && (g.net.inc.any fun j ↦ j.far == z) && g.net.inc.any fun j ↦ j.far != z

theorem mixedB_iff {z : ℕ} {gs : List Group} : mixedB z gs = true ↔
    ∃ g ∈ gs, g.var = true ∧ (∃ j ∈ g.net.inc, j.far = z) ∧ ∃ j ∈ g.net.inc, j.far ≠ z := by
  simp [mixedB, and_assoc]

/-- **The shape of the doubled pendant edge**: one end of the doubled edge is on the long cycle,
the other is the pendant vertex `zOf c C`, off the cycle; every vertex of the walk is on the
cycle or is the pendant vertex. -/
theorem pendant_shape {p : List ℕ} {c C : List ℕ × List ℕ} (h : PendantOK Gx p c C) :
    ((c.1.getD 0 0 ∈ C.1 ∧ c.1.getD 1 0 = zOf c C) ∨
      (c.1.getD 1 0 ∈ C.1 ∧ c.1.getD 0 0 = zOf c C)) ∧ zOf c C ∉ C.1 ∧
      ∀ v ∈ p, v ∈ C.1 ∨ v = zOf c C := by
  have hc := Net.eq_pair_of_length_two h.two
  -- a vertex of the doubled edge lies on the long cycle
  obtain ⟨x, hxc, hxC⟩ : ∃ x ∈ c.1, x ∈ C.1 := by
    by_contra hno
    have h01 := (h.walk2.step 0 (by rw [h.two]; omega)).2.2
    rw [h.two] at h01
    have hc0 : c.1.getD 0 0 ∈ c.1 := Circle.pos_mem (by rw [h.two]; omega)
    have hc1 : c.1.getD 1 0 ∈ c.1 := Circle.pos_mem (by rw [h.two]; omega)
    have hn0 : c.1.getD 0 0 ∉ C.1 := fun hm ↦ hno ⟨_, hc0, hm⟩
    have hn1 : c.1.getD 1 0 ∉ C.1 := fun hm ↦ hno ⟨_, hc1, hm⟩
    have hnd : (c.1.getD 0 0 :: c.1.getD 1 0 :: C.1).Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hn1, h.nodupC⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨h01, hn0⟩
    have := length_le_dedup hnd fun v hv ↦ by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h.sub _ (List.mem_append_left _ hc0)
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact h.sub _ (List.mem_append_left _ hc1)
        · exact h.sub _ (List.mem_append_right _ hv)
    have := h.d1
    have := h.lenC
    simp only [List.length_cons] at *
    omega
  obtain ⟨z, hzc, hzC, -⟩ := h.miss
  rw [hc] at hxc hzc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxc hzc
  have hshape : (c.1.getD 0 0 ∈ C.1 ∧ c.1.getD 1 0 = zOf c C ∧ zOf c C ∉ C.1) ∨
      (c.1.getD 1 0 ∈ C.1 ∧ c.1.getD 0 0 = zOf c C ∧ zOf c C ∉ C.1) := by
    by_cases h0 : c.1.getD 0 0 ∈ C.1
    · have hz : zOf c C = c.1.getD 1 0 := by
        have h' : C.1.contains (c.1.getD 0 0) = true := List.contains_iff_mem.2 h0
        simp only [zOf, h', ↓reduceIte]
      refine Or.inl ⟨h0, hz.symm, ?_⟩
      rw [hz]
      rcases hzc with rfl | rfl
      · exact absurd h0 hzC
      · exact hzC
    · have hz : zOf c C = c.1.getD 0 0 := by
        have h' : C.1.contains (c.1.getD 0 0) = false :=
          Bool.eq_false_iff.2 fun h'' ↦ h0 (List.contains_iff_mem.1 h'')
        simp only [zOf, h', Bool.false_eq_true, ↓reduceIte]
      refine Or.inr ⟨?_, hz.symm, hz ▸ h0⟩
      rcases hxc with rfl | rfl
      · exact absurd hxC h0
      · exact hxC
  refine ⟨hshape.imp (fun h' ↦ ⟨h'.1, h'.2.1⟩) (fun h' ↦ ⟨h'.1, h'.2.1⟩),
    hshape.elim (·.2.2) (·.2.2), fun v hv ↦ ?_⟩
  rcases List.mem_append.1 (h.cover v hv) with hv' | hv'
  · rw [hc] at hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hshape with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rcases hv' with rfl | rfl <;> tauto
  · exact Or.inl hv'

end Guard

/-! ### The result of case (b) -/

section BRes

variable {V : List ℕ} {gs : List Group} {c C : List ℕ × List ℕ} {inc : List Inc} {t : ℕ}
  {J : JoinQuery → Option (List Bool)}

/-- **The (A) result of case (b)**: the unit network `bUnit` combined with the groups, closed by
a minimum even edge set (normalized). -/
def bRes (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (V : List ℕ) (c C : List ℕ × List ℕ)
    (gs : List Group) (inc : List Inc) (t : ℕ) : Res :=
  closedResN J Gx (combine (bUnit V c C gs inc t) gs)

theorem cExt_bUnit : ∀ x ∈ (bUnit V c C gs inc t).cExt, 0 ≤ x := by
  intro x hx
  change x ∈ (inc ++ linkIncs gs).map fun _ ↦ (0 : ℚ) at hx
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
  exact le_rfl

/-- The facts of case (b), from the doubled pendant edge and the guard. -/
theorem bFacts {U : UnitW} (hP : PendantOK Gx U.pos c C) (h : UnitOK Gx U.V gs inc t)
    (hmix : mixedB (zOf c C) gs = true) : ∃ g ∈ gs, g.var = true ∧ ∃ j₁ ∈ g.net.inc,
      ∃ j₂ ∈ g.net.inc, j₂.far ∈ C.1 ∧ ((c.1.getD 0 0 ∈ C.1 ∧ c.1.getD 1 0 = j₁.far) ∨
        (c.1.getD 1 0 ∈ C.1 ∧ c.1.getD 0 0 = j₁.far)) := by
  obtain ⟨g, hg, hv, ⟨j₁, hj₁, h₁⟩, ⟨j₂, hj₂, h₂⟩⟩ := mixedB_iff.1 hmix
  obtain ⟨hsh, -, hcov⟩ := pendant_shape hP
  have hfar := (valid_var' (h.groups g hg) hv).2.2.2.2.2.1 j₂ hj₂
  have hw : j₂.far ∈ C.1 := by
    rcases hcov _ (List.mem_dedup.1 hfar) with h' | h'
    · exact h'
    · exact absurd h' h₂
  refine ⟨g, hg, hv, j₁, hj₁, j₂, hj₂, hw, ?_⟩
  rw [h₁]
  exact hsh

theorem valid_bRes (hJ : IsMinJoinAlg J) {U : UnitW} (hk : 7 ≤ U.k)
    (hP : PendantOK Gx U.pos c C) (h : UnitOK Gx U.V gs inc t) (hmix : mixedB (zOf c C) gs = true) :
    (bRes J Gx U.V c C gs inc t).Valid Gx (U.V ++ gs.flatMap Group.U) := by
  have hD : SWOK Gx U.V (pendantD c C) := swok_pendant hP
  have hC : 4 ≤ C.1.length := by have := hP.lenC; unfold UnitW.k at hk; omega
  have hcb := combOK_bUnit h hD hP.two hC
  obtain ⟨g, hg, hv, j₁, hj₁, j₂, hj₂, hw, hz⟩ := bFacts hP h hmix
  exact valid_closedResN hJ hcb.wf_combine hcb.sound_combine hcb.incOK_combine
    (hcb.cExt_combine cExt_bUnit) (isBridgeless_combine_bUnit h hD hP.two hg hv hj₁ hj₂ hw hz)

theorem value_bRes {U : UnitW} (hk : 7 ≤ U.k) (hP : PendantOK Gx U.pos c C)
    (h : UnitOK Gx U.V gs inc t) :
    (bRes J Gx U.V c C gs inc t).net.value =
      4 / 3 * (U.k : ℚ) - 8 / 3 + (gs.map Group.charge).sum := by
  have hD : SWOK Gx U.V (pendantD c C) := swok_pendant hP
  have hC : 4 ≤ C.1.length := by have := hP.lenC; unfold UnitW.k at hk; omega
  have hcb := combOK_bUnit h hD hP.two hC
  rw [bRes, value_combResN hcb]
  have hv : (bUnit U.V c C gs inc t).value = 4 / 3 * (C.1.length : ℚ) :=
    value_bNet (vs := U.V) (c := c) (inc := inc ++ linkIncs gs) (t := t) hC
  have hl : (C.1.length : ℚ) + 2 = U.k := by exact_mod_cast hP.lenC
  rw [hv]
  linarith

/-- **Doubled pendant edge, a group linked at the pendant vertex and elsewhere**: the result of
case (b) is valid and meets the requirement (Lemma 8.7(iii)). -/
theorem reqTop_bRes (hJ : IsMinJoinAlg J) {U : UnitW} (he : U.exc = false) (hd : U.d = 1)
    (hk : 7 ≤ U.k) (hP : PendantOK Gx U.pos c C) (h : UnitOK Gx U.V gs inc t)
    (hmix : mixedB (zOf c C) gs = true) :
    ReqTop U (gs.map Group.charge).sum (bRes J Gx U.V c C gs inc t) := by
  have hD : SWOK Gx U.V (pendantD c C) := swok_pendant hP
  have hC : 4 ≤ C.1.length := by have := hP.lenC; unfold UnitW.k at hk; omega
  have hcb := combOK_bUnit h hD hP.two hC
  obtain ⟨g, hg, hv, j₁, hj₁, j₂, hj₂, hw, hz⟩ := bFacts hP h hmix
  have hb := isBridgeless_combine_bUnit (t := t) (inc := inc) h hD hP.two hg hv hj₁ hj₂ hw hz
  have hcl := closed_closedResN_le hJ hcb.wf_combine hcb.sound_combine hb
    (hcb.cExt_combine cExt_bUnit)
  have hval := value_bRes (J := J) hk hP h
  change ((bRes J Gx U.V c C gs inc t).closed.sum : ℚ) ≤
    (bRes J Gx U.V c C gs inc t).net.value at hcl
  refine (reqTop_nonexc he).2 ?_
  rw [eff_of_A rfl, beta_of_A rfl, hd, Nat.cast_one]
  have hk' : (7 : ℚ) ≤ U.k := by exact_mod_cast hk
  exact max_le (by linarith) (by linarith)

theorem inc_bRes {U : UnitW} (hk : 7 ≤ U.k) (hP : PendantOK Gx U.pos c C)
    (h : UnitOK Gx U.V gs inc t) : (bRes J Gx U.V c C gs inc t).net.inc = inc := by
  have hD : SWOK Gx U.V (pendantD c C) := swok_pendant hP
  have hC : 4 ≤ C.1.length := by have := hP.lenC; unfold UnitW.k at hk; omega
  exact inc_combine_unit h (combOK_bUnit h hD hP.two hC) rfl

theorem owned_bRes {U : UnitW} (hk : 7 ≤ U.k) (hP : PendantOK Gx U.pos c C)
    (h : UnitOK Gx U.V gs inc t) :
    (bRes J Gx U.V c C gs inc t).net.Owned (U.V ++ gs.flatMap Group.U) := by
  have hD : SWOK Gx U.V (pendantD c C) := swok_pendant hP
  have hC : 4 ≤ C.1.length := by have := hP.lenC; unfold UnitW.k at hk; omega
  exact owned_combResN (combOK_bUnit h hD hP.two hC)

theorem thirds_bNet {vs : List ℕ} : (bNet vs c C inc t).Thirds := by
  have h := thirds_swNet (vs := vs) (D := [C]) (inc := inc) (t := t)
  refine ⟨?_, h.2⟩
  have h1 := h.1
  change (3 * ([C].map swConst).sum).den = 1 at h1
  change (3 * (([C].map swConst).sum + 2)).den = 1
  obtain ⟨z, hz⟩ := sum_swConst_int [C]
  rw [hz, show (3 : ℚ) * (z + 2) = ((3 * z + 6 : ℤ) : ℚ) by push_cast; ring]
  exact Rat.den_intCast _

theorem thirds_bRes (hth : ∀ g ∈ gs, g.var = true → g.net.Thirds) :
    (bRes J Gx V c C gs inc t).net.Thirds :=
  thirds_combine (thirds_bNet (vs := V) (c := c) (C := C) (inc := inc ++ linkIncs gs) (t := t)) hth

end BRes

end GraphicTSP.Mass.Pend
