module

public import GraphicTSP.Mass.SmallCfgSel
public import GraphicTSP.Mass.PendantBase

/-!
# Every parity of a small piece from one closed solution (Lemma 8.12)

The unit network `Pend.unitNet V D gs inc t` (the split walk over the constituents `D`, owned by
the actual vertices `V`) combined with the groups. When every constituent has length at most
four the unit network costs exactly `k = Σ |c|` under every selection (`cost_unitNet_le4`).

* `exists_closedSel`: a closed even selection `σ*` of the combination of cost at most
  `Σ swVal + F` (Lemmas 7.7 and 7.8).
* **`exists_real`**: for every even set `X` of ports, changing `σ*` on the unit's own names (an
  `X`-join on the steps, one incidence per port of `X`) gives a connected multiset of the piece
  with odd set `X`, of size at most `cost σ* − (k − s)`, where `s` is the size of the unit's
  realization under the new selection; the selected steps at each vertex change parity exactly at
  `X`.
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets

variable {Gx : MGraph} {V : List ℕ} {D : List (List ℕ × List ℕ)} {gs : List Group}
  {inc : List Inc} {t : ℕ}

/-! ### The unit network with constituents of length at most four -/

theorem swConst_le4 (c : List ℕ × List ℕ) (h : c.1.length ≤ 4) : swConst c = c.1.length := by
  unfold swConst
  split_ifs with h4
  · have : c.1.length = 4 := by omega
    rw [this]
    norm_num
  · rfl

theorem swCoef_le4 (c : List ℕ × List ℕ) (h : c.1.length ≤ 4) : swCoef c = 0 := by
  unfold swCoef
  split_ifs with h4
  · have : (c.1.length : ℚ) = 4 := by exact_mod_cast (show c.1.length = 4 by omega)
    rw [this]
    norm_num
  · rfl

theorem swVal_le4 (c : List ℕ × List ℕ) (h : c.1.length ≤ 4) : swVal c = c.1.length := by
  unfold swVal
  split_ifs with h4
  · have : (c.1.length : ℚ) = 4 := by exact_mod_cast (show c.1.length = 4 by omega)
    rw [this]
    norm_num
  · rfl

theorem swLen_cons (c : List ℕ × List ℕ) (D : List (List ℕ × List ℕ)) :
    swLen (c :: D) = c.1.length + swLen D := by
  simp [swLen]

theorem swCost_le4 (σ : ℕ → Bool) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    (∀ c ∈ D, c.1.length ≤ 4) → swCost t σ off D = swLen D
  | _, [], _ => by simp [swCost, swLen]
  | off, c :: D, h => by
    rw [swCost, swConst_le4 c (h c List.mem_cons_self), swCoef_le4 c (h c List.mem_cons_self),
      swCost_le4 σ _ D fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc'), swLen_cons]
    push_cast
    ring

theorem sum_swVal_le4 : ∀ (D : List (List ℕ × List ℕ)), (∀ c ∈ D, c.1.length ≤ 4) →
    (D.map swVal).sum = swLen D
  | [], _ => by simp [swLen]
  | c :: D, h => by
    rw [List.map_cons, List.sum_cons, swVal_le4 c (h c List.mem_cons_self),
      sum_swVal_le4 D fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc'), swLen_cons]
    push_cast
    ring

/-- **The unit network costs `k`** when every constituent has length at most four. -/
theorem cost_unitNet_le4 (h4 : ∀ c ∈ D, c.1.length ≤ 4) (σ : ℕ → Bool) :
    (Pend.unitNet V D gs inc t).cost σ = swLen D := by
  change (swNet V D (inc ++ Pend.linkIncs gs) t).cost σ = _
  rw [cost_swNet, swCost_le4 σ 0 D h4]

theorem realizeOn_unitNet (hD : SWOK Gx V D) (σ : ℕ → Bool) :
    (Pend.unitNet V D gs inc t).realizeOn Gx σ = swMult Gx t σ 0 D :=
  realizeOn_swNet (vs := V) (inc := inc ++ Pend.linkIncs gs) (fun c hc ↦ (hD.cyc c hc).k_pos) σ

theorem aux_unitNet :
    (Pend.unitNet V D gs inc t).aux = (List.range (swLen D)).map (freshName t) :=
  aux_swNet (vs := V) (inc := inc ++ Pend.linkIncs gs)

/-- **The even condition of the unit network**: at every actual vertex, the selected steps and
the selected incidences have even total. -/
theorem evenSel_unitNet_iff (hU : Pend.UnitOK Gx V gs inc t) (hD : SWOK Gx V D)
    (σ : ℕ → Bool) : (Pend.unitNet V D gs inc t).EvenSel σ ↔
      ∀ x ∈ V, Even (swSel t σ x 0 D + incCnt (inc ++ Pend.linkIncs gs) σ x) := by
  rw [Pend.unitNet, Pend.own0, evenSel_relabelNet (wf_swNet hD hU.wf hU.incOK_unit).local
    (Pend.injV_pair0 _)]
  unfold Net.EvenSel
  refine forall₂_congr fun x _ ↦ ?_
  change Even ((((D.flatMap swSteps).zip (swNames t 0 D)).filter _).length +
    ((((inc ++ Pend.linkIncs gs).map Inc.port).zip ((inc ++ Pend.linkIncs gs).map
      fun j ↦ extName j.edge)).filter _).length) ↔ _
  rw [filter_zip_swNames σ x 0 D, length_filter_att_ext]

/-! ### The closed solution -/

/-- **A closed even selection** of the combination of cost at most its value
`Σ swVal + F`. -/
theorem exists_closedSel (hU : Pend.UnitOK Gx V gs inc t) (hD : SWOK Gx V D) :
    ∃ σs, (combine (Pend.unitNet V D gs inc t) gs).EvenSel σs ∧
      (∀ j ∈ inc, σs (extName j.edge) = false) ∧
      (combine (Pend.unitNet V D gs inc t) gs).cost σs ≤
        (D.map swVal).sum + (gs.map Group.charge).sum := by
  have hcb := hU.combOK_unitNet (t := t) hD
  obtain ⟨σs, hev, hext, hcost⟩ := exists_closed_le_value hcb.wf_combine
    (hcb.isBridgeless_combine (Pend.isBridgeless_unitNet hD))
    (hcb.cExt_combine Pend.cExt_unitNet)
  refine ⟨σs, hev, fun j hj ↦ hext _ ?_, ?_⟩
  · rw [hcb.ext_combine, Pend.inc_combine_unit hU hcb rfl]
    exact List.mem_map_of_mem hj
  · rwa [hcb.value_combine, Pend.value_unitNet fun c hc ↦ (hD.cyc c hc).k_pos] at hcost

/-! ### Every parity -/

theorem portSel_of_not_mem {X : List ℕ} (hXp : ∀ p ∈ X, ∃ j ∈ inc, j.port = p) {s : ℕ}
    (hs : ∀ j ∈ inc, s ≠ extName j.edge) : portSel inc X s = false := by
  unfold portSel
  rw [List.contains_eq_mem, decide_eq_false_iff_not]
  intro hm
  obtain ⟨p, hp, hps⟩ := List.mem_map.1 hm
  exact hs _ (pickInc_spec (hXp p hp)).1 hps.symm

/-- **Every parity of the piece from one closed solution**: for an even set `X` of ports, a
selection `σ` of the unit's steps whose selected steps change parity exactly at `X`, with a
connected multiset of the piece with odd set `X` of size at most `cost σ* − (k − s)`, `s` the
size of the unit's realization under `σ`. -/
theorem exists_real (hU : Pend.UnitOK Gx V gs inc t) (hD : SWOK Gx V D)
    (h4 : ∀ c ∈ D, c.1.length ≤ 4) {σs : ℕ → Bool}
    (hσs : (combine (Pend.unitNet V D gs inc t) gs).EvenSel σs)
    (hσx : ∀ j ∈ inc, σs (extName j.edge) = false) {X : List ℕ} (hXn : X.Nodup)
    (hXp : ∀ p ∈ X, ∃ j ∈ inc, j.port = p) (hXe : Even X.length) :
    ∃ σ : ℕ → Bool, (Gx.cW (V ++ gs.flatMap Group.U) X : ℚ) +
        ((swLen D : ℚ) - Gx.size (swMult Gx t σ 0 D)) ≤
          (combine (Pend.unitNet V D gs inc t) gs).cost σs ∧
      ∀ v, swSel t σ v 0 D % 2 = (swSel t σs v 0 D + if v ∈ X then 1 else 0) % 2 := by
  have hcb := hU.combOK_unitNet (t := t) hD
  set N := Pend.unitNet V D gs inc t with hN
  have hXV : X ⊆ V := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := hXp p hp
    exact hU.port j hj
  obtain ⟨ρ, hρ⟩ := exists_stepJoin (t := t) hD hXV hXn hXe
  set σ : ℕ → Bool := fun s ↦ if s ∈ N.aux then (σs s ^^ ρ s) else (σs s || portSel inc X s)
    with hσ
  have hnd : (inc.map Inc.edge).Nodup := hU.incOK.1
  have hincLink : ∀ j ∈ inc, j.edge ∉ linkEdges gs := by
    intro j hj hl
    have h2 := hU.incOK_unit.1
    rw [List.map_append, Pend.linkIncs_edges] at h2
    exact List.disjoint_of_nodup_append h2 (List.mem_map_of_mem hj) hl
  have hauxInc : ∀ s ∈ N.aux, ∀ j ∈ inc, s ≠ extName j.edge := by
    intro s hs j _ h
    rw [aux_unitNet] at hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact freshName_ne_extName t i j.edge h
  have hF1 : ∀ i < swLen D, σ (freshName t i) = (σs (freshName t i) ^^ ρ (freshName t i)) := by
    intro i hi
    have : freshName t i ∈ N.aux := by
      rw [aux_unitNet]
      exact List.mem_map_of_mem (List.mem_range.2 hi)
    simp only [hσ, this, ↓reduceIte]
  have hout : ∀ s, s ∉ N.aux → (∀ j ∈ inc, s ≠ extName j.edge) → σ s = σs s := by
    intro s h1 h2
    simp only [hσ, h1, ↓reduceIte, portSel_of_not_mem hXp h2, Bool.or_false]
  have hF4 : ∀ j ∈ inc, σ (extName j.edge) = portSel inc X (extName j.edge) := by
    intro j hj
    have h1 : extName j.edge ∉ N.aux := fun h ↦ hauxInc _ h j hj rfl
    simp only [hσ, h1, ↓reduceIte, hσx j hj, Bool.false_or]
  have hF3 : ∀ e ∈ linkEdges gs, σ (extName e) = σs (extName e) := by
    intro e he
    refine hout _ (fun h ↦ ?_) fun j hj h ↦ hincLink j hj (by rw [← extName_inj.1 h]; exact he)
    rw [aux_unitNet] at h
    obtain ⟨i, -, hi⟩ := List.mem_map.1 h
    exact freshName_ne_extName t i e hi
  have hF2 : ∀ g ∈ gs.filter (·.var), ∀ s ∈ g.net.aux ++ g.net.ext, σ s = σs s := by
    intro g hg s hs
    rcases List.mem_append.1 hs with hs | hs
    · refine hout s (fun h ↦ ?_) fun j hj h ↦ ?_
      · exact List.disjoint_of_nodup_append hcb.aux h (List.mem_flatMap.2 ⟨g, hg, hs⟩)
      · have hg' := List.mem_filter.1 hg
        exact hU.auxOut g hg'.1 (by simpa using hg'.2) s hs j hj h
    · rw [(hcb.var_valid hg).2.1.ext_eq] at hs
      obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hs
      exact hF3 _ (mem_linkEdges hg hj')
  have hF5 : ∀ j ∈ Pend.linkIncs gs, σ (extName j.edge) = σs (extName j.edge) := fun j hj ↦
    hF3 _ (by rw [← Pend.linkIncs_edges]; exact List.mem_map_of_mem hj)
  -- the even condition, part by part
  have hσsP := (cmb_evenSel_iff hcb σs).1 hσs
  have hσM : (combine N gs).EvenSel σ := by
    refine (cmb_evenSel_iff hcb σ).2 fun p hp ↦ ?_
    rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
    · have h0 := (evenSel_unitNet_iff hU hD σs).1 (hσsP _ hp)
      refine (evenSel_unitNet_iff hU hD σ).2 fun x hx ↦ ?_
      have e0 := h0 x hx
      rw [incCnt_append, incCnt_eq_zero hσx, zero_add] at e0
      rw [incCnt_append, incCnt_congr hF4, incCnt_portSel hnd hXp, incCnt_congr hF5]
      have h1 := swSel_xor hF1 x
      have h2 := hρ x
      rw [Nat.even_iff] at e0 ⊢
      split_ifs at h2 ⊢ <;> omega
    · exact (Net.evenSel_congr _ (hF2 g hg)).2 (hσsP _ hp)
  -- the cost
  have hcN : ∀ τ, N.cost τ = swLen D := cost_unitNet_le4 h4
  have hcost : (combine N gs).cost σ = (combine N gs).cost σs := by
    have := cmb_cost_congr hcb hF2 hF3
    rw [hcN, hcN] at this
    linarith
  -- the slack
  have hsl := cmb_size_slack hcb hσM
  rw [hcN, realizeOn_unitNet hD] at hsl
  -- the shape
  obtain ⟨-, -, hin, hcon, hpar, -⟩ := hcb.sound_combine σ hσM
  have hMinc : (combine N gs).inc = inc := Pend.inc_combine_unit hU hcb rfl
  have hodd : ∀ v, (combine N gs).OddAt σ v ↔ v ∈ X := by
    intro v
    rw [Net.oddAt_iff_countP hcb.ext_combine, hMinc]
    change incCnt inc σ v % 2 = 1 ↔ _
    rw [incCnt_congr hF4, incCnt_portSel hnd hXp]
    split_ifs with h <;> simp [h]
  have hIC : Gx.IsConnOdd ((combine N gs).realizeOn Gx σ) (V ++ gs.flatMap Group.U) X :=
    ⟨hin, hcon, fun v hv ↦ (hpar v hv).trans (hodd v)⟩
  have hcW : Gx.cW (V ++ gs.flatMap Group.U) X ≤ Gx.size ((combine N gs).realizeOn Gx σ) :=
    Nat.sInf_le ⟨_, hIC, rfl⟩
  refine ⟨σ, ?_, fun v ↦ ?_⟩
  · have : (Gx.cW (V ++ gs.flatMap Group.U) X : ℚ) ≤ Gx.size ((combine N gs).realizeOn Gx σ) := by
      exact_mod_cast hcW
    rw [← hcost]
    linarith
  · have h1 := swSel_xor hF1 v
    have h2 := hρ v
    split_ifs at h2 ⊢ <;> omega

end GraphicTSP.Mass.SmallCfg
