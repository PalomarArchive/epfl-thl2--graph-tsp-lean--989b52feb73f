module

public import GraphicTSP.Mass.PendCVal

/-!
# The doubled pendant edge, case (c): the outside groups

The variable groups linked at `z` are closed at `z` by the empty walk at `z` combined with them
(`zRes`); the fixed groups are added as they are (`fixSum`); their total is `zL`.

* `ZOK`, `ZOK.combOK`: the facts of the groups at the single vertex `[z]` (the unit facts
  `Pend.UnitOK` without outer incidences or leaving edges) give `CombOK` for the empty walk.
* `Ctx.zRes_closed`, `Ctx.zRes_le`: `zRes` is a closed solution of `z` and the groups linked at
  `z`, costing at most their charges.
* `Ctx.trOK`: **the setting of the translation** (`TrOK`) holds for the unit's data.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets Pend

/-! ### The groups at a single vertex -/

/-- The facts of variable groups at the single vertex `z` with owner tag `t`. -/
structure ZOK (Gx : MGraph) (z : ℕ) (gs : List Group) (t : ℕ) : Prop where
  wf : Gx.WF
  groups : ∀ g ∈ gs, g.Valid Gx [z]
  nodup : ([z] ++ gs.flatMap Group.U).Nodup
  owned : ∀ g ∈ gs, g.var = true → g.net.Owned g.U
  aux : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup
  auxExt : ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
    ((gs.filter (·.var)).flatMap fun g ↦ g.net.ext)
  fresh : ∀ g ∈ gs, g.var = true → ∀ s ∈ g.net.aux, ∀ i, s ≠ freshName t i

theorem swok_nil (Gx : MGraph) (z : ℕ) : SWOK Gx [z] [] :=
  ⟨List.nodup_singleton z, fun _ h ↦ absurd h List.not_mem_nil,
    fun _ h ↦ absurd h List.not_mem_nil, fun u hu v hv ↦ by
      rw [List.mem_singleton] at hu hv
      rw [hu, hv]
      exact Relation.EqvGen.refl _⟩

namespace ZOK

variable {Gx : MGraph} {z : ℕ} {gs : List Group} {t : ℕ} (h : ZOK Gx z gs t)
include h

theorem var_valid {g : Group} (hg : g ∈ gs.filter (·.var)) :
    g.U.Disjoint [z] ∧ g.net.WF ∧ g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧
      IncOK Gx g.U g.net.inc ∧ (∀ j ∈ g.net.inc, j.far ∈ [z]) ∧ g.net.closeAt.IsBridgeless ∧
        g.net.H.IsConnected := by
  have hg' := List.mem_filter.1 hg
  exact valid_var' (h.groups g hg'.1) (by simpa using hg'.2)

theorem nodup_var : ([z] ++ (gs.filter (·.var)).flatMap Group.U).Nodup :=
  (((List.filter_sublist).flatMap Group.U).append_left [z]).nodup h.nodup

theorem nodup_links : (linkEdges gs).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun g hg ↦ (h.var_valid hg).2.2.2.2.1.1, ?_⟩
  have hU := (List.nodup_flatMap.1 (List.nodup_append.1 h.nodup_var).2.1).2
  refine hU.imp_of_mem fun {a b} ha hb hab ↦ ?_
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  exact links_disjoint (h.groups a ha'.1) (by simpa using ha'.2) (h.groups b hb'.1)
    (by simpa using hb'.2) hab

/-- The incidences of the empty walk at `z`: the reversed links. -/
theorem incOK_links : IncOK Gx [z] ([] ++ linkIncs gs) := by
  refine ⟨by rw [List.nil_append, linkIncs_edges]; exact h.nodup_links, fun j hj ↦ ?_⟩
  rw [List.nil_append] at hj
  obtain ⟨g, hg, j', hj', rfl⟩ := mem_linkIncs.1 hj
  obtain ⟨hdisj, -, -, -, hig, hfar, -⟩ := h.var_valid hg
  obtain ⟨hlt, hp, -, he⟩ := hig.2 j' hj'
  refine ⟨hlt, hfar j' hj', fun hv ↦ hdisj hp hv, ?_⟩
  exact he.symm.imp (fun h' ↦ h') fun h' ↦ h'

/-- **`CombOK` for the empty walk at `z`** with the groups. -/
theorem combOK : CombOK Gx [z] (Pend.unitNet [z] [] gs [] t) gs where
  wf := wf_relabelNet (wf_swNet (swok_nil Gx z) h.wf h.incOK_links) (injV_pair0 _)
  sound := (sound_relabelNet (wf_swNet (swok_nil Gx z) h.wf h.incOK_links).local (injV_pair0 _) Gx
    [z]).2 (sound_swNet (swok_nil Gx z) h.wf)
  inc := by
    change IncOK Gx [z] (swNet [z] [] ([] ++ linkIncs gs) t).inc
    exact h.incOK_links
  owned := owned_relabelNet fun x hx ↦ by
    rw [Nat.unpair_pair]
    exact hx
  groups := h.groups
  ownedVar := h.owned
  nodup := h.nodup
  links := fun g hg hv j hj ↦ by
    change j.edge ∈ ([] ++ linkIncs gs).map Inc.edge
    rw [List.nil_append, linkIncs_edges]
    exact mem_linkEdges (List.mem_filter.2 ⟨hg, by simpa using hv⟩) hj
  out := fun j hj ↦ by
    change j ∈ [] ++ linkIncs gs at hj
    rw [List.nil_append] at hj
    left
    rw [← linkIncs_edges]
    exact List.mem_map_of_mem hj
  aux := by
    change ((swNet [z] [] ([] ++ linkIncs gs) t).aux ++ _).Nodup
    refine List.nodup_append.2 ⟨(List.nodup_append.1
      (wf_swNet (t := t) (swok_nil Gx z) h.wf h.incOK_links).2.2.2.2.2.2.2).1, h.aux, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [aux_swNet] at ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hb
    have hg' := List.mem_filter.1 hg
    exact h.fresh g hg'.1 (by simpa using hg'.2) _ hs i rfl
  auxExt := by
    intro s hs hs'
    change s ∈ (swNet [z] [] ([] ++ linkIncs gs) t).aux ++ _ at hs
    change s ∈ (swNet [z] [] ([] ++ linkIncs gs) t).ext ++ _ at hs'
    have hext : (swNet [z] [] ([] ++ linkIncs gs) t).ext =
        ([] ++ linkIncs gs).map fun (j : Inc) ↦ extName j.edge :=
      (wf_swNet (t := t) (swok_nil Gx z) h.wf h.incOK_links).ext_eq
    rw [hext] at hs'
    rcases List.mem_append.1 hs with hs | hs
    · rw [aux_swNet] at hs
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, -, hj⟩ := List.mem_map.1 hs'
        exact freshName_ne_extName t i j.edge hj.symm
      · obtain ⟨g, hg, hs'⟩ := List.mem_flatMap.1 hs'
        rw [(h.var_valid hg).2.1.ext_eq] at hs'
        obtain ⟨j, -, hj⟩ := List.mem_map.1 hs'
        exact freshName_ne_extName t i j.edge hj.symm
    · obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
      rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
        rw [List.nil_append] at hj
        obtain ⟨g', hg', j', hj', rfl⟩ := mem_linkIncs.1 hj
        refine h.auxExt hs (List.mem_flatMap.2 ⟨g', hg', ?_⟩)
        rw [(h.var_valid hg').2.1.ext_eq]
        exact List.mem_map.2 ⟨j', hj', rfl⟩
      · exact h.auxExt hs hs'

end ZOK

/-! ### The outside multiset -/

theorem getD_fixSum {n i : ℕ} (hi : i < n) (gs : List Group) :
    (fixSum n gs).getD i 0 = ((gs.filter fun g ↦ !g.var).map fun g ↦ g.fix.getD i 0).sum := by
  simp [fixSum, List.getD_eq_getElem?_getD, hi]

@[simp] theorem length_fixSum (n : ℕ) (gs : List Group) : (fixSum n gs).length = n := by
  simp [fixSum]

theorem sum_fixSum {n : ℕ} {fs : List Group} (hfs : ∀ g ∈ fs, g.fix.length = n) :
    ((List.range n).map fun i ↦ (fs.map fun g ↦ g.fix.getD i 0).sum).sum =
      (fs.map fun g ↦ g.fix.sum).sum := by
  induction fs with
  | nil => simp
  | cons g fs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add, map_range_getD (hfs g List.mem_cons_self),
      ih fun g' hg' ↦ hfs g' (List.mem_cons_of_mem _ hg')]

theorem zG_ringG {z : ℕ} {g : Group} (hg : zG z g = true) : ringG z g = false := by
  simp only [zG, Bool.and_eq_true] at hg
  simp [ringG, hg.1, hg.2]

namespace Ctx

variable {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ} (h : Ctx Gx V p gs inc t c C)
include h

omit h in
theorem sub_zG : (((gs.filter (zG (Pend.zOf c C))).filter (·.var)).flatMap fun g ↦ g.net.aux)
    |>.Sublist ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux) :=
  ((List.filter_sublist).filter _).flatMap _

/-- The groups linked at `z` satisfy the facts at `[z]`. -/
theorem zok : ZOK Gx (Pend.zOf c C) (gs.filter (zG (Pend.zOf c C))) t := by
  have hsub : ∀ g ∈ gs.filter (zG (Pend.zOf c C)), g ∈ gs := fun g hg ↦ (List.mem_filter.1 hg).1
  have hext : (((gs.filter (zG (Pend.zOf c C))).filter (·.var)).flatMap fun g ↦ g.net.ext)
      |>.Sublist ((gs.filter (·.var)).flatMap fun g ↦ g.net.ext) :=
    ((List.filter_sublist).filter _).flatMap _
  have hsa := sub_zG (c := c) (C := C) (gs := gs)
  refine ⟨h.unit.wf, fun g hg ↦ ?_, ?_, fun g hg ↦ h.unit.owned g (hsub g hg),
    hsa.nodup h.unit.aux, fun a ha hb ↦ h.unit.auxExt (hsa.subset ha)
      (hext.subset hb), fun g hg ↦ h.unit.fresh g (hsub g hg)⟩
  · have hz := (List.mem_filter.1 hg).2
    have hvar := (zG_iff.1 hz).1
    obtain ⟨u1, u2, u3, u4, u5⟩ := h.unit.groups g (hsub g hg)
    refine ⟨u1, u2, u3, fun a ha hb ↦ ?_, ?_⟩
    · rw [List.mem_singleton] at hb
      exact u4 ha (hb ▸ h.z_mem_V)
    · simp only [hvar, ↓reduceIte] at u5 ⊢
      obtain ⟨a1, a2, a3, a4, -, a6, a7⟩ := u5
      exact ⟨a1, a2, a3, a4, fun j hj ↦ List.mem_singleton.2 (h.zG_far (hsub g hg) hz j hj),
        a6, a7⟩
  · refine List.nodup_cons.2 ⟨fun hz ↦ ?_, ?_⟩
    · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hz
      exact h.not_mem_U_of_mem_V (hsub g hg) h.z_mem_V hu
    · exact ((List.filter_sublist).flatMap Group.U).nodup (List.nodup_append.1 h.unit.nodup).2.1

theorem zRes_valid {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) :
    (zRes J Gx (Pend.zOf c C) gs t).Valid Gx
      ([Pend.zOf c C] ++ (gs.filter (zG (Pend.zOf c C))).flatMap Group.U) :=
  valid_combResN hJ h.zok.combOK (isBridgeless_unitNet (swok_nil Gx _)) cExt_unitNet

/-- **The closed solution at `z` costs at most the charges** of the groups linked at `z`. -/
theorem zRes_le {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) :
    ((zRes J Gx (Pend.zOf c C) gs t).closed.sum : ℚ) ≤
      ((gs.filter (zG (Pend.zOf c C))).map Group.charge).sum := by
  have := closed_combResN_le hJ h.zok.combOK (isBridgeless_unitNet (swok_nil Gx _)) cExt_unitNet
  rw [value_unitNet fun c hc ↦ absurd hc List.not_mem_nil] at this
  simp only [List.map_nil, List.sum_nil, zero_add] at this
  exact this

theorem zRes_closed {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) :
    (zRes J Gx (Pend.zOf c C) gs t).closed.length = Gx.edges.length ∧
    Gx.InsideOn (Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed)
      ([Pend.zOf c C] ++ (gs.filter (zG (Pend.zOf c C))).flatMap Group.U) ∧
    Gx.ConnOn (Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed)
      ([Pend.zOf c C] ++ (gs.filter (zG (Pend.zOf c C))).flatMap Group.U) ∧
    ∀ v ∈ [Pend.zOf c C] ++ (gs.filter (zG (Pend.zOf c C))).flatMap Group.U,
      Even (Gx.degOf (Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed) v) := by
  obtain ⟨-, -, -, -, hty⟩ := h.zRes_valid hJ
  exact hty.2

end Ctx

theorem mult_zL (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (z : ℕ) (gs : List Group)
    (t : ℕ) : Gx.mult (zL J Gx z gs t) = fun e ↦
      ((gs.filter fun g ↦ !g.var).map fun g ↦ Gx.mult g.fix e).sum +
        Gx.mult (zRes J Gx z gs t).closed e := by
  funext e
  change (addN _ _ _).getD e.val 0 = _
  rw [getD_addN e.isLt, getD_fixSum e.isLt, add_comm]
  rfl

/-! ### The setting of the translation for the unit -/

namespace Ctx

variable {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ} (h : Ctx Gx V p gs inc t c C) {J : JoinQuery → Option (List Bool)}
  (hJ : IsMinJoinAlg J)
include h hJ

omit hJ in
theorem fix_facts {g : Group} (hg : g ∈ gs.filter fun g ↦ !g.var) :
    g.U.Disjoint V ∧ g.fix.length = Gx.edges.length ∧
      (∀ e : Gx.Edge, 0 < Gx.mult g.fix e →
        ((Gx.ends e).1 ∈ g.U ∨ (Gx.ends e).2 ∈ g.U) ∧
          (Gx.ends e).1 ∈ g.U ++ V ∧ (Gx.ends e).2 ∈ g.U ++ V) ∧
      Gx.ConnOn (Gx.mult g.fix) g.U ∧
      (∃ e : Gx.Edge, 0 < Gx.mult g.fix e ∧ ((Gx.ends e).1 ∈ V ∨ (Gx.ends e).2 ∈ V)) ∧
      ∀ v ∈ g.U ++ V, Even (Gx.degOf (Gx.mult g.fix) v) :=
  valid_fix (h.unit.groups g (List.mem_filter.1 hg).1) (by simpa using (List.mem_filter.1 hg).2)

omit h hJ in
theorem mem_W_of_fix {g : Group} (hg : g ∈ gs) {v : ℕ} (hv : v ∈ g.U ++ V) :
    v ∈ V ++ gs.flatMap Group.U := by
  rcases List.mem_append.1 hv with hv | hv
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hv⟩)
  · exact List.mem_append_left _ hv

omit hJ in
theorem mem_W_of_z {v : ℕ}
    (hv : v ∈ [Pend.zOf c C] ++ (gs.filter (zG (Pend.zOf c C))).flatMap Group.U) :
    v ∈ V ++ gs.flatMap Group.U := by
  rcases List.mem_append.1 hv with hv | hv
  · rw [List.mem_singleton.1 hv]
    exact List.mem_append_left _ h.z_mem_V
  · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hv
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, (List.mem_filter.1 hg).1, hu⟩)

theorem zl_in : Gx.InsideOn (Gx.mult (zL J Gx (Pend.zOf c C) gs t)) (V ++ gs.flatMap Group.U) := by
  intro e he
  rw [mult_zL J Gx (Pend.zOf c C) gs t] at he
  simp only at he
  by_cases hz : 0 < Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed e
  · have := (h.zRes_closed hJ).2.1 e hz
    exact ⟨h.mem_W_of_z this.1, h.mem_W_of_z this.2⟩
  · obtain ⟨g, hg, hge⟩ : ∃ g ∈ gs.filter (fun g ↦ !g.var), 0 < Gx.mult g.fix e := by
      by_contra hno
      push Not at hno
      have : ((gs.filter fun g ↦ !g.var).map fun g ↦ Gx.mult g.fix e).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
          exact Nat.le_zero.1 (hno g hg)
      omega
    obtain ⟨-, ha, hb⟩ := (h.fix_facts hg).2.2.1 e hge
    have hg' := (List.mem_filter.1 hg).1
    exact ⟨mem_W_of_fix hg' ha, mem_W_of_fix hg' hb⟩

theorem zl_even (v : ℕ) : Even (Gx.degOf (Gx.mult (zL J Gx (Pend.zOf c C) gs t)) v) := by
  rw [mult_zL J Gx (Pend.zOf c C) gs t, Net.degOf_listSum Gx (gs.filter fun g ↦ !g.var)
    (fun g ↦ Gx.mult g.fix) (Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed) v]
  have h1 : (((gs.filter fun g ↦ !g.var).map fun g ↦ Gx.degOf (Gx.mult g.fix) v).sum) % 2 = 0 := by
    refine sum_even_mod_two _ _ fun g hg ↦ ?_
    obtain ⟨-, -, hin, -, -, hev⟩ := h.fix_facts hg
    by_cases hvx : v ∈ g.U ++ V
    · exact hev v hvx
    · rw [degOf_eq_zero_of_insideOn (fun e he ↦ ⟨(hin e he).2.1, (hin e he).2.2⟩) hvx]
      exact ⟨0, rfl⟩
  have h2 : Even (Gx.degOf (Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed) v) := by
    obtain ⟨-, hin, -, hev⟩ := h.zRes_closed hJ
    by_cases hv : v ∈ [Pend.zOf c C] ++ (gs.filter (zG (Pend.zOf c C))).flatMap Group.U
    · exact hev v hv
    · rw [degOf_eq_zero_of_insideOn hin hv]
      exact ⟨0, rfl⟩
  exact Nat.even_iff.2 (by rw [Nat.add_mod, h1, Nat.even_iff.1 h2])

theorem zl_att : ∀ v ∈ V ++ gs.flatMap Group.U,
    v ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U ∨
      ∃ u, (u ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U ∨
        u = Pend.zOf c C) ∧
        Gx.Linked (fun e ↦ 0 < Gx.mult (zL J Gx (Pend.zOf c C) gs t) e) v u := by
  have hZ : ∀ e, 0 < Gx.mult (zRes J Gx (Pend.zOf c C) gs t).closed e →
      0 < Gx.mult (zL J Gx (Pend.zOf c C) gs t) e := fun e he ↦ by
    rw [mult_zL J Gx (Pend.zOf c C) gs t]
    exact Nat.lt_of_lt_of_le he (Nat.le_add_left _ _)
  have hF : ∀ g ∈ gs.filter (fun g ↦ !g.var), ∀ e, 0 < Gx.mult g.fix e →
      0 < Gx.mult (zL J Gx (Pend.zOf c C) gs t) e := fun g hg e he ↦ by
    rw [mult_zL J Gx (Pend.zOf c C) gs t]
    have : Gx.mult g.fix e ≤ ((gs.filter fun g ↦ !g.var).map fun g ↦ Gx.mult g.fix e).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨g, hg, rfl⟩)
    exact Nat.lt_of_lt_of_le he (this.trans (Nat.le_add_right _ _))
  have hV : ∀ u ∈ V, u ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U ∨
      u = Pend.zOf c C := fun u hu ↦
    ((h.mem_V u).1 hu).imp (List.mem_append_left _) id
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · rcases hV v hv with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨v, Or.inr h', Linked.refl _ _⟩
  obtain ⟨g, hg, hvg⟩ := List.mem_flatMap.1 hv
  cases hr : ringG (Pend.zOf c C) g
  · cases hvar : g.var
    · -- a fixed group: attached to `V`
      have hgf : g ∈ gs.filter (fun g ↦ !g.var) := List.mem_filter.2 ⟨hg, by simp [hvar]⟩
      obtain ⟨hd, -, hin, hcon, ⟨e₀, he₀, hV₀⟩, -⟩ := h.fix_facts hgf
      have hlink := linked_ends (G := Gx)
        (S := fun e ↦ 0 < Gx.mult (zL J Gx (Pend.zOf c C) gs t) e) (hF g hgf e₀ he₀)
      have hcon' : ∀ y ∈ g.U, Gx.Linked (fun e ↦ 0 < Gx.mult (zL J Gx (Pend.zOf c C) gs t) e)
          v y := fun y hy ↦ (hcon v hvg y hy).mono fun e he ↦ hF g hgf e he
      obtain ⟨hU, -, -⟩ := hin e₀ he₀
      right
      rcases hV₀ with ha | hb
      · have hbU : (Gx.ends e₀).2 ∈ g.U := hU.resolve_left fun h' ↦ hd h' ha
        exact ⟨_, hV _ ha, (hcon' _ hbU).trans hlink.symm⟩
      · have haU : (Gx.ends e₀).1 ∈ g.U := hU.resolve_right fun h' ↦ hd h' hb
        exact ⟨_, hV _ hb, (hcon' _ haU).trans hlink⟩
    · -- a variable group linked at `z`
      have hz : zG (Pend.zOf c C) g = true := by
        simp only [ringG, hvar, Bool.true_and, Bool.not_eq_false'] at hr
        simp [zG, hvar, hr]
      have hgz : g ∈ gs.filter (zG (Pend.zOf c C)) := List.mem_filter.2 ⟨hg, hz⟩
      obtain ⟨-, -, hcon, -⟩ := h.zRes_closed hJ
      refine Or.inr ⟨Pend.zOf c C, Or.inr rfl, (hcon v ?_ _ ?_).mono hZ⟩
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hgz, hvg⟩)
      · exact List.mem_append_left _ (List.mem_singleton_self _)
  · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, List.mem_filter.2 ⟨hg, hr⟩,
      hvg⟩))

/-- **The setting of the translation** for the unit. -/
theorem trOK : TrOK Gx (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
    (Pend.zOf c C)) (V ++ gs.flatMap Group.U)
    (C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) (xOf c C) (Pend.zOf c C)
    (c.2.getD 0 0) inc (zL J Gx (Pend.zOf c C) gs t) where
  len := length_auxHost _ _ _ _ _
  agree := fun i hi h1 h2 ↦ by
    rw [auxHost_getD hi] at h1 h2 ⊢
    exact h.auxE_back h1 h2
  sub := fun _ hv ↦ h.mem_W'_imp hv
  x_mem := List.mem_append_left _ (xOf_shape h.pend).1
  z_mem := List.mem_append_left _ h.z_mem_V
  z_not := fun hz ↦ h.not_mem_zs hz List.mem_cons_self
  exz_lt := (exz_ok h.pend).1
  exz_ends := (exz_ok h.pend).2
  zl_len := length_addN _ _ _
  zl_in := h.zl_in hJ
  zl_even := h.zl_even hJ
  att := h.zl_att hJ
  incOK := h.unit.incOK
  port := fun j hj ↦ ((h.mem_V _).1 (h.unit.port j hj)).imp (List.mem_append_left _) id

/-- The size of the outside multiset: the closed solution at `z` and the fixed groups. -/
theorem sum_zL : ((zL J Gx (Pend.zOf c C) gs t).sum : ℚ) =
    (zRes J Gx (Pend.zOf c C) gs t).closed.sum +
      ((gs.filter fun g ↦ !g.var).map fun g ↦ (g.fix.sum : ℚ)).sum := by
  have hfs : ∀ g ∈ gs.filter (fun g ↦ !g.var), g.fix.length = Gx.edges.length :=
    fun g hg ↦ (h.fix_facts hg).2.1
  unfold zL
  rw [sum_addN (h.zRes_closed hJ).1 (length_fixSum _ _)]
  unfold fixSum
  rw [sum_fixSum hfs]
  push_cast
  rw [List.map_map]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun g _ ↦ by simp [Nat.cast_list_sum])

end Ctx

end GraphicTSP.Mass.PendC
