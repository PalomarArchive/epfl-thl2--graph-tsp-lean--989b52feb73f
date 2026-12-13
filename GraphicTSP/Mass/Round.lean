module

public import GraphicTSP.Mass.FoldOK
public import GraphicTSP.Mass.Walk
public import GraphicTSP.Mass.Combine
public import GraphicTSP.Mass.Repeated
public import GraphicTSP.Mass.Accounting

/-!
# The tree-credit result of a unit and the root (§7.5)

* `linkIncs gs`: the links of the variable groups as incidences of the parent unit.
* `tcNet G C T w gs`: the tree-credit network of unit `w` (its walk's non-loop steps with the
  first-visit tree flags of `Mass/Walk.lean`) with the outer incidences of its piece and the
  links, its auxiliary vertices owned by the start of the walk; `tcRes`: combined with the
  groups (`combine`, `Mass/Combine.lean`) and closed by the computed minimum closed selection.
* `combOK_tc`: the hypotheses of `combine` hold for groups meeting the groups contract `UIn`;
  `uout_tcRes`: the tree-credit result meets the unit contract `UOut`; `closed_tcRes_le`: its
  closed solution costs at most `4k/3 − 2(d+1)/3 + Σ charges`; `reqTop_tcRes`: it meets the
  requirement of the rest of the tree at exceptional units and at units with `d ≥ 3`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### Definitions -/

/-- The links of the variable groups, as incidences of the parent unit (port and far end
exchanged). -/
def linkIncs (gs : List Group) : List Inc :=
  (gs.filter (·.var)).flatMap fun g ↦ g.net.inc.map fun j ↦ ⟨j.far, j.port, j.edge⟩

/-- The tree-credit network of the unit `U` with incidences `inc` and fresh tag `t`, its auxiliary
vertices owned by the start of the walk. -/
def unitNet (Gx : MGraph) (U : UnitW) (inc : List Inc) (t : ℕ) : Net :=
  ownNet (uRoot U) (treeNet U.V (uSteps U) (uEdges Gx U) (uFlags U) inc t)

/-- The tree-credit network of the unit `w` with the groups `gs`: the outer incidences of its
piece and the links of the variable groups. -/
def tcNet (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : Net :=
  unitNet (hostOf G C) (unitAt C w) (incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs) (2 * w)

/-- **The tree-credit result** of the unit `w` with the groups `gs` (Lemma 7.11, with the
combination of §7.4): the combined network, closed by the computed minimum closed selection. -/
def tcRes (J : JoinQuery → Option (List Bool)) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ)
    (gs : List Group) : Res :=
  closedRes J (hostOf G C) (combine (tcNet G C T w gs) gs)

/-! ### Links -/

section Links

variable {Gx : MGraph} {V : List ℕ} {gs : List Group}

theorem linkIncs_edges (gs : List Group) : (linkIncs gs).map Inc.edge = linkEdges gs := by
  simp [linkIncs, linkEdges, List.map_flatMap, Function.comp_def]

theorem mem_linkIncs {j : Inc} : j ∈ linkIncs gs ↔
    ∃ g ∈ gs.filter (·.var), ∃ i ∈ g.net.inc, j = ⟨i.far, i.port, i.edge⟩ := by
  simp only [linkIncs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨g, hg, i, hi, rfl⟩; exact ⟨g, hg, i, hi, rfl⟩
  · rintro ⟨g, hg, i, hi, rfl⟩; exact ⟨g, hg, i, hi, rfl⟩

theorem nodup_linkEdges (hval : ∀ g ∈ gs, g.Valid Gx V) (hnd : (V ++ gs.flatMap Group.U).Nodup) :
    (linkEdges gs).Nodup := by
  have hnd' : ((gs.filter (·.var)).flatMap Group.U).Nodup :=
    ((List.filter_sublist).flatMap Group.U).nodup (List.nodup_append.1 hnd).2.1
  refine List.nodup_flatMap.2 ⟨fun g hg ↦ ?_, ?_⟩
  · have hg' := List.mem_filter.1 hg
    exact (valid_var' (hval g hg'.1) (by simpa using hg'.2)).2.2.2.2.1.1
  · refine (List.nodup_flatMap.1 hnd').2.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have ha' := List.mem_filter.1 ha
    have hb' := List.mem_filter.1 hb
    exact links_disjoint (hval a ha'.1) (by simpa using ha'.2) (hval b hb'.1)
      (by simpa using hb'.2) hab

/-- The links are valid incidences of the parent unit. -/
theorem incOK_linkIncs (hval : ∀ g ∈ gs, g.Valid Gx V)
    (hnd : (V ++ gs.flatMap Group.U).Nodup) : IncOK Gx V (linkIncs gs) := by
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [linkIncs_edges]; exact nodup_linkEdges hval hnd
  · obtain ⟨g, hg, i, hi, rfl⟩ := mem_linkIncs.1 hj
    have hg' := List.mem_filter.1 hg
    obtain ⟨hd, -, -, -, hinc, hfar, -⟩ := valid_var' (hval g hg'.1) (by simpa using hg'.2)
    obtain ⟨h1, h2, -, h4⟩ := hinc.2 i hi
    exact ⟨h1, hfar i hi, fun h ↦ hd h2 h, h4.symm⟩

/-- The ends of a link lie in the parent unit and in the group. -/
theorem link_ends (hval : ∀ g ∈ gs, g.Valid Gx V) {j : Inc} (hj : j ∈ linkIncs gs) :
    j.port ∈ V ∧ ∃ g ∈ gs, j.far ∈ g.U := by
  obtain ⟨g, hg, i, hi, rfl⟩ := mem_linkIncs.1 hj
  have hg' := List.mem_filter.1 hg
  obtain ⟨-, -, -, -, hinc, hfar, -⟩ := valid_var' (hval g hg'.1) (by simpa using hg'.2)
  exact ⟨hfar i hi, g, hg'.1, (hinc.2 i hi).2.1⟩

end Links

/-! ### Outer incidences -/

section Outer

variable {G : MGraph} {C : Cover} {T : BTree}

theorem V_sub_pieceC (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {w : ℕ}
    (hw : w < C.units.length) {v : ℕ} (hv : v ∈ C.V w) : v ∈ pieceC G C T w :=
  (mem_pieceC_iff hT hG hC hw).2 (V_sub_piece (treeOK_of_OK hT) w (by rwa [← V_eq_unitAt]))

theorem mem_pieceC_root (hT : T.OK G C) (hC : CoverOK G C) {v : ℕ} (hv : v ∈ G.verts) :
    v ∈ pieceC G C T T.root :=
  (mem_pieceC_iff_unitOf hT hT.1).2
    ⟨hv, (treeOK_of_OK hT).mem_desc_root _ (BlockTree.unitOf_lt hC hv)⟩

/-- The root piece has no outer incidences. -/
theorem incOf_root (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) :
    incOf (hostOf G C) (pieceC G C T T.root) = [] := by
  rw [← List.map_eq_nil_iff (f := Inc.edge), List.eq_nil_iff_forall_not_mem]
  intro i hi
  obtain ⟨hi, hc⟩ := mem_incOf_edges.1 hi
  obtain ⟨h1, h2⟩ := getD_edges_mem (wf_hostOf hG hC) hi
  exact (hc.1 (mem_pieceC_root hT hC h1)) (mem_pieceC_root hT hC h2)

/-- The outer incidences of a piece leave from its unit, along edges of its parent block. -/
theorem outer_inc (hT : T.OK G C) (hG : G.WF) (hC : CoverOK G C) {w : ℕ}
    (hw : w < C.units.length) {j : Inc} (hj : j ∈ incOf (hostOf G C) (pieceC G C T w)) :
    j.port ∈ C.V w ∧ ∃ hwr : w ≠ T.root,
      j.edge ∈ (T.blocks[blkOf T w]'(blkOf_lt (treeOK_of_OK hT) hw hwr)).edges := by
  by_cases hwr : w = T.root
  · subst hwr; rw [incOf_root hT hG hC] at hj; simp at hj
  · have h1 := (perm_incOf_edges hT hG hC hw hwr).subset (List.mem_map_of_mem hj)
    obtain ⟨hb, htouch⟩ := List.mem_filter.1 h1
    rw [decide_eq_true_iff] at htouch
    obtain ⟨-, -, hf, he⟩ := incOK_incOf.2 j hj
    have hfV : j.far ∉ C.V w := fun h ↦ hf (V_sub_pieceC hT hG hC hw h)
    refine ⟨?_, hwr, hb⟩
    rcases he with he | he <;> rw [he] at htouch <;> simp only at htouch <;> tauto

end Outer

/-! ### The hypotheses of `combine` -/

section TC

variable {G : MGraph} {C : Cover} {T : BTree}

theorem pos_ne_nil (hC : CoverOK G C) {w : ℕ} (hw : w < C.units.length) :
    (unitAt C w).pos ≠ [] := by
  intro h
  have := (hC.1 _ (unitAt_mem hw)).2
  simp [UnitW.k, h] at this

theorem uRoot_mem {U : UnitW} (h : U.pos ≠ []) : uRoot U ∈ U.V := by
  unfold uRoot UnitW.V
  rw [List.mem_dedup]
  obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil h
  rw [hl]
  simp

theorem extName_inj {a b : ℕ} (h : extName a = extName b) : a = b := by
  unfold extName at h; omega

theorem tcNet_inc (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) :
    (tcNet G C T w gs).inc = incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs := rfl

theorem tcNet_aux (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) :
    (tcNet G C T w gs).aux = (List.range (uSteps (unitAt C w)).length).map (freshName (2 * w)) :=
  rfl

theorem tcNet_ext (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) :
    (tcNet G C T w gs).ext =
      (incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs).map fun j ↦ extName j.edge := rfl

variable {w : ℕ} {gs : List Group}

theorem sub_pieceC (hin : UIn G C T w gs) {g : Group} (hg : g ∈ gs) {v : ℕ} (hv : v ∈ g.U) :
    v ∈ pieceC G C T w :=
  hin.perm.subset (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hv⟩))

theorem nodup_tc (hG : G.WF) (hin : UIn G C T w gs) : (C.V w ++ gs.flatMap Group.U).Nodup :=
  hin.perm.nodup_iff.2 (pieceC_nodup hG w)

/-- Outer incidences are not links. -/
theorem outer_not_link (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) {j : Inc} (hj : j ∈ incOf (hostOf G C) (pieceC G C T w)) :
    j.edge ∉ linkEdges gs := by
  intro hl
  rw [← linkIncs_edges] at hl
  obtain ⟨j', hj', hje⟩ := List.mem_map.1 hl
  obtain ⟨hp, g, hg, hf⟩ := link_ends hin.valid hj'
  have hc := (mem_incOf_edges.1 (List.mem_map_of_mem (f := Inc.edge) hj)).2
  have hP := V_sub_pieceC hT hG hC hw hp
  have hF := sub_pieceC hin hg hf
  obtain ⟨-, -, -, he⟩ := (incOK_linkIncs hin.valid (nodup_tc hG hin)).2 j' hj'
  rw [← hje] at hc
  rcases he with he | he <;> rw [he] at hc <;> simp only at hc <;> tauto

/-- The incidences of the tree-credit network are valid at the unit. -/
theorem incOK_tc (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) :
    IncOK (hostOf G C) (C.V w) (incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs) := by
  have hL := incOK_linkIncs hin.valid (nodup_tc hG hin)
  have hO := incOK_incOf (Gx := hostOf G C) (W := pieceC G C T w)
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [List.map_append]
    refine List.nodup_append.2 ⟨hO.1, hL.1, fun a ha b hb hab ↦ ?_⟩
    subst hab
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact outer_not_link hG hC hT hw hin hj (by rw [← linkIncs_edges]; exact hb)
  · rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨h1, -, h3, h4⟩ := hO.2 j hj
      exact ⟨h1, (outer_inc hT hG hC hw hj).1, fun h ↦ h3 (V_sub_pieceC hT hG hC hw h), h4⟩
    · exact hL.2 j hj

/-- The incidence names of the outer edges of a piece are not names under its unit. -/
theorem outer_name (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    {j : Inc} (hj : j ∈ incOf (hostOf G C) (pieceC G C T w))
    (hn : NameUnder T w (extName j.edge)) : False := by
  obtain ⟨-, hwr, hb⟩ := outer_inc hT hG hC hw hj
  have hTk := treeOK_of_OK hT
  have hl := blkOf_lt hTk hw hwr
  have hwb : w ∈ (T.blocks[blkOf T w]'hl).kids := mem_kids_blkOf hl
  obtain ⟨x, hx, hxs⟩ := hn
  rcases hxs with ⟨i, hi⟩ | ⟨b, hbm, hbx, hB⟩
  · exact fresh_ne_ext _ _ _ hi.symm
  · rcases hB with ⟨i, hi⟩ | ⟨e, he, hee⟩
    · exact fresh_ne_ext _ _ _ hi.symm
    · have := extName_inj hee
      subst this
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hbm
      by_cases hkb : k = blkOf T w
      · subst hkb
        exact hTk.not_mem_desc_of_child (List.getElem_mem hl) hwb (by rw [hbx]; exact hx)
      · exact edges_disjoint (edges_nodup_all hT) hk hl hkb he hb

/-- The extension names of the variable groups are those of the links. -/
theorem ext_groups (hin : UIn G C T w gs) {s : ℕ}
    (hs : s ∈ (gs.filter (·.var)).flatMap fun g ↦ g.net.ext) :
    ∃ e ∈ linkEdges gs, s = extName e := by
  obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hs
  have hg' := List.mem_filter.1 hg
  obtain ⟨-, hwf, -⟩ := valid_var' (hin.valid g hg'.1) (by simpa using hg'.2)
  rw [hwf.ext_eq] at hs
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs
  exact ⟨j.edge, mem_linkEdges hg hj, rfl⟩

/-- **The hypotheses of `combine` hold for the tree-credit network** with groups meeting the
groups contract. -/
theorem combOK_tc (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) : CombOK (hostOf G C) (C.V w) (tcNet G C T w gs) gs := by
  have tn := tnetOK_unit hC (unitAt_mem hw)
  have hV := V_eq_unitAt C w
  have hinc := incOK_tc hG hC hT hw hin
  rw [hV] at hinc
  have hwf := wf_treeNet (t := 2 * w) tn hinc
  refine ⟨wf_ownNet hwf, ?_, ?_, ?_, hin.valid, fun g hg hv ↦ (hin.thirds g hg hv).2,
    nodup_tc hG hin, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact (sound_ownNet hwf _ _).2 (sound_treeNet tn)
  · rw [hV]; exact hinc
  · rw [hV]; exact owned_ownNet (uRoot_mem (pos_ne_nil hC hw))
  · intro g hg hv j hj
    rw [tcNet_inc, List.map_append, linkIncs_edges]
    exact List.mem_append_right _ (mem_linkEdges (List.mem_filter.2 ⟨hg, by simpa using hv⟩) hj)
  · intro j hj
    rw [tcNet_inc] at hj
    rcases List.mem_append.1 hj with hj | hj
    · exact Or.inr fun g hg hf ↦ (incOK_incOf.2 j hj).2.2.1 (sub_pieceC hin hg hf)
    · exact Or.inl (by rw [← linkIncs_edges]; exact List.mem_map_of_mem hj)
  · rw [tcNet_aux]
    refine List.nodup_append.2 ⟨List.Nodup.map (fun a b h ↦ (freshName_inj h).2)
      List.nodup_range, hin.aux, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hb
    have hg' := List.mem_filter.1 hg
    exact (hin.names g hg'.1 (by simpa using hg'.2) _ hs).2 i rfl
  · intro s hs hs'
    rw [tcNet_aux] at hs
    rw [tcNet_ext] at hs'
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, -, hj⟩ := List.mem_map.1 hs'
        exact fresh_ne_ext _ _ _ hj.symm
      · obtain ⟨e, -, he⟩ := ext_groups hin hs'
        exact fresh_ne_ext _ _ _ he
    · rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
        rcases List.mem_append.1 hj with hj | hj
        · obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
          have hg' := List.mem_filter.1 hg
          exact outer_name hG hC hT hw hj (hin.names g hg'.1 (by simpa using hg'.2) _ hsg).1
        · apply hin.auxExt hs
          have hl : j.edge ∈ linkEdges gs := by
            rw [← linkIncs_edges]; exact List.mem_map_of_mem hj
          obtain ⟨g, hg, hl⟩ := List.mem_flatMap.1 hl
          obtain ⟨i, hi, hie⟩ := List.mem_map.1 hl
          have hg' := List.mem_filter.1 hg
          obtain ⟨-, hwf, -⟩ := valid_var' (hin.valid g hg'.1) (by simpa using hg'.2)
          refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
          rw [hwf.ext_eq, ← hie]
          exact List.mem_map_of_mem (f := fun j ↦ extName j.edge) hi
      · exact hin.auxExt hs hs'

theorem bridgeless_tcNet (hC : CoverOK G C) (hw : w < C.units.length) :
    (tcNet G C T w gs).H.IsBridgeless :=
  isBridgeless_ownNet (isBridgeless_treeNet (tnetOK_unit hC (unitAt_mem hw)))

theorem cExt_tcNet : ∀ c ∈ (tcNet G C T w gs).cExt, 0 ≤ c := by
  intro c hc
  simp only [tcNet, unitNet, ownNet, relabelNet_cExt, treeNet, List.mem_map] at hc
  obtain ⟨_, -, rfl⟩ := hc
  exact le_rfl

theorem value_tcNet_le (hC : CoverOK G C) (hw : w < C.units.length) :
    (tcNet G C T w gs).value ≤ 4 / 3 * (unitAt C w).k - 2 / 3 * ((unitAt C w).d + 1) :=
  value_treeNet_le (vs := (unitAt C w).V) (es := uEdges (hostOf G C) (unitAt C w)) (t := 2 * w)
    (count_uFlags (pos_ne_nil hC hw)) length_uSteps_le

/-- **The tree-credit result meets the unit contract.** -/
theorem uout_tcRes {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hin : UIn G C T w gs) :
    UOut G C T w (tcRes J G C T w gs) := by
  have h := combOK_tc hG hC hT hw hin
  have hmem : ∀ x, x ∈ C.V w ++ gs.flatMap Group.U ↔ x ∈ pieceC G C T w :=
    fun x ↦ hin.perm.mem_iff
  refine ⟨(valid_congr_mem hmem).1 (valid_combRes hJ h (bridgeless_tcNet hC hw) cExt_tcNet),
    ?_, ?_, ?_, ?_⟩
  · have : (tcRes J G C T w gs).net.inc = incOf (hostOf G C) (pieceC G C T w) := by
      change (combine _ gs).inc = _
      rw [h.inc_combine, tcNet_inc, List.filter_append, List.filter_eq_self.2,
        List.filter_eq_nil_iff.2, List.append_nil]
      · intro j hj
        have : j.edge ∈ linkEdges gs := by rw [← linkIncs_edges]; exact List.mem_map_of_mem hj
        simp [this]
      · intro j hj
        simp [outer_not_link hG hC hT hw hin hj]
    rw [this]
  · intro s hs
    change s ∈ (combine _ gs).aux at hs
    rw [aux_combine, tcNet_aux] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
        exact nameUnder_self (Or.inl ⟨i, rfl⟩)
      · obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
        have hg' := List.mem_filter.1 hg
        exact (hin.names g hg'.1 (by simpa using hg'.2) s hsg).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
      obtain ⟨g, hg, hl⟩ := List.mem_flatMap.1 he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
      have hg' := List.mem_filter.1 hg
      obtain ⟨b, hb, hbp, hib⟩ := hin.links g hg'.1 (by simpa using hg'.2) i hi
      exact nameUnder_self (Or.inr ⟨b, hb, hbp, Or.inr ⟨i.edge, hib, rfl⟩⟩)
  · exact (thirds_closedRes _ _ _).2 (thirds_combine ((thirds_ownNet).2 thirds_treeNet)
      fun g hg hv ↦ (hin.thirds g hg hv).1)
  · exact owned_mono h.owned_combine fun x hx ↦ hin.perm.subset hx

/-- The closed solution of the tree-credit result costs at most `4k/3 − 2(d+1)/3 + Σ charges`. -/
theorem closed_tcRes_le {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hin : UIn G C T w gs) :
    ((tcRes J G C T w gs).closed.sum : ℚ) ≤
      4 / 3 * (unitAt C w).k - 2 / 3 * ((unitAt C w).d + 1) + (gs.map Group.charge).sum := by
  have := closed_combRes_le hJ (combOK_tc hG hC hT hw hin) (bridgeless_tcNet hC hw) cExt_tcNet
  have := value_tcNet_le (T := T) (gs := gs) hC hw
  unfold tcRes
  linarith

/-- **The tree-credit result meets the requirement of the rest of the tree** at exceptional units
and at units with at least three repeated visits. -/
theorem reqTop_tcRes {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hin : UIn G C T w gs)
    (hd : (unitAt C w).exc = true ∨ 3 ≤ (unitAt C w).d) :
    ReqTop (unitAt C w) (gs.map Group.charge).sum (tcRes J G C T w gs) := by
  have h := combOK_tc hG hC hT hw hin
  have hv := value_tcNet_le (T := T) (gs := gs) hC hw
  have hvl : (tcRes J G C T w gs).net.value ≤ 4 / 3 * (unitAt C w).k -
      2 / 3 * ((unitAt C w).d + 1) + (gs.map Group.charge).sum := by
    change (combine _ gs).value ≤ _
    rw [h.value_combine]
    linarith
  have hcl : ((tcRes J G C T w gs).closed.sum : ℚ) ≤ (tcRes J G C T w gs).net.value :=
    closed_closedRes_le hJ h.wf_combine h.sound_combine
      (h.isBridgeless_combine (bridgeless_tcNet hC hw)) (h.cExt_combine cExt_tcNet)
  cases he : (unitAt C w).exc
  · exact reqTop_treeCredit he (by simpa [he] using hd) rfl hvl hcl
  · exact reqTop_exc_treeCredit he rfl hvl hcl

end TC

/-! ### The algorithm -/

section Alg

variable (J : JoinQuery → Option (List Bool)) (RB : MGraph × BlockIn → List Group)

/-- The groups at the root after the pass. -/
def rootGs (G : MGraph) (C : Cover) (T : BTree) (U : ℕ → List Group → Res) : List Group :=
  gsAt (T.blocks.foldl (bstep RB G C T U) []) T.root

/-- The closed solution of the root: its tree-credit result with the root groups (step (3) of
the algorithm, §7.9). -/
def rootClosed (G : MGraph) (C : Cover) (T : BTree) (U : ℕ → List Group → Res) : List ℕ :=
  (tcRes J G C T T.root (rootGs RB G C T U)).closed

/-- **The rounding algorithm** (§§7–8) with the block tree `BT`, the removal of the
artificial edges `D` and the unit results `Um walk G C T` (the menu). -/
def roundWith (BT : MGraph × Cover → BTree) (D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ)
    (Um : Bool → MGraph → Cover → BTree → ℕ → List Group → Res) (x : Bool × MGraph × Cover) :
    List ℕ :=
  D (x.2.1, x.2.2.artEdges,
    rootClosed J RB x.2.1 x.2.2 (BT (x.2.1, x.2.2)) (Um x.1 x.2.1 x.2.2 (BT (x.2.1, x.2.2))))

theorem rootGs_eq {G : MGraph} {C : Cover} {T : BTree} {n : ℕ} (hT : TreeOK T n)
    (U : ℕ → List Group → Res) : rootGs RB G C T U = gsD RB G C T U T.root := by
  rw [← gsAt_root RB G C U hT, pendOf, List.take_length]
  rfl

end Alg

/-! ### Correctness (Theorem 7.1) -/

section Correct

variable {J : JoinQuery → Option (List Bool)} {RB : MGraph × BlockIn → List Group}
  {D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ}

/-- **Theorem 7.1** for a valid tree and unit results `U` meeting the unit contract and the
requirements of the rest of the tree and of the small subtrees (whenever the groups meet the
groups contract), with small subtrees of at most 30 vertices. -/
theorem round_ok (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hD : IsDropArtAlg D)
    {walk : Bool} {K : ℕ} {G : MGraph} {C : Cover} {T : BTree} (hR : ReducedProps K G)
    (hcase : CaseOK walk G C) (hT : T.OK G C) (U : ℕ → List Group → Res)
    (hU : ∀ w < C.units.length, w ≠ T.root → ∀ gs, UIn G C T w gs → UOut G C T w (U w gs))
    (htop : ∀ w < C.units.length, w ≠ T.root → top T C w = true → ∀ gs, UIn G C T w gs →
      ReqTop (unitAt C w) (gs.map Group.charge).sum (U w gs))
    (hsr : ∀ w < C.units.length, sroot T C w = true → ∀ gs, UIn G C T w gs →
      if subHasExc T C w then ReqSmallExc (subNv T C w) (U w gs)
      else ReqSmall walk (4 / 3 * subL T C w) (subMarked T C walk w) (U w gs))
    (h30 : ∀ w < C.units.length, sroot T C w = true → subNv T C w ≤ 30) :
    G.IsPartial (G.mult (D (G, C.artEdges, rootClosed J RB G C T U))) ∧
      G.oddCount (G.mult (D (G, C.artEdges, rootClosed J RB G C T U))) ≤ 16 * C.h ∧
      (G.size (G.mult (D (G, C.artEdges, rootClosed J RB G C T U))) : ℚ) ≤
        4 / 3 * C.L + 37 * C.h - saving walk G C := by
  have hC := hcase.coverOK
  have hG : G.WF := hR.simpleConn.1.1
  have hGc : G.IsConnected := hR.simpleConn.2.1
  have hTk := treeOK_of_OK hT
  have hfold := fold_ok hG hC hT hRB hU
  have hr := hT.1
  obtain ⟨hin, -⟩ := hfold T.root hr
  have hm : rootClosed J RB G C T U = (tcRes J G C T T.root (gsD RB G C T U T.root)).closed := by
    rw [rootClosed, rootGs_eq RB hTk]
  have hout := uout_tcRes hJ hG hC hT hr hin
  have hA := hout.valid.2.2.2.2
  simp only [tcRes, ty_closedRes] at hA
  rw [← tcRes, ← hm] at hA
  have hpart : (hostOf G C).IsPartial ((hostOf G C).mult (rootClosed J RB G C T U)) :=
    fun u hu v hv ↦ hA.2.2.2.1 u (mem_pieceC_root hT hC hu) v (mem_pieceC_root hT hC hv)
  have heven : ∀ v ∈ (hostOf G C).verts,
      Even ((hostOf G C).degOf ((hostOf G C).mult (rootClosed J RB G C T U)) v) :=
    fun v hv ↦ hA.2.2.2.2 v (mem_pieceC_root hT hC hv)
  set F : ℕ → ℚ := fun u ↦ if u < C.units.length then ((gsD RB G C T U u).map Group.charge).sum
    else kidEff T (resD RB G C T U) u with hFdef
  have hF : ∀ u, F u ≤ kidEff T (resD RB G C T U) u := by
    intro u
    by_cases hu : u < C.units.length
    · simp only [hFdef, hu, ↓reduceIte]; exact (hfold u hu).2
    · simp only [hFdef, hu, ↓reduceIte, le_refl]
  have hFu : ∀ u < C.units.length, F u = ((gsD RB G C T U u).map Group.charge).sum := by
    intro u hu; simp only [hFdef, hu, ↓reduceIte]
  have hroot : ((rootClosed J RB G C T U).sum : ℚ) ≤ 4 / 3 * (unitAt C T.root).k + F T.root -
      2 / 3 * ((unitAt C T.root).d + 1) := by
    rw [hm, hFu _ hr]
    have := closed_tcRes_le hJ hG hC hT hr hin
    linarith
  have hb := root_bound hTk hcase (resD RB G C T U) F hF
    (fun u hu hur ht ↦ by rw [hFu u hu]; exact htop u hu hur ht _ (hfold u hu).1)
    (fun u hu hs ↦ hsr u hu hs _ (hfold u hu).1) h30 hroot
  have hsize : ((hostOf G C).size ((hostOf G C).mult (rootClosed J RB G C T U)) : ℚ) ≤
      bound T C walk T.root :=
    le_trans (by exact_mod_cast size_mult_le _) hb
  exact round_bound hcase hTk hG hGc (wf_hostOf hG hC) hD _ hpart heven hsize

end Correct

end GraphicTSP.Mass
