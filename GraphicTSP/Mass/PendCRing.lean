module

public import GraphicTSP.Mass.PendCHost

/-!
# The doubled pendant edge, case (c): the ring input in the auxiliary host is valid

* `valid_ringG`: the ring groups are valid at the long cycle in the auxiliary host.
* `ringInC_ok`: **the ring input is valid** (`RingIn.OK`) in the auxiliary host.
* `ring_facts`: the guarantees of a ring algorithm on this input (valid candidates for the ring
  piece, incidences a permutation of the moved outer incidences, names, `RingOutcome`, thirds,
  ownership).
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets

theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

@[simp] theorem edge_incX (x z : ℕ) (j : Inc) : (incX x z j).edge = j.edge := by
  unfold incX; split_ifs <;> rfl

@[simp] theorem far_incX (x z : ℕ) (j : Inc) : (incX x z j).far = j.far := by
  unfold incX; split_ifs <;> rfl

theorem port_incX (x z : ℕ) (j : Inc) : (incX x z j).port = swp x z j.port := by
  unfold incX swp; split_ifs <;> rfl

theorem map_edge_incX (x z : ℕ) (inc : List Inc) :
    (inc.map (incX x z)).map Inc.edge = inc.map Inc.edge := by
  simp [List.map_map, Function.comp_def]

theorem filter_ringG_var (z : ℕ) (gs : List Group) :
    ((gs.filter (ringG z)).filter (·.var)).Sublist (gs.filter (·.var)) := by
  rw [List.filter_filter]
  exact List.monotone_filter_right gs fun g hg ↦ by
    simp only [Bool.and_eq_true] at hg
    exact hg.1

namespace Ctx

variable {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ} (h : Ctx Gx V p gs inc t c C)
include h

theorem auxE_inside' {q : ℕ × ℕ}
    (ha : q.1 ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U)
    (hb : q.2 ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    auxE (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C)
      (freshV Gx) q = q := by
  obtain ⟨a, b⟩ := q
  exact h.auxE_inside ha hb

/-- The edges inside the ring piece are kept in the auxiliary host. -/
theorem aux_agree {i : ℕ} (hi : i < Gx.edges.length)
    (ha : (Gx.edges.getD i (0, 0)).1 ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U)
    (hb : (Gx.edges.getD i (0, 0)).2 ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
      (Pend.zOf c C)).edges.getD i (0, 0) = Gx.edges.getD i (0, 0) := by
  rw [auxHost_getD hi]
  exact h.auxE_inside' ha hb

/-- The edges of the auxiliary host inside the ring piece are those of the host. -/
theorem aux_agree' {i : ℕ} (hi : i < Gx.edges.length)
    (ha : ((auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
      (Pend.zOf c C)).edges.getD i (0, 0)).1 ∈
        C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U)
    (hb : ((auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
      (Pend.zOf c C)).edges.getD i (0, 0)).2 ∈
        C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    Gx.edges.getD i (0, 0) = (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs)
      (xOf c C) (Pend.zOf c C)).edges.getD i (0, 0) := by
  rw [auxHost_getD hi] at ha hb ⊢
  exact (h.auxE_back ha hb).symm

theorem U_sub_verts {g : Group} (hg : g ∈ gs) : ∀ u ∈ g.U, u ∈ Gx.verts :=
  fun _ hu ↦ (h.unit.groups g hg).2.2.1 hu

theorem W'_sub_verts {v : ℕ}
    (hv : v ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) : v ∈ Gx.verts := by
  rcases List.mem_append.1 hv with hv | hv
  · exact h.V_sub_verts v (h.cyc_sub_V hv)
  · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hv
    exact h.U_sub_verts (List.mem_filter.1 hg).1 v hu

/-- **The ring groups are valid** at the long cycle in the auxiliary host. -/
theorem valid_ringG {g : Group} (hg : g ∈ gs.filter (ringG (Pend.zOf c C))) :
    g.Valid (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
      (Pend.zOf c C)) C.1 := by
  obtain ⟨hg', hr⟩ := List.mem_filter.1 hg
  obtain ⟨hvar, hfar⟩ := ringG_iff.1 hr
  have hv := h.unit.groups g hg'
  obtain ⟨hdisj, hwf, hS, hne, hinc, hfarV, hcl, hcon⟩ := valid_var' hv hvar
  obtain ⟨hU1, hU2, hU3, -, -⟩ := hv
  have hUW' : ∀ u ∈ g.U, u ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U :=
    fun u hu ↦ List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩)
  have hlen := length_auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
    (Pend.zOf c C)
  have hfarC : ∀ j ∈ g.net.inc, j.far ∈ C.1 := fun j hj ↦
    ((h.mem_V j.far).1 (hfarV j hj)).resolve_right (hfar j hj)
  refine ⟨hU1, hU2, fun u hu ↦ List.mem_append_left _ (hU3 hu),
    fun a ha hb ↦ hdisj ha (h.cyc_sub_V hb), ?_⟩
  simp only [hvar, ↓reduceIte]
  refine ⟨hwf, sound_of_agree hlen (fun i hi ha hb ↦ h.aux_agree hi (hUW' _ ha) (hUW' _ hb)) hS,
    hne, incOK_of_agree hlen (fun j hj ↦ ?_) hinc, hfarC, hcl, hcon⟩
  obtain ⟨hlt, hp, -, he⟩ := hinc.2 j hj
  have hp' := hUW' _ hp
  have hf' : j.far ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U :=
    List.mem_append_left _ (hfarC j hj)
  rcases he with he | he <;> refine h.aux_agree hlt ?_ ?_ <;> rw [he] <;> assumption

/-- **The ring input is valid** in the auxiliary host (Lemma 8.8(ii)). -/
theorem ringInC_ok : (ringInC C (xOf c C) (Pend.zOf c C) gs inc t).OK
    (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C)) := by
  have hlen := length_auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
    (Pend.zOf c C)
  have hk : C.1.length + 2 = p.length := h.pend.lenC
  have hk7 := h.k7
  have hcW' : ∀ v ∈ C.1, v ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U :=
    fun v hv ↦ List.mem_append_left _ hv
  have hxW : xOf c C ∈ V ++ gs.flatMap Group.U := List.mem_append_left _ h.x_mem_V
  unfold RingIn.OK
  refine ⟨?_, h.pend.nodupC, fun v hv ↦ List.mem_append_left _ (h.V_sub_verts v
    (h.cyc_sub_V hv)), h.pend.walkC.len, ces_nodup h.pend.walkC h.pend.nodupC (by omega),
    fun i hi ↦ ?_, fun g hg ↦ h.valid_ringG hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 4 ≤ C.1.length
    omega
  · change i < C.1.length at hi
    obtain ⟨hlt, he, -⟩ := h.pend.walkC.step i hi
    refine ⟨by rw [hlen]; exact hlt, ?_⟩
    have h1 := getD_mem_of_lt hi
    have h2 := getD_mem_of_lt (Nat.mod_lt (i + 1) (by omega : 0 < C.1.length))
    have hag := h.aux_agree hlt
      (by rcases he with he | he <;> rw [he] <;> exact hcW' _ (by assumption))
      (by rcases he with he | he <;> rw [he] <;> exact hcW' _ (by assumption))
    simp only [ringInC, RingIn.k]
    rw [hag]
    exact he
  · change (C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U).Nodup
    obtain ⟨-, hRO, hdis⟩ := List.nodup_append.1 h.nodup_split
    obtain ⟨hR, -, -⟩ := List.nodup_append.1 hRO
    exact List.nodup_append.2 ⟨h.pend.nodupC, hR, fun a ha b hb ↦
      hdis a (h.cyc_sub_V ha) b (List.mem_append_left _ hb)⟩
  · exact ((filter_ringG_var (Pend.zOf c C) gs).flatMap _).nodup h.unit.aux
  · intro g hg hv s hs i
    exact h.unit.fresh g (List.mem_filter.1 hg).1 hv s hs i
  · change IncOK _ (C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U)
      (inc.map (incX (xOf c C) (Pend.zOf c C)))
    refine ⟨by rw [map_edge_incX]; exact h.unit.incOK.1, fun j' hj' ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    obtain ⟨hlt, -, hf, he⟩ := h.unit.incOK.2 j hj
    have hp := h.unit.port j hj
    refine ⟨by rw [edge_incX, hlen]; exact hlt, ?_, ?_, ?_⟩
    · rw [port_incX]
      unfold swp
      split_ifs with hz
      · exact hcW' _ (xOf_shape h.pend).1
      · exact hcW' _ (((h.mem_V _).1 hp).resolve_right hz)
    · rw [far_incX]
      exact h.not_mem_W'_of_not_mem_W hf
    · rw [edge_incX, far_incX, port_incX, auxHost_getD hlt]
      have hpW : j.port ∈ V ++ gs.flatMap Group.U := List.mem_append_left _ hp
      rcases he with he | he <;> rw [he]
      · rcases auxE_cases (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
          (Pend.zOf c C) (freshV Gx) j.port j.far with ⟨-, he'⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
        · rw [he', h.swp_of_not_mem_W hf]
          exact Or.inl rfl
        all_goals exact absurd (iff_of_true hpW hf) hc
      · rcases auxE_cases (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
          (Pend.zOf c C) (freshV Gx) j.far j.port with ⟨-, he'⟩ | ⟨hc, -⟩ | ⟨hc, -⟩
        · rw [he', h.swp_of_not_mem_W hf]
          exact Or.inr rfl
        all_goals exact absurd (iff_of_false hf (not_not.2 hpW)) hc
  · intro j' hj'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
    have hp := h.unit.port j hj
    change (incX (xOf c C) (Pend.zOf c C) j).port ∈ C.1
    rw [port_incX]
    unfold swp
    split_ifs with hz
    · exact (xOf_shape h.pend).1
    · exact ((h.mem_V _).1 hp).resolve_right hz
  · intro e hcr
    change e.val ∈ (inc.map (incX (xOf c C) (Pend.zOf c C))).map Inc.edge
    rw [map_edge_incX]
    have hlt : e.val < Gx.edges.length := by have := e.isLt; omega
    rw [ends_eq_getD, auxHost_getD hlt] at hcr
    generalize hq : Gx.edges.getD e.val (0, 0) = q at hcr
    obtain ⟨a, b⟩ := q
    have hW'W := fun v ↦ h.mem_W_iff v
    rcases auxE_cases (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
      (Pend.zOf c C) (freshV Gx) a b with ⟨hc, -⟩ | ⟨-, -, he⟩ | ⟨hc, hza, hzb, he⟩
    · refine h.unit.cross ⟨e.val, hlt⟩ ?_
      have he : Gx.ends ⟨e.val, hlt⟩ = (a, b) := by rw [ends_eq_getD]; exact hq
      rw [he]
      exact hc
    · rw [he] at hcr
      exfalso
      have hz : Pend.zOf c C ∉ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U :=
        fun hz ↦ h.not_mem_zs hz List.mem_cons_self
      have hν : freshV Gx ∉ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U :=
        fun hν ↦ freshV_not_mem Gx (h.W'_sub_verts hν)
      exact hz (hcr.2 hν)
    · rw [he] at hcr
      exfalso
      simp only at hcr
      by_cases ha : a ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U
      · have hb := hcr.1 ha
        have haW := h.mem_W'_imp ha
        have hbW : b ∈ V ++ gs.flatMap Group.U := by
          by_contra hbW
          exact hc (iff_of_true haW hbW)
        rcases (hW'W b).1 hbW with hb' | hb'
        · exact hb hb'
        · exact hzb hb'
      · have hb : b ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U := by
          by_contra hb
          exact ha (hcr.2 hb)
        have hbW := h.mem_W'_imp hb
        have haW : a ∈ V ++ gs.flatMap Group.U := by
          by_contra haW
          exact hc (iff_of_false haW (not_not.2 hbW))
        rcases (hW'W a).1 haW with ha' | ha'
        · exact ha ha'
        · exact hza ha'

/-- **The guarantees of a ring algorithm** on the ring input in the auxiliary host. -/
theorem ring_facts {R : MGraph × RingIn → List Res} (hR : IsRingAlg R) :
    (∀ r ∈ R (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
        (Pend.zOf c C), ringInC C (xOf c C) (Pend.zOf c C) gs inc t),
      r.Valid (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
        (Pend.zOf c C)) (C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) ∧
      r.net.inc.Perm (inc.map (incX (xOf c C) (Pend.zOf c C))) ∧
      ∀ s ∈ r.net.aux, (∃ g ∈ gs.filter (ringG (Pend.zOf c C)), s ∈ g.net.aux ∨ s ∈ g.net.ext) ∨
        ∃ i, s = freshName t i) ∧
    RingOutcome (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
        (Pend.zOf c C)) (ringInC C (xOf c C) (Pend.zOf c C) gs inc t)
      (R (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
        (Pend.zOf c C), ringInC C (xOf c C) (Pend.zOf c C) gs inc t)) ∧
    ((∀ g ∈ gs, g.var = true → g.net.Thirds) →
      ∀ r ∈ R (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
        (Pend.zOf c C), ringInC C (xOf c C) (Pend.zOf c C) gs inc t), r.net.Thirds) ∧
    ∀ r ∈ R (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
        (Pend.zOf c C), ringInC C (xOf c C) (Pend.zOf c C) gs inc t),
      r.net.Owned (C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) := by
  have hsub : ∀ g ∈ gs.filter (ringG (Pend.zOf c C)), g ∈ gs := fun g hg ↦ (List.mem_filter.1 hg).1
  obtain ⟨hcand, hout, hth, hown⟩ := hR.2.2 _ (ringInC C (xOf c C) (Pend.zOf c C) gs inc t)
    h.wf_auxHost h.ringInC_ok (fun g hg hv ↦ h.unit.owned g (hsub g hg) hv)
    (fun a ha hb ↦ h.unit.auxExt (((filter_ringG_var (Pend.zOf c C) gs).flatMap _).subset ha)
      (((filter_ringG_var (Pend.zOf c C) gs).flatMap _).subset hb))
    (fun a ha hb ↦ by
      obtain ⟨g, hg, hs⟩ :=
        List.mem_flatMap.1 (((filter_ringG_var (Pend.zOf c C) gs).flatMap _).subset ha)
      have hg' := List.mem_filter.1 hg
      obtain ⟨j', hj', hje⟩ := List.mem_map.1 hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hj'
      exact h.unit.auxOut g hg'.1 (by simpa using hg'.2) a hs j hj (by rw [← hje, edge_incX]))
  exact ⟨hcand, hout, fun ht ↦ hth fun g hg hv ↦ ht g (hsub g hg) hv, hown⟩

end Ctx

end GraphicTSP.Mass.PendC
