module

public import GraphicTSP.Mass.PendCZ

/-!
# The doubled pendant edge, case (c): the candidates meet the unit contract

* `COut`: the facts of a candidate at the unit level (valid on the piece, the outer incidences
  up to order, names, thirds, ownership).
* `Ctx.cout_xCands`: every translated ring candidate and every split result satisfies them.
* `uout_X`: **the candidates `X` meet the unit contract** (`RestOK.out`).
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets Pend PendU

/-- The facts of a candidate at the unit level: valid on the piece `W`, its incidences those of
`inc` up to order, auxiliary names fresh of tag `t`, of the variable groups or of the links, in
thirds, owned by the piece. -/
structure COut (Gx : MGraph) (W : List ℕ) (inc : List Inc) (gs : List Group) (t : ℕ)
    (r : Res) : Prop where
  valid : r.Valid Gx W
  inc : (r.net.inc.map Inc.edge).Perm (inc.map Inc.edge)
  aux : ∀ s ∈ r.net.aux, (∃ i, s = freshName t i) ∨
    s ∈ ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux) ∨ s ∈ (linkEdges gs).map extName
  thirds : r.net.Thirds
  owned : r.net.Owned W

namespace Ctx

variable {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ} (h : Ctx Gx V p gs inc t c C) {J : JoinQuery → Option (List Bool)}
  (hJ : IsMinJoinAlg J) {R : MGraph × RingIn → List Res} (hR : IsRingAlg R)
include h hJ hR

/-- **The candidates of case (c) satisfy the unit-level facts.** -/
theorem cout_xCands (hth : ∀ g ∈ gs, g.var = true → g.net.Thirds) :
    ∀ r ∈ xCands J R Gx V c C gs inc t, COut Gx (V ++ gs.flatMap Group.U) inc gs t r := by
  have hT := h.trOK hJ
  obtain ⟨hcand, -, hth', hown⟩ := h.ring_facts hR
  have hthR := hth' hth
  have hW := hT.sub
  intro r hr
  unfold xCands candsOf at hr
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
    obtain ⟨hv, hp, haux⟩ := hcand r₀ hr₀
    refine ⟨hT.valid_trRes hv hp, ?_, fun s hs ↦ ?_, thirds_trNet (hthR r₀ hr₀) _ _ _ _,
      owned_mono (hown r₀ hr₀) hW⟩
    · exact (map_unp_perm hT.incOK.1 hp).map Inc.edge
    · rcases haux s hs with ⟨g, hg, hs'⟩ | ⟨i, rfl⟩
      · have hg' := List.mem_filter.1 hg
        have hvar := (ringG_iff.1 hg'.2).1
        have hgv : g ∈ gs.filter (·.var) := List.mem_filter.2 ⟨hg'.1, by simpa using hvar⟩
        rcases hs' with hs' | hs'
        · exact Or.inr (Or.inl (List.mem_flatMap.2 ⟨g, hgv, hs'⟩))
        · rw [(valid_var' (h.unit.groups g hg'.1) hvar).2.1.ext_eq] at hs'
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hs'
          exact Or.inr (Or.inr (List.mem_map.2 ⟨j.edge, mem_linkEdges hgv hj, rfl⟩))
      · exact Or.inl ⟨i, rfl⟩
  · split_ifs at hr with hsp
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      have hr₀' := List.mem_filter.1 hr₀
      obtain ⟨hv, -, -⟩ := hcand r₀ hr₀'.1
      refine ⟨hT.valid_spRes hv (by simpa using hr₀'.2) hsp t, List.Perm.refl _,
        fun s hs ↦ ?_, thirds_spNet _ _ _ _ _ _, owned_spNet (hW _ hT.x_mem) hT.z_mem _ _ _ _⟩
      simp only [spRes, spNet, List.mem_singleton] at hs
      exact Or.inl ⟨0, hs⟩
    · simp at hr

end Ctx

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res} {G : MGraph}
  {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}

/-- The unit contract from the unit-level facts. -/
theorem uout_of_cout (hin : UIn G C T w gs) {r : Res}
    (h : COut (hostOf G C) ((unitAt C w).V ++ gs.flatMap Group.U)
      (incOf (hostOf G C) (pieceC G C T w)) gs (2 * w) r) : UOut G C T w r := by
  have hV := V_eq_unitAt C w
  have hmem : ∀ x, x ∈ (unitAt C w).V ++ gs.flatMap Group.U ↔ x ∈ pieceC G C T w := by
    intro x
    rw [← hV]
    exact hin.perm.mem_iff
  refine ⟨(valid_congr_mem hmem).1 h.valid, h.inc, fun s hs ↦ ?_, h.thirds,
    owned_mono h.owned fun x hx ↦ (hmem x).1 hx⟩
  rcases h.aux s hs with ⟨i, rfl⟩ | hs | hs
  · exact nameUnder_self (Or.inl ⟨i, rfl⟩)
  · obtain ⟨g, hg, hsg⟩ := List.mem_flatMap.1 hs
    have hg' := List.mem_filter.1 hg
    exact (hin.names g hg'.1 (by simpa using hg'.2) s hsg).1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    obtain ⟨g, hg, hl⟩ := List.mem_flatMap.1 he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    have hg' := List.mem_filter.1 hg
    obtain ⟨b, hb, hbp, hib⟩ := hin.links g hg'.1 (by simpa using hg'.2) i hi
    exact nameUnder_self (Or.inr ⟨b, hb, hbp, Or.inr ⟨i.edge, hib, rfl⟩⟩)

/-- The context of case (c) from the runtime guard. -/
theorem ctx_of_guard (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs)
    (hg : xGuard (hostOf G C) (unitAt C w).V (unitAt C w).pos
      (uEdges (hostOf G C) (unitAt C w)) gs = true) :
    Ctx (hostOf G C) (unitAt C w).V (unitAt C w).pos gs (incOf (hostOf G C) (pieceC G C T w))
      (2 * w) (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2 := by
  simp only [xGuard, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨⟨-, hk⟩, -⟩, hp⟩, hmix⟩ := hg
  exact ⟨unitOK_of_uin hG hC hT hw hin, (pendOKB_iff rfl).1 hp, rfl, hk, hmix⟩

/-- **The candidates of case (c) meet the unit contract** (`RestOK.out`). -/
theorem uout_X (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hG : G.WF) (hC : CoverOK G C)
    (hT : T.OK G C) (hw : w < C.units.length) (hin : UIn G C T w gs) :
    ∀ r ∈ X J R G C T w gs, UOut G C T w r := by
  intro r hr
  unfold X xCore at hr
  split_ifs at hr with hg
  · have hctx := ctx_of_guard hG hC hT hw hin hg
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    refine uout_normRes (uout_mixMenu (fun r hr ↦ ?_) r' hr')
    exact uout_of_cout hin (hctx.cout_xCands hJ hR (fun g hg hv ↦ (hin.thirds g hg hv).1) r hr)
  · simp at hr

end GraphicTSP.Mass.PendC
