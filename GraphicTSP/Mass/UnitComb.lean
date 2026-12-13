module

public import GraphicTSP.Mass.Round
public import GraphicTSP.Mass.ClosedPolyTime

/-!
# Unit networks combined with their groups, in general (§7.4)

`Mass/Round.lean` proves the hypotheses of `combine` and the unit contract for the tree-credit
network. Here the same is done for any unit network `N` on the actual vertices `C.V w` whose
incidences are the outer incidences of the piece and the links (`incOf … ++ linkIncs gs`), whose
auxiliary names are fresh names of the unit's tag `2w`, and whose vertices are owned by `C.V w`
(`BaseOK`): `combOK_base`, `uout_combBase` (with the closed result of the combination).

Also: the unit contract and the requirements survive the normalization of the closed solution
(`normRes`; the algorithm computes `closedResN = normRes ∘ closedRes`), and the
choice of the first candidate passing a test (`pick`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### Normalized results -/

section Norm

variable {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {r : Res}

theorem uout_normRes (h : UOut G C T w r) : UOut G C T w (normRes r) :=
  ⟨valid_normRes h.valid, h.inc, h.names, h.thirds, h.owned⟩

theorem reqTop_normRes {U : UnitW} {F : ℚ} (h : ReqTop U F r) : ReqTop U F (normRes r) := by
  unfold ReqTop at h ⊢
  have h1 := beta_normRes_le r
  have h2 := eff_normRes_le r
  split_ifs at h ⊢
  · exact ⟨h.1, h1.trans h.2⟩
  · exact h2.trans h

theorem reqSmall_normRes {walk : Bool} {B : ℚ} {mk : Bool} (h : ReqSmall walk B mk r) :
    ReqSmall walk B mk (normRes r) :=
  ⟨(eff_normRes_le r).trans h.1, h.2⟩

theorem reqSmallExc_normRes {m : ℚ} (h : ReqSmallExc m r) : ReqSmallExc m (normRes r) :=
  (beta_normRes_le r).trans h

end Norm

/-! ### Choosing a candidate -/

/-- The first candidate passing the test `p`, else `dflt`. -/
def pick (p : Res → Bool) (cands : List Res) (dflt : Res) : Res := (cands.find? p).getD dflt

theorem pick_mem_or (p : Res → Bool) (cands : List Res) (dflt : Res) :
    pick p cands dflt ∈ cands ∨ pick p cands dflt = dflt := by
  unfold pick
  cases h : cands.find? p with
  | none => exact Or.inr rfl
  | some r => exact Or.inl (List.mem_of_find?_eq_some h)

theorem pick_spec {p : Res → Bool} {cands : List Res} (dflt : Res)
    (h : ∃ r ∈ cands, p r = true) : p (pick p cands dflt) = true := by
  unfold pick
  cases hf : cands.find? p with
  | none =>
    obtain ⟨r, hr, hp⟩ := h
    exact absurd hp (by simpa using List.find?_eq_none.1 hf r hr)
  | some r => exact List.find?_some hf

/-! ### A base unit network -/

section Base

variable {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}

/-- The facts of a unit network `N` of the unit `w` with groups `gs` that `combine` needs. -/
structure BaseOK (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) (N : Net) :
    Prop where
  wf : N.WF
  sound : N.Sound (hostOf G C) (C.V w)
  inc : N.inc = incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs
  aux : ∀ s ∈ N.aux, ∃ i, s = freshName (2 * w) i
  owned : N.Owned (C.V w)

/-- **The hypotheses of `combine`** for a base unit network. -/
theorem combOK_base (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) {N : Net} (hN : BaseOK G C T w gs N) :
    CombOK (hostOf G C) (C.V w) N gs := by
  have hinc := incOK_tc hG hC hT hw hin
  rw [← hN.inc] at hinc
  have hext : N.ext = N.inc.map fun j ↦ extName j.edge := hN.wf.ext_eq
  have hauxnd : N.aux.Nodup := (List.nodup_append.1 hN.wf.2.2.2.2.2.2.2).1
  refine ⟨hN.wf, hN.sound, hinc, hN.owned, hin.valid, fun g hg hv ↦ (hin.thirds g hg hv).2,
    nodup_tc hG hin, ?_, ?_, ?_, ?_⟩
  · intro g hg hv j hj
    rw [hN.inc, List.map_append, linkIncs_edges]
    exact List.mem_append_right _ (mem_linkEdges (List.mem_filter.2 ⟨hg, by simpa using hv⟩) hj)
  · intro j hj
    rw [hN.inc] at hj
    rcases List.mem_append.1 hj with hj | hj
    · exact Or.inr fun g hg hf ↦ (incOK_incOf.2 j hj).2.2.1 (sub_pieceC hin hg hf)
    · exact Or.inl (by rw [← linkIncs_edges]; exact List.mem_map_of_mem hj)
  · refine List.nodup_append.2 ⟨hauxnd, hin.aux, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨i, rfl⟩ := hN.aux a ha
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hb
    have hg' := List.mem_filter.1 hg
    exact (hin.names g hg'.1 (by simpa using hg'.2) _ hs).2 i rfl
  · intro s hs hs'
    rw [hext, hN.inc] at hs'
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨i, rfl⟩ := hN.aux s hs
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

/-- **The closed result of a base unit network combined with its groups meets the unit
contract** (for a bridgeless network in thirds with nonnegative incidence coefficients). -/
theorem uout_combBase {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hin : UIn G C T w gs)
    {N : Net} (hN : BaseOK G C T w gs N) (hb : N.H.IsBridgeless) (hc : ∀ c ∈ N.cExt, 0 ≤ c)
    (hth : N.Thirds) : UOut G C T w (closedRes J (hostOf G C) (combine N gs)) := by
  have h := combOK_base hG hC hT hw hin hN
  have hmem : ∀ x, x ∈ C.V w ++ gs.flatMap Group.U ↔ x ∈ pieceC G C T w :=
    fun x ↦ hin.perm.mem_iff
  refine ⟨(valid_congr_mem hmem).1 (valid_combRes hJ h hb hc), ?_, ?_, ?_, ?_⟩
  · have : (closedRes J (hostOf G C) (combine N gs)).net.inc =
        incOf (hostOf G C) (pieceC G C T w) := by
      change (combine _ gs).inc = _
      rw [h.inc_combine, hN.inc, List.filter_append, List.filter_eq_self.2,
        List.filter_eq_nil_iff.2, List.append_nil]
      · intro j hj
        have : j.edge ∈ linkEdges gs := by rw [← linkIncs_edges]; exact List.mem_map_of_mem hj
        simp [this]
      · intro j hj
        simp [outer_not_link hG hC hT hw hin hj]
    rw [this]
  · intro s hs
    change s ∈ (combine _ gs).aux at hs
    rw [aux_combine] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · obtain ⟨i, rfl⟩ := hN.aux s hs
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
  · exact (thirds_closedRes _ _ _).2 (thirds_combine hth fun g hg hv ↦ (hin.thirds g hg hv).1)
  · exact owned_mono h.owned_combine fun x hx ↦ hin.perm.subset hx

end Base

end GraphicTSP.Mass
