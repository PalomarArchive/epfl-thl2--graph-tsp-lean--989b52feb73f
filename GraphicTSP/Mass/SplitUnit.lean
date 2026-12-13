module

public import GraphicTSP.Mass.UnitComb
public import GraphicTSP.Mass.Lemma71

/-!
# A unit with one or two repeated visits (Lemma 8.5, `d ∈ {1, 2}`)

The split-walk network (`swNet` of the decomposition `splitD` of the walk, Definition 8.4), with the
outer incidences of the piece and the links, combined with the groups and closed
(`splitCands`). The candidate is offered only when the decomposition passes the runtime test
`swokB` of `SWOK` (it may fail for the doubled pendant edge, which is handled by other
candidates).

* `swokB_iff`: the runtime test is `SWOK`;
* `walkOK_unit`: the walk of a nonexceptional unit is a loopless closed walk on host edges;
* `uout_splitCands`: the split candidate meets the unit contract;
* `reqTop_split_unit`: Lemma 7.19 for `d ∈ {1, 2}` at a unit of the rest of the tree (through
  Lemma 8.5), given candidates for the doubled pendant edge.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-- The runtime test of `CycOK` (componentwise comparisons). -/
def cycB (Gx : MGraph) (c : List ℕ × List ℕ) : Bool :=
  decide (2 ≤ c.1.length) && (List.range c.1.length).all fun i ↦
    decide (c.2.getD i 0 < Gx.edges.length) &&
      (((Gx.edges.getD (c.2.getD i 0) (0, 0)).1 == c.1.getD i 0 &&
          (Gx.edges.getD (c.2.getD i 0) (0, 0)).2 == c.1.getD ((i + 1) % c.1.length) 0) ||
        ((Gx.edges.getD (c.2.getD i 0) (0, 0)).1 == c.1.getD ((i + 1) % c.1.length) 0 &&
          (Gx.edges.getD (c.2.getD i 0) (0, 0)).2 == c.1.getD i 0))

/-- The runtime test of `SWOK`. -/
def swokB (Gx : MGraph) (vs : List ℕ) (D : List (List ℕ × List ℕ)) : Bool :=
  decide vs.Nodup && D.all (cycB Gx) && D.all (fun c ↦ c.1.all vs.contains) &&
    isConnectedB ⟨vs, D.flatMap swSteps⟩

/-- The split-walk network of the unit `w` with the groups `gs`. -/
def swUnitNet (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : Net :=
  ownNet (uRoot (unitAt C w)) (swNet (unitAt C w).V
    (splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)))
    (incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs) (2 * w))

/-- The split candidate of the unit `w`, when the decomposition passes the runtime test. -/
def splitCands (J : JoinQuery → Option (List Bool)) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ)
    (gs : List Group) : List Res :=
  if swokB (hostOf G C) (unitAt C w).V (splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)))
  then [normRes (closedRes J (hostOf G C) (combine (swUnitNet G C T w gs) gs))] else []

section Split

variable {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}

/-- The runtime test of `CycOK` is `CycOK`. -/
theorem su_cycB_iff {Gx : MGraph} (c : List ℕ × List ℕ) : cycB Gx c = true ↔ CycOK Gx c.1 c.2 := by
  simp only [cycB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun i hi ↦ (h i hi).1, fun i hi ↦ ?_⟩
    rcases (h i hi).2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl (Prod.ext e1 e2)
    · exact Or.inr (Prod.ext e1 e2)
  · intro h
    refine ⟨h.two, fun i hi ↦ ⟨h.lt i hi, ?_⟩⟩
    rcases h.ends i hi with he | he
    · exact Or.inl (by rw [he]; exact ⟨rfl, rfl⟩)
    · exact Or.inr (by rw [he]; exact ⟨rfl, rfl⟩)

/-- The auxiliary graph of the constituents is well formed. -/
theorem su_wf_graph {Gx : MGraph} (hG : Gx.WF) {vs : List ℕ} {D : List (List ℕ × List ℕ)}
    (hn : vs.Nodup) (hc : ∀ c ∈ D, CycOK Gx c.1 c.2) (hs : ∀ c ∈ D, ∀ v ∈ c.1, v ∈ vs) :
    (⟨vs, D.flatMap swSteps⟩ : MGraph).WF := by
  refine ⟨hn, fun p hp ↦ ?_⟩
  obtain ⟨c, hc', i, hi, rfl⟩ := mem_flatMap_swSteps hp
  exact ⟨hs c hc' _ (Circle.pos_mem hi),
    hs c hc' _ (Circle.pos_mem (Nat.mod_lt _ (hc c hc').k_pos)), (hc c hc').pos_ne hG hi⟩

theorem swokB_iff {Gx : MGraph} (hG : Gx.WF) {vs : List ℕ} {D : List (List ℕ × List ℕ)} :
    swokB Gx vs D = true ↔ SWOK Gx vs D := by
  simp only [swokB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, su_cycB_iff,
    List.contains_iff_mem]
  constructor
  · rintro ⟨⟨⟨hn, hc⟩, hs⟩, hconn⟩
    exact ⟨hn, hc, hs, (Nets.isConnected_iff _).1 ((isConnectedB_iff (su_wf_graph hG hn hc hs)).1
      hconn)⟩
  · intro h
    exact ⟨⟨⟨h.nodup, h.cyc⟩, h.sub⟩, (isConnectedB_iff (su_wf_graph hG h.nodup h.cyc h.sub)).2
      ((Nets.isConnected_iff _).2 h.conn)⟩

/-- A nonexceptional unit has no artificial step. -/
theorem su_art_false (hC : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) (he : U.exc = false)
    (i : ℕ) : U.art.getD i false = false := by
  rw [List.getD_eq_getElem?_getD]
  cases h : U.art[i]? with
  | none => rfl
  | some b => exact hC.2.2.2.2.1 U hU he b (List.mem_of_getElem? h)

/-- A nonexceptional unit has no loop step. -/
theorem su_uSteps (hG : G.WF) (hC : CoverOK G C) {U : UnitW} (hU : U ∈ C.units)
    (he : U.exc = false) : uSteps U = U.steps := by
  unfold uSteps noLoops
  rw [List.filter_eq_self]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hik : i < U.k := by rwa [length_steps] at hi
  have hs := steps_getD hik
  rw [List.getD_eq_getElem _ _ hi] at hs
  rw [hs]
  have hadj := hC.2.1 U hU i hik (su_art_false hC hU he i)
  rw [MGraph.adj_iff_mem] at hadj
  simp only [bne_iff_ne, ne_eq]
  rcases hadj with h | h
  · exact (hG.2 _ h).2.2
  · exact fun h' ↦ (hG.2 _ h).2.2 h'.symm

/-- The walk of a nonexceptional unit is a loopless closed walk on host edges. -/
theorem walkOK_unit (hG : G.WF) (hC : CoverOK G C) (hw : w < C.units.length)
    (he : (unitAt C w).exc = false) :
    WalkOK (hostOf G C) (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)) := by
  have hU := unitAt_mem hw
  have hst := su_uSteps hG hC hU he
  have tn := tnetOK_unit hC hU
  have hk : 4 ≤ (unitAt C w).k := (hC.1 _ hU).2
  have hlen : (uSteps (unitAt C w)).length = (unitAt C w).pos.length := by
    rw [hst, length_steps]
    rfl
  refine ⟨by unfold UnitW.k at hk; omega, by simp [uEdges, hlen], fun i hi ↦ ?_⟩
  have hi' : i < (uSteps (unitAt C w)).length := by rw [hlen]; exact hi
  obtain ⟨h1, h2⟩ := tn.host i hi'
  have hm : (uSteps (unitAt C w)).getD i (0, 0) ∈ uSteps (unitAt C w) := by
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem _
  have hne := (tn.ends _ hm).2.2
  rw [hst, steps_getD (U := unitAt C w) hi] at h2 hne
  exact ⟨h1, h2, hne⟩

/-- The split-walk network of a unit passing the test is a base unit network. -/
theorem su_baseOK (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs)
    (h : SWOK (hostOf G C) (unitAt C w).V
      (splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)))) :
    BaseOK G C T w gs (swUnitNet G C T w gs) := by
  have hV := V_eq_unitAt C w
  have hinc := incOK_tc hG hC hT hw hin
  rw [hV] at hinc
  have hG' := wf_hostOf hG hC
  have hwf := wf_swNet (t := 2 * w) h hG' hinc
  refine ⟨wf_ownNet hwf, ?_, rfl, fun s hs ↦ mem_swNames hs, ?_⟩
  · rw [hV]
    exact (sound_ownNet hwf _ _).2 (sound_swNet h hG')
  · rw [hV]
    exact owned_ownNet (uRoot_mem (pos_ne_nil hC hw))

/-- The split-walk network of a unit passing the test is bridgeless. -/
theorem su_bridgeless (h : SWOK (hostOf G C) (unitAt C w).V
      (splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)))) :
    (swUnitNet G C T w gs).H.IsBridgeless :=
  isBridgeless_ownNet (isBridgeless_swNet h)

/-- The incidence coefficients of the split-walk network vanish. -/
theorem su_cExt : ∀ c ∈ (swUnitNet G C T w gs).cExt, 0 ≤ c :=
  fun _ hc ↦ (cExt_swNet (vs := (unitAt C w).V) (t := 2 * w)
    (D := splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))) hc).ge

/-- **The split candidate meets the unit contract.** -/
theorem uout_splitCands {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) (hG : G.WF)
    (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hin : UIn G C T w gs) :
    ∀ r ∈ splitCands J G C T w gs, UOut G C T w r := by
  intro r hr
  unfold splitCands at hr
  split_ifs at hr with hs
  · rw [List.mem_singleton] at hr
    subst hr
    have h := (swokB_iff (wf_hostOf hG hC)).1 hs
    exact uout_normRes (uout_combBase hJ hG hC hT hw hin (su_baseOK hG hC hT hw hin h)
      (su_bridgeless h) su_cExt ((thirds_ownNet).2 thirds_swNet))
  · simp at hr

/-- **Lemma 7.19 for `d ∈ {1, 2}`** at a nonexceptional unit of the rest of the tree: among
candidates containing the split candidate, one is valid and meets the requirement, given valid
candidates meeting it for the doubled pendant edge. -/
theorem reqTop_split_unit {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length) (hwr : w ≠ T.root)
    (htop : top T C w = true) (he : (unitAt C w).exc = false) (hd1 : 1 ≤ (unitAt C w).d)
    (hd2 : (unitAt C w).d ≤ 2) (hin : UIn G C T w gs) {cands : List Res}
    (hsub : ∀ r ∈ splitCands J G C T w gs, r ∈ cands)
    (hpend : ∀ c C', PendantOK (hostOf G C) (unitAt C w).pos c C' → ∃ r ∈ cands,
      r.Valid (hostOf G C) (pieceC G C T w) ∧ ReqTop (unitAt C w) (gs.map Group.charge).sum r) :
    ∃ r ∈ cands, r.Valid (hostOf G C) (pieceC G C T w) ∧
      ReqTop (unitAt C w) (gs.map Group.charge).sum r := by
  by_cases hp : ∃ c C', PendantOK (hostOf G C) (unitAt C w).pos c C'
  · obtain ⟨c, C', hp⟩ := hp
    exact hpend c C' hp
  · have hn := nv_of_top htop hwr
    have hk : 7 ≤ (unitAt C w).k := by
      unfold UnitW.d at hd1
      omega
    obtain ⟨hs, hv⟩ := splitNet_bound (walkOK_unit hG hC hw he) hk hd1 hp
      (incOf (hostOf G C) (pieceC G C T w) ++ linkIncs gs) (2 * w)
    have hB := (swokB_iff (wf_hostOf hG hC)).2 hs
    have hmem : normRes (closedRes J (hostOf G C) (combine (swUnitNet G C T w gs) gs)) ∈
        splitCands J G C T w gs := by
      simp [splitCands, hB]
    have h := combOK_base hG hC hT hw hin (su_baseOK hG hC hT hw hin hs)
    have hv' : (swUnitNet G C T w gs).value ≤ 4 / 3 * ((unitAt C w).k : ℚ) - 7 / 3 := hv
    refine ⟨_, hsub _ hmem, (uout_splitCands hJ hG hC hT hw hin _ hmem).valid,
      reqTop_normRes (reqTop_closedRes_split hJ he hd2 h.wf_combine h.sound_combine
        (h.isBridgeless_combine (su_bridgeless hs)) (h.cExt_combine su_cExt) ?_)⟩
    rw [h.value_combine]
    linarith

end Split

end GraphicTSP.Mass
