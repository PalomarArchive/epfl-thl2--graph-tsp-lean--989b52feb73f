module

public import GraphicTSP.Mass.Pendant
public import GraphicTSP.Mass.Menu

/-!
# The pendant candidates of a unit (`PendOK`, Lemma 8.9)

The candidates `pCands J X G C T w gs` that the menu `unitRes` (`Mass/Menu.lean`) offers at a
unit `w` with one or two repeated visits, and their contract `PendOK`.

* When the walk passes the runtime test of a loopless closed walk of length at least `7` with a
  repeated visit (`walkB`), the canonical pair (`pendPair`) is tested for the doubled pendant
  edge (`pendOKB`, the runtime test of `PendantOK`). If the test passes, the candidates are the
  pendant candidates `Pend.pendCands` (cases (a) and (b) of §8.3); otherwise the split walk
  over `splitD` combined with the groups (it is valid then, by `split_or_pendant'`).
* The candidates `X G C T w gs` of the remaining pendant case (c) are appended. Their contract is
  `RestOK`: they meet the unit contract, and when the canonical pair is the doubled pendant edge,
  some variable group exists and none is linked at the pendant vertex and elsewhere, one of them
  meets the requirement.

**`pendOK_pCands`**: `RestOK X G C T → PendOK (pCands J X) G C T`.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendU

open MGraph Nets

/-! ### Runtime tests -/

section Tests

variable {Gx : MGraph}

/-- The runtime test of `StepOK`. -/
def stepB (Gx : MGraph) (x y j : ℕ) : Bool :=
  decide (j < Gx.edges.length) &&
    (((Gx.edges.getD j (0, 0)).1 == x && (Gx.edges.getD j (0, 0)).2 == y) ||
      ((Gx.edges.getD j (0, 0)).1 == y && (Gx.edges.getD j (0, 0)).2 == x)) && x != y

theorem stepB_iff {x y j : ℕ} : stepB Gx x y j = true ↔ StepOK Gx x y j := by
  unfold stepB StepOK
  generalize Gx.edges.getD j (0, 0) = q
  obtain ⟨a, b⟩ := q
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
    ne_eq, Prod.mk.injEq]
  tauto

/-- The runtime test of `WalkOK`. -/
def walkB (Gx : MGraph) (p e : List ℕ) : Bool :=
  decide (0 < p.length) && e.length == p.length &&
    (List.range p.length).all fun i ↦
      stepB Gx (p.getD i 0) (p.getD ((i + 1) % p.length) 0) (e.getD i 0)

theorem walkB_iff {p e : List ℕ} : walkB Gx p e = true ↔ WalkOK Gx p e := by
  unfold walkB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    stepB_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- The runtime test of `Nodup`: no position repeats an earlier one. -/
def nodupB (l : List ℕ) : Bool := (List.range l.length).all fun i ↦ !repAt l i

theorem nodupB_iff {l : List ℕ} : nodupB l = true ↔ l.Nodup := by
  unfold nodupB
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h
    refine nodup_of_getD fun i j hij hj hq ↦ ?_
    have hm := getD_mem_take (p := l) hij hj.le
    rw [hq] at hm
    have h2 : repAt l j = true := List.elem_iff.2 hm
    rw [h j hj] at h2
    exact Bool.false_ne_true h2
  · intro hn i hi
    by_contra hc
    have hc' : repAt l i = true := by simpa using hc
    have hm : l.getD i 0 ∈ l.take i := List.elem_iff.1 hc'
    obtain ⟨j, hj, hjq⟩ := List.mem_iff_getElem.1 hm
    simp only [List.length_take] at hj
    have hji : j < i := by omega
    rw [List.getElem_take, List.getD_eq_getElem _ _ hi] at hjq
    have := (List.Nodup.getElem_inj_iff hn).1 hjq
    omega

/-- The runtime test of `PendantOK` (`V` the distinct positions). -/
def pendOKB (Gx : MGraph) (p V : List ℕ) (c C : List ℕ × List ℕ) : Bool :=
  walkB Gx c.1 c.2 && c.1.length == 2 && walkB Gx C.1 C.2 && nodupB C.1 &&
    C.1.length + 2 == p.length && (c.1 ++ C.1).all p.contains && p.all (c.1 ++ C.1).contains &&
    c.1.any (fun z ↦ !C.1.contains z && p.contains z) && V.length + 1 == p.length

theorem pendOKB_iff {p V : List ℕ} {c C : List ℕ × List ℕ} (hV : V = p.dedup) :
    pendOKB Gx p V c C = true ↔ PendantOK Gx p c C := by
  subst hV
  unfold pendOKB
  simp only [Bool.and_eq_true, beq_iff_eq, walkB_iff, nodupB_iff, List.all_eq_true,
    List.any_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, ⟨z, hz, hz1, hz2⟩⟩, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, ⟨z, hz, hz1, hz2⟩, by omega⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h.walk2, h.two⟩, h.walkC⟩, h.nodupC⟩, h.lenC⟩, h.sub⟩, h.cover⟩,
      h.miss⟩, by have := h.d1; have := h.lenC; omega⟩

end Tests

/-! ### The candidates -/

section Cands

/-- **The core candidates** at a unit with actual vertices `V`, walk `p` along host edges `es`,
groups `gs`, outer incidences `inc` and fresh tag `t`: the pendant candidates if the canonical
pair is the doubled pendant edge, else the split walk combined with the groups (both only for a
loopless closed walk of length at least `7` with a repeated visit). -/
def pCore (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (V p es : List ℕ)
    (gs : List Group) (inc : List Inc) (t : ℕ) : List Res :=
  if walkB Gx p es && decide (7 ≤ p.length) && decide (V.length < p.length) then
    if pendOKB Gx p V (pendPair p es).1 (pendPair p es).2 then
      Pend.pendCands J Gx V p es gs inc t
    else [Pend.unitRes J Gx V (splitD p es) gs inc t]
  else []

/-- **The pendant candidates of the unit `w`** (the plug-in `P` of the menu), with the candidates
`X` of the remaining pendant case appended. -/
def pCands (J : JoinQuery → Option (List Bool))
    (X : MGraph → Cover → BTree → ℕ → List Group → List Res) (G : MGraph) (C : Cover)
    (T : BTree) (w : ℕ) (gs : List Group) : List Res :=
  pCore J (hostOf G C) (unitAt C w).V (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w)) gs
    (incOf (hostOf G C) (pieceC G C T w)) (2 * w) ++ X G C T w gs

/-- **The contract of the remaining pendant case** (case (c) of the doubled pendant edge,
variable groups, none linked at the pendant vertex and elsewhere): the candidates `X` meet the
unit contract, and in that case one of them meets the requirement. -/
structure RestOK (X : MGraph → Cover → BTree → ℕ → List Group → List Res) (G : MGraph)
    (C : Cover) (T : BTree) : Prop where
  out : ∀ w < C.units.length, ∀ gs, UIn G C T w gs → ∀ r ∈ X G C T w gs, UOut G C T w r
  req : ∀ w < C.units.length, w ≠ T.root → top T C w = true → (unitAt C w).exc = false →
    (unitAt C w).d = 1 → ∀ gs, UIn G C T w gs →
    PendantOK (hostOf G C) (unitAt C w).pos
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2 →
    (∃ g ∈ gs, g.var = true) →
    Pend.mixedB (Pend.zOf (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2) gs = false →
    ∃ r ∈ X G C T w gs, ReqTop (unitAt C w) (gs.map Group.charge).sum r

end Cands

/-! ### The unit facts from the fold invariant -/

section Facts

variable {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}

theorem ends_eq_getD' {Gx : MGraph} (e : Gx.Edge) : Gx.ends e = Gx.edges.getD e.val (0, 0) := by
  simp [MGraph.ends]

/-- **The facts of a unit** (`Pend.UnitOK`) from the fold invariant `UIn`, with the outer
incidences of the piece and the fresh tag `2w`. -/
theorem unitOK_of_uin (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) :
    Pend.UnitOK (hostOf G C) (unitAt C w).V gs (incOf (hostOf G C) (pieceC G C T w)) (2 * w) := by
  have hV := V_eq_unitAt C w
  have hmem : ∀ x, x ∈ (unitAt C w).V ++ gs.flatMap Group.U ↔ x ∈ pieceC G C T w := by
    intro x
    rw [← hV]
    exact hin.perm.mem_iff
  have htc := incOK_tc hG hC hT hw hin
  refine ⟨wf_hostOf hG hC, fun g hg ↦ hV ▸ hin.valid g hg, hV ▸ nodup_tc hG hin,
    fun g hg hv ↦ (hin.thirds g hg hv).2, hin.aux, hin.auxExt,
    fun g hg hv s hs i ↦ (hin.names g hg hv s hs).2 i, ?_, ?_, ?_, ?_⟩
  · intro g hg hv s hs j hj hsj
    exact outer_name hG hC hT hw hj (hsj ▸ (hin.names g hg hv s hs).1)
  · exact (incOK_congr_mem hmem).2 incOK_incOf
  · intro j hj
    rw [← hV]
    exact (htc.2 j (List.mem_append_left _ hj)).2.1
  · intro e he
    rw [mem_incOf_edges]
    refine ⟨e.isLt, ?_⟩
    rw [ends_eq_getD'] at he
    rw [← hmem, ← hmem]
    exact he

/-- **The unit contract** from the facts of a candidate: valid on the piece, the outer
incidences, auxiliary names fresh of tag `2w`, of the variable groups or of the links, in thirds,
owned by the piece. -/
theorem uout_of (hin : UIn G C T w gs) {r : Res}
    (hv : r.Valid (hostOf G C) ((unitAt C w).V ++ gs.flatMap Group.U))
    (hinc : r.net.inc = incOf (hostOf G C) (pieceC G C T w))
    (haux : ∀ s ∈ r.net.aux, (∃ i, s = freshName (2 * w) i) ∨
      s ∈ ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux) ∨ s ∈ (linkEdges gs).map extName)
    (hth : r.net.Thirds) (how : r.net.Owned ((unitAt C w).V ++ gs.flatMap Group.U)) :
    UOut G C T w r := by
  have hV := V_eq_unitAt C w
  have hmem : ∀ x, x ∈ (unitAt C w).V ++ gs.flatMap Group.U ↔ x ∈ pieceC G C T w := by
    intro x
    rw [← hV]
    exact hin.perm.mem_iff
  refine ⟨(valid_congr_mem hmem).1 hv, by rw [hinc], fun s hs ↦ ?_, hth,
    owned_mono how fun x hx ↦ (hmem x).1 hx⟩
  rcases haux s hs with ⟨i, rfl⟩ | hs | hs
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

/-- The auxiliary names of the split candidate. -/
theorem aux_unitRes {J : JoinQuery → Option (List Bool)} {Gx : MGraph} {V : List ℕ}
    {D : List (List ℕ × List ℕ)} {inc : List Inc} {t : ℕ} :
    ∀ s ∈ (Pend.unitRes J Gx V D gs inc t).net.aux, (∃ i, s = freshName t i) ∨
      s ∈ ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux) ∨ s ∈ (linkEdges gs).map extName := by
  intro s hs
  change s ∈ (combine _ gs).aux at hs
  rw [aux_combine] at hs
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · left
      change s ∈ (swNet V D (inc ++ Pend.linkIncs gs) t).aux at hs
      rw [aux_swNet] at hs
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      exact ⟨i, rfl⟩
    · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hs)

end Facts

/-! ### The contract -/

section Contract

variable {J : JoinQuery → Option (List Bool)}
  {X : MGraph → Cover → BTree → ℕ → List Group → List Res} {G : MGraph} {C : Cover} {T : BTree}

/-- The core candidates meet the unit contract. -/
theorem uout_pCore (hJ : IsMinJoinAlg J) (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C)
    {w : ℕ} (hw : w < C.units.length) {gs : List Group} (hin : UIn G C T w gs) :
    ∀ r ∈ pCore J (hostOf G C) (unitAt C w).V (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))
      gs (incOf (hostOf G C) (pieceC G C T w)) (2 * w), UOut G C T w r := by
  intro r hr
  have hU := unitOK_of_uin hG hC hT hw hin
  have hth : ∀ g ∈ gs, g.var = true → g.net.Thirds := fun g hg hv ↦ (hin.thirds g hg hv).1
  unfold pCore at hr
  split_ifs at hr with hg hp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, walkB_iff] at hg
    obtain ⟨⟨hW, hk⟩, -⟩ := hg
    have hP := (pendOKB_iff rfl).1 hp
    obtain ⟨hv, hinc, how⟩ := Pend.valid_pendCands hJ hk hP hU r hr
    exact uout_of hin hv hinc (Pend.aux_pendCands r hr) (Pend.thirds_pendCands hth r hr) how
  · simp only [Bool.and_eq_true, decide_eq_true_eq, walkB_iff] at hg
    obtain ⟨⟨hW, hk⟩, hd⟩ := hg
    rw [List.mem_singleton] at hr
    subst hr
    have hs : SWOK (hostOf G C) (unitAt C w).V
        (splitD (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))) := by
      rcases split_or_pendant' hW hk hd with ⟨hs, -⟩ | hP
      · exact hs
      · exact absurd ((pendOKB_iff rfl).2 hP) hp
    exact uout_of hin (Pend.valid_unitRes hJ hU hs) (Pend.inc_unitRes hU hs) aux_unitRes
      (Pend.thirds_unitRes hth) (Pend.owned_unitRes hU hs)
  · simp at hr

/-- **The pendant candidates meet the contract `PendOK`** (Lemma 8.9), given the contract of the
candidates of the remaining case. -/
theorem pendOK_pCands (hJ : IsMinJoinAlg J) (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C)
    (hX : RestOK X G C T) : PendOK (pCands J X) G C T := by
  refine ⟨fun w hw gs hin r hr ↦ ?_, fun w hw hwr htop he hd1 hd2 gs hin c C' _ ↦ ?_⟩
  · rcases List.mem_append.1 hr with hr | hr
    · exact uout_pCore hJ hG hC hT hw hin r hr
    · exact hX.out w hw gs hin r hr
  · have hn := nv_of_top htop hwr
    set U := unitAt C w with hUdef
    set Gx := hostOf G C
    set es := uEdges Gx U
    have hk : 7 ≤ U.pos.length := by
      have : U.d = U.pos.length - U.V.length := rfl
      unfold UnitW.nv at hn
      omega
    have hdl : U.V.length < U.pos.length := by
      have : U.d = U.pos.length - U.V.length := rfl
      omega
    have hW : WalkOK Gx U.pos es := walkOK_unit hG hC hw he
    have hU := unitOK_of_uin hG hC hT hw hin
    have hguard : (walkB Gx U.pos es && decide (7 ≤ U.pos.length) &&
        decide (U.V.length < U.pos.length)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, walkB_iff]
      exact ⟨⟨hW, hk⟩, hdl⟩
    by_cases hp : pendOKB Gx U.pos U.V (pendPair U.pos es).1 (pendPair U.pos es).2 = true
    · have hP := (pendOKB_iff rfl).1 hp
      have hd : U.d = 1 := by
        have h1 := hP.d1
        have h2 : U.d = U.pos.length - U.pos.dedup.length := rfl
        omega
      obtain ⟨r, hr, -, hq⟩ := Pend.pendant_req (extra := X G C T w gs) hJ he hd hn hP hU
        fun hvar hm ↦ by
          obtain ⟨r, hr, hq⟩ := hX.req w hw hwr htop he hd gs hin hP hvar hm
          exact ⟨r, hr, (hX.out w hw gs hin r hr).valid |>
            (valid_congr_mem fun x ↦ by rw [← V_eq_unitAt]; exact hin.perm.mem_iff).2, hq⟩
      refine ⟨r, ?_, hq⟩
      rw [show pCands J X G C T w gs = pCore J Gx U.V U.pos es gs (incOf Gx (pieceC G C T w))
        (2 * w) ++ X G C T w gs from rfl]
      unfold pCore
      simp only [hguard, hp, ↓reduceIte]
      exact hr
    · have hs : SWOK Gx U.V (splitD U.pos es) ∧
          ((splitD U.pos es).map swVal).sum ≤ 4 / 3 * (U.pos.length : ℚ) - 7 / 3 := by
        rcases split_or_pendant' hW hk hdl with h | hP
        · exact h
        · exact absurd ((pendOKB_iff rfl).2 hP) hp
      obtain ⟨hs, hv⟩ := hs
      have hcb := hU.combOK_unitNet (t := 2 * w) hs
      refine ⟨Pend.unitRes J Gx U.V (splitD U.pos es) gs (incOf Gx (pieceC G C T w)) (2 * w),
        ?_, ?_⟩
      · rw [show pCands J X G C T w gs = pCore J Gx U.V U.pos es gs (incOf Gx (pieceC G C T w))
          (2 * w) ++ X G C T w gs from rfl]
        unfold pCore
        simp only [hguard, hp, ↓reduceIte, Bool.false_eq_true]
        exact List.mem_append_left _ (List.mem_singleton_self _)
      · refine reqTop_closedResN_split hJ he hd2 hcb.wf_combine hcb.sound_combine
          (hcb.isBridgeless_combine (Pend.isBridgeless_unitNet hs))
          (hcb.cExt_combine Pend.cExt_unitNet) ?_
        rw [hcb.value_combine, Pend.value_unitNet fun c hc ↦ (hs.cyc c hc).k_pos]
        have : (U.k : ℚ) = U.pos.length := rfl
        linarith

end Contract

end GraphicTSP.Mass.PendU
