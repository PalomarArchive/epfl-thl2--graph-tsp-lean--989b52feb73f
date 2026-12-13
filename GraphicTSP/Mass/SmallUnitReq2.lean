module

public import GraphicTSP.Mass.SmallUnitReq

/-!
# The requirement of the small-subtree candidates, with the finer fixed-group clause

`Mass/SmallUnitReq.lean` reduces `SmallOK` to the step `SuStep`, whose fixed-group clause applies
when the whole piece of `x` is unmarked (cycle case). The (A)-clause of the block rounding
(Lemma 5.12 (v)) gives more: the groups at `x` are fixed as soon as every kid's piece is unmarked
(the kids' results are then of type (A)), whether or not `x` itself is marked. This is hypothesis
(2) of Lemma 8.17, which the lone marked pentagon needs. Here the step takes that finer clause
(`SuStepK`, a weaker hypothesis than `SuStep`: `suStepK_of_suStep`), the induction of Lemma 8.19 is
redone (`su_req_descK`), and

* **`smallOK_of_stepK`**, **`smallOKK`**: the contract of `S` from `SuStepK`;
* `suStepK_of_low`: units with at least three repeated visits (tree credit), so that what remains
  is `SuStepKLow` (units with at most two repeated visits).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-- **Lemma 8.17, one unit, with the finer fixed-group clause**: at a unit `x` of a small
subtree without exceptional units, for groups meeting the groups contract whose charge is at most
the kids' budget, and all fixed in the cycle case when every kid's piece is unmarked, some
candidate of the menu meets the requirement of the piece of `x`. -/
def SuStepK (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
    (P : MGraph → Cover → BTree → ℕ → List Group → List Res) (walk : Bool) (G : MGraph)
    (C : Cover) (T : BTree) : Prop :=
  ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
    ∀ x ∈ desc T w, ∀ gs, UIn G C T x gs → (gs.map Group.charge).sum ≤ suKidB walk T C x →
      (walk = false → (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
        ∀ g ∈ gs, g.var = false) →
      ∃ r ∈ suMenu J R P G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r

/-- **The step with the finer clause at units with at most two repeated visits** (what remains of
`SuStepK`). -/
def SuStepKLow (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
    (P : MGraph → Cover → BTree → ℕ → List Group → List Res) (walk : Bool) (G : MGraph)
    (C : Cover) (T : BTree) : Prop :=
  ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
    ∀ x ∈ desc T w, (unitAt C x).d < 3 → ∀ gs, UIn G C T x gs →
      (gs.map Group.charge).sum ≤ suKidB walk T C x →
      (walk = false → (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
        ∀ g ∈ gs, g.var = false) →
      ∃ r ∈ suMenu J R P G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  {walk : Bool} {G : MGraph} {C : Cover} {T : BTree}

/-- `SuStepK` is weaker than `SuStep`: an unmarked piece has unmarked kids. -/
theorem suStepK_of_suStep (hT : T.OK G C) (h : SuStep J R P walk G C T) :
    SuStepK J R P walk G C T := by
  have hTk := treeOK_of_OK hT
  intro w hw hs he x hx gs hin hF hfix
  refine h w hw hs he x hx gs hin hF fun hwf hmx ↦ hfix hwf fun b hb y hy ↦ ?_
  obtain ⟨hbT, hbp⟩ := List.mem_filter.1 hb
  have hbp : b.par = x := by simpa using hbp
  have hyx : y ∈ desc T x := hbp ▸ hTk.desc_subset_of_kid hbT hy y (TreeOK.mem_desc_self y)
  unfold subMarked at hmx ⊢
  rw [List.any_eq_false] at hmx ⊢
  exact fun z hz ↦ hmx z (hTk.desc_trans x y z hz hyx)

/-- **Lemma 8.19 below a small root without exceptional units**, from the step with the
finer clause. -/
theorem su_req_descK (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hRB : IsRoundBlockAlg RB)
    (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hP : PendOK P G C T)
    (hstep : SuStepK J R P walk G C T) {w : ℕ} (hw : w < C.units.length)
    (hs : sroot T C w = true) (he : subHasExc T C w = false) :
    ∀ x ∈ desc T w, ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x)
      (resD RB G C T (suUnit J R P walk G C T) x) := by
  have hTk := treeOK_of_OK hT
  set U := suUnit J R P walk G C T with hUdef
  have hU : ∀ x < C.units.length, x ≠ T.root → ∀ gs, UIn G C T x gs → UOut G C T x (U x gs) :=
    fun x hx _ gs hin ↦ uout_suUnit hJ hR hG hC hT hP.out walk hx hin
  have hfold := fold_ok (RB := RB) (U := U) hG hC hT hRB hU
  have key : ∀ k, ∀ x ∈ desc T w, blkOf T x = k → ReqSmall walk (4 / 3 * subL T C x)
      (subMarked T C walk x) (resD RB G C T U x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx hk
      have hxn := hTk.lt_of_mem_desc hw x hx
      obtain ⟨hin, hF⟩ := hfold x hxn
      have hkid : ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, b ∈ T.blocks ∧ y ∈ desc T w ∧
          blkOf T y < k ∧ y < C.units.length ∧ y ≠ T.root := by
        intro b hb y hy
        obtain ⟨hbT, hbp⟩ := List.mem_filter.1 hb
        have hbp : b.par = x := by simpa using hbp
        have hyx : y ∈ desc T x :=
          hbp ▸ hTk.desc_subset_of_kid hbT hy y (TreeOK.mem_desc_self y)
        refine ⟨hbT, hTk.desc_trans w x y hyx hx, ?_, hTk.kids_lt b hbT y hy,
          fun h ↦ hTk.not_mem_kids_root hbT (h ▸ hy)⟩
        have := hTk.blkOf_lt_of_child hbT hy
        rw [hbp] at this
        omega
      have hreq : ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, ReqSmall walk (4 / 3 * subL T C y)
          (subMarked T C walk y) (resD RB G C T U y) := fun b hb y hy ↦ by
        obtain ⟨-, hyw, hlt, -⟩ := hkid b hb y hy
        exact ih _ hlt y hyw rfl
      have hF' : ((gsD RB G C T U x).map Group.charge).sum ≤ suKidB walk T C x :=
        hF.trans (List.sum_le_sum fun b hb ↦ List.sum_le_sum fun y hy ↦ (hreq b hb y hy).1)
      have hfix : walk = false →
          (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
          ∀ g ∈ gsD RB G C T U x, g.var = false := by
        intro hwf hmk g hg
        obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.1 hg
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
        have hjl := List.mem_range.1 h1
        have hp : T.blocks[j].par = x := by simpa [blockAt_eq hjl] using h2
        have hbT := List.getElem_mem hjl
        have hbc : T.blocks[j] ∈ childBlocks T x := List.mem_filter.2 ⟨hbT, by simpa using hp⟩
        have hres : ∀ y ∈ T.blocks[j].kids, UOut G C T y (resD RB G C T U y) := fun y hy ↦ by
          obtain ⟨-, -, -, hyn, hyr⟩ := hkid _ hbc y hy
          exact hU y hyn hyr _ (hfold y hyn).1
        have hnd : T.blocks[j].kids.Nodup := (List.nodup_flatMap.1 hTk.nodup_kids).1 _ hbT
        rw [grpOf_eq RB G C T U hTk hjl hres hnd] at hgj
        refine var_false_of_isRoundBlockAlg hRB (wf_hostOf hG hC) (blockIn_ok hG hC hT hbT hres)
          ?_ ?_ g hgj
        · intro kd hkd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hkd
          exact (hres y hy).owned
        · intro kd hkd
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hkd
          exact (hreq _ hbc y hy).2 hwf (hmk _ hbc y hy)
      obtain ⟨r, hr, hq⟩ := hstep w hw hs he x hx _ hin hF' hfix
      have hpk := pick_spec (p := suReqB walk T C x) (cands := suMenu J R P G C T x
        (gsD RB G C T U x)) (normRes (tcRes J G C T x (gsD RB G C T U x)))
        ⟨r, hr, (suReqB_iff hTk hxn).2 hq⟩
      exact (suReqB_iff hTk hxn).1 hpk
  exact fun x hx ↦ key _ x hx rfl

/-- **The small-subtree candidates meet `SmallOK`**, given the step with the finer clause. -/
theorem smallOK_of_stepK (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hRB : IsRoundBlockAlg RB)
    {K : ℕ} (hRd : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C) (hP : PendOK P G C T)
    (hstep : SuStepK J R P walk G C T) : SmallOK (smallCands J R P RB) walk G C T := by
  have hG : G.WF := hRd.simpleConn.1.1
  have hTk := treeOK_of_OK hT
  refine ⟨smallOK_out hJ hR hRB hG hC hT hP.out walk, fun w hw hs gs _ ↦ ?_⟩
  unfold ReqSm
  cases he : subHasExc T C w
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h30 := su_length_suBlocks hRd hC hT hw hs
    refine ⟨suUnit J R P walk G C T w (suGs RB G C T (suUnit J R P walk G C T) w), ?_, ?_⟩
    · refine List.mem_append_right _ ?_
      unfold suSmallCands
      simp only [h30, ↓reduceIte, List.mem_singleton]
    · rw [suGs_eq RB G C _ hTk hw h30]
      exact su_req_descK hJ hR hRB hG hC hT hP hstep hw hs he w (TreeOK.mem_desc_self w)
  · simp only [↓reduceIte]
    refine ⟨suExcRes G C T w, List.mem_append_left _ ?_, reqSmallExc_suExcRes hRd hC hT hw hs⟩
    unfold suExcCands
    simp only [suExcB_of_sroot hRd hC hT hw hs, ↓reduceIte, List.mem_singleton]

/-- **The contract of `S`** (`SmallOK`) for `smallCands J R P RB`, given the pendant
candidates' contract and the step with the finer clause. -/
theorem smallOKK {BT : MGraph × Cover → BTree} (hJ : IsMinJoinAlg J) (hR : IsRingAlg R)
    (hRB : IsRoundBlockAlg RB) (hBT : IsBlockTreeAlg BT)
    (hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hstep : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SuStepK J R P walk G C (BT (G, C))) :
    ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SmallOK (smallCands J R P RB) walk G C (BT (G, C)) := by
  intro walk K G C hK hRd hcase
  have hC := hcase.coverOK
  exact smallOK_of_stepK hJ hR hRB hRd hC (hBT.2 K G C hK hRd hC) (hP K G C hK hRd hC)
    (hstep walk K G C hK hRd hcase)

/-- **The step with the finer clause at units with at least three repeated visits**: tree credit
(`reqTop_tcRes`), since `4 L(W_x)/3` is at least `4k/3` plus the kids' budget. -/
theorem suStepK_of_low (hJ : IsMinJoinAlg J) (hG : G.WF) (hcase : CaseOK walk G C)
    (hT : T.OK G C) (h : SuStepKLow J R P walk G C T) : SuStepK J R P walk G C T := by
  have hC := hcase.coverOK
  have hTk := treeOK_of_OK hT
  intro w hw hs he x hx gs hin hF hfix
  by_cases hd : (unitAt C x).d < 3
  · exact h w hw hs he x hx hd gs hin hF hfix
  have hd : (3 : ℚ) ≤ (unitAt C x).d := by exact_mod_cast not_lt.1 hd
  have hxn := hTk.lt_of_mem_desc hw x hx
  have hex : (unitAt C x).exc = false := by
    unfold subHasExc at he
    rw [List.any_eq_false] at he
    simpa using he x hx
  have hwalk : walk = true := by
    by_contra hwf
    rw [Bool.not_eq_true] at hwf
    have hnd := (unitFacts_unitAt hcase hxn).nonexc_cycle hex hwf
    have : (unitAt C x).d = 0 := by
      unfold UnitW.d UnitW.nv UnitW.V UnitW.k
      rw [List.dedup_eq_self.2 hnd, Nat.sub_self]
    rw [this] at hd
    norm_num at hd
  have htop := reqTop_tcRes hJ hG hC hT hxn hin (Or.inr (by exact_mod_cast hd))
  unfold ReqTop at htop
  simp only [hex, Bool.false_eq_true, ↓reduceIte] at htop
  set S := ((childBlocks T x).map fun b ↦ (b.kids.map fun y ↦ subL T C y).sum).sum
  have hS : subL T C x = (unitAt C x).k + S := subSum_eq hTk _ x
  have hK : suKidB walk T C x ≤ 4 / 3 * S := by
    calc suKidB walk T C x ≤ ((childBlocks T x).map fun b ↦
          (b.kids.map fun y ↦ 4 / 3 * subL T C y).sum).sum :=
          List.sum_le_sum fun b _ ↦ List.sum_le_sum fun y _ ↦ by split_ifs <;> linarith
      _ = 4 / 3 * S := by simp only [List.sum_map_mul_left, S]
  refine ⟨_, List.mem_cons_self, reqSmall_normRes ⟨?_, fun hwf ↦ absurd hwalk (by simp [hwf])⟩⟩
  rw [hS]
  split_ifs <;> linarith

end GraphicTSP.Mass
