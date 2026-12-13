module

public import GraphicTSP.Mass.SmallUnitPass
public import GraphicTSP.Mass.FixedFromBlock

/-!
# The requirement of the small-subtree candidates (`SmallOK`, Lemma 8.19)

The `req` field of `SmallOK` for `smallCands` (`Mass/SmallUnitPass.lean`).

* A small subtree with an exceptional unit: the tree bound of the exact table
  (`reqSmallExc_suExcRes`, `Mass/SmallUnit.lean`).
* A small subtree without exceptional units: by induction over the subtree, from one step at each
  unit (`SuStep`, Lemma 8.17): given groups whose charge is at most the kids' budgets (`suKidB`),
  and fixed when the cycle-case piece is unmarked (the (A)-clause of the block rounding,
  Lemma 5.12 (v)), the menu `suMenu` has a candidate meeting the requirement of the piece.
  The step is proved here for units with at least three repeated visits (tree credit,
  `suStep_of_low`); the remaining units are the hypothesis `SuStepLow`.

Main results: `su_length_suBlocks` (at most thirty blocks below a small root), `su_req_desc`
(the induction), `smallOK_of_step`, `smallOK` (the contract of `S`, from `SuStep`), and
`suStep_of_low`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-- The kids' budget at `x`: `Σ (4 L(W_y)/3 − [W_y marked]/9)` over the kids `y` of the child
blocks of `x`. -/
def suKidB (walk : Bool) (T : BTree) (C : Cover) (x : ℕ) : ℚ :=
  ((childBlocks T x).map fun b ↦ (b.kids.map fun y ↦
    4 / 3 * subL T C y - if subMarked T C walk y then 1 / 9 else 0).sum).sum

/-- **Lemma 8.17, one unit**: at a unit `x` of a small subtree without exceptional units,
for groups meeting the groups contract whose charge is at most the kids' budget, and all fixed
when the piece of `x` is unmarked in the cycle case, some candidate of the menu meets the
requirement of the piece of `x`. -/
def SuStep (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
    (P : MGraph → Cover → BTree → ℕ → List Group → List Res) (walk : Bool) (G : MGraph)
    (C : Cover) (T : BTree) : Prop :=
  ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
    ∀ x ∈ desc T w, ∀ gs, UIn G C T x gs → (gs.map Group.charge).sum ≤ suKidB walk T C x →
      (walk = false → subMarked T C walk x = false → ∀ g ∈ gs, g.var = false) →
      ∃ r ∈ suMenu J R P G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r

/-- **The step at units with at most two repeated visits** (what remains of `SuStep`). -/
def SuStepLow (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
    (P : MGraph → Cover → BTree → ℕ → List Group → List Res) (walk : Bool) (G : MGraph)
    (C : Cover) (T : BTree) : Prop :=
  ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
    ∀ x ∈ desc T w, (unitAt C x).d < 3 → ∀ gs, UIn G C T x gs →
      (gs.map Group.charge).sum ≤ suKidB walk T C x →
      (walk = false → subMarked T C walk x = false → ∀ g ∈ gs, g.var = false) →
      ∃ r ∈ suMenu J R P G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  {walk : Bool} {G : MGraph} {C : Cover} {T : BTree}

/-! ### At most thirty blocks below a small root -/

/-- **At most thirty blocks below a small root**: their first kids are distinct units below the
root, and the subtree has at most thirty actual vertices. -/
theorem su_length_suBlocks {K : ℕ} (hR : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C)
    {w : ℕ} (hw : w < C.units.length) (hs : sroot T C w = true) :
    (suBlocks T C.units.length w).length ≤ 30 := by
  have hTk := treeOK_of_OK hT
  set L := suBlocks T C.units.length w
  have hL : ∀ b ∈ L, b ∈ T.blocks ∧ b.par ∈ desc T w := fun b hb ↦ by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
    rw [List.contains_iff_mem, mem_descSet_iff hTk hw] at h2
    exact ⟨h1, h2⟩
  have hsub : (L.flatMap BBlock.kids).Sublist (T.blocks.flatMap BBlock.kids) :=
    List.filter_sublist.flatMap _
  have hnd := hTk.nodup_kids.sublist hsub
  have hsd : L.flatMap BBlock.kids ⊆ desc T w := fun y hy ↦ by
    obtain ⟨b, hb, hy⟩ := List.mem_flatMap.1 hy
    exact su_kid_mem_desc hTk (hL b hb).1 (hL b hb).2 hy
  have h1 : L.length ≤ (L.flatMap BBlock.kids).length := by
    rw [List.length_flatMap]
    have : ∀ b ∈ L, 1 ≤ b.kids.length := fun b hb ↦
      List.length_pos_iff.2 (hTk.kids_ne b (hL b hb).1)
    calc L.length = (L.map fun _ ↦ 1).sum := by simp
      _ ≤ (L.map fun b ↦ b.kids.length).sum := List.sum_le_sum this
  have h2 := (hnd.subperm hsd).length_le
  have h3 : ((desc T w).length : ℚ) ≤ subNv T C w := by
    unfold subNv subSum
    calc ((desc T w).length : ℚ) = ((desc T w).map fun _ ↦ (1 : ℚ)).sum := by simp
      _ ≤ _ := List.sum_le_sum fun x hx ↦ by
        have hV := su_V_ne_nil hC (hTk.lt_of_mem_desc hw x hx)
        rw [V_eq_unitAt] at hV
        have : 1 ≤ (unitAt C x).nv := List.length_pos_iff.2 hV
        exact_mod_cast this
  have h4 : ((desc T w).length : ℚ) ≤ 30 := h3.trans (subNv_le_30 hR hC hT w hw hs)
  have h5 : (desc T w).length ≤ 30 := by exact_mod_cast h4
  omega

/-! ### The induction over a small subtree -/

/-- **Lemma 8.19 below a small root without exceptional units**, from the step: every unit
of the subtree gets a result meeting the requirement of its piece. -/
theorem su_req_desc (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hRB : IsRoundBlockAlg RB)
    (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hP : PendOK P G C T)
    (hstep : SuStep J R P walk G C T) {w : ℕ} (hw : w < C.units.length)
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
          y ∈ desc T x ∧ blkOf T y < k ∧ y < C.units.length ∧ y ≠ T.root := by
        intro b hb y hy
        obtain ⟨hbT, hbp⟩ := List.mem_filter.1 hb
        have hbp : b.par = x := by simpa using hbp
        have hyx : y ∈ desc T x :=
          hbp ▸ hTk.desc_subset_of_kid hbT hy y (TreeOK.mem_desc_self y)
        refine ⟨hbT, hTk.desc_trans w x y hyx hx, hyx, ?_, hTk.kids_lt b hbT y hy,
          fun h ↦ hTk.not_mem_kids_root hbT (h ▸ hy)⟩
        have := hTk.blkOf_lt_of_child hbT hy
        rw [hbp] at this
        omega
      have hreq : ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, ReqSmall walk (4 / 3 * subL T C y)
          (subMarked T C walk y) (resD RB G C T U y) := fun b hb y hy ↦ by
        obtain ⟨-, hyw, -, hlt, -⟩ := hkid b hb y hy
        exact ih _ hlt y hyw rfl
      have hF' : ((gsD RB G C T U x).map Group.charge).sum ≤ suKidB walk T C x :=
        hF.trans (List.sum_le_sum fun b hb ↦ List.sum_le_sum fun y hy ↦ (hreq b hb y hy).1)
      have hfix : walk = false → subMarked T C walk x = false →
          ∀ g ∈ gsD RB G C T U x, g.var = false := by
        intro hwf hmx g hg
        obtain ⟨j, hj, hgj⟩ := List.mem_flatMap.1 hg
        obtain ⟨h1, h2⟩ := List.mem_filter.1 hj
        have hjl := List.mem_range.1 h1
        have hp : T.blocks[j].par = x := by simpa [blockAt_eq hjl] using h2
        have hbT := List.getElem_mem hjl
        have hbc : T.blocks[j] ∈ childBlocks T x := List.mem_filter.2 ⟨hbT, by simpa using hp⟩
        have hres : ∀ y ∈ T.blocks[j].kids, UOut G C T y (resD RB G C T U y) := fun y hy ↦ by
          obtain ⟨-, -, -, -, hyn, hyr⟩ := hkid _ hbc y hy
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
          obtain ⟨-, -, hyx, -⟩ := hkid _ hbc y hy
          have hmy : subMarked T C walk y = false := by
            unfold subMarked at hmx ⊢
            rw [List.any_eq_false] at hmx ⊢
            exact fun z hz ↦ hmx z (hTk.desc_trans x y z hz hyx)
          exact (hreq _ hbc y hy).2 hwf hmy
      obtain ⟨r, hr, hq⟩ := hstep w hw hs he x hx _ hin hF' hfix
      have hpk := pick_spec (p := suReqB walk T C x) (cands := suMenu J R P G C T x
        (gsD RB G C T U x)) (normRes (tcRes J G C T x (gsD RB G C T U x)))
        ⟨r, hr, (suReqB_iff hTk hxn).2 hq⟩
      exact (suReqB_iff hTk hxn).1 hpk
  exact fun x hx ↦ key _ x hx rfl

/-! ### The contract -/

/-- **The small-subtree candidates meet `SmallOK`**, given the step of Lemma 8.17. -/
theorem smallOK_of_step (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hRB : IsRoundBlockAlg RB)
    {K : ℕ} (hRd : ReducedProps K G) (hC : CoverOK G C) (hT : T.OK G C) (hP : PendOK P G C T)
    (hstep : SuStep J R P walk G C T) : SmallOK (smallCands J R P RB) walk G C T := by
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
      exact su_req_desc hJ hR hRB hG hC hT hP hstep hw hs he w (TreeOK.mem_desc_self w)
  · simp only [↓reduceIte]
    refine ⟨suExcRes G C T w, List.mem_append_left _ ?_, reqSmallExc_suExcRes hRd hC hT hw hs⟩
    unfold suExcCands
    simp only [suExcB_of_sroot hRd hC hT hw hs, ↓reduceIte, List.mem_singleton]

/-- **The contract of `S`** (`SmallOK`) for `smallCands J R P RB`, given the pendant candidates'
contract and the step of Lemma 8.17. -/
theorem smallOK {BT : MGraph × Cover → BTree} (hJ : IsMinJoinAlg J) (hR : IsRingAlg R)
    (hRB : IsRoundBlockAlg RB) (hBT : IsBlockTreeAlg BT)
    (hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hstep : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SuStep J R P walk G C (BT (G, C))) :
    ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SmallOK (smallCands J R P RB) walk G C (BT (G, C)) := by
  intro walk K G C hK hRd hcase
  have hC := hcase.coverOK
  exact smallOK_of_step hJ hR hRB hRd hC (hBT.2 K G C hK hRd hC) (hP K G C hK hRd hC)
    (hstep walk K G C hK hRd hcase)

/-! ### Units with at least three repeated visits -/

/-- **The step at units with at least three repeated visits**: tree credit (`reqTop_tcRes`),
since `4 L(W_x)/3` is at least `4k/3` plus the kids' budget. -/
theorem suStep_of_low (hJ : IsMinJoinAlg J) (hG : G.WF) (hcase : CaseOK walk G C)
    (hT : T.OK G C) (h : SuStepLow J R P walk G C T) : SuStep J R P walk G C T := by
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
