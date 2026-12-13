module

public import GraphicTSP.Mass.RingUnit
public import GraphicTSP.Mass.SplitUnit

/-!
# The menu of a unit and the rounding algorithm (§§7.7 and 7.9)

The result of a nonroot unit `w` with groups `gs` (`unitRes`) is the first candidate passing the
runtime test of the unit's requirement, else the tree-credit result; all candidates normalized
(`normRes`):

* a nonexceptional unit of the rest of the tree with `d = 0` (a simple cycle): the mixtures of
  the candidates of the ring algorithm (Lemma 7.19; the ring algorithm is called only on groups in
  thirds owned by their vertices, the precondition of its growth clause);
* a nonexceptional unit of the rest of the tree with `d ∈ {1, 2}`: the candidates `P` for the
  doubled pendant edge (a parameter, Lemma 8.9) and the split candidate (Lemma 8.5);
* the root of a small subtree: the candidates `S` (a parameter; Lemma 8.19 and the tree
  bound);
* every other unit (exceptional, `d ≥ 3`, inside small subtrees): the tree-credit result.

`roundCover` runs the pass with these results and closes the root by its tree-credit result,
normalized. `menu_ok` discharges the hypotheses of `round_ok` (Theorem 7.1) from the
contracts of `P` and `S`; `roundCover_ok` is Theorem 7.1 for `roundCover`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### Runtime tests -/

/-- The runtime test of `ReqTop`. -/
def reqTopB (U : UnitW) (F : ℚ) (r : Res) : Bool :=
  if U.exc then decide (r.ty = .A) && decide (r.beta ≤ 4 / 3 * U.k + F + 4 / 3 - 2 / 3 * U.d)
  else decide (r.eff ≤ 4 / 3 * U.k + F - U.d / 9)

theorem reqTopB_iff {U : UnitW} {F : ℚ} {r : Res} : reqTopB U F r = true ↔ ReqTop U F r := by
  unfold reqTopB ReqTop
  split_ifs <;> simp

/-- The requirement of a small-subtree root `u` (Definition 7.16). -/
def ReqSm (walk : Bool) (T : BTree) (C : Cover) (u : ℕ) (r : Res) : Prop :=
  if subHasExc T C u then ReqSmallExc (subNv T C u) r
  else ReqSmall walk (4 / 3 * subL T C u) (subMarked T C walk u) r

/-- The runtime test of `ReqSm`. -/
def reqSmB (walk : Bool) (T : BTree) (C : Cover) (u : ℕ) (r : Res) : Bool :=
  if subHasExc T C u then decide (r.beta ≤ 2 * subNv T C u)
  else decide (r.eff ≤ 4 / 3 * subL T C u - (if subMarked T C walk u then 1 / 9 else 0)) &&
    (walk || subMarked T C walk u || decide (r.ty = .A))

theorem reqSmB_iff {walk : Bool} {T : BTree} {C : Cover} {u : ℕ} {r : Res} :
    reqSmB walk T C u r = true ↔ ReqSm walk T C u r := by
  unfold reqSmB ReqSm ReqSmallExc ReqSmall
  split_ifs with h1 h2
  · simp
  · simp [h2]
  · cases walk <;> simp [h2]

theorem reqSm_normRes {walk : Bool} {T : BTree} {C : Cover} {u : ℕ} {r : Res}
    (h : ReqSm walk T C u r) : ReqSm walk T C u (normRes r) := by
  unfold ReqSm at h ⊢
  split_ifs at h ⊢
  · exact reqSmallExc_normRes h
  · exact reqSmall_normRes h

/-- The variable groups are in thirds and owned by their vertices (runtime test before the ring
algorithm). -/
def groupsB (gs : List Group) : Bool := gs.all fun g ↦ !g.var || (thirdsB g.net && ownedB g.net g.U)

theorem groupsB_of_uIn {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}
    (hin : UIn G C T w gs) : groupsB gs = true := by
  unfold groupsB
  rw [List.all_eq_true]
  intro g hg
  cases hv : g.var
  · rfl
  · obtain ⟨h1, h2⟩ := hin.thirds g hg hv
    simp [(thirdsB_iff _).2 h1, (ownedB_iff _ _).2 h2]

/-! ### The menu -/

section Menu

variable (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
  (P : MGraph → Cover → BTree → ℕ → List Group → List Res)
  (S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res)

/-- The ring candidates at the unit `w`, mixed (only for groups passing `groupsB`). -/
def ringCands (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : List Res :=
  if groupsB gs then mixMenu (R (hostOf G C, ringIn G C T w (gs.map cleanG))) else []

/-- **The result of the nonroot unit `w`** with the groups `gs`. -/
def unitRes (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : Res :=
  if top T C w && !(unitAt C w).exc && (unitAt C w).d == 0 then
    pick (reqTopB (unitAt C w) (gs.map Group.charge).sum) ((ringCands R G C T w gs).map normRes)
      (normRes (tcRes J G C T w gs))
  else if top T C w && !(unitAt C w).exc && ((unitAt C w).d == 1 || (unitAt C w).d == 2) then
    pick (reqTopB (unitAt C w) (gs.map Group.charge).sum)
      (P G C T w gs ++ splitCands J G C T w gs) (normRes (tcRes J G C T w gs))
  else if sroot T C w then
    pick (reqSmB walk T C w) (S walk G C T w gs) (normRes (tcRes J G C T w gs))
  else normRes (tcRes J G C T w gs)

/-- The normalized closed solution of the root. -/
def rootClosedN (RB : MGraph × BlockIn → List Group) (walk : Bool) (G : MGraph) (C : Cover)
    (T : BTree) : List ℕ :=
  normSol (rootClosed J RB G C T (unitRes J R P S walk G C T))

/-- **The rounding algorithm** (§7.9): block tree `BT`, block rounding `RB`, ring `R`,
removal of the artificial edges `D`, candidates `P` (doubled pendant edge) and `S` (small
subtrees). -/
def roundCover (RB : MGraph × BlockIn → List Group) (BT : MGraph × Cover → BTree)
    (D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ) (x : Bool × MGraph × Cover) : List ℕ :=
  D (x.2.1, x.2.2.artEdges, rootClosedN J R P S RB x.1 x.2.1 x.2.2 (BT (x.2.1, x.2.2)))

end Menu

/-! ### The menu meets the hypotheses of `round_ok` -/

section MenuOK

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}
  {walk : Bool} {G : MGraph} {C : Cover} {T : BTree}

/-- The contract of the pendant candidates: they meet the unit contract, and at a nonexceptional
unit of the rest of the tree with `d ∈ {1, 2}` whose walk is a doubled pendant edge, one meets
the requirement. -/
structure PendOK (P : MGraph → Cover → BTree → ℕ → List Group → List Res) (G : MGraph)
    (C : Cover) (T : BTree) : Prop where
  out : ∀ w < C.units.length, ∀ gs, UIn G C T w gs → ∀ r ∈ P G C T w gs, UOut G C T w r
  req : ∀ w < C.units.length, w ≠ T.root → top T C w = true → (unitAt C w).exc = false →
    1 ≤ (unitAt C w).d → (unitAt C w).d ≤ 2 → ∀ gs, UIn G C T w gs →
    ∀ c C', PendantOK (hostOf G C) (unitAt C w).pos c C' →
      ∃ r ∈ P G C T w gs, ReqTop (unitAt C w) (gs.map Group.charge).sum r

/-- The contract of the small-subtree candidates: they meet the unit contract, and at the root
of a small subtree one meets the requirement. -/
structure SmallOK (S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res) (walk : Bool)
    (G : MGraph) (C : Cover) (T : BTree) : Prop where
  out : ∀ w < C.units.length, ∀ gs, UIn G C T w gs → ∀ r ∈ S walk G C T w gs, UOut G C T w r
  req : ∀ w < C.units.length, sroot T C w = true → ∀ gs, UIn G C T w gs →
    ∃ r ∈ S walk G C T w gs, ReqSm walk T C w r

theorem uout_pick {w : ℕ} {p : Res → Bool} {cands : List Res} {dflt : Res}
    (hc : ∀ r ∈ cands, UOut G C T w r) (hd : UOut G C T w dflt) :
    UOut G C T w (pick p cands dflt) := by
  rcases pick_mem_or p cands dflt with h | h
  · exact hc _ h
  · rw [h]; exact hd

theorem uout_mixMenu {w : ℕ} {cands : List Res} (hc : ∀ r ∈ cands, UOut G C T w r) :
    ∀ r ∈ mixMenu cands, UOut G C T w r := by
  intro r hr
  have hv := valid_of_mem_mixMenu (fun r hr ↦ (hc r hr).valid) hr
  rcases List.mem_append.1 hr with hr | hr
  · exact hc r hr
  · obtain ⟨r₁, h₁, hr⟩ := List.mem_flatMap.1 hr
    obtain ⟨r₂, -, rfl⟩ := List.mem_map.1 hr
    have h1 := hc r₁ (List.mem_filter.1 h₁).1
    exact ⟨hv, h1.inc, h1.names, h1.thirds, h1.owned⟩

variable (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) (hG : G.WF) (hC : CoverOK G C)
  (hT : T.OK G C)

include hJ hR hG hC hT in
/-- **Every unit result meets the unit contract.** -/
theorem uout_unitRes (hP : PendOK P G C T) (hS : SmallOK S walk G C T) {w : ℕ}
    (hw : w < C.units.length) {gs : List Group} (hin : UIn G C T w gs) :
    UOut G C T w (unitRes J R P S walk G C T w gs) := by
  have hdf := uout_normRes (uout_tcRes hJ hG hC hT hw hin)
  unfold unitRes
  split_ifs with h1 h2 h3
  · refine uout_pick (fun r hr ↦ ?_) hdf
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    refine uout_normRes ?_
    unfold ringCands at hr'
    simp only [groupsB_of_uIn hin, ↓reduceIte] at hr'
    have hd : (unitAt C w).d = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1; exact h1.2
    exact uout_mixMenu (uout_ring hR hG hC hT hw hd hin) r' hr'
  · refine uout_pick (fun r hr ↦ ?_) hdf
    rcases List.mem_append.1 hr with hr | hr
    · exact hP.out w hw gs hin r hr
    · exact uout_splitCands hJ hG hC hT hw hin r hr
  · exact uout_pick (hS.out w hw gs hin) hdf
  · exact hdf

include hJ hR hG hC hT in
/-- **Every unit result of the rest of the tree meets its requirement.** -/
theorem reqTop_unitRes (hP : PendOK P G C T) {w : ℕ} (hw : w < C.units.length)
    (hwr : w ≠ T.root) (htop : top T C w = true) {gs : List Group} (hin : UIn G C T w gs) :
    ReqTop (unitAt C w) (gs.map Group.charge).sum (unitRes J R P S walk G C T w gs) := by
  have hnot : ∀ (_ : (unitAt C w).exc = true ∨ 3 ≤ (unitAt C w).d), ReqTop (unitAt C w)
      (gs.map Group.charge).sum (normRes (tcRes J G C T w gs)) :=
    fun h ↦ reqTop_normRes (reqTop_tcRes hJ hG hC hT hw hin h)
  have hs : sroot T C w = false := by
    unfold top at htop; unfold sroot; simp only [Bool.and_eq_true, Bool.not_eq_true'] at htop
    simp [htop.1]
  unfold unitRes
  simp only [htop, Bool.true_and, hs, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
    obtain ⟨he, hd⟩ := h1
    obtain ⟨r, hr, -, hreq⟩ := reqTop_ring hR hG hC hT hw hwr htop he hd hin
    refine reqTopB_iff.1 (pick_spec _ ⟨normRes r, List.mem_map_of_mem ?_,
      reqTopB_iff.2 (reqTop_normRes hreq)⟩)
    unfold ringCands
    simp only [groupsB_of_uIn hin, ↓reduceIte]
    exact hr
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true] at h2
    obtain ⟨he, hd12⟩ := h2
    have hd1 : 1 ≤ (unitAt C w).d := by omega
    have hd2 : (unitAt C w).d ≤ 2 := by omega
    obtain ⟨r, hr, -, hreq⟩ := reqTop_split_unit hJ hG hC hT hw hwr htop he hd1 hd2 hin
      (cands := P G C T w gs ++ splitCands J G C T w gs) (fun r hr ↦ List.mem_append_right _ hr)
      (fun c C' hp ↦ by
        obtain ⟨r, hr, hreq⟩ := hP.req w hw hwr htop he hd1 hd2 gs hin c C' hp
        exact ⟨r, List.mem_append_left _ hr, (hP.out w hw gs hin r hr).valid, hreq⟩)
    exact reqTopB_iff.1 (pick_spec _ ⟨r, hr, reqTopB_iff.2 hreq⟩)
  · refine hnot ?_
    by_contra hc
    rw [not_or] at hc
    have he : (unitAt C w).exc = false := by simpa using hc.1
    have hd : (unitAt C w).d ≤ 2 := by omega
    rcases Nat.lt_or_ge (unitAt C w).d 1 with h0 | h0
    · exact h1 (by simp [he]; omega)
    · exact h2 (by simp [he]; omega)

/-- **Every small-subtree root result meets its requirement.** -/
theorem reqSm_unitRes (hS : SmallOK S walk G C T) {w : ℕ} (hw : w < C.units.length)
    (hs : sroot T C w = true) {gs : List Group} (hin : UIn G C T w gs) :
    ReqSm walk T C w (unitRes J R P S walk G C T w gs) := by
  have htop : top T C w = false := by
    unfold sroot at hs; unfold top; simp only [Bool.and_eq_true] at hs; simp [hs.1]
  unfold unitRes
  simp only [htop, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs]
  obtain ⟨r, hr, hreq⟩ := hS.req w hw hs gs hin
  exact reqSmB_iff.1 (pick_spec _ ⟨r, hr, reqSmB_iff.2 hreq⟩)

end MenuOK

/-! ### Theorem 7.1 for the algorithm -/

section Main

variable {J : JoinQuery → Option (List Bool)} {RB : MGraph × BlockIn → List Group}
  {D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ}

/-- `round_ok` for the normalized closed solution of the root. -/
theorem round_okN (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hD : IsDropArtAlg D)
    {walk : Bool} {K : ℕ} {G : MGraph} {C : Cover} {T : BTree} (hR : ReducedProps K G)
    (hcase : CaseOK walk G C) (hT : T.OK G C) (U : ℕ → List Group → Res)
    (hU : ∀ w < C.units.length, w ≠ T.root → ∀ gs, UIn G C T w gs → UOut G C T w (U w gs))
    (htop : ∀ w < C.units.length, w ≠ T.root → top T C w = true → ∀ gs, UIn G C T w gs →
      ReqTop (unitAt C w) (gs.map Group.charge).sum (U w gs))
    (hsr : ∀ w < C.units.length, sroot T C w = true → ∀ gs, UIn G C T w gs →
      if subHasExc T C w then ReqSmallExc (subNv T C w) (U w gs)
      else ReqSmall walk (4 / 3 * subL T C w) (subMarked T C walk w) (U w gs))
    (h30 : ∀ w < C.units.length, sroot T C w = true → subNv T C w ≤ 30) :
    G.IsPartial (G.mult (D (G, C.artEdges, normSol (rootClosed J RB G C T U)))) ∧
      G.oddCount (G.mult (D (G, C.artEdges, normSol (rootClosed J RB G C T U)))) ≤ 16 * C.h ∧
      (G.size (G.mult (D (G, C.artEdges, normSol (rootClosed J RB G C T U)))) : ℚ) ≤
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
  have hpart : (hostOf G C).IsPartial ((hostOf G C).mult (normSol (rootClosed J RB G C T U))) :=
    fun u hu v hv ↦ (connOn_normSol.2 hA.2.2.2.1) u (mem_pieceC_root hT hC hu) v
      (mem_pieceC_root hT hC hv)
  have heven : ∀ v ∈ (hostOf G C).verts,
      Even ((hostOf G C).degOf ((hostOf G C).mult (normSol (rootClosed J RB G C T U))) v) :=
    fun v hv ↦ even_degOf_normSol.2 (hA.2.2.2.2 v (mem_pieceC_root hT hC hv))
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
  have h1 : ((hostOf G C).size ((hostOf G C).mult (normSol (rootClosed J RB G C T U))) : ℚ) ≤
      ((normSol (rootClosed J RB G C T U)).sum : ℚ) := by exact_mod_cast size_mult_le _
  have h2 : ((normSol (rootClosed J RB G C T U)).sum : ℚ) ≤ (rootClosed J RB G C T U).sum := by
    exact_mod_cast sum_normSol_le _
  exact round_bound hcase hTk hG hGc (wf_hostOf hG hC) hD _ hpart heven
    (h1.trans (h2.trans hb))

variable {R : MGraph × RingIn → List Res} {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}
  {BT : MGraph × Cover → BTree}

/-- **Theorem 7.1 for `roundCover`** in one case, for a valid tree. -/
theorem roundCover_case (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hD : IsDropArtAlg D) {walk : Bool} {K : ℕ} {G : MGraph} {C : Cover} (hRd : ReducedProps K G)
    (hcase : CaseOK walk G C) (hT : (BT (G, C)).OK G C) (hP : PendOK P G C (BT (G, C)))
    (hS : SmallOK S walk G C (BT (G, C))) :
    G.IsPartial (G.mult (roundCover J R P S RB BT D (walk, G, C))) ∧
      G.oddCount (G.mult (roundCover J R P S RB BT D (walk, G, C))) ≤ 16 * C.h ∧
      (G.size (G.mult (roundCover J R P S RB BT D (walk, G, C))) : ℚ) ≤
        4 / 3 * C.L + 37 * C.h - saving walk G C := by
  have hC := hcase.coverOK
  have hG : G.WF := hRd.simpleConn.1.1
  exact round_okN hJ hRB hD hRd hcase hT _
    (fun w hw _ gs hin ↦ uout_unitRes hJ hR hG hC hT hP hS hw hin)
    (fun w hw hwr ht gs hin ↦ reqTop_unitRes hJ hR hG hC hT hP hw hwr ht hin)
    (fun w hw hs gs hin ↦ reqSm_unitRes hS hw hs hin) (subNv_le_30 hRd hC hT)

/-- **Theorem 7.1** for `roundCover`, given the contracts of the block tree, the block rounding,
the ring algorithm, the removal of the artificial edges, and the candidates for the doubled
pendant edge and the small subtrees. -/
theorem roundCover_ok (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hBT : IsBlockTreeAlg BT) (hD : IsDropArtAlg D)
    (hP : ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hS : ∀ (walk : Bool) (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      CaseOK walk G C → SmallOK S walk G C (BT (G, C))) :
    ∀ (K : ℕ) (G : MGraph) (C : Cover), 30 ≤ K → ReducedProps K G →
      (WalkCaseOK G C →
        G.IsPartial (G.mult (roundCover J R P S RB BT D (true, G, C))) ∧
        G.oddCount (G.mult (roundCover J R P S RB BT D (true, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (roundCover J R P S RB BT D (true, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - ((C.L : ℚ) - G.card) / 270) ∧
      (CycleCaseOK G C →
        G.IsPartial (G.mult (roundCover J R P S RB BT D (false, G, C))) ∧
        G.oddCount (G.mult (roundCover J R P S RB BT D (false, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (roundCover J R P S RB BT D (false, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - C.pent / 54) := by
  intro K G C hK hRd
  refine ⟨fun hW ↦ ?_, fun hY ↦ ?_⟩
  · have hcase : CaseOK true G C := by simpa [CaseOK] using hW
    have hC := hcase.coverOK
    have := roundCover_case hJ hRB hR hD hRd hcase (hBT.2 K G C hK hRd hC) (hP K G C hK hRd hC)
      (hS true K G C hK hRd hcase)
    simpa [saving] using this
  · have hcase : CaseOK false G C := by simpa [CaseOK] using hY
    have hC := hcase.coverOK
    have := roundCover_case hJ hRB hR hD hRd hcase (hBT.2 K G C hK hRd hC) (hP K G C hK hRd hC)
      (hS false K G C hK hRd hcase)
    simpa [saving] using this

end Main

end GraphicTSP.Mass
