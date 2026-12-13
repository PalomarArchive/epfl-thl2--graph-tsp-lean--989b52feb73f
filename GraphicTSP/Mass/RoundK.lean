module

public import GraphicTSP.Mass.SizeDefs

/-!
# Theorem 7.1 for the clamped rounding

`roundCoverK` (`Mass/SizeDefs.lean`) rounds with the clamped unit results `unitResK`: the result
of `unitResP` on the normalized groups `gs.map normG` when it fits the size budget, `res0`
otherwise. On the inputs of the contract the clamp never triggers (hypothesis `hsz`: a size bound
of `unitResP` on groups whose fixed multisets have multiplicities at most `2`), so the clamped
unit result is `unitRes` on the normalized groups, and the normalized groups meet the groups
contract `UIn` with smaller charges. This file proves:

* facts on `normG`: `valid_normG`, `uIn_normG`, `fix_le_two_normG`, `sum_charge_normG_le`,
  `grpMu_map_normG_le`; and `reqTop_mono` (the requirement is monotone in the child charges);
* `unitResK_eq_unitRes`: on a tree, below the budget, `unitResK = unitRes ∘ map normG`;
* **`roundCoverK_ok`**: Theorem 7.1 for `roundCoverK`, from the hypotheses of
  `roundCoverP_ok` and `hsz`;
* **`spec_ofK`**: `MassSpec` from these and the certificate of `roundCoverK`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM

/-! ### The normalized groups -/

section NormG

theorem normG_of_fixed {g : Group} (h : g.var = false) :
    normG g = { g with fix := normSol g.fix } := by
  simp [normG, h]

theorem valid_normG {g : Group} {Gx : MGraph} {V : List ℕ} (h : g.Valid Gx V) :
    (normG g).Valid Gx V := by
  cases hv : g.var
  · rw [normG_of_fixed hv]
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [hv, Bool.false_eq_true, ↓reduceIte] at h5
    obtain ⟨hl, hin, hcon, hex, hev⟩ := h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    simp only [hv, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by rw [length_normSol, hl], fun e he ↦ hin e (by rwa [mult_normSol, normM_pos] at he),
      connOn_normSol.2 hcon, ?_, fun v hv' ↦ even_degOf_normSol.2 (hev v hv')⟩
    obtain ⟨e, he, hV⟩ := hex
    exact ⟨e, by rwa [mult_normSol, normM_pos], hV⟩
  · rwa [normG_of_var hv]

theorem filter_var_map_normG (gs : List Group) :
    (gs.map normG).filter (·.var) = gs.filter (·.var) := by
  rw [List.filter_map]
  have e : ((fun g : Group ↦ g.var) ∘ normG) = fun g ↦ g.var := funext var_normG
  rw [e]
  conv_rhs => rw [← List.map_id (gs.filter (·.var))]
  exact List.map_congr_left fun g hg ↦ normG_of_var (by simpa using (List.mem_filter.1 hg).2)

theorem uIn_normG {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}
    (h : UIn G C T w gs) : UIn G C T w (gs.map normG) := by
  have hvar : ∀ g ∈ gs.map normG, g.var = true → g ∈ gs := by
    intro g hg hv
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    rw [var_normG] at hv
    rwa [normG_of_var hv]
  have hU : (gs.map normG).flatMap Group.U = gs.flatMap Group.U := by
    simp only [List.flatMap_map, U_normG]
  refine ⟨fun g hg ↦ ?_, by rw [hU]; exact h.perm, fun g hg hv ↦ h.links g (hvar g hg hv) hv,
    by rw [filter_var_map_normG]; exact h.aux, by rw [filter_var_map_normG]; exact h.auxExt,
    fun g hg hv ↦ h.names g (hvar g hg hv) hv, fun g hg hv ↦ h.thirds g (hvar g hg hv) hv⟩
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact valid_normG (h.valid g0 hg0)

theorem fix_le_two_normG (gs : List Group) :
    ∀ g ∈ gs.map normG, g.var = false → ∀ m ∈ g.fix, m ≤ 2 := by
  intro g hg hv m hm
  obtain ⟨g0, -, rfl⟩ := List.mem_map.1 hg
  rw [var_normG] at hv
  rw [fix_normG_of_fixed hv] at hm
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm
  unfold normM
  split_ifs <;> omega

theorem charge_normG_le (g : Group) : (normG g).charge ≤ g.charge := by
  cases hv : g.var
  · rw [normG_of_fixed hv]
    simp only [Group.charge, hv, Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast sum_normSol_le g.fix
  · rw [normG_of_var hv]

theorem sum_charge_normG_le (gs : List Group) :
    ((gs.map normG).map Group.charge).sum ≤ (gs.map Group.charge).sum := by
  rw [List.map_map]
  exact List.sum_le_sum fun g _ ↦ charge_normG_le g

theorem kok_length_encSol_normSol_le (l : List ℕ) :
    (encSol (normSol l)).length ≤ (encSol l).length := by
  rw [encSol, PolyTime.encUnaryList_eq, length_encList, length_encList, normSol, List.map_map]
  exact List.sum_le_sum fun m _ ↦ by simp [normM_le m]

theorem length_encGroup_normG_le (g : Group) :
    (encGroup (normG g)).length ≤ (encGroup g).length := by
  cases hv : g.var
  · rw [normG_of_fixed hv]
    simp only [encGroup_apply, length_encPair]
    have := kok_length_encSol_normSol_le g.fix
    omega
  · rw [normG_of_var hv]

theorem grpMu_map_normG_le (gs : List Group) : grpMu (gs.map normG) ≤ grpMu gs := by
  unfold grpMu
  have hw : ((gs.map normG).map fun g ↦ g.net.attW) = gs.map fun g ↦ g.net.attW := by
    simp only [List.map_map, Function.comp_def, net_normG]
  have he : (encList encGroup (gs.map normG)).length ≤ (encList encGroup gs).length := by
    simp only [length_encList, List.map_map]
    refine List.sum_le_sum fun g _ ↦ ?_
    change 2 * (encGroup (normG g)).length + 1 ≤ 2 * (encGroup g).length + 1
    have := length_encGroup_normG_le g
    omega
  rw [hw]
  omega

/-- The requirement of a unit of the rest of the tree is monotone in the child charges. -/
theorem reqTop_mono {U : UnitW} {F F' : ℚ} {r : Res} (hF : F' ≤ F) (h : ReqTop U F' r) :
    ReqTop U F r := by
  unfold ReqTop at h ⊢
  split_ifs at h ⊢
  · exact ⟨h.1, by linarith [h.2]⟩
  · linarith

end NormG

/-! ### The clamp does not trigger -/

section Main

variable {J : JoinQuery → Option (List Bool)} {RB : MGraph × BlockIn → List Group}
  {R : MGraph × RingIn → List Res} {BT : MGraph × Cover → BTree}
  {Dr : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res} {K D : ℕ}

/-- Below the budget, on a tree, the clamped unit result is `unitRes` on the normalized groups. -/
theorem unitResK_eq_unitRes {walk : Bool} {G : MGraph} {C : Cover} {T : BTree} {w : ℕ}
    {gs : List Group} (hT : TreeOK T C.units.length)
    (hsz : resMu (unitResP J R P S walk G C T w (gs.map normG)) ≤
      grpMu (gs.map normG) + K * (skelU G C T w + 2) ^ D) :
    unitResK J R P S K D walk G C T w gs = unitRes J R P S walk G C T w (gs.map normG) := by
  have := grpMu_map_normG_le gs
  rw [unitResK_of_le J R P S (by omega), unitResP_eq hT]

/-- **Theorem 7.1 for `roundCoverK`** in one case, for a valid tree. -/
theorem roundCoverK_case (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hDr : IsDropArtAlg Dr) {walk : Bool} {K' : ℕ} {G : MGraph} {C : Cover}
    (hRd : ReducedProps K' G) (hcase : CaseOK walk G C) (hT : (BT (G, C)).OK G C)
    (hP : PendOK P G C (BT (G, C))) (hS : SmallOK S walk G C (BT (G, C)))
    (hsz : ∀ w < C.units.length, ∀ gs, UIn G C (BT (G, C)) w gs →
      (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      resMu (unitResP J R P S walk G C (BT (G, C)) w gs) ≤
        grpMu gs + K * (skelU G C (BT (G, C)) w + 2) ^ D) :
    G.IsPartial (G.mult (roundCoverK J R P S RB BT Dr K D (walk, G, C))) ∧
      G.oddCount (G.mult (roundCoverK J R P S RB BT Dr K D (walk, G, C))) ≤ 16 * C.h ∧
      (G.size (G.mult (roundCoverK J R P S RB BT Dr K D (walk, G, C))) : ℚ) ≤
        4 / 3 * C.L + 37 * C.h - saving walk G C := by
  have hC := hcase.coverOK
  have hG : G.WF := hRd.simpleConn.1.1
  have e : ∀ w < C.units.length, ∀ gs, UIn G C (BT (G, C)) w gs →
      unitResK J R P S K D walk G C (BT (G, C)) w gs =
        unitRes J R P S walk G C (BT (G, C)) w (gs.map normG) :=
    fun w hw gs hin ↦ unitResK_eq_unitRes (treeOK_of_OK hT)
      (hsz w hw _ (uIn_normG hin) (fix_le_two_normG gs))
  exact round_okN hJ hRB hDr hRd hcase hT (unitResK J R P S K D walk G C (BT (G, C)))
    (fun w hw _ gs hin ↦ by
      rw [e w hw gs hin]; exact uout_unitRes hJ hR hG hC hT hP hS hw (uIn_normG hin))
    (fun w hw hwr ht gs hin ↦ by
      rw [e w hw gs hin]
      exact reqTop_mono (sum_charge_normG_le gs)
        (reqTop_unitRes hJ hR hG hC hT hP hw hwr ht (uIn_normG hin)))
    (fun w hw hs gs hin ↦ by
      rw [e w hw gs hin]; exact reqSm_unitRes hS hw hs (uIn_normG hin))
    (subNv_le_30 hRd hC hT)

/-- **Theorem 7.1** for `roundCoverK`: the hypotheses of `roundCoverP_ok`,
and the size bound `hsz` of the unclamped unit results on the inputs of the contract (groups
meeting `UIn` whose fixed multisets have multiplicities at most `2`), so that the clamp never
triggers. -/
theorem roundCoverK_ok (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hBT : IsBlockTreeAlg BT) (hDr : IsDropArtAlg Dr)
    (hP : ∀ (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hS : ∀ (walk : Bool) (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G →
      CaseOK walk G C → SmallOK S walk G C (BT (G, C)))
    (hsz : ∀ (walk : Bool) (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G →
      CaseOK walk G C → ∀ w < C.units.length, ∀ gs, UIn G C (BT (G, C)) w gs →
      (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      resMu (unitResP J R P S walk G C (BT (G, C)) w gs) ≤
        grpMu gs + K * (skelU G C (BT (G, C)) w + 2) ^ D) :
    ∀ (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G →
      (WalkCaseOK G C →
        G.IsPartial (G.mult (roundCoverK J R P S RB BT Dr K D (true, G, C))) ∧
        G.oddCount (G.mult (roundCoverK J R P S RB BT Dr K D (true, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (roundCoverK J R P S RB BT Dr K D (true, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - ((C.L : ℚ) - G.card) / 270) ∧
      (CycleCaseOK G C →
        G.IsPartial (G.mult (roundCoverK J R P S RB BT Dr K D (false, G, C))) ∧
        G.oddCount (G.mult (roundCoverK J R P S RB BT Dr K D (false, G, C))) ≤ 16 * C.h ∧
        (G.size (G.mult (roundCoverK J R P S RB BT Dr K D (false, G, C))) : ℚ) ≤
          4 / 3 * C.L + 37 * C.h - C.pent / 54) := by
  intro K' G C hK hRd
  refine ⟨fun hW ↦ ?_, fun hY ↦ ?_⟩
  · have hcase : CaseOK true G C := by simpa [CaseOK] using hW
    have hC := hcase.coverOK
    have := roundCoverK_case hJ hRB hR hDr hRd hcase (hBT.2 K' G C hK hRd hC)
      (hP K' G C hK hRd hC) (hS true K' G C hK hRd hcase) (hsz true K' G C hK hRd hcase)
    simpa [saving] using this
  · have hcase : CaseOK false G C := by simpa [CaseOK] using hY
    have hC := hcase.coverOK
    have := roundCoverK_case hJ hRB hR hDr hRd hcase (hBT.2 K' G C hK hRd hC)
      (hP K' G C hK hRd hC) (hS false K' G C hK hRd hcase) (hsz false K' G C hK hRd hcase)
    simpa [saving] using this

/-- **The contract of `Mass` from its parts**, for the clamped rounding `roundCoverK`. -/
theorem spec_ofK (hJ : IsMinJoinAlg J) (hRB : IsRoundBlockAlg RB) (hR : IsRingAlg R)
    (hBT : IsBlockTreeAlg BT) (hDr : IsDropArtAlg Dr)
    (hP : ∀ (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G → CoverOK G C →
      PendOK P G C (BT (G, C)))
    (hS : ∀ (walk : Bool) (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G →
      CaseOK walk G C → SmallOK S walk G C (BT (G, C)))
    (hsz : ∀ (walk : Bool) (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G →
      CaseOK walk G C → ∀ w < C.units.length, ∀ gs, UIn G C (BT (G, C)) w gs →
      (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      resMu (unitResP J R P S walk G C (BT (G, C)) w gs) ≤
        grpMu gs + K * (skelU G C (BT (G, C)) w + 2) ^ D)
    (hpoly : ComputableInPolyTime (roundCoverK J R P S RB BT Dr K D)
      (encPair encBool (encPair encMGraph encCover)) encSol) :
    MassSpec :=
  ⟨_, hpoly, roundCoverK_ok hJ hRB hR hBT hDr hP hS hsz⟩

end Main

end GraphicTSP.Mass
