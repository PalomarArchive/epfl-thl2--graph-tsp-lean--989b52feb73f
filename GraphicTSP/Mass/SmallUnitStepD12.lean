module

public import GraphicTSP.Mass.SmallUnitReq2
public import GraphicTSP.Mass.PendantUnit

/-!
# Lemma 8.17 at a unit with one or two repeated visits

The step `SuStepKLow` (`Mass/SmallUnitReq2.lean`) at a unit `x` of a small subtree without
exceptional units with `1 ≤ d ≤ 2`, for the pendant candidates `P = PendU.pCands J X`. Such a
unit is nonexceptional with a repeated visit, so the walk case holds and `x` is marked: the
requirement is `eff ≤ 4 L(W_x)/3 − 1/9`. The charge `F` of the groups is at most the kids' budget,
`4/3 (L(W_x) − k)`, and at most `4/3 (L(W_x) − k) − 1/9` when some kid's piece is marked
(equation (8.2), `sd12_kidB_marked`). The candidates used:

* a walk of length `k ≥ 7`: the split candidate (`splitCands`, value at most `4k/3 − 7/3 + F`)
  unless the walk is the doubled pendant edge (`split_or_pendant'`); then the pendant candidates
  of `pCands`: all groups fixed (case (a)), a group linked at the pendant vertex and elsewhere
  (case (b)), and otherwise, when some kid's piece is marked, the pendant split walk (value
  `4k/3 − 2 + F`);
* a walk of length `k ≤ 6` (so `n_v ≤ 5`): tree credit when `d = 2` and some kid's piece is
  marked; the split candidate on the Hamiltonian square beside a doubled edge (`d = 2`, lengths
  `2, 4`); the split candidate on two triangles (lengths `3, 3`, value `4k/3 − 2 + F`) when some
  kid's piece is marked (`sd12_small` classifies the cycle decompositions).

The configurations left (`SuD12Gap`, the hypothesis of `suStep_d12`) are the small
configurations of §8.5 at `n_v ≤ 5` (`SdSmallGap`: a triangle with a doubled pendant
edge, the doubled pendant edge on a square, the doubled tree and two triangles, the last two only
without a marked kid) and case (c) of the doubled pendant edge without a marked kid (`SdPendGap`:
`PendU.RestOK` covers case (c) only at units of the rest of the tree).

Main results: **`suStep_d12`**; `suStepKLow_of_d12` (`SuStepKLow` from the step at `d = 0` and
the gap); `suD12Gap_of` (the gap from the small configurations and candidates `X` meeting the
requirement of the rest of the tree in case (c)).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets

/-! ### The configurations left open -/

section Gap

/-- No kid of the child blocks of `x` has a marked piece. -/
def SdKidsFree (walk : Bool) (T : BTree) (C : Cover) (x : ℕ) : Prop :=
  ∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false

/-- The lengths of the constituents of the cycle decomposition of the walk of `x` (`decomp`, as
used by `splitD`). -/
def sdLens (G : MGraph) (C : Cover) (x : ℕ) : List ℕ :=
  (decomp (unitAt C x).pos.length (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).map
    fun c ↦ c.1.length

/-- **The small configurations of §8.5** that the candidates do not reach (all with
`n_v ≤ 5`), by the lengths of the constituents of the cycle decomposition: a triangle with a
doubled pendant edge (`2, 3`); the doubled pendant edge on a square (`2, 4` with one repeated
visit; with two the square passes through all actual vertices and the split walk suffices); the
doubled tree (`2, 2, 2`); two triangles (`3, 3`) when no kid's piece is marked. With two
repeated visits no kid's piece is marked (otherwise tree credit suffices). -/
def SdSmallGap (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (x : ℕ) : Prop :=
  ((unitAt C x).d = 2 → SdKidsFree walk T C x) ∧
    ((sdLens G C x).Perm [2, 3] ∨ ((sdLens G C x).Perm [2, 4] ∧ (unitAt C x).d = 1) ∨
      (sdLens G C x).Perm [2, 2, 2] ∨ ((sdLens G C x).Perm [3, 3] ∧ SdKidsFree walk T C x))

/-- **Case (c) of the doubled pendant edge without a marked kid**: a walk of length at least
seven whose canonical pair is the doubled pendant edge, some variable group and none linked at
the pendant vertex and elsewhere, and no kid's piece marked. -/
def SdPendGap (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (x : ℕ) (gs : List Group) :
    Prop :=
  7 ≤ (unitAt C x).k ∧ SdKidsFree walk T C x ∧
    PendantOK (hostOf G C) (unitAt C x).pos
      (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).1
      (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).2 ∧
    (∃ g ∈ gs, g.var = true) ∧
    Pend.mixedB (Pend.zOf (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).1
      (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).2) gs = false

/-- **The configurations left open at units with one or two repeated visits** (the hypothesis of
`suStep_d12`): at a unit `x` of a small subtree without exceptional units with `1 ≤ d ≤ 2`, for
groups meeting the groups contract with charge at most the kids' budget, in a configuration of
`SdSmallGap` or `SdPendGap`, some candidate of the menu meets the requirement of the piece. -/
def SuD12Gap (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
    (X : MGraph → Cover → BTree → ℕ → List Group → List Res) (walk : Bool) (G : MGraph)
    (C : Cover) (T : BTree) : Prop :=
  ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
    ∀ x ∈ desc T w, 1 ≤ (unitAt C x).d → (unitAt C x).d ≤ 2 → ∀ gs, UIn G C T x gs →
      (gs.map Group.charge).sum ≤ suKidB walk T C x →
      (SdSmallGap walk G C T x ∨ SdPendGap walk G C T x gs) →
      ∃ r ∈ suMenu J R (PendU.pCands J X) G C T x gs,
        ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r

end Gap

/-! ### The kids' budget -/

section Budget

variable {walk : Bool} {T : BTree} {C : Cover} {n : ℕ}

/-- A sum of differences is the difference of the sums. -/
theorem sd12_sum_map_sub {α : Type} (l : List α) (f g : α → ℚ) :
    (l.map fun a ↦ f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The kids' budget is at most `4/3 (L(W_x) − k)`. -/
theorem sd12_kidB_le (hT : TreeOK T n) (x : ℕ) :
    suKidB walk T C x ≤ 4 / 3 * (subL T C x - (unitAt C x).k) := by
  have hS : subL T C x = (unitAt C x).k + ((childBlocks T x).map fun b ↦
      (b.kids.map fun y ↦ subL T C y).sum).sum := subSum_eq hT _ x
  rw [hS, add_sub_cancel_left, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun b _ ↦ ?_
  rw [← List.sum_map_mul_left]
  exact List.sum_le_sum fun y _ ↦ by split_ifs <;> linarith

/-- **Equation (8.2)**: when some kid's piece is marked, the kids' budget is at most
`4/3 (L(W_x) − k) − 1/9`. -/
theorem sd12_kidB_marked (hT : TreeOK T n) {x : ℕ} (h : ¬ SdKidsFree walk T C x) :
    suKidB walk T C x ≤ 4 / 3 * (subL T C x - (unitAt C x).k) - 1 / 9 := by
  unfold SdKidsFree at h
  push Not at h
  obtain ⟨b₀, hb₀, y₀, hy₀, hm⟩ := h
  have hm : subMarked T C walk y₀ = true := by simpa using hm
  set m : ℕ → ℚ := fun y ↦ if subMarked T C walk y then 1 / 9 else 0 with hmdef
  have hm0 : ∀ y, 0 ≤ m y := fun y ↦ by simp only [hmdef]; split_ifs <;> norm_num
  have hS : subL T C x = (unitAt C x).k + ((childBlocks T x).map fun b ↦
      (b.kids.map fun y ↦ subL T C y).sum).sum := subSum_eq hT _ x
  have e : suKidB walk T C x = 4 / 3 * (subL T C x - (unitAt C x).k) -
      ((childBlocks T x).map fun b ↦ (b.kids.map m).sum).sum := by
    rw [hS, add_sub_cancel_left, ← List.sum_map_mul_left, ← sd12_sum_map_sub]
    unfold suKidB
    refine congrArg List.sum (List.map_congr_left fun b _ ↦ ?_)
    rw [← List.sum_map_mul_left, ← sd12_sum_map_sub]
  have h1 : (1 / 9 : ℚ) ≤ (b₀.kids.map m).sum := by
    have := List.single_le_sum (l := b₀.kids.map m)
      (fun z hz ↦ by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact hm0 y) (m y₀)
      (List.mem_map_of_mem hy₀)
    simpa [hmdef, hm] using this
  have h2 : (b₀.kids.map m).sum ≤ ((childBlocks T x).map fun b ↦ (b.kids.map m).sum).sum :=
    List.single_le_sum (fun z hz ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
        exact List.sum_nonneg fun q hq ↦ by
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq
          exact hm0 y) _
      (List.mem_map_of_mem (f := fun b ↦ (b.kids.map m).sum) hb₀)
  rw [e]
  linarith

end Budget

/-! ### Short walks with a repeated visit -/

section Short

variable {Gx : MGraph}

/-- **The cycle decompositions of a walk of length five or six with a repeated visit**: the
lengths of the constituents are `2, 3`, or `2, 4` (with two repeated visits the square passes
through all actual vertices and the split walk is it alone, of value `4k/3 − 4`), or `2, 2, 2`,
or `3, 3` (the split walk is the decomposition, of value `4k/3 − 2`). -/
theorem sd12_small {p e : List ℕ} (hW : WalkOK Gx p e) (h5 : 5 ≤ p.length) (hk : p.length ≤ 6)
    (hd : p.dedup.length < p.length) :
    ((decomp p.length p e).map fun c ↦ c.1.length).Perm [2, 3] ∨
    (((decomp p.length p e).map fun c ↦ c.1.length).Perm [2, 4] ∧
      (p.dedup.length + 2 = p.length → SWOK Gx p.dedup (splitD p e) ∧
        ((splitD p e).map swVal).sum ≤ 4 / 3 * (p.length : ℚ) - 7 / 3)) ∨
    ((decomp p.length p e).map fun c ↦ c.1.length).Perm [2, 2, 2] ∨
    (((decomp p.length p e).map fun c ↦ c.1.length).Perm [3, 3] ∧
      SWOK Gx p.dedup (splitD p e) ∧
      ((splitD p e).map swVal).sum ≤ 4 / 3 * (p.length : ℚ) - 2) := by
  obtain ⟨hf, hnd⟩ := decomp_facts p.length p e hW
  have hnd := hnd le_rfl
  have hpn : ¬ p.Nodup := fun hn ↦ by
    rw [List.Nodup.dedup hn] at hd
    omega
  have h2 := two_le_length_decomp (n := p.length) (e := e) (by omega) hpn
  have hsw := swok_decomp hW p.length
  have hsplit : splitD p e = if 7 ≤ ((decomp p.length p e).map swMin).sum then
      decomp p.length p e else (decomp p.length p e).filter fun c ↦ decide (3 ≤ c.1.length) :=
    rfl
  rw [hsplit]
  generalize decomp p.length p e = D at hf hnd h2 hsw ⊢
  have htwo : ∀ c ∈ D, 2 ≤ c.1.length := fun c hc ↦ (hf.walk c hc).two
  have hsum := hf.sum
  rcases D with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, _ | ⟨c₄, rest⟩⟩⟩⟩
  · simp at h2
  · simp at h2
  · have l₁ := htwo c₁ (by simp)
    have l₂ := htwo c₂ (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum ⊢
    have hm : ¬ 7 ≤ swMin c₁ + swMin c₂ := by unfold swMin; omega
    simp only [hm, ↓reduceIte]
    have hm₁ : c₁ ∈ [c₁, c₂] := by simp
    have hm₂ : c₂ ∈ [c₁, c₂] := by simp
    obtain h | h | h | h | h : (c₁.1.length = 2 ∧ c₂.1.length = 3) ∨
        (c₁.1.length = 3 ∧ c₂.1.length = 2) ∨ (c₁.1.length = 2 ∧ c₂.1.length = 4) ∨
        (c₁.1.length = 4 ∧ c₂.1.length = 2) ∨ (c₁.1.length = 3 ∧ c₂.1.length = 3) := by omega
    · left
      rw [h.1, h.2]
    · left
      rw [h.1, h.2]
      exact List.Perm.swap 2 3 []
    · -- the doubled edge `c₁` beside the square `c₂`
      refine Or.inr (Or.inl ⟨by rw [h.1, h.2], fun hd2 ↦ ?_⟩)
      have hf' : List.filter (fun c ↦ decide (3 ≤ c.1.length)) [c₁, c₂] = [c₂] := by
        simp [h.1, h.2]
      rw [hf']
      refine ⟨swok_single (hf.walk c₂ hm₂) (List.nodup_dedup p)
        (fun v hv ↦ List.mem_dedup.2 (hf.sub c₂ hm₂ v hv)) fun v hv ↦ ?_, ?_⟩
      · by_contra hvc
        have := length_le_dedup (List.nodup_cons.2 ⟨hvc, hnd c₂ hm₂⟩) fun u hu ↦ by
          rcases List.mem_cons.1 hu with rfl | hu
          · exact List.mem_dedup.1 hv
          · exact hf.sub c₂ hm₂ u hu
        simp only [List.length_cons] at this
        omega
      · rw [← hsum]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, swVal,
          h.1, h.2]
        norm_num
    · -- the square `c₁` beside the doubled edge `c₂`
      refine Or.inr (Or.inl ⟨by rw [h.1, h.2]; exact List.Perm.swap 2 4 [], fun hd2 ↦ ?_⟩)
      have hf' : List.filter (fun c ↦ decide (3 ≤ c.1.length)) [c₁, c₂] = [c₁] := by
        simp [h.1, h.2]
      rw [hf']
      refine ⟨swok_single (hf.walk c₁ hm₁) (List.nodup_dedup p)
        (fun v hv ↦ List.mem_dedup.2 (hf.sub c₁ hm₁ v hv)) fun v hv ↦ ?_, ?_⟩
      · by_contra hvc
        have := length_le_dedup (List.nodup_cons.2 ⟨hvc, hnd c₁ hm₁⟩) fun u hu ↦ by
          rcases List.mem_cons.1 hu with rfl | hu
          · exact List.mem_dedup.1 hv
          · exact hf.sub c₁ hm₁ u hu
        simp only [List.length_cons] at this
        omega
      · rw [← hsum]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, swVal,
          h.1, h.2]
        norm_num
    · -- two triangles
      refine Or.inr (Or.inr (Or.inr ⟨by rw [h.1, h.2], ?_⟩))
      have hf' : List.filter (fun c ↦ decide (3 ≤ c.1.length)) [c₁, c₂] = [c₁, c₂] := by
        simp [h.1, h.2]
      rw [hf']
      refine ⟨hsw, ?_⟩
      rw [← hsum]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, swVal,
        h.1, h.2]
      norm_num
  · have l₁ := htwo c₁ (by simp)
    have l₂ := htwo c₂ (by simp)
    have l₃ := htwo c₃ (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    refine Or.inr (Or.inr (Or.inl ?_))
    simp only [List.map_cons, List.map_nil, show c₁.1.length = 2 by omega,
      show c₂.1.length = 2 by omega, show c₃.1.length = 2 by omega]
    exact List.Perm.refl _
  · have l₁ := htwo c₁ (by simp)
    have l₂ := htwo c₂ (by simp)
    have l₃ := htwo c₃ (by simp)
    have l₄ := htwo c₄ (by simp)
    simp only [List.map_cons, List.sum_cons] at hsum
    omega

end Short

/-! ### The candidates -/

section Cands

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {G : MGraph} {C : Cover}
  {T : BTree} {x : ℕ} {gs : List Group}

theorem sd12_mem_tc : normRes (tcRes J G C T x gs) ∈ suMenu J R P G C T x gs :=
  List.mem_cons_self

theorem sd12_mem_split {r : Res} (h : r ∈ splitCands J G C T x gs) :
    r ∈ suMenu J R P G C T x gs :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h)))

theorem sd12_mem_P {r : Res} (h : r ∈ P G C T x gs) : r ∈ suMenu J R P G C T x gs :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ h)))

variable (hJ : IsMinJoinAlg J) (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C)
  (hx : x < C.units.length) (hin : UIn G C T x gs)
include hJ hG hC hT hx hin

/-- **Tree credit**: effective budget at most `4k/3 − 2(d+1)/3 + F + 2`. -/
theorem sd12_tc :
    (normRes (tcRes J G C T x gs)).eff ≤
      4 / 3 * (unitAt C x).k - 2 / 3 * ((unitAt C x).d + 1) + (gs.map Group.charge).sum + 2 := by
  have h := combOK_tc hG hC hT hx hin
  have hv := value_tcNet_le (T := T) (gs := gs) hC hx
  have hvl : (tcRes J G C T x gs).net.value ≤ 4 / 3 * (unitAt C x).k -
      2 / 3 * ((unitAt C x).d + 1) + (gs.map Group.charge).sum := by
    change (combine _ gs).value ≤ _
    rw [h.value_combine]
    linarith
  have hcl : ((tcRes J G C T x gs).closed.sum : ℚ) ≤ (tcRes J G C T x gs).net.value :=
    closed_closedRes_le hJ h.wf_combine h.sound_combine
      (h.isBridgeless_combine (bridgeless_tcNet hC hx)) (h.cExt_combine cExt_tcNet)
  have hb := beta_le_value_add_two (r := tcRes J G C T x gs) rfl hcl
  calc (normRes (tcRes J G C T x gs)).eff ≤ (tcRes J G C T x gs).eff := eff_normRes_le _
    _ = (tcRes J G C T x gs).beta := eff_of_A rfl
    _ ≤ _ := by linarith

/-- **The split candidate**: when the split walk passes the test, it is offered, with effective
budget at most its value plus `F + 2`. -/
theorem sd12_split
    (hs : SWOK (hostOf G C) (unitAt C x).V
      (splitD (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x)))) :
    ∃ r ∈ splitCands J G C T x gs, r.eff ≤
      ((splitD (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).map swVal).sum +
        (gs.map Group.charge).sum + 2 := by
  have hB := (swokB_iff (wf_hostOf hG hC)).2 hs
  have hmem : normRes (closedRes J (hostOf G C) (combine (swUnitNet G C T x gs) gs)) ∈
      splitCands J G C T x gs := by
    simp [splitCands, hB]
  have h := combOK_base hG hC hT hx hin (su_baseOK hG hC hT hx hin hs)
  refine ⟨_, hmem, ?_⟩
  have hb := beta_closedRes_le hJ h.wf_combine h.sound_combine
    (h.isBridgeless_combine (su_bridgeless hs)) (h.cExt_combine su_cExt)
  have hv : (swUnitNet G C T x gs).value =
      ((splitD (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).map swVal).sum :=
    value_swNet (vs := (unitAt C x).V) (t := 2 * x) fun c hc ↦ (hs.cyc c hc).k_pos
  rw [h.value_combine, hv] at hb
  calc _ ≤ _ := eff_normRes_le _
    _ = _ := eff_of_A rfl
    _ ≤ _ := hb

end Cands

/-- **The pendant split walk**: effective budget at most `4k/3 + F`. -/
theorem sd12_pend_unitRes {J : JoinQuery → Option (List Bool)} {Gx : MGraph} {gs : List Group}
    {inc : List Inc} {t : ℕ} (hJ : IsMinJoinAlg J) {U : UnitW} (hk : 7 ≤ U.k)
    {c cc : List ℕ × List ℕ} (hP : PendantOK Gx U.pos c cc) (h : Pend.UnitOK Gx U.V gs inc t) :
    (Pend.unitRes J Gx U.V (pendantD c cc) gs inc t).eff ≤
      4 / 3 * U.k + (gs.map Group.charge).sum := by
  have hD : SWOK Gx U.V (pendantD c cc) := swok_pendant hP
  have hk' : 6 ≤ U.pos.length := by unfold UnitW.k at hk; omega
  have hv := Pend.value_unitRes (J := J) h hD
  rw [Pend.sum_swVal_pendant hP hk'] at hv
  have hcl := Pend.closed_unitRes_le hJ h hD
  rw [Pend.sum_swVal_pendant hP hk'] at hcl
  rw [eff_of_A rfl, beta_of_A rfl]
  change max _ _ ≤ 4 / 3 * (U.pos.length : ℚ) + _
  exact max_le (by linarith) (by linarith)

/-! ### The requirement at a unit with a repeated visit -/

section Req

variable {walk : Bool} {G : MGraph} {C : Cover} {T : BTree}

/-- **The unit facts**: below a small root without exceptional units, a unit with a repeated
visit is nonexceptional, the walk case holds, and the piece of the unit is marked. -/
theorem sd12_facts (hcase : CaseOK walk G C) (hT : T.OK G C) {w : ℕ}
    (hw : w < C.units.length) (he : subHasExc T C w = false) {x : ℕ} (hx : x ∈ desc T w)
    (hd1 : 1 ≤ (unitAt C x).d) :
    (unitAt C x).exc = false ∧ walk = true ∧ subMarked T C walk x = true := by
  have hTk := treeOK_of_OK hT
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
    omega
  subst hwalk
  refine ⟨hex, rfl, ?_⟩
  unfold subMarked
  rw [List.any_eq_true]
  refine ⟨x, TreeOK.mem_desc_self x, ?_⟩
  simp only [marked, hex, Bool.not_false, ↓reduceIte, Bool.true_and, decide_eq_true_eq]
  omega

/-- **The requirement from an effective budget**: at a unit with a repeated visit below a small
root without exceptional units, with charge at most the kids' budget, a result of effective
budget at most `4k/3 + F − 1/9`, or at most `4k/3 + F` when some kid's piece is marked, meets the
small-piece requirement. -/
theorem sd12_req (hcase : CaseOK walk G C) (hT : T.OK G C) {w : ℕ}
    (hw : w < C.units.length) (he : subHasExc T C w = false) {x : ℕ} (hx : x ∈ desc T w)
    (hd1 : 1 ≤ (unitAt C x).d) {gs : List Group}
    (hF : (gs.map Group.charge).sum ≤ suKidB walk T C x) {r : Res}
    (h : r.eff ≤ 4 / 3 * (unitAt C x).k + (gs.map Group.charge).sum - 1 / 9 ∨
      (¬ SdKidsFree walk T C x ∧ r.eff ≤ 4 / 3 * (unitAt C x).k + (gs.map Group.charge).sum)) :
    ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  have hTk := treeOK_of_OK hT
  obtain ⟨-, hwalk, hmk⟩ := sd12_facts hcase hT hw he hx hd1
  subst hwalk
  have hK := sd12_kidB_le (walk := true) (C := C) hTk x
  rw [hmk]
  refine reqSmall_of_eff ?_ (Or.inl rfl)
  simp only [↓reduceIte]
  rcases h with h | ⟨hm, h⟩
  · linarith
  · linarith [sd12_kidB_marked (walk := true) (C := C) hTk hm]

/-- At a unit with a repeated visit below a small root without exceptional units, the
requirement of the rest of the tree implies the small-piece requirement. -/
theorem sd12_reqSmall_of_reqTop (hcase : CaseOK walk G C) (hT : T.OK G C) {w : ℕ}
    (hw : w < C.units.length) (he : subHasExc T C w = false) {x : ℕ} (hx : x ∈ desc T w)
    (hd1 : 1 ≤ (unitAt C x).d) {gs : List Group}
    (hF : (gs.map Group.charge).sum ≤ suKidB walk T C x) {r : Res}
    (h : ReqTop (unitAt C x) (gs.map Group.charge).sum r) :
    ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  obtain ⟨hex, -, -⟩ := sd12_facts hcase hT hw he hx hd1
  have hd1q : (1 : ℚ) ≤ (unitAt C x).d := by exact_mod_cast hd1
  have := (reqTop_nonexc hex).1 h
  exact sd12_req hcase hT hw he hx hd1 hF (Or.inl (by linarith))

end Req

/-! ### The step -/

section Step

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {X : MGraph → Cover → BTree → ℕ → List Group → List Res} {walk : Bool} {G : MGraph}
  {C : Cover} {T : BTree}

/-- **Lemma 8.17 at units with one or two repeated visits** (the step `SuStepKLow` at
`1 ≤ d ≤ 2`, pendant candidates `PendU.pCands J X`), given the configurations left open
(`SuD12Gap`): at a unit `x` of a small subtree without exceptional units, for groups meeting the
groups contract with charge at most the kids' budget, some candidate of the menu meets the
requirement of the piece of `x`. -/
theorem suStep_d12 (hJ : IsMinJoinAlg J) (hG : G.WF) (hcase : CaseOK walk G C)
    (hT : T.OK G C) (hgap : SuD12Gap J R X walk G C T) :
    ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, 1 ≤ (unitAt C x).d → (unitAt C x).d ≤ 2 → ∀ gs, UIn G C T x gs →
        (gs.map Group.charge).sum ≤ suKidB walk T C x →
        (walk = false → (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
          ∀ g ∈ gs, g.var = false) →
        ∃ r ∈ suMenu J R (PendU.pCands J X) G C T x gs,
          ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r := by
  intro w hw hs he x hx hd1 hd2 gs hin hF _
  have hC := hcase.coverOK
  have hxn := (treeOK_of_OK hT).lt_of_mem_desc hw x hx
  have hreq := fun r ↦ sd12_req (r := r) hcase hT hw he hx hd1 hF
  have hreqTop := fun r ↦ sd12_reqSmall_of_reqTop (r := r) hcase hT hw he hx hd1 hF
  obtain ⟨hex, hwalk, -⟩ := sd12_facts hcase hT hw he hx hd1
  subst hwalk
  have hn4 : 4 ≤ (unitAt C x).nv := (unitFacts_unitAt hcase hxn).nonexc_walk hex rfl
  have hkp : (unitAt C x).k = (unitAt C x).pos.length := rfl
  have hnp : (unitAt C x).nv = (unitAt C x).pos.dedup.length := rfl
  have hdk : (unitAt C x).d = (unitAt C x).k - (unitAt C x).nv := rfl
  have hnk : (unitAt C x).nv ≤ (unitAt C x).k := UnitFacts.nv_le_k _
  have hkq : ((unitAt C x).k : ℚ) = ((unitAt C x).pos.length : ℚ) := rfl
  have hW := walkOK_unit hG hC hxn hex
  have hd' : (unitAt C x).pos.dedup.length < (unitAt C x).pos.length := by omega
  by_cases hk7 : 7 ≤ (unitAt C x).k
  · rcases split_or_pendant' hW (by omega) hd' with ⟨hsw, hv⟩ | hP
    · obtain ⟨r, hr, hre⟩ := sd12_split hJ hG hC hT hxn hin hsw
      exact ⟨r, sd12_mem_split hr, hreq r (Or.inl (by linarith))⟩
    · -- the doubled pendant edge
      have hd1' : (unitAt C x).d = 1 := by have := hP.d1; omega
      have hU := PendU.unitOK_of_uin hG hC hT hxn hin
      have hmemP : ∀ r ∈ Pend.pendCands J (hostOf G C) (unitAt C x).V (unitAt C x).pos
          (uEdges (hostOf G C) (unitAt C x)) gs (incOf (hostOf G C) (pieceC G C T x)) (2 * x),
          r ∈ suMenu J R (PendU.pCands J X) G C T x gs := by
        intro r hr
        refine sd12_mem_P ?_
        have hguard : (PendU.walkB (hostOf G C) (unitAt C x).pos
            (uEdges (hostOf G C) (unitAt C x)) && decide (7 ≤ (unitAt C x).pos.length) &&
            decide ((unitAt C x).V.length < (unitAt C x).pos.length)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, PendU.walkB_iff]
          exact ⟨⟨hW, by omega⟩, hd'⟩
        have hp : PendU.pendOKB (hostOf G C) (unitAt C x).pos (unitAt C x).V
            (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).1
            (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).2 = true :=
          (PendU.pendOKB_iff rfl).2 hP
        change r ∈ PendU.pCore J (hostOf G C) (unitAt C x).V (unitAt C x).pos
          (uEdges (hostOf G C) (unitAt C x)) gs (incOf (hostOf G C) (pieceC G C T x)) (2 * x) ++
            X G C T x gs
        unfold PendU.pCore
        simp only [hguard, hp, ↓reduceIte]
        exact List.mem_append_left _ hr
      by_cases hfix : ∀ g ∈ gs, g.var = false
      · exact ⟨_, hmemP _ (Pend.mem_pendCands.2 (Or.inl rfl)),
          hreqTop _ (Pend.reqTop_unitRes_fixed hJ hex hd1' hk7 hP hU hfix)⟩
      · have hvar : ∃ g ∈ gs, g.var = true := by
          push Not at hfix
          obtain ⟨g, hg, hv⟩ := hfix
          exact ⟨g, hg, by simpa using hv⟩
        cases hm : Pend.mixedB
            (Pend.zOf (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).1
              (pendPair (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))).2) gs
        · by_cases hfree : SdKidsFree true T C x
          · exact hgap w hw hs he x hx hd1 hd2 gs hin hF (Or.inr ⟨hk7, hfree, hP, hvar, hm⟩)
          · exact ⟨_, hmemP _ (Pend.mem_pendCands.2 (Or.inl rfl)),
              hreq _ (Or.inr ⟨hfree, sd12_pend_unitRes hJ hk7 hP hU⟩)⟩
        · exact ⟨_, hmemP _ (Pend.mem_pendCands.2 (Or.inr ⟨hm, rfl⟩)),
            hreqTop _ (Pend.reqTop_bRes hJ hex hd1' hk7 hP hU hm)⟩
  · have hk6 : (unitAt C x).pos.length ≤ 6 := by omega
    have h5 : 5 ≤ (unitAt C x).pos.length := by omega
    by_cases htc : (unitAt C x).d = 2 ∧ ¬ SdKidsFree true T C x
    · -- tree credit
      have h := sd12_tc hJ hG hC hT hxn hin
      rw [htc.1] at h
      push_cast at h
      exact ⟨_, sd12_mem_tc, hreq _ (Or.inr ⟨htc.2, by linarith⟩)⟩
    · have hfree2 : (unitAt C x).d = 2 → SdKidsFree true T C x := fun h2 ↦ by
        by_contra hc
        exact htc ⟨h2, hc⟩
      have gap : SdSmallGap true G C T x → ∃ r ∈ suMenu J R (PendU.pCands J X) G C T x gs,
          ReqSmall true (4 / 3 * subL T C x) (subMarked T C true x) r := fun hg ↦
        hgap w hw hs he x hx hd1 hd2 gs hin hF (Or.inl hg)
      rcases sd12_small hW h5 hk6 hd' with h | ⟨h, hham⟩ | h | ⟨h, hsw, hv⟩
      · exact gap ⟨hfree2, Or.inl h⟩
      · by_cases h2 : (unitAt C x).d = 2
        · -- the Hamiltonian square beside a doubled edge
          obtain ⟨hsw, hv⟩ := hham (by omega)
          obtain ⟨r, hr, hre⟩ := sd12_split hJ hG hC hT hxn hin hsw
          exact ⟨r, sd12_mem_split hr, hreq r (Or.inl (by linarith))⟩
        · exact gap ⟨hfree2, Or.inr (Or.inl ⟨h, by omega⟩)⟩
      · exact gap ⟨hfree2, Or.inr (Or.inr (Or.inl h))⟩
      · by_cases hfree : SdKidsFree true T C x
        · exact gap ⟨hfree2, Or.inr (Or.inr (Or.inr ⟨h, hfree⟩))⟩
        · -- two triangles with a marked kid
          obtain ⟨r, hr, hre⟩ := sd12_split hJ hG hC hT hxn hin hsw
          exact ⟨r, sd12_mem_split hr, hreq r (Or.inr ⟨hfree, by linarith⟩)⟩

/-- **The step at units with at most two repeated visits** (`SuStepKLow`) for the pendant
candidates `PendU.pCands J X`, from the step at simple cycles (`d = 0`) and the configurations
left open at one or two repeated visits. -/
theorem suStepKLow_of_d12 (hJ : IsMinJoinAlg J) (hG : G.WF) (hcase : CaseOK walk G C)
    (hT : T.OK G C) (hgap : SuD12Gap J R X walk G C T)
    (h0 : ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, (unitAt C x).d = 0 → ∀ gs, UIn G C T x gs →
        (gs.map Group.charge).sum ≤ suKidB walk T C x →
        (walk = false → (∀ b ∈ childBlocks T x, ∀ y ∈ b.kids, subMarked T C walk y = false) →
          ∀ g ∈ gs, g.var = false) →
        ∃ r ∈ suMenu J R (PendU.pCands J X) G C T x gs,
          ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r) :
    SuStepKLow J R (PendU.pCands J X) walk G C T := by
  intro w hw hs he x hx hd gs hin hF hfix
  rcases Nat.eq_zero_or_pos (unitAt C x).d with h | h
  · exact h0 w hw hs he x hx h gs hin hF hfix
  · exact suStep_d12 hJ hG hcase hT hgap w hw hs he x hx h (by omega) gs hin hF hfix

end Step

/-! ### Discharging the pendant configurations by `X` -/

section Rest

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {X : MGraph → Cover → BTree → ℕ → List Group → List Res} {walk : Bool} {G : MGraph}
  {C : Cover} {T : BTree}

/-- **The gap from the small configurations and candidates `X` for case (c)**: `SuD12Gap` holds
when the small configurations are met by the menu and, in case (c) of the doubled pendant edge
without a marked kid, some candidate of `X` meets the requirement of the rest of the tree (what
`PendU.RestOK` asks at units of the rest of the tree). -/
theorem suD12Gap_of (hcase : CaseOK walk G C) (hT : T.OK G C)
    (hsmall : ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, 1 ≤ (unitAt C x).d → (unitAt C x).d ≤ 2 → ∀ gs, UIn G C T x gs →
        (gs.map Group.charge).sum ≤ suKidB walk T C x → SdSmallGap walk G C T x →
        ∃ r ∈ suMenu J R (PendU.pCands J X) G C T x gs,
          ReqSmall walk (4 / 3 * subL T C x) (subMarked T C walk x) r)
    (hX : ∀ w < C.units.length, sroot T C w = true → subHasExc T C w = false →
      ∀ x ∈ desc T w, ∀ gs, UIn G C T x gs → SdPendGap walk G C T x gs →
        ∃ r ∈ X G C T x gs, ReqTop (unitAt C x) (gs.map Group.charge).sum r) :
    SuD12Gap J R X walk G C T := by
  intro w hw hs he x hx hd1 hd2 gs hin hF hg
  rcases hg with hg | hg
  · exact hsmall w hw hs he x hx hd1 hd2 gs hin hF hg
  · obtain ⟨r, hr, hq⟩ := hX w hw hs he x hx gs hin hg
    exact ⟨r, sd12_mem_P (List.mem_append_right _ hr),
      sd12_reqSmall_of_reqTop hcase hT hw he hx hd1 hF hq⟩

end Rest

end GraphicTSP.Mass
