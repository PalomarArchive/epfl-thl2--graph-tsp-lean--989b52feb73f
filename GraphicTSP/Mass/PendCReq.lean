module

public import GraphicTSP.Mass.PendCOut

/-!
# The doubled pendant edge, case (c): the requirement (Lemma 8.9(ii))

The doubled pendant edge `xz`, case (c) (some group variable, none linked at `z`
and elsewhere), at a top nonroot unit with one repeated visit (`k ≥ 7`, so the long cycle has
`j = k − 2 ≥ 5` vertices). With the ring outcome at `B' = 4j/3 + F'` (`F' ≤ F_R`) and the outside
multiset of size `c_Z ≤ F − F_R`:

* a closed candidate of size at most `B' − 2`, or `B' − C = 5/3`: the mixture of the translated
  network and the translated closed solution has `β ≤ B' + c_Z + 7/3`;
* `B' − C = 4/3` (then `j ≥ 6`, the row facts allowing a split only on a square): with two ports
  of the ring input, its (S) or (P) candidate translated has `eff ≤ B' + c_Z + 2`; otherwise all
  ports are `x` and `z` and the split result has `β ≤ C + c_Z + 10/3 = B' + c_Z + 2`.

In all cases `eff ≤ 4k/3 + F − 1/9` (`7/3 ≤ 8/3 − 1/9`).

* `Ctx.req`: the requirement for the unit-level candidates;
* `restOK`: **`RestOK`** for `X J R` (a subcase with two opposite square sites would need
  `k = 6`, which is excluded at top units).
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets Pend PendU

/-! ### The budgets of the translated results -/

theorem value_trNet (N : Net) (z : ℕ) (inc : List Inc) (zl : List ℕ) (exz : ℕ) :
    (trNet N z inc zl exz).value = N.value + zl.sum + 2 := by
  simp only [Net.value, trNet]
  ring

theorem sum_closed_trRes {n z exz : ℕ} {inc : List Inc} {zl : List ℕ} {r : Res}
    (h1 : r.closed.length = n) (h2 : zl.length = n) (h3 : exz < n) :
    ((trRes n z exz inc zl r).closed.sum : ℚ) = r.closed.sum + zl.sum + 2 := by
  change ((addN n r.closed (addN n zl (twoAt n exz))).sum : ℚ) = _
  rw [sum_addN h1 (length_addN _ _ _), sum_addN h2 (length_twoAt _ _), sum_twoAt h3]
  push_cast
  ring

theorem eff_trRes_of_ne {n z exz : ℕ} {inc : List Inc} {zl : List ℕ} {r : Res}
    (hty : r.ty ≠ .A) : (trRes n z exz inc zl r).eff = r.eff + zl.sum + 2 := by
  obtain ⟨ty, N, cl, side, compat⟩ := r
  cases ty
  · exact absurd rfl hty
  · simp only [Res.eff, Res.beta, trRes, trNet]
    norm_num
    ring
  · simp only [Res.eff, Res.beta, trRes, trNet]
    norm_num
    ring

theorem eff_spRes (n z x exz t : ℕ) (inc : List Inc) (zl : List ℕ) (r : Res) :
    (spRes n z x exz t inc zl r).eff = (addN n r.closed zl).sum + 2 + 4 / 3 := by
  simp [Res.eff, Res.beta, spRes, spNet]

theorem eff_le_beta (r : Res) : r.eff ≤ r.beta := by
  unfold Res.eff
  split_ifs <;> linarith

/-- The charges split over the ring groups, the groups linked at `z` and the fixed groups. -/
theorem sum_split3 (z : ℕ) (f : Group → ℚ) (gs : List Group) :
    (gs.map f).sum = ((gs.filter (ringG z)).map f).sum + ((gs.filter (zG z)).map f).sum +
      ((gs.filter fun g ↦ !g.var).map f).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rcases hv : g.var <;> rcases ha : g.net.inc.any (fun j ↦ j.far == z) <;>
      simp [ringG, zG, hv, ha, ih] <;> ring

/-! ### Ports -/

theorem eq_of_dedup_length_le_one {l : List ℕ} (h : l.dedup.length ≤ 1) {a b : ℕ} (ha : a ∈ l)
    (hb : b ∈ l) : a = b := by
  by_contra hab
  have hsub : [a, b] ⊆ l.dedup := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simpa
  have := (List.subperm_of_subset (by simp [hab]) hsub).length_le
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem exists_ne_of_two_le {l : List ℕ} (h : 2 ≤ l.dedup.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  by_contra hno
  push Not at hno
  cases l with
  | nil => simp at h
  | cons a l =>
    have hsub : (a :: l).dedup ⊆ [a] := fun y hy ↦ by
      rw [List.mem_dedup] at hy
      simp [hno y hy a List.mem_cons_self]
    have := (List.subperm_of_subset (List.nodup_dedup _) hsub).length_le
    simp only [List.length_cons, List.length_nil] at this
    omega

/-- When the ring input has fewer than two ports but the piece has two, **all ports are `x` and
`z`**, and both occur. -/
theorem spB_of_ports {x z : ℕ} {inc : List Inc} (h2 : 2 ≤ (inc.map Inc.port).dedup.length)
    (h1 : ¬ 2 ≤ ((inc.map (incX x z)).map Inc.port).dedup.length) : spB x z inc = true := by
  have hall : ∀ j ∈ inc, ∀ j' ∈ inc, swp x z j.port = swp x z j'.port := fun j hj j' hj' ↦ by
    rw [← port_incX, ← port_incX]
    exact eq_of_dedup_length_le_one (by omega)
      (List.mem_map_of_mem (List.mem_map_of_mem hj)) (List.mem_map_of_mem (List.mem_map_of_mem hj'))
  obtain ⟨a, ha, b, hb, hab⟩ := exists_ne_of_two_le h2
  obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.1 ha
  obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.1 hb
  have h12 := hall j₁ hj₁ j₂ hj₂
  have hx : swp x z j₁.port = x := by
    unfold swp at h12 ⊢
    split_ifs at h12 ⊢ with c1 c2 c2 <;> first | rfl | omega
  have hxz : (j₁.port = x ∧ j₂.port = z) ∨ (j₁.port = z ∧ j₂.port = x) := by
    unfold swp at h12 hx
    split_ifs at h12 hx with c1 c2 c2 <;> omega
  simp only [spB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  refine ⟨⟨fun j hj ↦ ?_, ?_⟩, ?_⟩
  · have := (hall j hj j₁ hj₁).trans hx
    unfold swp at this
    split_ifs at this with c
    · exact Or.inr c
    · exact Or.inl this
  · rcases hxz with ⟨h, -⟩ | ⟨-, h⟩
    · exact ⟨j₁, hj₁, h⟩
    · exact ⟨j₂, hj₂, h⟩
  · rcases hxz with ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨j₂, hj₂, h⟩
    · exact ⟨j₁, hj₁, h⟩

/-! ### The requirement -/

namespace Ctx

variable {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ} (h : Ctx Gx V p gs inc t c C) {J : JoinQuery → Option (List Bool)}
  (hJ : IsMinJoinAlg J) {R : MGraph × RingIn → List Res} (hR : IsRingAlg R)
include h hJ hR

/-- **The requirement of case (c)** for the unit-level candidates, when the piece has two
ports. -/
theorem req (hports : 2 ≤ (inc.map Inc.port).dedup.length) :
    ∃ r ∈ mixMenu (xCands J R Gx V c C gs inc t),
      r.eff ≤ 4 / 3 * (p.length : ℚ) + (gs.map Group.charge).sum - 1 / 9 := by
  have hT := h.trOK hJ
  obtain ⟨hcand, hout, -, -⟩ := h.ring_facts hR
  set z := Pend.zOf c C with hz
  set x := xOf c C with hx
  set exz := c.2.getD 0 0 with hexz
  set zl := zL J Gx z gs t with hzl
  set Gx' := auxHost Gx (V ++ gs.flatMap Group.U) (zsOf z gs) x z with hGx'
  set ri := ringInC C x z gs inc t with hri
  set rs := R (Gx', ri) with hrs
  have hxc : xCands J R Gx V c C gs inc t = rs.map (trRes Gx.edges.length z exz inc zl) ++
      if spB x z inc then (rs.filter fun r ↦ decide (r.ty = .A)).map
        (spRes Gx.edges.length z x exz t inc zl) else [] := rfl
  have hmem : ∀ r ∈ rs, trRes Gx.edges.length z exz inc zl r ∈ xCands J R Gx V c C gs inc t :=
    fun r hr ↦ by
      rw [hxc]
      exact List.mem_append_left _ (List.mem_map_of_mem hr)
  have hlen : ∀ r ∈ rs, r.ty = .A → r.closed.length = Gx.edges.length := fun r hr hA ↦ by
    obtain ⟨-, -, -, -, hty⟩ := (hcand r hr).1
    rw [hA] at hty
    exact hty.2.1.trans hT.len
  -- the charges
  have hcZ : (zl.sum : ℚ) ≤ ((gs.filter (zG z)).map Group.charge).sum +
      ((gs.filter fun g ↦ !g.var).map Group.charge).sum := by
    rw [hzl, h.sum_zL hJ]
    have hfix : ((gs.filter fun g ↦ !g.var).map Group.charge).sum =
        ((gs.filter fun g ↦ !g.var).map fun g ↦ (g.fix.sum : ℚ)).sum :=
      congrArg List.sum (List.map_congr_left fun g hg ↦ by
        have := (List.mem_filter.1 hg).2
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at this
        simp [Group.charge, this])
    rw [hfix]
    linarith [h.zRes_le hJ]
  have hF := sum_split3 z Group.charge gs
  have hk : (p.length : ℚ) = C.1.length + 2 := by
    have := h.pend.lenC
    rw [← this]
    push_cast
    ring
  obtain ⟨F', hF', ⟨r₁, hr₁, hA₁, hv₁⟩, hcase⟩ := hout
  change F' ≤ ((gs.filter (ringG z)).map Group.charge).sum at hF'
  change r₁.net.value ≤ 4 / 3 * (C.1.length : ℚ) + F' - 4 / 3 at hv₁
  have hn := hT.zl_len
  have hex := hT.exz_lt
  -- the common target
  suffices hs : ∃ r ∈ mixMenu (xCands J R Gx V c C gs inc t),
      r.eff ≤ 4 / 3 * (C.1.length : ℚ) + F' + zl.sum + 7 / 3 by
    obtain ⟨r, hr, hq⟩ := hs
    exact ⟨r, hr, by rw [hk]; linarith⟩
  -- the mixture of the translated network and a translated closed solution
  have hmix : ∀ r₂ ∈ rs, r₂.ty = .A → (r₂.closed.sum : ℚ) ≤ 4 / 3 * (C.1.length : ℚ) + F' - 5 / 3 →
      ∃ r ∈ mixMenu (xCands J R Gx V c C gs inc t),
        r.eff ≤ 4 / 3 * (C.1.length : ℚ) + F' + zl.sum + 7 / 3 := by
    intro r₂ hr₂ hA₂ hc₂
    refine ⟨mixA (trRes Gx.edges.length z exz inc zl r₁) (trRes Gx.edges.length z exz inc zl r₂),
      mixA_mem (hmem r₁ hr₁) (hmem r₂ hr₂) hA₁ hA₂, ?_⟩
    rw [eff_of_A (r := mixA (trRes Gx.edges.length z exz inc zl r₁)
      (trRes Gx.edges.length z exz inc zl r₂)) hA₁,
      beta_mixA (r₁ := trRes Gx.edges.length z exz inc zl r₁) hA₁,
      sum_closed_trRes (hlen r₂ hr₂ hA₂) hn hex]
    change max ((trNet r₁.net z inc zl exz).value + 4 / 3) _ ≤ _
    rw [value_trNet]
    exact max_le (by linarith) (by linarith)
  rcases hcase with ⟨r₂, hr₂, hA₂, hc₂⟩ | ⟨Cc, hBC, ⟨r₂, hr₂, hA₂, hc₂⟩, hSP, hRow⟩
  · exact hmix r₂ hr₂ hA₂ (by change _ ≤ 4 / 3 * (C.1.length : ℚ) + F' - 2 at hc₂; linarith)
  change 4 / 3 * (C.1.length : ℚ) + F' - Cc = 4 / 3 ∨
    4 / 3 * (C.1.length : ℚ) + F' - Cc = 5 / 3 at hBC
  rcases hBC with h43 | h53
  swap
  · exact hmix r₂ hr₂ hA₂ (by linarith)
  have hj5 : 5 ≤ C.1.length := by
    have := h.pend.lenC
    have := h.k7
    omega
  have hj6 : 6 ≤ ri.k := by
    change 6 ≤ C.1.length
    by_contra hj
    have := (hRow (by change C.1.length ≤ 5; omega)).1
    change 4 / 3 * (C.1.length : ℚ) + F' - Cc = 4 / 3 → C.1.length = 4 at this
    have := this h43
    omega
  by_cases hp2 : 2 ≤ ri.ports.length
  · obtain ⟨r₃, hr₃, hty₃, hb₃⟩ := hSP hj6 hp2
    change r₃.beta ≤ 4 / 3 * (C.1.length : ℚ) + F' at hb₃
    refine ⟨trRes Gx.edges.length z exz inc zl r₃, List.mem_append_left _ (hmem r₃ hr₃), ?_⟩
    rw [eff_trRes_of_ne hty₃]
    linarith [eff_le_beta r₃]
  · have hsp : spB x z inc = true := spB_of_ports hports hp2
    refine ⟨spRes Gx.edges.length z x exz t inc zl r₂, List.mem_append_left _ ?_, ?_⟩
    · rw [hxc]
      simp only [hsp, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hr₂, by simp [hA₂]⟩))
    · rw [eff_spRes, sum_addN (hlen r₂ hr₂ hA₂) hn, Nat.cast_add]
      linarith

end Ctx

/-! ### `RestOK` -/

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}

/-- **The requirement of case (c)** (Lemma 8.9(ii)) at any nonroot unit with `k ≥ 7` whose
canonical pair is the doubled pendant edge (so `d = 1`), not only at top units (the small-subtree
candidates use it inside small subtrees). -/
theorem restReq_gen (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) {G : MGraph} {C : Cover}
    {T : BTree} (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) {w : ℕ}
    (hw : w < C.units.length) (hwr : w ≠ T.root) (he : (unitAt C w).exc = false)
    (hk7 : 7 ≤ (unitAt C w).k) {gs : List Group}
    (hin : UIn G C T w gs)
    (hP : PendantOK (hostOf G C) (unitAt C w).pos
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2)
    (hmix : Pend.mixedB (Pend.zOf (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).1
      (pendPair (unitAt C w).pos (uEdges (hostOf G C) (unitAt C w))).2) gs = false) :
    ∃ r ∈ X J R G C T w gs, ReqTop (unitAt C w) (gs.map Group.charge).sum r := by
  have hd1 : (unitAt C w).d = 1 := by
    have h1 := hP.d1
    have h2 : (unitAt C w).d = (unitAt C w).pos.length - (unitAt C w).pos.dedup.length := rfl
    have h3 : 7 ≤ (unitAt C w).pos.length := hk7
    omega
  have hdk : (unitAt C w).pos.length - (unitAt C w).V.length = 1 := hd1
  have hk : 7 ≤ (unitAt C w).pos.length := hk7
  have hdl : (unitAt C w).V.length < (unitAt C w).pos.length := by omega
  have hW := walkOK_unit hG hC hw he
  have hguard : xGuard (hostOf G C) (unitAt C w).V (unitAt C w).pos
      (uEdges (hostOf G C) (unitAt C w)) gs = true := by
    simp only [xGuard, Bool.and_eq_true, decide_eq_true_eq, walkB_iff, Bool.not_eq_true']
    exact ⟨⟨⟨⟨hW, hk⟩, hdl⟩, (pendOKB_iff rfl).2 hP⟩, hmix⟩
  have hctx := ctx_of_guard hG hC hT hw hin hguard
  have hports : 2 ≤ ((incOf (hostOf G C) (pieceC G C T w)).map Inc.port).dedup.length :=
    two_le_ports (gs := gs) hG hC hT hw hwr (by unfold UnitW.nv; omega)
  obtain ⟨r, hr, hq⟩ := hctx.req hJ hR hports
  refine ⟨normRes r, ?_, reqTop_normRes ((reqTop_nonexc he).2 ?_)⟩
  · unfold X xCore
    simp only [hguard, ↓reduceIte]
    exact List.mem_map_of_mem hr
  · rw [hd1]
    change r.eff ≤ 4 / 3 * ((unitAt C w).pos.length : ℚ) + (gs.map Group.charge).sum -
      ((1 : ℕ) : ℚ) / 9
    push_cast
    exact hq

/-- **The candidates `X` of case (c) meet the contract `RestOK`** on reduced graphs, for any
block tree algorithm (a top nonroot unit has `n_v ≥ 6`, so `k ≥ 7`). -/
theorem restOK (hJ : IsMinJoinAlg J) (hR : IsRingAlg R) {BT : MGraph × Cover → BTree}
    (hBT : IsBlockTreeAlg BT) (K : ℕ) (G : MGraph) (C : Cover) (hK : 30 ≤ K)
    (hRd : ReducedProps K G) (hC : CoverOK G C) : RestOK (X J R) G C (BT (G, C)) := by
  have hG := hRd.simpleConn.1.1
  have hT := hBT.2 K G C hK hRd hC
  refine ⟨fun w hw gs hin ↦ uout_X hJ hR hG hC hT hw hin,
    fun w hw hwr htop he hd1 gs hin hP _ hmix ↦ ?_⟩
  have hn : 5 < (unitAt C w).V.length := nv_of_top htop hwr
  have hdk : (unitAt C w).pos.length - (unitAt C w).V.length = 1 := hd1
  exact restReq_gen hJ hR hG hC hT hw hwr he (by change 7 ≤ (unitAt C w).pos.length; omega)
    hin hP hmix

end GraphicTSP.Mass.PendC
