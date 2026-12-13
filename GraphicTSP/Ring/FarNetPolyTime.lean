module

public import GraphicTSP.Ring.FarNet
public import GraphicTSP.Ring.AlgPolyCands1

/-!
# The ring algorithm in polynomial time: the far-row network

Polynomial-time certificates for the far-row network of `Ring/FarNet.lean`
(`Ring.farAlg_polytime`) and the size bound of its result (`Ring.farAlg_size`).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

namespace Ring

namespace Far

variable {α : Type} {input : α ↪ List Bool}

theorem sig_polytime : ComputableInPolyTime (fun p : RingIn × ℕ ↦ sig p.1 p.2)
    (encPair encRingIn encUnary) encUnaryList := by
  unfold sig
  polytime

@[fun_prop] theorem sig' {f : α → RingIn} {g : α → ℕ} (hf : ComputableInPolyTime f input encRingIn)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ sig (f a) (g a)) input encUnaryList :=
  sig_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem cc_polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ cc p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encBool := by
  unfold cc
  polytime

@[fun_prop] theorem cc' {f g h : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ cc (f a) (g a) (h a)) input encBool :=
  cc_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem litF_polytime :
    ComputableInPolyTime (fun p : (RingIn × ℕ × ℕ) × ℕ × Bool ↦
      litF p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    (encPair (encPair encRingIn (encPair encUnary encUnary)) (encPair encUnary encBool))
    encClause := by
  unfold litF
  polytime

theorem thrF_polytime :
    ComputableInPolyTime (fun p : (RingIn × ℕ × ℕ) × (List ℕ × Bool) × ℕ × Bool ↦
      thrF p.1.1 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
    (encPair (encPair encRingIn (encPair encUnary encUnary))
      (encPair (encPair encUnaryList encBool) (encPair encUnary encBool))) encClause := by
  unfold thrF
  polytime

@[fun_prop] theorem thrF' {r : α → RingIn} {lo hi : α → ℕ} {idx : α → List ℕ} {v : α → Bool}
    {t : α → ℕ} {b : α → Bool} (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hidx : ComputableInPolyTime idx input encUnaryList)
    (hv : ComputableInPolyTime v input encBool) (ht : ComputableInPolyTime t input encUnary)
    (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun a ↦ thrF (r a) (lo a) (hi a) (idx a) (v a) (t a) (b a)) input
      encClause :=
  thrF_polytime.comp (g := fun a ↦ ((r a, lo a, hi a), (idx a, v a), t a, b a))
    ((hr.prod (hlo.prod hhi)).prod ((hidx.prod hv).prod (ht.prod hb)))

@[fun_prop] theorem litF' {r : α → RingIn} {lo hi i : α → ℕ} {v : α → Bool}
    (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hi' : ComputableInPolyTime i input encUnary) (hv : ComputableInPolyTime v input encBool) :
    ComputableInPolyTime (fun a ↦ litF (r a) (lo a) (hi a) (i a) (v a)) input encClause :=
  litF_polytime.comp (g := fun a ↦ ((r a, lo a, hi a), i a, v a))
    ((hr.prod (hlo.prod hhi)).prod (hi'.prod hv))

theorem arcJ_eq_far (lo hi : ℕ) : Ring.arcJ lo hi = CP.arcB lo hi := by
  funext p
  simp [Ring.arcJ, CP.arcB]

/-- The encoding of the arguments `ri, lo, hi, d`. -/
abbrev encRLHD : (RingIn × ℕ × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair encRingIn (encPair encUnary encUnary)) encUnary

theorem guards_polytime : ComputableInPolyTime (fun p : ((RingIn × ℕ × ℕ) × ℕ) × Bool ↦
      guards p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
    (encPair encRLHD encBool)
    (encList (encPair (encList encClause) (encPair encBool encBool))) := by
  unfold guards shC miC moC evC arcI outI RingIn.k
  simp only [arcJ_eq_far]
  polytime

@[fun_prop] theorem guards' {r : α → RingIn} {lo hi d : α → ℕ} {s : α → Bool}
    (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hs : ComputableInPolyTime s input encBool) :
    ComputableInPolyTime (fun a ↦ guards (r a) (lo a) (hi a) (d a) (s a)) input
      (encList (encPair (encList encClause) (encPair encBool encBool))) :=
  guards_polytime.comp (g := fun a ↦ (((r a, lo a, hi a), d a), s a))
    (((hr.prod (hlo.prod hhi)).prod hd).prod hs)

theorem firstC_polytime : ComputableInPolyTime (fun p : (RingIn × ℕ × ℕ) × Bool × ℕ × Bool ↦
      firstC p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2)
    (encPair (encPair encRingIn (encPair encUnary encUnary)) (encPair encBool
      (encPair encUnary encBool))) encClause := by
  unfold firstC befI RingIn.k
  simp only [arcJ_eq_far]
  polytime

@[fun_prop] theorem firstC' {r : α → RingIn} {lo hi l : α → ℕ} {κ v : α → Bool}
    (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hκ : ComputableInPolyTime κ input encBool) (hl : ComputableInPolyTime l input encUnary)
    (hv : ComputableInPolyTime v input encBool) :
    ComputableInPolyTime (fun a ↦ firstC (r a) (lo a) (hi a) (κ a) (l a) (v a)) input
      encClause :=
  firstC_polytime.comp (g := fun a ↦ ((r a, lo a, hi a), κ a, l a, v a))
    ((hr.prod (hlo.prod hhi)).prod (hκ.prod (hl.prod hv)))

/-- The rows of a circle edge. -/
abbrev encRows : List (List Clause × ℤ) ↪ List Bool :=
  encList (encPair (encList encClause) encIntBin)

/-- The two rows of a guard at a circle edge. -/
def rowsG (ri : RingIn) (lo hi l : ℕ) (s : Bool) (g : List Clause × Bool × Bool) :
    List (List Clause × ℤ) :=
  [(g.1 ++ [litF ri lo hi l (if g.2.1 then s else !s)], 1),
    (g.1 ++ [litF ri lo hi l (if g.2.1 then s else !s),
      firstC ri lo hi g.2.2 l (if g.2.1 then s else !s)], -2)]

/-- A guard. -/
abbrev encGuard : List Clause × Bool × Bool ↪ List Bool :=
  encPair (encList encClause) (encPair encBool encBool)

theorem rowsG_polytime : ComputableInPolyTime (fun p : ((RingIn × ℕ × ℕ) × ℕ × Bool) ×
      (List Clause × Bool × Bool) ↦ rowsG p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair (encPair encRingIn (encPair encUnary encUnary)) (encPair encUnary encBool))
      encGuard) encRows := by
  unfold rowsG
  polytime

@[fun_prop] theorem rowsG' {r : α → RingIn} {lo hi l : α → ℕ} {s : α → Bool}
    {g : α → List Clause × Bool × Bool} (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hl : ComputableInPolyTime l input encUnary) (hs : ComputableInPolyTime s input encBool)
    (hg : ComputableInPolyTime g input encGuard) :
    ComputableInPolyTime (fun a ↦ rowsG (r a) (lo a) (hi a) (l a) (s a) (g a)) input encRows :=
  rowsG_polytime.comp (g := fun a ↦ (((r a, lo a, hi a), l a, s a), g a))
    (((hr.prod (hlo.prod hhi)).prod (hl.prod hs)).prod hg)

theorem rowsAt_eq (ri : RingIn) (lo hi d l : ℕ) : rowsAt ri lo hi d l =
    ([], 1) :: [true, false].flatMap fun s ↦
      (guards ri lo hi d s).flatMap fun g ↦ rowsG ri lo hi l s g := rfl

theorem rowsAt_polytime : ComputableInPolyTime (fun p : ((RingIn × ℕ × ℕ) × ℕ) × ℕ ↦
      rowsAt p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) (encPair encRLHD encUnary) encRows := by
  simp only [rowsAt_eq]
  polytime

@[fun_prop] theorem rowsAt' {r : α → RingIn} {lo hi d l : α → ℕ}
    (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hd : ComputableInPolyTime d input encUnary) (hl : ComputableInPolyTime l input encUnary) :
    ComputableInPolyTime (fun a ↦ rowsAt (r a) (lo a) (hi a) (d a) (l a)) input encRows :=
  rowsAt_polytime.comp (g := fun a ↦ (((r a, lo a, hi a), d a), l a))
    (((hr.prod (hlo.prod hhi)).prod hd).prod hl)

theorem circRules_polytime : ComputableInPolyTime (fun p : (RingIn × ℕ × ℕ) × ℕ ↦
      circRules p.1.1 p.1.2.1 p.1.2.2 p.2) encRLHD (encList encRule) := by
  unfold circRules RingIn.ce RingIn.k
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem circRules' {r : α → RingIn} {lo hi d : α → ℕ}
    (hr : ComputableInPolyTime r input encRingIn)
    (hlo : ComputableInPolyTime lo input encUnary) (hhi : ComputableInPolyTime hi input encUnary)
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun a ↦ circRules (r a) (lo a) (hi a) (d a)) input (encList encRule) :=
  circRules_polytime.comp (g := fun a ↦ ((r a, lo a, hi a), d a))
    ((hr.prod (hlo.prod hhi)).prod hd)

theorem net_eq (ri : RingIn) (cf : Cfg) : net ri cf =
    { H := ⟨[Nat.pair (getDN ri.cyc 0) 0, Nat.pair (getDN ri.cyc 0) 1],
        [(Nat.pair (getDN ri.cyc 0) 0, Nat.pair (getDN ri.cyc 0) 1)]⟩
      aux := [freshName ri.tag 0]
      inc := ri.inc
      att := ri.inc.map fun j ↦ if j.port == (ri.inc.headD ⟨0, 0, 0⟩).port
        then Nat.pair (getDN ri.cyc 0) 1 else Nat.pair (getDN ri.cyc 0) 0
      ext := ri.inc.map fun j ↦ extName j.edge
      c0 := (CP.twoN ri.cyc.length cf : ℚ) - 2
      cAux := [-1]
      cExt := List.replicate ri.inc.length 0
      rules := Rule.const (Mass.fixDelta cf.fixd ++ Mass.fixDelta (cf.bins.headD Bin.dflt).m1) ::
        circRules ri (min (cf.bins.headD Bin.dflt).x (cf.bins.headD Bin.dflt).y)
          (max (cf.bins.headD Bin.dflt).x (cf.bins.headD Bin.dflt).y)
          (min (max (cf.bins.headD Bin.dflt).x (cf.bins.headD Bin.dflt).y -
              min (cf.bins.headD Bin.dflt).x (cf.bins.headD Bin.dflt).y)
            (ri.cyc.length - (max (cf.bins.headD Bin.dflt).x (cf.bins.headD Bin.dflt).y -
              min (cf.bins.headD Bin.dflt).x (cf.bins.headD Bin.dflt).y))) } := by
  rw [net, ← CP.twoC_eq_cp]
  simp only [side, List.map_map, va, vb, p0, RingIn.pos, getD_eq_getDN, CP.deltaOf_eq]
  rfl

theorem net_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ net p.1 p.2)
    (encPair encRingIn encCfg) encNet := by
  simp only [net_eq]
  have := unary_pair
  polytime

@[fun_prop] theorem net' {r : α → RingIn} {c : α → Cfg}
    (hr : ComputableInPolyTime r input encRingIn) (hc : ComputableInPolyTime c input encCfg) :
    ComputableInPolyTime (fun a ↦ net (r a) (c a)) input encNet :=
  net_polytime.comp (g := fun a ↦ (r a, c a)) (hr.prod hc)

theorem res_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ res p.1 p.2)
    (encPair encRingIn encCfg) encRes := by
  unfold res side p0
  polytime

@[fun_prop] theorem res' {r : α → RingIn} {c : α → Cfg}
    (hr : ComputableInPolyTime r input encRingIn) (hc : ComputableInPolyTime c input encCfg) :
    ComputableInPolyTime (fun a ↦ res (r a) (c a)) input encRes :=
  res_polytime.comp (g := fun a ↦ (r a, c a)) (hr.prod hc)

end Far

/-- **The far-row constructor is computable in polynomial time.** -/
theorem farAlg_polytime :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ farAlg p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) (encList encRes) := by
  unfold farAlg
  polytime

namespace Far

/-! ### Size -/

/-- The configuration without the parts the far row does not read. -/
def cfgR (cf : Cfg) : Cfg := ⟨[], cf.fixd, cf.bins.map fun b ↦ { b with U := [] }, []⟩

theorem farAlg_reduce (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    farAlg Gx ri cf = farAlg Gx { ri with gs := [] } (cfgR cf) := by
  rcases cf with ⟨fixU, fixd, bins, vars⟩
  cases bins <;> rfl

theorem length_encSol_le_far {l : List ℕ} (h : ∀ m ∈ l, m ≤ 2) :
    (encSol l).length ≤ 5 * l.length := by
  rw [encSol, encUnaryList_eq, Net.length_encList_eq]
  have := List.sum_le_length_nsmul (l.map fun a ↦ 2 * (encUnary a).length + 1) 5 (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := h a ha
    simp only [encUnary_apply, List.length_replicate]
    omega)
  simp at this ⊢
  omega

theorem edges_le_far (Gx : MGraph) : Gx.edges.length ≤ (encMGraph Gx).length := by
  have := length_le_length_encList encDart Gx.edges
  rw [encMGraph_apply, length_encPair]
  simp only at this ⊢
  omega

theorem cyc_le_far (ri : RingIn) : ri.cyc.length ≤ (encRingIn ri).length := by
  have := length_le_length_encList encUnary ri.cyc
  simp only [encRingIn_apply, encUnaryList_eq, length_encPair] at this ⊢
  omega

theorem length_encCfg_cfgR_le {n k : ℕ} {cf : Cfg} (hs : cfgShape n k cf)
    (hb : cf.bins.length ≤ 1) : (encCfg (cfgR cf)).length ≤ 100 * (n + k + 1) := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hf := length_encSol_le_far h2
  have u0 : (encUnaryList ([] : List ℕ)).length = 0 := by simp [encUnaryList_eq]
  have u1 : (encList encGroup ([] : List Group)).length = 0 := by simp
  have hbins : (encList encBin (cf.bins.map fun b ↦ { b with U := [] })).length ≤
      40 * (n + k + 1) := by
    rcases hc : cf.bins with _ | ⟨b, _ | ⟨b', bs⟩⟩
    · simp
    · obtain ⟨e0, e1, m0, m1, hx, hy⟩ := h3 b (by simp [hc])
      have g0 := length_encSol_le_far m0
      have g1 := length_encSol_le_far m1
      rw [e0] at g0
      rw [e1] at g1
      simp only [List.map_cons, List.map_nil, Net.length_encList_eq, List.sum_cons,
        List.sum_nil, encBin_apply, length_encPair, encUnary_apply, List.length_replicate, u0]
      omega
    · rw [hc] at hb
      simp at hb
  rw [h1] at hf
  simp only [cfgR, encCfg_apply, length_encPair, u0, u1]
  omega

end Far

/-- **The far-row result is of polynomial size** in the skeleton of the input. -/
theorem farAlg_size : ∃ c d : ℕ, ∀ (Gx : MGraph) (ri : RingIn) (cf : Cfg),
    cfgShape Gx.edges.length ri.k cf → cf.bins.length ≤ 1 → ∀ r ∈ farAlg Gx ri cf,
      (encList encRes [r]).length + 16 * r.net.attW ≤ c * (ringSkel (Gx, ri) + 2) ^ d := by
  obtain ⟨c, d, h⟩ := farAlg_polytime.polyBounded_length.exists_le
  refine ⟨17 * c * 200 ^ d, d, fun Gx ri cf hs hb r hr ↦ ?_⟩
  have hr' : r = Far.res ri cf := List.mem_singleton.1 hr
  have hL : (encList encRes [r]).length = (encList encRes (farAlg Gx ri cf)).length := by
    rw [farAlg, hr']
  have hA : r.net.attW ≤ (encList encRes [r]).length := by
    have e1 := Net.length_encNet r.net
    have e2 : (encRes r).length = 2 * (encPieceTy r.ty).length + 2 * (encNet r.net).length +
        2 * (encSol r.closed).length + 2 * (encBoolList r.side).length +
        (encList (encPair encUnary encUnary) r.compat).length + 4 := by
      simp only [encRes_apply, length_encPair]; ring
    rw [Net.length_encList_eq]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold Net.attW
    omega
  have h1 := h ((Gx, { ri with gs := [] }), Far.cfgR cf)
  simp only at h1
  rw [← Far.farAlg_reduce, ← hL] at h1
  have hk : ri.k = ({ ri with gs := [] } : RingIn).cyc.length := rfl
  have h2 := Far.length_encCfg_cfgR_le hs hb
  have h3 := Far.edges_le_far Gx
  have h4 := Far.cyc_le_far { ri with gs := [] }
  have h5 : (encPair (encPair encMGraph encRingIn) encCfg
      ((Gx, { ri with gs := [] }), Far.cfgR cf)).length + 1 ≤ 200 * (ringSkel (Gx, ri) + 2) := by
    simp only [length_encPair, ringSkel]
    omega
  have h6 := Nat.pow_le_pow_left h5 d
  rw [mul_pow] at h6
  calc (encList encRes [r]).length + 16 * r.net.attW ≤ 17 * (encList encRes [r]).length := by
        omega
    _ ≤ 17 * (c * (200 ^ d * (ringSkel (Gx, ri) + 2) ^ d)) := by
        have := Nat.mul_le_mul_left c h6
        omega
    _ = 17 * c * 200 ^ d * (ringSkel (Gx, ri) + 2) ^ d := by ring

end Ring

end GraphicTSP
