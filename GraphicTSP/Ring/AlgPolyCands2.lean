module

public import GraphicTSP.Ring.AlgPolyCands1

/-!
# The ring algorithm in polynomial time: the connector network of Lemma 6.11

Polynomial-time certificates for the connector network `conNet`, its degree constraints `conD`
and its minimum admissible selection, the first step of the candidate `c51` of Lemma 6.11.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Mass

namespace Ring

namespace CP

variable {α : Type} {input : α ↪ List Bool}

/-! ### The chosen segment -/

/-- The binary link `b` joins `u` and `v`. -/
def spansB (b : Bin) (u v : ℕ) : Bool := (b.x == u && b.y == v) || (b.x == v && b.y == u)

/-- The segment `j` of the used sites `us` is not spanned by a binary link of `bins`. -/
def segFree (bins : List Bin) (us : List ℕ) (j : ℕ) : Bool :=
  bins.all fun b ↦ !spansB b (getDN us j) (getDN us ((j + 1) % us.length))

/-- The chosen segment, without `firstIdx`. -/
def j0L (bins : List Bin) (us : List ℕ) : ℕ :=
  firstL us.length ((List.range us.length).filter (segFree bins us))

theorem j0_eq (ri : RingIn) (cf : Cfg) : cf.j0 ri = j0L cf.bins (cf.us ri) := by
  unfold Cfg.j0 j0L
  rw [firstIdx_eq_cp]
  rfl

theorem sx_eq (ri : RingIn) (cf : Cfg) : cf.sx ri = getDN (cf.us ri) (j0L cf.bins (cf.us ri)) := by
  unfold Cfg.sx Cfg.seg
  rw [j0_eq]
  rfl

theorem sy_eq (ri : RingIn) (cf : Cfg) : cf.sy ri =
    getDN (cf.us ri) ((j0L cf.bins (cf.us ri) + 1) % (cf.us ri).length) := by
  unfold Cfg.sy Cfg.seg
  rw [j0_eq]
  rfl

theorem j0L_polytime : ComputableInPolyTime (fun p : List Bin × List ℕ ↦ j0L p.1 p.2)
    (encPair (encList encBin) encUnaryList) encUnary := by
  unfold j0L segFree spansB
  polytime

@[fun_prop] theorem j0L' {f : α → List Bin} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encBin))
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ j0L (f a) (g a)) input encUnary :=
  j0L_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem sx_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ p.2.sx p.1)
    (encPair encRingIn encCfg) encUnary := by
  simp only [sx_eq]
  polytime

@[fun_prop] theorem sx' {f : α → RingIn} {g : α → Cfg} (hf : ComputableInPolyTime f input encRingIn)
    (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ (g a).sx (f a)) input encUnary :=
  sx_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem sy_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ p.2.sy p.1)
    (encPair encRingIn encCfg) encUnary := by
  simp only [sy_eq]
  polytime

@[fun_prop] theorem sy' {f : α → RingIn} {g : α → Cfg} (hf : ComputableInPolyTime f input encRingIn)
    (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ (g a).sy (f a)) input encUnary :=
  sy_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Designated links -/

theorem far_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × Inc ↦ p.1.2.far p.1.1 p.2)
    (encPair (encPair encRingIn encCfg) encInc) encBool := by
  unfold Cfg.far site
  polytime

@[fun_prop] theorem far' {f : α → RingIn} {g : α → Cfg} {h : α → Inc}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encInc) :
    ComputableInPolyTime (fun a ↦ (g a).far (f a) (h a)) input encBool :=
  far_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem dsg_eq (ri : RingIn) (cf : Cfg) (g : Group) : cf.dsg ri g =
    firstL g.net.inc.length ((List.range g.net.inc.length).filter fun t ↦
      cf.far ri (g.net.inc.getD t ⟨0, 0, 0⟩)) := by
  unfold Cfg.dsg
  rw [firstIdx_eq_cp]

theorem dsg_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × Group ↦ p.1.2.dsg p.1.1 p.2)
    (encPair (encPair encRingIn encCfg) encGroup) encUnary := by
  simp only [dsg_eq]
  polytime

@[fun_prop] theorem dsg' {f : α → RingIn} {g : α → Cfg} {h : α → Group}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encGroup) :
    ComputableInPolyTime (fun a ↦ (g a).dsg (f a) (h a)) input encUnary :=
  dsg_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-! ### The connector network -/

theorem kc_polytime : ComputableInPolyTime (fun p : RingIn × ℕ ↦ kc p.1 p.2)
    (encPair encRingIn encUnary) encUnary := by
  have := unary_pair
  unfold kc RingIn.pos
  polytime

@[fun_prop] theorem kc' {f : α → RingIn} {g : α → ℕ} (hf : ComputableInPolyTime f input encRingIn)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ kc (f a) (g a)) input encUnary :=
  kc_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem kn_polytime : ComputableInPolyTime (fun p : RingIn × ℕ ↦ kn p.1 p.2)
    (encPair encRingIn encUnary) encUnary := by
  have := unary_pair
  unfold kn RingIn.pos
  polytime

@[fun_prop] theorem kn' {f : α → RingIn} {g : α → ℕ} (hf : ComputableInPolyTime f input encRingIn)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ kn (f a) (g a)) input encUnary :=
  kn_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem blk_polytime : ComputableInPolyTime (fun p : RingIn × Group ↦ blk p.1 p.2)
    (encPair encRingIn encGroup) (encList (encPair encUnary encUnary)) := by
  unfold blk links site
  polytime

@[fun_prop] theorem blk' {f : α → RingIn} {g : α → Group}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ blk (f a) (g a)) input (encList (encPair encUnary encUnary)) :=
  blk_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem conH_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ conH p.1 p.2)
    (encPair encRingIn encCfg) encMGraph := by
  unfold conH RingIn.k
  polytime

@[fun_prop] theorem conH' {f : α → RingIn} {g : α → Cfg}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ conH (f a) (g a)) input encMGraph :=
  conH_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem linkWd_polytime : ComputableInPolyTime (fun p : Net × ℕ ↦ linkWd p.1 p.2)
    (encPair encNet encUnary) (encList encRat) := by
  unfold linkWd
  polytime

@[fun_prop] theorem linkWd' {f : α → Net} {g : α → ℕ} (hf : ComputableInPolyTime f input encNet)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ linkWd (f a) (g a)) input (encList encRat) :=
  linkWd_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem blkW_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × Group ↦ blkW p.1.2 p.1.1 p.2)
    (encPair (encPair encRingIn encCfg) encGroup) (encList encRat) := by
  unfold blkW
  polytime

@[fun_prop] theorem blkW' {f : α → RingIn} {g : α → Cfg} {h : α → Group}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encGroup) :
    ComputableInPolyTime (fun a ↦ blkW (g a) (f a) (h a)) input (encList encRat) :=
  blkW_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem conNet_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ conNet p.1 p.2)
    (encPair encRingIn encCfg) encNet := by
  unfold conNet
  have h1 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ conH p.1 p.2)
      (encPair encRingIn encCfg) encMGraph := conH_polytime
  have h2 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ List.range (conH p.1 p.2).edges.length)
      (encPair encRingIn encCfg) encUnaryList := by polytime
  have h3 : ComputableInPolyTime (fun _ : RingIn × Cfg ↦ ([] : List Inc))
      (encPair encRingIn encCfg) (encList encInc) := by polytime
  have h4 : ComputableInPolyTime (fun _ : RingIn × Cfg ↦ ([] : List ℕ))
      (encPair encRingIn encCfg) encUnaryList := by polytime
  have h5 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ (p.2.fixd.sum : ℚ) +
      (p.2.bins.map fun b ↦ (b.C0 : ℚ)).sum + (p.2.vars.map fun g ↦ g.net.c0 + 2).sum +
      2 * p.1.k - 2) (encPair encRingIn encCfg) encRat := by
    unfold Bin.C0 RingIn.k
    polytime
  have h6 : ComputableInPolyTime (fun p : RingIn × Cfg ↦
      (List.range p.1.k).map (fun i ↦ if i = p.1.pv (p.2.sx p.1) then (1 : ℚ) else -1) ++
        (p.2.us p.1).map (fun x ↦ if x = p.2.sy p.1 then (-2 : ℚ) else 0) ++
        p.2.bins.map (fun b ↦ (b.C1 : ℚ) - b.C0) ++ p.2.vars.flatMap (blkW p.2 p.1))
      (encPair encRingIn encCfg) (encList encRat) := by
    unfold Bin.C0 Bin.C1 RingIn.pv RingIn.k
    polytime
  have h7 : ComputableInPolyTime (fun _ : RingIn × Cfg ↦ ([] : List ℚ))
      (encPair encRingIn encCfg) (encList encRat) := by polytime
  have h8 : ComputableInPolyTime (fun _ : RingIn × Cfg ↦ ([] : List Rule))
      (encPair encRingIn encCfg) (encList encRule) := by polytime
  exact encNet_mk_polyTime h1 h2 h3 h4 h4 h5 h6 h7 h8

@[fun_prop] theorem conNet' {f : α → RingIn} {g : α → Cfg}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ conNet (f a) (g a)) input encNet :=
  conNet_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem conD_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ conD p.1 p.2)
    (encPair encRingIn encCfg) encUnaryList := by
  unfold conD
  polytime

@[fun_prop] theorem conD' {f : α → RingIn} {g : α → Cfg}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ conD (f a) (g a)) input encUnaryList :=
  conD_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem zeroFix_conNet (ri : RingIn) (cf : Cfg) : (conNet ri cf).zeroFix = [] := rfl

/-- **The minimum admissible selection of the connector network in polynomial time.** -/
theorem conSel_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime
      (fun p : RingIn × Cfg ↦ (conNet p.1 p.2).minSel A (conNet p.1 p.2).zeroFix (conD p.1 p.2))
      (encPair encRingIn encCfg) (encOption encUnaryList) := by
  simp only [zeroFix_conNet]
  refine (Net.minSel_polytime hA).comp
    (g := fun p : RingIn × Cfg ↦ ((conNet p.1 p.2, []), conD p.1 p.2))
    ?_
  polytime

/-! ### Indices of the connector network -/

theorem pre_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × ℕ ↦ pre p.1.1 p.1.2 p.2)
    (encPair (encPair encRingIn encCfg) encUnary) encUnary := by
  unfold pre
  polytime

@[fun_prop] theorem pre' {f : α → RingIn} {g : α → Cfg} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ pre (f a) (g a) (h a)) input encUnary :=
  pre_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem goff_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × ℕ ↦ goff p.1.1 p.1.2 p.2)
    (encPair (encPair encRingIn encCfg) encUnary) encUnary := by
  unfold goff RingIn.k
  polytime

@[fun_prop] theorem goff' {f : α → RingIn} {g : α → Cfg} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ goff (f a) (g a) (h a)) input encUnary :=
  goff_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem lnk_polytime :
    ComputableInPolyTime (fun p : ((RingIn × Cfg) × ℕ) × ℕ ↦ lnk p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRingIn encCfg) encUnary) encUnary) encUnary := by
  unfold lnk
  polytime

@[fun_prop] theorem lnk' {f : α → RingIn} {g : α → Cfg} {h i : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnary) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ lnk (f a) (g a) (h a) (i a)) input encUnary :=
  lnk_polytime.comp (g := fun a ↦ (((f a, g a), h a), i a)) (((hf.prod hg).prod hh).prod hi)

/-! ### The tests of a selection, given by its true names -/

theorem se_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.se p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encBool := by
  unfold Cfg.se Net.listSel RingIn.pv RingIn.k
  polytime

@[fun_prop] theorem se' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).se (f a) (Net.listSel (h a))) input encBool :=
  se_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem sy1_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.sy1 p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encBool := by
  unfold Cfg.sy1 Net.listSel cn RingIn.k
  polytime

@[fun_prop] theorem sy1' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).sy1 (f a) (Net.listSel (h a))) input encBool :=
  sy1_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem atX_polytime : ComputableInPolyTime (fun p : ((RingIn × Cfg) × List ℕ) × ℕ ↦
    atX p.1.1.1 p.1.1.2 (Net.listSel p.1.2) p.2)
    (encPair (encPair (encPair encRingIn encCfg) encUnaryList) encUnary) encBool := by
  unfold atX selAt Net.listSel site
  polytime

@[fun_prop] theorem atX' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ atX (f a) (g a) (Net.listSel (h a)) (i a)) input encBool :=
  atX_polytime.comp (g := fun a ↦ (((f a, g a), h a), i a)) (((hf.prod hg).prod hh).prod hi)

theorem farAt_polytime : ComputableInPolyTime (fun p : ((RingIn × Cfg) × List ℕ) × ℕ ↦
    selAt p.1.1.1 p.1.1.2 (Net.listSel p.1.2) p.2 (p.1.1.2.far p.1.1.1))
    (encPair (encPair (encPair encRingIn encCfg) encUnaryList) encUnary) encBool := by
  unfold selAt Net.listSel
  polytime

@[fun_prop] theorem farAt' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ selAt (f a) (g a) (Net.listSel (h a)) (i a) ((g a).far (f a)))
      input encBool :=
  farAt_polytime.comp (g := fun a ↦ (((f a, g a), h a), i a)) (((hf.prod hg).prod hh).prod hi)

theorem binX_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.binX p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encBool := by
  unfold Cfg.binX bn Net.listSel RingIn.k
  polytime

@[fun_prop] theorem binX' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).binX (f a) (Net.listSel (h a))) input encBool :=
  binX_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem caseA_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.caseA p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encBool := by
  unfold Cfg.caseA
  polytime

@[fun_prop] theorem caseA' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).caseA (f a) (Net.listSel (h a))) input encBool :=
  caseA_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem listSel_apply_cp (l : List ℕ) (s : ℕ) : Net.listSel l s = l.contains s := rfl

theorem tst_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.tst p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encUnary := by
  unfold Cfg.tst
  simp only [firstIdx_eq_cp]
  polytime

@[fun_prop] theorem tst' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).tst (f a) (Net.listSel (h a))) input encUnary :=
  tst_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem caseB_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.caseB p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encBool := by
  unfold Cfg.caseB
  polytime

@[fun_prop] theorem caseB' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).caseB (f a) (Net.listSel (h a))) input encBool :=
  caseB_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem prv_polytime : ComputableInPolyTime (fun p : ((RingIn × Cfg) × List ℕ) × ℕ ↦
    p.1.1.2.prv p.1.1.1 (Net.listSel p.1.2) p.2)
    (encPair (encPair (encPair encRingIn encCfg) encUnaryList) encUnary) encBool := by
  unfold Cfg.prv
  polytime

@[fun_prop] theorem prv' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ (g a).prv (f a) (Net.listSel (h a)) (i a)) input encBool :=
  prv_polytime.comp (g := fun a ↦ (((f a, g a), h a), i a)) (((hf.prod hg).prod hh).prod hi)

theorem jy_polytime : ComputableInPolyTime (fun p : (RingIn × Cfg) × List ℕ ↦
    p.1.2.jy p.1.1 (Net.listSel p.2)) (encPair (encPair encRingIn encCfg) encUnaryList)
    encUnary := by
  unfold Cfg.jy RingIn.pv RingIn.k
  simp only [listSel_apply_cp]
  polytime

@[fun_prop] theorem jy' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (g a).jy (f a) (Net.listSel (h a))) input encUnary :=
  jy_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem cc_polytime : ComputableInPolyTime (fun p : ((RingIn × Cfg) × List ℕ) × ℕ ↦
    p.1.1.2.cc p.1.1.1 (Net.listSel p.1.2) p.2)
    (encPair (encPair (encPair encRingIn encCfg) encUnaryList) encUnary) encUnary := by
  unfold Cfg.cc Cfg.om RingIn.pv RingIn.k
  simp only [listSel_apply_cp]
  polytime

@[fun_prop] theorem cc' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ (g a).cc (f a) (Net.listSel (h a)) (i a)) input encUnary :=
  cc_polytime.comp (g := fun a ↦ (((f a, g a), h a), i a)) (((hf.prod hg).prod hh).prod hi)

/-! ### The groups under a selection -/

/-- The selection `selOf N L` of a network has the true names of its own edges selected by it. -/
theorem selOf_eq_cp (N : Net) (L : List Bool) :
    selOf N L = Net.listSel ((N.aux ++ N.ext).filter (selOf N L)) := by
  funext s
  have hmem : selOf N L s = true → s ∈ N.aux ++ N.ext := by
    intro h
    unfold selOf at h
    split_ifs at h with h1 h2 <;> simp_all
  cases h : selOf N L s
  · symm
    simp [Net.listSel, List.mem_filter, h]
  · symm
    simp [Net.listSel, List.mem_filter, h, List.mem_append.1 (hmem h)]

/-- The true names of the selection of the variable group `t` of the connector network. -/
def grpNames (ri : RingIn) (cf : Cfg) (l : List ℕ) (t : ℕ) : List ℕ :=
  ((cf.vars.getD t gdflt).net.aux ++ (cf.vars.getD t gdflt).net.ext).filter
    (grpSel ri cf (Net.listSel l) t)

theorem grpSel_eq (ri : RingIn) (cf : Cfg) (l : List ℕ) (t : ℕ) :
    grpSel ri cf (Net.listSel l) t = Net.listSel (grpNames ri cf l t) := by
  unfold grpNames grpSel
  exact selOf_eq_cp _ _

theorem grpNames_polytime : ComputableInPolyTime (fun p : ((RingIn × Cfg) × List ℕ) × ℕ ↦
    grpNames p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair encRingIn encCfg) encUnaryList) encUnary) encUnaryList := by
  unfold grpNames grpSel selOf selL Net.listSel
  simp only [getD_eq_getDB]
  polytime

@[fun_prop] theorem grpNames' {f : α → RingIn} {g : α → Cfg} {h : α → List ℕ} {i : α → ℕ}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg)
    (hh : ComputableInPolyTime h input encUnaryList) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ grpNames (f a) (g a) (h a) (i a)) input encUnaryList :=
  grpNames_polytime.comp (g := fun a ↦ (((f a, g a), h a), i a)) (((hf.prod hg).prod hh).prod hi)

theorem grpSol_polytime : ComputableInPolyTime (fun p : (((MGraph × Group) × List ℕ) × ℕ) × Bool ↦
    grpSol p.1.1.1.1 p.1.1.1.2 (Net.listSel p.1.1.2) p.1.2 p.2)
    (encPair (encPair (encPair (encPair encMGraph encGroup) encUnaryList) encUnary) encBool)
    (encList encNat) := by
  unfold grpSol Net.realize selLinks provOn dLink
  simp only [listSel_apply_cp, Net.evalRules_listSel]
  polytime

@[fun_prop] theorem grpSol' {f : α → MGraph} {g : α → Group} {h : α → List ℕ} {i : α → ℕ}
    {j : α → Bool} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encGroup) (hh : ComputableInPolyTime h input encUnaryList)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encBool) :
    ComputableInPolyTime (fun a ↦ grpSol (f a) (g a) (Net.listSel (h a)) (i a) (j a)) input
      (encList encNat) :=
  grpSol_polytime.comp (g := fun a ↦ ((((f a, g a), h a), i a), j a))
    ((((hf.prod hg).prod hh).prod hi).prod hj)

/-! ### The realization of a selection -/

theorem getD_map_range_cp (n i : ℕ) (f : ℕ → ℕ) (hi : i < n) :
    ((List.range n).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem selBins_eq_cp (n : ℕ) (σ : ℕ → Bool) (L : List (Bin × ℕ)) :
    selBins n σ L = (List.range n).map fun i ↦ (L.map fun p ↦ (p.1.m (σ p.2)).getD i 0).sum := by
  induction L with
  | nil => simp [selBins]
  | cons p L ih =>
    simp only [selBins, addL, ih]
    refine List.map_congr_left fun i hi ↦ ?_
    rw [getD_map_range_cp _ _ _ (List.mem_range.1 hi), List.map_cons, List.sum_cons]

theorem grpsSol_eq_cp (Gx : MGraph) (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) (ts : List ℕ) :
    grpsSol Gx ri cf σ ts = (List.range Gx.edges.length).map fun i ↦
      (ts.map fun t ↦ (grpSol Gx (cf.vars.getD t gdflt) (grpSel ri cf σ t)
        (cf.dsg ri (cf.vars.getD t gdflt)) (cf.prv ri σ t)).getD i 0).sum := by
  induction ts with
  | nil => simp [grpsSol]
  | cons t ts ih =>
    simp only [grpsSol, addL, ih]
    refine List.map_congr_left fun i hi ↦ ?_
    rw [getD_map_range_cp _ _ _ (List.mem_range.1 hi), List.map_cons, List.sum_cons]

/-- The realized binary links of a selection given by its true names, pointwise. -/
def binsL (n : ℕ) (ri : RingIn) (cf : Cfg) (l : List ℕ) : List ℕ :=
  (List.range n).map fun i ↦
    ((cbins ri cf).map fun p ↦ (p.1.m (Net.listSel l p.2)).getD i 0).sum

/-- The attached realizations of the variable groups of a selection given by its true names,
pointwise (multiplicities in binary). -/
def grpsL (Gx : MGraph) (ri : RingIn) (cf : Cfg) (l : List ℕ) : List ℕ :=
  (List.range Gx.edges.length).map fun i ↦
    ((List.range cf.vars.length).map fun t ↦
      (grpSol Gx (cf.vars.getD t gdflt) (Net.listSel (grpNames ri cf l t))
        (cf.dsg ri (cf.vars.getD t gdflt)) (cf.prv ri (Net.listSel l) t)).getD i 0).sum

theorem real51_eq (Gx : MGraph) (ri : RingIn) (cf : Cfg) (l : List ℕ) :
    real51 Gx ri cf (Net.listSel l) = addL Gx.edges.length
      (circSolL Gx.edges.length ri.ces
        ((List.range ri.ces.length).map (cf.cc ri (Net.listSel l))))
      (addL Gx.edges.length (binsL Gx.edges.length ri cf l)
        (addL Gx.edges.length (grpsL Gx ri cf l) cf.fixd)) := by
  unfold real51 binsL grpsL
  rw [circSol_eq, selBins_eq_cp, grpsSol_eq_cp]
  simp only [grpSel_eq]

theorem addLB_polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ addL p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair (encList encNat) (encList encNat))) (encList encNat) := by
  unfold addL
  polytime

theorem addLB' {f : α → ℕ} {g h : α → List ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encNat))
    (hh : ComputableInPolyTime h input (encList encNat)) :
    ComputableInPolyTime (fun a ↦ addL (f a) (g a) (h a)) input (encList encNat) :=
  addLB_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem cbins_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ cbins p.1 p.2)
    (encPair encRingIn encCfg) (encList (encPair encBin encUnary)) := by
  unfold cbins bn RingIn.k
  polytime

@[fun_prop] theorem cbins' {f : α → RingIn} {g : α → Cfg}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ cbins (f a) (g a)) input (encList (encPair encBin encUnary)) :=
  cbins_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem binsL_polytime : ComputableInPolyTime (fun p : ((ℕ × RingIn) × Cfg) × List ℕ ↦
    binsL p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair encUnary encRingIn) encCfg) encUnaryList) encUnaryList := by
  unfold binsL Bin.m
  simp only [listSel_apply_cp, getD_eq_getDN]
  polytime

theorem grpsL_polytime : ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦
    grpsL p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList) (encList encNat) := by
  unfold grpsL
  polytime

/-- **The realization of a selection in polynomial time** (multiplicities in binary). -/
theorem real51_polytime : ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦
    real51 p.1.1.1 p.1.1.2 p.1.2 (Net.listSel p.2))
    (encPair (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList) (encList encNat) := by
  simp only [real51_eq]
  have hn : ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦
      p.1.1.1.edges.length)
      (encPair (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList) encUnary := by
    polytime
  have hA : ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦
      circSolL p.1.1.1.edges.length p.1.1.2.ces
        ((List.range p.1.1.2.ces.length).map (p.1.2.cc p.1.1.2 (Net.listSel p.2))))
      (encPair (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList) encUnaryList := by
    polytime
  have hB : ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦
      binsL p.1.1.1.edges.length p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList) encUnaryList :=
    binsL_polytime.comp
      (g := fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦
        (((p.1.1.1.edges.length, p.1.1.2), p.1.2), p.2)) (by polytime)
  have hD : ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × List ℕ ↦ p.1.2.fixd)
      (encPair (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList) encUnaryList := by
    polytime
  exact addLB' hn (toBinaryList hA)
    (addLB' hn (toBinaryList hB) (addLB' hn grpsL_polytime (toBinaryList hD)))

theorem closed51_eq (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    closed51 A Gx ri cf = ((conNet ri cf).minSel A (conNet ri cf).zeroFix (conD ri cf)).elim
      (List.replicate Gx.edges.length 0) fun l ↦ real51 Gx ri cf (Net.listSel l) := by
  unfold closed51
  cases (conNet ri cf).minSel A (conNet ri cf).zeroFix (conD ri cf) <;> rfl

/-- **The closed solution of Lemma 6.11 in polynomial time** (multiplicities in binary). -/
theorem closed51_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ closed51 A p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) (encList encNat) := by
  simp only [closed51_eq]
  have h1 : ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦
      (conNet p.1.2 p.2).minSel A (conNet p.1.2 p.2).zeroFix (conD p.1.2 p.2))
      (encPair (encPair encMGraph encRingIn) encCfg) (encOption encUnaryList) :=
    (conSel_polytime hA).comp (g := fun p : (MGraph × RingIn) × Cfg ↦ (p.1.2, p.2))
      ((snd _ _).comp (fst _ _) |>.prod (snd _ _))
  have h2 : ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦
      List.replicate p.1.1.edges.length 0)
      (encPair (encPair encMGraph encRingIn) encCfg) (encList encNat) := by
    polytime
  exact optionElim' h1 h2 real51_polytime

/-- **The candidate of Lemma 6.11 in polynomial time.** -/
theorem c51_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ c51 A p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) encRes := by
  unfold c51
  have h1 : ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ genC A p.1.1 p.1.2)
      (encPair (encPair encMGraph encRingIn) encCfg) encRes := (genC_polytime hA).comp (fst _ _)
  have h2 := closed51_polytime hA
  polytime

end CP

end Ring

end GraphicTSP
