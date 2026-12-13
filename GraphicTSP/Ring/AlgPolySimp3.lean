module

public import GraphicTSP.Ring.AlgPolySimp2

/-!
# The ring algorithm: demotion and the steps of `binLoop` in polynomial time
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Mass

namespace Ring

namespace SP

variable {α : Type} {input : α ↪ List Bool}

/-! ### Sums of aligned multisets -/

/-- The entrywise sum of the multisets `ms` on the first `n` host edges. -/
def sumAt (n : ℕ) (ms : List (List ℕ)) : List ℕ :=
  (List.range n).map fun i ↦ (ms.map fun m ↦ getDN m i).sum

theorem getD_sumAt {n i : ℕ} (ms : List (List ℕ)) (hi : i < n) :
    (sumAt n ms).getD i 0 = (ms.map fun m ↦ m.getD i 0).sum := by
  unfold sumAt
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rfl

theorem fixBins_eq (n : ℕ) (bs : List Bin) : fixBins n bs = sumAt n (bs.map Bin.m1) := by
  induction bs with
  | nil => simp [fixBins, sumAt, getDN, List.map_const']
  | cons b bs ih =>
    rw [fixBins, ih, addL]
    conv_rhs => unfold sumAt
    refine List.map_congr_left fun i hi ↦ ?_
    rw [getD_sumAt _ (List.mem_range.1 hi)]
    simp [getDN]

theorem fixBins0_eq (n : ℕ) (bs : List Bin) : fixBins0 n bs = sumAt n (bs.map Bin.m0) := by
  induction bs with
  | nil => simp [fixBins0, sumAt, getDN, List.map_const']
  | cons b bs ih =>
    rw [fixBins0, ih, addL]
    conv_rhs => unfold sumAt
    refine List.map_congr_left fun i hi ↦ ?_
    rw [getD_sumAt _ (List.mem_range.1 hi)]
    simp [getDN]

theorem sumAt_polytime : ComputableInPolyTime (fun p : ℕ × List (List ℕ) ↦ sumAt p.1 p.2)
    (encPair encUnary (encList encSol)) encSol := by
  unfold sumAt
  polytime

@[fun_prop] theorem sumAt' {n : α → ℕ} {ms : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary)
    (hm : ComputableInPolyTime ms input (encList encSol)) :
    ComputableInPolyTime (fun a ↦ sumAt (n a) (ms a)) input encSol :=
  sumAt_polytime.comp (g := fun a ↦ (n a, ms a)) (hn.prod hm)

/-! ### Demotion and normalization of the fixed part -/

theorem keepB_eq (b : Bin) : keepB b = decide (b.m1.sum < b.m0.sum) := rfl

theorem demote_eq (n : ℕ) (cf : Cfg) : demote n cf =
    ⟨cf.fixU ++ (cf.bins.filter fun b ↦ !decide (b.m1.sum < b.m0.sum)).flatMap Bin.U,
      addL n cf.fixd (sumAt n ((cf.bins.filter fun b ↦ !decide (b.m1.sum < b.m0.sum)).map Bin.m0)),
      cf.bins.filter fun b ↦ decide (b.m1.sum < b.m0.sum), cf.vars⟩ := by
  rw [demote, fixBins0_eq]
  rfl

theorem demote_polytime : ComputableInPolyTime (fun p : ℕ × Cfg ↦ demote p.1 p.2)
    (encPair encUnary encCfg) encCfg := by
  simp only [demote_eq, addL]
  simp only [getD_eq_getDN]
  polytime

theorem normFix_polytime : ComputableInPolyTime normFix encCfg encCfg := by
  unfold normFix
  polytime


/-! ### Used sites, picks -/

/-- The used sites with repetitions. -/
def usedRaw (cf : Cfg) (ri : RingIn) : List ℕ :=
  (cf.bins.flatMap fun b ↦ [b.x, b.y]) ++
    cf.vars.flatMap fun g ↦ g.net.inc.map fun j ↦ ri.cyc.idxOf j.far

theorem us_eq (cf : Cfg) (ri : RingIn) :
    cf.us ri = (List.range ri.k).filter fun i ↦ (usedRaw cf ri).contains i := by
  unfold Cfg.us
  refine List.filter_congr fun i _ ↦ ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.contains_iff_mem]
  simp [Cfg.used, usedRaw, Cfg.sites, List.mem_dedup]

/-- The used sites in increasing order, as a function of the input pair. -/
def usL (cf : Cfg) (ri : RingIn) : List ℕ :=
  (List.range ri.cyc.length).filter fun i ↦ (usedRaw cf ri).contains i

theorem us_eq_usL (cf : Cfg) (ri : RingIn) : cf.us ri = usL cf ri := us_eq cf ri

theorem usedRaw_polytime : ComputableInPolyTime (fun p : Cfg × RingIn ↦ usedRaw p.1 p.2)
    (encPair encCfg encRingIn) encUnaryList := by
  unfold usedRaw
  polytime

@[fun_prop] theorem usedRaw' {f : α → Cfg} {g : α → RingIn}
    (hf : ComputableInPolyTime f input encCfg) (hg : ComputableInPolyTime g input encRingIn) :
    ComputableInPolyTime (fun a ↦ usedRaw (f a) (g a)) input encUnaryList :=
  usedRaw_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem usL_polytime : ComputableInPolyTime (fun p : Cfg × RingIn ↦ usL p.1 p.2)
    (encPair encCfg encRingIn) encUnaryList := by
  unfold usL
  polytime

@[fun_prop] theorem usL' {f : α → Cfg} {g : α → RingIn} (hf : ComputableInPolyTime f input encCfg)
    (hg : ComputableInPolyTime g input encRingIn) :
    ComputableInPolyTime (fun a ↦ usL (f a) (g a)) input encUnaryList :=
  usL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The picks, on list-level data. -/
def picksL (cf : Cfg) (u : List ℕ) : List ℕ :=
  (List.range u.length).map fun j ↦ (cf.bins.map fun b ↦
    (b.x == getDN u j && b.y == getDN u ((j + 1) % u.length)) ||
      (b.x == getDN u ((j + 1) % u.length) && b.y == getDN u j)).idxOf true

theorem picks_eq (cf : Cfg) (ri : RingIn) : picks cf ri = picksL cf (usL cf ri) := by
  unfold picks picksL
  rw [← us_eq_usL]
  refine List.map_congr_left fun j _ ↦ ?_
  rw [findIdx_eq_idxOf_map]
  rfl

theorem picksL_polytime : ComputableInPolyTime (fun p : Cfg × List ℕ ↦ picksL p.1 p.2)
    (encPair encCfg encUnaryList) encUnaryList := by
  unfold picksL
  polytime

@[fun_prop] theorem picksL' {f : α → Cfg} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encCfg)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ picksL (f a) (g a)) input encUnaryList :=
  picksL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Fixing binary links -/

theorem pairOff_eq (n : ℕ) (cf : Cfg) : pairOff n cf =
    ⟨cf.fixU ++ (cf.bins.take (2 * (cf.bins.length / 2))).flatMap Bin.U,
      addL n cf.fixd (sumAt n ((cf.bins.take (2 * (cf.bins.length / 2))).map Bin.m1)),
      cf.bins.drop (2 * (cf.bins.length / 2)), cf.vars⟩ := by
  rw [pairOff, fixBins_eq]

theorem pairOff_polytime : ComputableInPolyTime (fun p : ℕ × Cfg ↦ pairOff p.1 p.2)
    (encPair encUnary encCfg) encCfg := by
  simp only [pairOff_eq, addL]
  simp only [getD_eq_getDN]
  polytime

/-- `List.getD` on a list of binary links with the placeholder, kept folded. -/
def getBin (l : List Bin) (t : ℕ) : Bin := l.getD t Bin.dflt

@[fun_prop] theorem getBin' {f : α → List Bin} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encBin))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ getBin (f a) (g a)) input encBin :=
  listGetDWithInput hf hg Bin.dflt

theorem fixPicks_eq (n : ℕ) (cf : Cfg) (ps : List ℕ) : fixPicks n cf ps =
    ⟨cf.fixU ++ (ps.map fun t ↦ getBin cf.bins t).flatMap Bin.U,
      addL n cf.fixd (sumAt n ((ps.map fun t ↦ getBin cf.bins t).map Bin.m1)),
      ((List.range cf.bins.length).filter fun t ↦ !ps.contains t).map fun t ↦ getBin cf.bins t,
      cf.vars⟩ := by
  rw [fixPicks, fixBins_eq]
  congr 2

theorem fixPicks_polytime :
    ComputableInPolyTime (fun p : (ℕ × Cfg) × List ℕ ↦ fixPicks p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encCfg) encUnaryList) encCfg := by
  simp only [fixPicks_eq, addL]
  simp only [getD_eq_getDN]
  polytime


@[fun_prop] theorem pairOff' {n : α → ℕ} {f : α → Cfg} (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime f input encCfg) :
    ComputableInPolyTime (fun a ↦ pairOff (n a) (f a)) input encCfg :=
  pairOff_polytime.comp (g := fun a ↦ (n a, f a)) (hn.prod hf)

@[fun_prop] theorem fixPicks' {n : α → ℕ} {f : α → Cfg} {ps : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hf : ComputableInPolyTime f input encCfg)
    (hps : ComputableInPolyTime ps input encUnaryList) :
    ComputableInPolyTime (fun a ↦ fixPicks (n a) (f a) (ps a)) input encCfg :=
  fixPicks_polytime.comp (g := fun a ↦ ((n a, f a), ps a)) ((hn.prod hf).prod hps)

@[fun_prop] theorem normFix' {f : α → Cfg} (hf : ComputableInPolyTime f input encCfg) :
    ComputableInPolyTime (fun a ↦ normFix (f a)) input encCfg :=
  normFix_polytime.comp hf

@[fun_prop] theorem demote' {n : α → ℕ} {f : α → Cfg} (hn : ComputableInPolyTime n input encUnary)
    (hf : ComputableInPolyTime f input encCfg) :
    ComputableInPolyTime (fun a ↦ demote (n a) (f a)) input encCfg :=
  demote_polytime.comp (g := fun a ↦ (n a, f a)) (hn.prod hf)

/-! ### The loop step -/

/-- All entries are below `m`. -/
def allLt (l : List ℕ) (m : ℕ) : Bool := l.all fun x ↦ decide (x < m)

theorem allLt_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ allLt p.1 p.2)
    (encPair encUnaryList encUnary) encBool := by
  unfold allLt
  refine allWithInput (list := fun p : List ℕ × ℕ ↦ p.1) (test := fun p x ↦ decide (x < p.2))
    (fst _ _) ?_
  polytime

@[fun_prop] theorem allLt' {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ allLt (f a) (g a)) input encBool :=
  allLt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The loop step on list-level data. -/
def loopStepL (n : ℕ) (ri : RingIn) (s : Bool × Cfg) : Bool × Cfg :=
  if s.1 then s
  else if (usL s.2 ri).length ≤ 2 then (true, normFix (pairOff n s.2))
  else if allLt (picksL s.2 (usL s.2 ri)) s.2.bins.length then
    (false, normFix (fixPicks n s.2 (picksL s.2 (usL s.2 ri))))
  else (true, s.2)

theorem loopStep_eq (n : ℕ) (ri : RingIn) : loopStep n ri = loopStepL n ri := by
  funext s
  unfold loopStep loopStepL allLt
  rw [us_eq_usL, picks_eq]

theorem loopStepL_polytime : ComputableInPolyTime
    (fun p : (ℕ × RingIn) × (Bool × Cfg) ↦ loopStepL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encRingIn) (encPair encBool encCfg)) (encPair encBool encCfg) := by
  unfold loopStepL
  polytime


end SP

end Ring

end GraphicTSP
