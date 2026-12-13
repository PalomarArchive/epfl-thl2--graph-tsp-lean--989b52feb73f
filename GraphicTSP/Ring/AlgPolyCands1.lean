module

public import GraphicTSP.Ring.Alg
public import GraphicTSP.Mass.CombinePolyTime
public import GraphicTSP.Block.CirclePolyTime

/-!
# The ring algorithm in polynomial time: the generic candidates

Polynomial-time certificates for the parts of `Ring.ringCandsCf` other than the candidate of
Lemma 6.11: the used sites `Cfg.us`, the runtime check `genChk`, the input with normalized fixed
groups `riN`, the generic candidate `genC`, the network `binNet` of a configuration
(`binNet_polytime`) with its candidate `binCand`, the candidate `c52` of Lemma 6.12, and the
far-row test `farB`. Configurations are encoded by `Ring.encCfg` (multiplicities in unary).
Friendly restatements (lists instead of functions on positions, no `match`, no `dedup`) carry the
certificates.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Mass

namespace Ring

namespace CP

variable {α : Type} {input : α ↪ List Bool}

/-! ### Used sites -/

/-- The used sites with repetitions. -/
def usedL (ri : RingIn) (cf : Cfg) : List ℕ :=
  cf.bins.flatMap (fun b ↦ [b.x, b.y]) ++
    cf.vars.flatMap fun g ↦ g.net.inc.map fun j ↦ ri.cyc.idxOf j.far

theorem mem_used_iff (ri : RingIn) (cf : Cfg) (i : ℕ) : i ∈ cf.used ri ↔ i ∈ usedL ri cf := by
  simp [Cfg.used, usedL, Cfg.sites]

theorem us_eq (ri : RingIn) (cf : Cfg) :
    cf.us ri = (List.range ri.cyc.length).filter fun i ↦ (usedL ri cf).contains i := by
  unfold Cfg.us
  refine List.filter_congr fun i _ ↦ ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.contains_iff_mem, mem_used_iff]

theorem usedL_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ usedL p.1 p.2)
    (encPair encRingIn encCfg) encUnaryList := by
  unfold usedL
  polytime

theorem us_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ p.2.us p.1)
    (encPair encRingIn encCfg) encUnaryList := by
  simp only [us_eq]
  have := usedL_polytime
  polytime

@[fun_prop] theorem us' {f : α → RingIn} {g : α → Cfg} (hf : ComputableInPolyTime f input encRingIn)
    (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ (g a).us (f a)) input encUnaryList :=
  us_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The runtime check -/

/-- Distinct entries, as a test. -/
def nodupB (l : List ℕ) : Bool := l.all fun x ↦ decide (l.count x ≤ 1)

theorem nodupB_eq (l : List ℕ) : nodupB l = decide l.Nodup := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [nodupB, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h a ↦ ?_, fun h a _ ↦ h a⟩
  by_cases ha : a ∈ l
  · exact h a ha
  · rw [List.count_eq_zero_of_not_mem ha]; omega

theorem revLinks_polytime : ComputableInPolyTime revLinks (encList encGroup) (encList encInc) := by
  unfold revLinks
  polytime

@[fun_prop] theorem revLinks' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ revLinks (f a)) input (encList encInc) :=
  revLinks_polytime.comp hf

theorem genUnit_polytime : ComputableInPolyTime genUnit encRingIn encNet := by
  unfold genUnit
  polytime

@[fun_prop] theorem genUnit' {f : α → RingIn} (hf : ComputableInPolyTime f input encRingIn) :
    ComputableInPolyTime (fun a ↦ genUnit (f a)) input encNet :=
  genUnit_polytime.comp hf

theorem alignedB_polytime : ComputableInPolyTime alignedB encNet encBool := by
  unfold alignedB
  polytime

@[fun_prop] theorem alignedB' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ alignedB (f a)) input encBool :=
  alignedB_polytime.comp hf

theorem genChk_eq (Gx : MGraph) (ri : RingIn) : genChk Gx ri =
    (decide (ri.gs.length ≤ Gx.verts.length) && nodupB (linkEdges ri.gs) &&
      alignedB (genUnit ri) &&
      ri.gs.all fun g ↦ !g.var || (alignedB g.net && g.net.inc.all fun j ↦
        decide (j.edge < Gx.edges.length) && decide (j.port ∈ Gx.verts) &&
          decide (j.far ∈ ri.cyc))) := by
  rw [genChk, nodupB_eq]
  rfl

theorem genChk_polytime : ComputableInPolyTime (fun p : MGraph × RingIn ↦ genChk p.1 p.2)
    (encPair encMGraph encRingIn) encBool := by
  simp only [genChk_eq]
  have h1 := alignedB_polytime
  have h2 := genUnit_polytime
  unfold nodupB
  polytime

@[fun_prop] theorem genChk' {f : α → MGraph} {g : α → RingIn}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encRingIn) :
    ComputableInPolyTime (fun a ↦ genChk (f a) (g a)) input encBool :=
  genChk_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The generic candidate -/

/-- `normSol` on unary multiplicities. -/
theorem normSolU_polytime : ComputableInPolyTime normSol encUnaryList encSol := by
  unfold normSol normM
  polytime

@[fun_prop] theorem normSolU' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ normSol (f a)) input encSol :=
  normSolU_polytime.comp hf

theorem padL_polytime : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ padL p.1 p.2)
    (encPair encUnary encUnaryList) encUnaryList := by
  unfold padL
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem padL' {f : α → ℕ} {g : α → List ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ padL (f a) (g a)) input encUnaryList :=
  padL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem normGrp_polytime : ComputableInPolyTime (fun p : ℕ × Group ↦ normGrp p.1 p.2)
    (encPair encUnary encGroup) encGroup := by
  unfold normGrp
  have := padL_polytime
  have := normSolU_polytime
  polytime

theorem riN_polytime : ComputableInPolyTime (fun p : MGraph × RingIn ↦ riN p.1 p.2)
    (encPair encMGraph encRingIn) encRingIn := by
  unfold riN
  have := normGrp_polytime
  polytime

@[fun_prop] theorem riN' {f : α → MGraph} {g : α → RingIn}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encRingIn) :
    ComputableInPolyTime (fun a ↦ riN (f a) (g a)) input encRingIn :=
  riN_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem genNet_polytime : ComputableInPolyTime genNet encRingIn encNet := by
  unfold genNet
  exact combine' genUnit_polytime (by polytime)

@[fun_prop] theorem genNet' {f : α → RingIn} (hf : ComputableInPolyTime f input encRingIn) :
    ComputableInPolyTime (fun a ↦ genNet (f a)) input encNet :=
  genNet_polytime.comp hf

theorem genC_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : MGraph × RingIn ↦ genC A p.1 p.2)
      (encPair encMGraph encRingIn) encRes := by
  unfold genC
  exact closedResN' hA (fst _ _) (genNet' (riN' (fst _ _) (snd _ _)))

@[fun_prop] theorem genC' {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) {f : α → MGraph}
    {g : α → RingIn} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encRingIn) :
    ComputableInPolyTime (fun a ↦ genC A (f a) (g a)) input encRes :=
  (genC_polytime hA).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The network of a configuration -/

theorem deltaOf_eq (m : List ℕ) : deltaOf m = fixDelta m := rfl

theorem binNames_eq (tag k : ℕ) (bins : List Bin) :
    binNames tag k bins = (bins.zip (List.range bins.length)).map fun p ↦
      (p.1, freshName tag (k + p.2)) := by
  unfold binNames
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getElem_zip]
  simp only [List.length_map, List.length_range] at h₁
  rw [List.getD_eq_getElem _ _ h₁]

theorem binRules_polytime : ComputableInPolyTime binRules (encList (encPair encBin encUnary))
    (encList encRule) := by
  unfold binRules
  simp only [deltaOf_eq]
  polytime

theorem binNet_eq (ri : RingIn) (cf : Cfg) : binNet ri cf =
    { H := ⟨(List.range ri.cyc.length).map fun i ↦ Nat.pair (getDN ri.cyc i) i,
        (List.range ri.cyc.length).map (fun i ↦ (Nat.pair (getDN ri.cyc i) i,
          Nat.pair (getDN ri.cyc ((i + 1) % ri.cyc.length)) ((i + 1) % ri.cyc.length))) ++
        cf.bins.map fun b ↦ (Nat.pair (getDN ri.cyc b.x) b.x, Nat.pair (getDN ri.cyc b.y) b.y)⟩
      aux := Circle.names ri.tag 0 ri.cyc.length ++
        (List.range cf.bins.length).map fun t ↦ freshName ri.tag (ri.cyc.length + t)
      inc := ri.inc
      att := ri.inc.map fun j ↦
        Nat.pair (getDN ri.cyc (ri.cyc.idxOf j.port)) (ri.cyc.idxOf j.port)
      ext := ri.inc.map fun j ↦ extName j.edge
      c0 := 2 * (ri.cyc.length : ℚ) - 4 + cf.fixd.sum + (cf.bins.map fun b ↦ (b.m0.sum : ℚ)).sum
      cAux := List.replicate ri.cyc.length (4 / (ri.cyc.length : ℚ) - 1) ++
        cf.bins.map fun b ↦ (b.m1.sum : ℚ) - b.m0.sum
      cExt := List.replicate ri.inc.length 0
      rules := Circle.rules ri.tag 0 ri.cyc.length ri.ces ++
        binRules (binNames ri.tag ri.cyc.length cf.bins) ++ [Rule.const (fixDelta cf.fixd)] } := by
  unfold binNet
  rw [map_getD_range cf.bins (fun b ↦ (cv ri b.x, cv ri b.y)) Bin.dflt,
    map_getD_range cf.bins (fun b ↦ (b.C1 : ℚ) - b.C0) Bin.dflt]
  rfl

end CP

open CP in
/-- **The network of a configuration is computable in polynomial time.** -/
theorem binNet_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ binNet p.1 p.2)
    (encPair encRingIn encCfg) encNet := by
  simp only [binNet_eq, binNames_eq]
  have := unary_pair
  have h1 : ComputableInPolyTime (fun p : RingIn × Cfg ↦
      ((List.range p.1.cyc.length).map fun i ↦ Nat.pair (getDN p.1.cyc i) i))
      (encPair encRingIn encCfg) encUnaryList := by polytime
  have h2 : ComputableInPolyTime (fun p : RingIn × Cfg ↦
      (List.range p.1.cyc.length).map (fun i ↦ (Nat.pair (getDN p.1.cyc i) i,
          Nat.pair (getDN p.1.cyc ((i + 1) % p.1.cyc.length)) ((i + 1) % p.1.cyc.length))) ++
        p.2.bins.map fun b ↦
          (Nat.pair (getDN p.1.cyc b.x) b.x, Nat.pair (getDN p.1.cyc b.y) b.y))
      (encPair encRingIn encCfg) (encList (encPair encUnary encUnary)) := by polytime
  have h3 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ Circle.names p.1.tag 0 p.1.cyc.length ++
      (List.range p.2.bins.length).map fun t ↦ freshName p.1.tag (p.1.cyc.length + t))
      (encPair encRingIn encCfg) encUnaryList := by polytime
  have h4 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ p.1.inc.map fun j ↦
      Nat.pair (getDN p.1.cyc (p.1.cyc.idxOf j.port)) (p.1.cyc.idxOf j.port))
      (encPair encRingIn encCfg) encUnaryList := by polytime
  have h5 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ 2 * (p.1.cyc.length : ℚ) - 4 +
      p.2.fixd.sum + (p.2.bins.map fun b ↦ (b.m0.sum : ℚ)).sum)
      (encPair encRingIn encCfg) encRat := by polytime
  have h6 : ComputableInPolyTime (fun p : RingIn × Cfg ↦
      List.replicate p.1.cyc.length (4 / (p.1.cyc.length : ℚ) - 1) ++
        p.2.bins.map fun b ↦ (b.m1.sum : ℚ) - b.m0.sum)
      (encPair encRingIn encCfg) (encList encRat) := by polytime
  have h7 : ComputableInPolyTime (fun p : RingIn × Cfg ↦
      Circle.rules p.1.tag 0 p.1.cyc.length p.1.ces ++
        binRules ((p.2.bins.zip (List.range p.2.bins.length)).map fun q ↦
          (q.1, freshName p.1.tag (p.1.cyc.length + q.2))) ++ [Rule.const (fixDelta p.2.fixd)])
      (encPair encRingIn encCfg) (encList encRule) := by
    have := binRules_polytime
    polytime
  have h8 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ p.1.inc.map fun j ↦ extName j.edge)
      (encPair encRingIn encCfg) encUnaryList := by polytime
  have h9 : ComputableInPolyTime (fun p : RingIn × Cfg ↦
      (List.replicate p.1.inc.length 0 : List ℚ))
      (encPair encRingIn encCfg) (encList encRat) := by polytime
  have h10 : ComputableInPolyTime (fun p : RingIn × Cfg ↦ p.1.inc)
      (encPair encRingIn encCfg) (encList encInc) := by polytime
  refine encNet_mk_polyTime ?_ h3 h10 h4 h8 h5 h6 h9 h7
  polytime

namespace CP

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop] theorem binNet' {f : α → RingIn} {g : α → Cfg}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ binNet (f a) (g a)) input encNet :=
  binNet_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The closed solution of Lemma 6.12 -/

/-- The arc `lo, …, hi − 1` as a test. -/
def arcB (lo hi i : ℕ) : Bool := decide (lo ≤ i) && decide (i < hi)

/-- The first entry of `l`, or `k` if it is empty. -/
def firstL (k : ℕ) (l : List ℕ) : ℕ := getDN (l ++ [k]) 0

theorem cnt_eq_cp (ri : RingIn) (J : ℕ → Bool) :
    ri.cnt J = ((List.range ri.k).filter J).length := by
  unfold RingIn.cnt
  induction ri.k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : J n <;> simp [h]

theorem firstIdx_eq_cp (p : ℕ → Bool) (n : ℕ) :
    RingIn.firstIdx p n = firstL n ((List.range n).filter p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [RingIn.firstIdx, ih, firstL, getDN, List.range_succ, List.filter_append]
    rcases hl : (List.range n).filter p with _ | ⟨a, l⟩
    · have hn : ¬ ([n].getD 0 0 < n) := by simp
      simp only [List.nil_append, hn, ↓reduceIte]
      cases h : p n <;> simp [h]
    · have ha : a ∈ (List.range n).filter p := hl ▸ List.mem_cons_self
      have ha' : a < n := List.mem_range.1 (List.mem_filter.1 ha).1
      simp [ha']

/-- The shorter-join realization of the arc `lo, …, hi − 1` at position `i`. -/
def circAt (k lo hi i : ℕ) : ℕ :=
  if 2 * ((List.range k).filter (arcB lo hi)).length ≤ k then
    (if arcB lo hi i then
      (if i == firstL k ((List.range k).filter (arcB lo hi)) then 0 else 2) else 1)
  else
    (if !arcB lo hi i then
      (if i == firstL k ((List.range k).filter fun j ↦ !arcB lo hi j) then 0 else 2) else 1)

theorem circMin_arcJ (ri : RingIn) (lo hi i : ℕ) :
    ri.circMin (arcJ lo hi) i = circAt ri.k lo hi i := by
  have e : arcJ lo hi = arcB lo hi := by
    funext j; simp [arcJ, arcB]
  rw [e]
  unfold RingIn.circMin RingIn.circA RingIn.circZ circAt
  rw [cnt_eq_cp, firstIdx_eq_cp, firstIdx_eq_cp]
  by_cases h : 2 * ((List.range ri.k).filter (arcB lo hi)).length ≤ ri.k
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]

/-- The link of the closed solution is on. -/
def betaB (k : ℕ) (cf : Cfg) : Bool :=
  !cf.bins.isEmpty && decide ((cf.bins.headD Bin.dflt).m1.sum + (cf.bins.headD Bin.dflt).dist k <
    (cf.bins.headD Bin.dflt).m0.sum + 2)

theorem closedβ_eq (k : ℕ) (cf : Cfg) : cf.closedβ k = betaB k cf := by
  unfold Cfg.closedβ betaB
  cases cf.bins with
  | nil => rfl
  | cons b bs =>
    change decide _ = (!false && decide (b.m1.sum + b.dist k < b.m0.sum + 2))
    rw [Bool.not_false, Bool.true_and, decide_eq_decide]
    unfold Bin.C0 Bin.C1
    omega

/-- The circle multiplicities of the closed solution, at the positions of the steps. -/
def ccL (ri : RingIn) (cf : Cfg) : List ℕ :=
  (List.range ri.ces.length).map fun i ↦
    if betaB ri.k cf then
      circAt ri.k (cf.bins.headD Bin.dflt).lo (cf.bins.headD Bin.dflt).hi i
    else 1

theorem closedCirc_eq (ri : RingIn) (cf : Cfg) (i : ℕ) :
    cf.closedCirc ri i = if betaB ri.k cf then
      circAt ri.k (cf.bins.headD Bin.dflt).lo (cf.bins.headD Bin.dflt).hi i
    else 1 := by
  rw [← closedβ_eq]
  unfold Cfg.closedCirc
  cases h : cf.bins with
  | nil => simp [Cfg.closedβ, h]
  | cons b bs =>
    change (if cf.closedβ ri.k then ri.circMin (arcJ b.lo b.hi) else fun _ ↦ 1) i = _
    simp only [List.headD_cons]
    split_ifs
    · exact circMin_arcJ ri _ _ i
    · rfl

/-- A circle multiset given by its multiplicities at the positions of the steps. -/
def circSolL (n : ℕ) (ces cl : List ℕ) : List ℕ :=
  (List.range n).map fun e ↦ if ces.contains e then getDN cl (ces.idxOf e) else 0

theorem circSol_eq (ri : RingIn) (n : ℕ) (c : ℕ → ℕ) :
    ri.circSol n c = circSolL n ri.ces ((List.range ri.ces.length).map c) := by
  unfold RingIn.circSol circSolL
  refine List.map_congr_left fun e _ ↦ ?_
  by_cases he : e ∈ ri.ces
  · have hi := List.idxOf_lt_length_of_mem he
    simp only [he, ↓reduceIte, List.contains_iff_mem, getDN]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  · simp [he]

/-- The link part of the closed solution (without a link, the empty list, read as zeros). -/
def binPartC (cf : Cfg) (β : Bool) : List ℕ :=
  if β then (cf.bins.headD Bin.dflt).m1 else (cf.bins.headD Bin.dflt).m0

/-- `addL` with its entries read by `getDN`. -/
def addLC (n : ℕ) (a b : List ℕ) : List ℕ := (List.range n).map fun i ↦ getDN a i + getDN b i

theorem addL_congr_right {n : ℕ} {a b b' : List ℕ} (h : ∀ i, b.getD i 0 = b'.getD i 0) :
    addL n a b = addL n a b' := by
  unfold addL
  exact List.map_congr_left fun i _ ↦ by rw [h i]

theorem closedRealL_eq (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    closedRealL Gx ri cf = addLC Gx.edges.length
      (circSolL Gx.edges.length ri.ces (ccL ri cf))
      (addLC Gx.edges.length cf.fixd (binPartC cf (betaB ri.k cf))) := by
  unfold closedRealL
  rw [circSol_eq, closedβ_eq]
  have hc : (List.range ri.ces.length).map (cf.closedCirc ri) = ccL ri cf := by
    unfold ccL
    exact List.map_congr_left fun i _ ↦ closedCirc_eq ri cf i
  rw [hc]
  have hb : ∀ i, (binPartL cf Gx.edges.length (betaB ri.k cf)).getD i 0 =
      (binPartC cf (betaB ri.k cf)).getD i 0 := by
    intro i
    unfold binPartL binPartC
    cases cf.bins with
    | nil => cases betaB ri.k cf <;> simp [Bin.dflt]
    | cons b bs => cases betaB ri.k cf <;> rfl
  rw [addL_congr_right hb]
  rfl

theorem arcB_polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ ↦ arcB p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary encUnary)) encBool := by
  unfold arcB
  polytime

@[fun_prop] theorem arcB' {f g h : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ arcB (f a) (g a) (h a)) input encBool :=
  arcB_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem firstL_polytime : ComputableInPolyTime (fun p : ℕ × List ℕ ↦ firstL p.1 p.2)
    (encPair encUnary encUnaryList) encUnary := by
  unfold firstL
  polytime

@[fun_prop] theorem firstL' {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ firstL (f a) (g a)) input encUnary :=
  firstL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem circAt_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ circAt p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)) encUnary := by
  unfold circAt
  polytime

@[fun_prop] theorem circAt' {f g h i : α → ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ circAt (f a) (g a) (h a) (i a)) input encUnary :=
  circAt_polytime.comp (g := fun a ↦ ((f a, g a), (h a, i a))) ((hf.prod hg).prod (hh.prod hi))

theorem betaB_polytime : ComputableInPolyTime (fun p : ℕ × Cfg ↦ betaB p.1 p.2)
    (encPair encUnary encCfg) encBool := by
  unfold betaB Bin.dist Bin.lo Bin.hi
  polytime

@[fun_prop] theorem betaB' {f : α → ℕ} {g : α → Cfg} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ betaB (f a) (g a)) input encBool :=
  betaB_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem ccL_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ ccL p.1 p.2)
    (encPair encRingIn encCfg) encUnaryList := by
  unfold ccL Bin.lo Bin.hi RingIn.k
  polytime

theorem circSolL_polytime :
    ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ circSolL p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnaryList encUnaryList)) encUnaryList := by
  unfold circSolL
  polytime

@[fun_prop] theorem circSolL' {f : α → ℕ} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ circSolL (f a) (g a) (h a)) input encUnaryList :=
  circSolL_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem addLC_polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × List ℕ ↦ addLC p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnaryList encUnaryList)) encUnaryList := by
  unfold addLC
  polytime

@[fun_prop] theorem addLC' {f : α → ℕ} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ addLC (f a) (g a) (h a)) input encUnaryList :=
  addLC_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem binPartC_polytime : ComputableInPolyTime (fun p : Cfg × Bool ↦ binPartC p.1 p.2)
    (encPair encCfg encBool) encUnaryList := by
  unfold binPartC
  polytime

@[fun_prop] theorem binPartC' {f : α → Cfg} {g : α → Bool}
    (hf : ComputableInPolyTime f input encCfg)
    (hg : ComputableInPolyTime g input encBool) :
    ComputableInPolyTime (fun a ↦ binPartC (f a) (g a)) input encUnaryList :=
  binPartC_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem closedRealL_polytime :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ closedRealL p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) encUnaryList := by
  simp only [closedRealL_eq]
  have := ccL_polytime
  unfold RingIn.k
  polytime

/-! ### The far-row test -/

theorem two_le_length_dedup_cp (l : List ℕ) :
    2 ≤ l.dedup.length ↔ (l.any fun x ↦ x != getDN l 0) = true := by
  simp only [List.any_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    rcases l with _ | ⟨a, t⟩
    · simp at h
    · by_contra hc
      push Not at hc
      have hsub : (a :: t).dedup ⊆ [a] := fun x hx ↦ by
        have := hc x (List.mem_dedup.1 hx)
        simp [getDN] at this
        simp [this]
      have := (List.nodup_dedup (a :: t)).length_le_of_subset hsub
      simp at this
      omega
  · rintro ⟨x, hx, hne⟩
    rcases l with _ | ⟨a, t⟩
    · simp at hx
    · simp only [getDN, List.getD_cons_zero] at hne
      have h1 : a ∈ (a :: t).dedup := List.mem_dedup.2 List.mem_cons_self
      have h2 : x ∈ (a :: t).dedup := List.mem_dedup.2 hx
      by_contra hc
      push Not at hc
      rcases hd : (a :: t).dedup with _ | ⟨u, _ | ⟨w, r⟩⟩
      · rw [hd] at h1; simp at h1
      · rw [hd] at h1 h2; simp at h1 h2; exact hne (h2.trans h1.symm)
      · rw [hd] at hc; simp at hc

/-- The configuration has no binary link. -/
def noBins (cf : Cfg) : Bool := cf.bins.isEmpty

theorem noBins_polytime : ComputableInPolyTime noBins encCfg encBool := by
  unfold noBins
  polytime

@[fun_prop] theorem noBins' {f : α → Cfg} (hf : ComputableInPolyTime f input encCfg) :
    ComputableInPolyTime (fun a ↦ noBins (f a)) input encBool :=
  noBins_polytime.comp hf

/-- The integer cost bound of Lemma 6.12 plus `2`, as a natural number without `match`. -/
def twoN (k : ℕ) (cf : Cfg) : ℕ :=
  if noBins cf then k + cf.fixd.sum + 2
  else k + cf.fixd.sum + min ((cf.bins.headD Bin.dflt).m0.sum + 2)
    ((cf.bins.headD Bin.dflt).m1.sum + (cf.bins.headD Bin.dflt).dist k)

theorem twoC_eq_cp (k : ℕ) (cf : Cfg) : (cf.twoC k : ℚ) = (twoN k cf : ℚ) - 2 := by
  have h : cf.twoC k = (twoN k cf : ℤ) - 2 := by
    unfold Cfg.twoC twoN noBins
    cases cf.bins with
    | nil => simp only [List.isEmpty_nil, ↓reduceIte]; push_cast; ring
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bin.C0,
        Bin.C1]
      omega
  rw [h]
  push_cast
  ring

theorem farB_eq (ri : RingIn) (cf : Cfg) : farB ri cf =
    ((decide (6 ≤ ri.k) &&
      ((ri.inc.map Inc.port).any fun x ↦ x != getDN (ri.inc.map Inc.port) 0)) &&
      !decide ((twoN ri.k cf : ℚ) - 2 ≤ 4 / 3 * (ri.k : ℚ) + cf.F - 2)) := by
  have h : decide (2 ≤ ri.ports.length) =
      (ri.inc.map Inc.port).any fun x ↦ x != getDN (ri.inc.map Inc.port) 0 := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact two_le_length_dedup_cp _
  unfold farB
  rw [h, twoC_eq_cp]

theorem value_polytime_cp : ComputableInPolyTime Net.value encNet encRat := by
  unfold Net.value
  polytime

@[fun_prop] theorem value_cp' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).value) input encRat :=
  value_polytime_cp.comp hf

theorem charge_polytime_cp : ComputableInPolyTime Group.charge encGroup encRat := by
  unfold Group.charge
  polytime

@[fun_prop] theorem charge_cp' {f : α → Group} (hf : ComputableInPolyTime f input encGroup) :
    ComputableInPolyTime (fun a ↦ (f a).charge) input encRat :=
  charge_polytime_cp.comp hf

theorem cfgF_polytime : ComputableInPolyTime Cfg.F encCfg encRat := by
  unfold Cfg.F Bin.val Bin.C0 Bin.C1
  polytime

@[fun_prop] theorem cfgF' {f : α → Cfg} (hf : ComputableInPolyTime f input encCfg) :
    ComputableInPolyTime (fun a ↦ (f a).F) input encRat :=
  cfgF_polytime.comp hf

theorem twoN_polytime : ComputableInPolyTime (fun p : ℕ × Cfg ↦ twoN p.1 p.2)
    (encPair encUnary encCfg) encUnary := by
  unfold twoN Bin.dist Bin.lo Bin.hi
  polytime

@[fun_prop] theorem twoN' {f : α → ℕ} {g : α → Cfg} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ twoN (f a) (g a)) input encUnary :=
  twoN_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem farB_polytime : ComputableInPolyTime (fun p : RingIn × Cfg ↦ farB p.1 p.2)
    (encPair encRingIn encCfg) encBool := by
  simp only [farB_eq]
  unfold RingIn.k
  polytime

@[fun_prop] theorem farB' {f : α → RingIn} {g : α → Cfg}
    (hf : ComputableInPolyTime f input encRingIn) (hg : ComputableInPolyTime g input encCfg) :
    ComputableInPolyTime (fun a ↦ farB (f a) (g a)) input encBool :=
  farB_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The candidates with at most two used sites -/

theorem binCand_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ binCand A p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) encRes := by
  unfold binCand
  exact closedResN' hA (fst _ _ |>.comp (fst _ _))
    (binNet' (snd _ _ |>.comp (fst _ _)) (snd _ _))

theorem c52_polytime {A : JoinQuery → Option (List Bool)}
    (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (MGraph × RingIn) × Cfg ↦ c52 A p.1.1 p.1.2 p.2)
      (encPair (encPair encMGraph encRingIn) encCfg) encRes := by
  unfold c52
  have h1 := binCand_polytime hA
  have h2 := closedRealL_polytime
  polytime

end CP

end Ring

end GraphicTSP
