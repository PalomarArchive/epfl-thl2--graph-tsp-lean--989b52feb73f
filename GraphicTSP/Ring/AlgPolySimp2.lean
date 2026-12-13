module

public import GraphicTSP.Ring.AlgPolySimp1

/-!
# The ring algorithm: the parts of a group step in polynomial time
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph Mass

namespace Ring

namespace SP

variable {α : Type} {input : α ↪ List Bool}

/-! ### Far ends -/

theorem farD_polytime : ComputableInPolyTime farD encNet encUnary := by
  unfold farD
  polytime

@[fun_prop] theorem farD' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ farD (f a)) input encUnary :=
  farD_polytime.comp hf

theorem find?_getD_sp {β γ : Type} (l : List β) (p : β → Bool) (f : β → γ) (d : γ) :
    ((l.find? p).map f).getD d = ((l.filter p).map f).headD d := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.filter_cons]
    cases p a
    · exact ih
    · rfl

theorem farE_eq (N : Net) :
    farE N = ((N.inc.filter fun j ↦ j.far != farD N).map Inc.far).headD (farD N) :=
  find?_getD_sp _ _ _ _

theorem farE_polytime : ComputableInPolyTime farE encNet encUnary := by
  rw [show farE = fun N ↦ ((N.inc.filter fun j ↦ j.far != farD N).map Inc.far).headD (farD N)
    from funext farE_eq]
  polytime

@[fun_prop] theorem farE' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ farE (f a)) input encUnary :=
  farE_polytime.comp hf

theorem twoFar_polytime : ComputableInPolyTime twoFar encNet encBool := by
  unfold twoFar
  polytime

@[fun_prop] theorem twoFar' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ twoFar (f a)) input encBool :=
  twoFar_polytime.comp hf

/-! ### Selections as name lists -/

/-- The names selected by `selOf N l`. -/
def selNames (N : Net) (l : List Bool) : List ℕ := (N.aux ++ N.ext).filter (selOf N l)

theorem selOf_eq_listSel (N : Net) (l : List Bool) : selOf N l = Net.listSel (selNames N l) := by
  funext s
  have key : Net.listSel (selNames N l) s = (decide (s ∈ N.aux ++ N.ext) && selOf N l s) := by
    rw [Bool.eq_iff_iff, Net.listSel_iff, selNames, List.mem_filter]
    simp
  rw [key]
  by_cases hs : s ∈ N.aux ++ N.ext
  · simp [hs]
  · have h1 : s ∉ N.aux := fun h ↦ hs (List.mem_append_left _ h)
    have h2 : s ∉ N.ext := fun h ↦ hs (List.mem_append_right _ h)
    simp [selOf, h1, h2]

theorem selNames_polytime : ComputableInPolyTime (fun p : Net × List Bool ↦ selNames p.1 p.2)
    (encPair encNet encBoolList) encUnaryList := by
  unfold selNames selOf
  simp only [getD_eq_getDB]
  polytime

@[fun_prop] theorem selNames' {f : α → Net} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encNet) (hg : ComputableInPolyTime g input encBoolList) :
    ComputableInPolyTime (fun a ↦ selNames (f a) (g a)) input encUnaryList :=
  selNames_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Attached realizations -/

/-- The attached realization of a variable group with designated link `0` and provision, for the
selection with true names `nm` (multiplicities in binary). -/
def grpSolL (n : ℕ) (g : Group) (nm : List ℕ) : List ℕ :=
  (List.range n).map fun i ↦ (Net.evalL g.net.rules nm i).toNat +
    (((g.net.inc.filter fun j ↦ nm.contains (extName j.edge)).map Inc.edge).count i +
      if !nm.contains (extName (g.net.inc.headD ⟨0, 0, 0⟩).edge) then
        2 * [(g.net.inc.headD ⟨0, 0, 0⟩).edge].count i else 0)

theorem getD_zero_inc_sp (l : List Inc) : l.getD 0 ⟨0, 0, 0⟩ = l.headD ⟨0, 0, 0⟩ := by
  cases l <;> rfl

theorem grpSol_listSel (Gx : MGraph) (g : Group) (nm : List ℕ) :
    grpSol Gx g (Net.listSel nm) 0 true = grpSolL Gx.edges.length g nm := by
  unfold grpSol grpSolL
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Net.realize, Net.evalRules_listSel, selLinks, provOn, dLink, getD_zero_inc_sp,
    Bool.true_and, Nat.add_assoc]
  rfl

theorem grpSolL_polytime : ComputableInPolyTime
    (fun p : (ℕ × Group) × List ℕ ↦ grpSolL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encGroup) encUnaryList) (encList encNat) := by
  unfold grpSolL
  polytime


/-! ### The join queries of one-site and two-site groups -/

theorem linkW_polytime : ComputableInPolyTime linkW encNet (encList encRat) := by
  unfold linkW
  polytime

@[fun_prop] theorem linkW' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ linkW (f a)) input (encList encRat) :=
  linkW_polytime.comp hf

theorem qOne_polytime : ComputableInPolyTime qOne encNet encJoinQuery := by
  unfold qOne wOne
  polytime

theorem root_eq_sp (N : Net) : root N = N.root := rfl

theorem splitAt_polytime : ComputableInPolyTime (fun p : Net × List Bool ↦ splitAt p.1 p.2)
    (encPair encNet encBoolList) encMGraph := by
  unfold splitAt
  simp only [root_eq_sp]
  polytime

theorem sideOf_polytime : ComputableInPolyTime sideOf encNet encBoolList := by
  unfold sideOf
  polytime

theorem qTwo_polytime : ComputableInPolyTime (fun p : Net × Bool ↦ qTwo p.1 p.2)
    (encPair encNet encBool) encJoinQuery := by
  have h1 := splitAt_polytime
  have h2 := sideOf_polytime
  unfold qTwo wTwo
  polytime

/-- The names selected by the one-site selection. -/
def oneNames (A : JoinQuery → Option (List Bool)) (N : Net) : List ℕ :=
  selNames N ((A (qOne N)).getD [])

/-- The names selected by the two-site selection at parity `β`. -/
def twoNames (A : JoinQuery → Option (List Bool)) (N : Net) (β : Bool) : List ℕ :=
  selNames N ((A (qTwo N β)).getD [])

theorem selOne_eq (A : JoinQuery → Option (List Bool)) (N : Net) :
    selOne A N = Net.listSel (oneNames A N) := selOf_eq_listSel _ _

theorem selTwo_eq (A : JoinQuery → Option (List Bool)) (N : Net) (β : Bool) :
    selTwo A N β = Net.listSel (twoNames A N β) := selOf_eq_listSel _ _

variable {A : JoinQuery → Option (List Bool)}

theorem oneNames_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (oneNames A) encNet encUnaryList := by
  have h1 := qOne_polytime
  unfold oneNames
  polytime

theorem twoNames_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : Net × Bool ↦ twoNames A p.1 p.2) (encPair encNet encBool)
      encUnaryList := by
  have h1 := qTwo_polytime
  unfold twoNames
  polytime


/-! ### Normalized sums -/

/-- The normalized sum of two multisets aligned with the `n` host edges. -/
def addN (n : ℕ) (a b : List ℕ) : List ℕ := normSol (addL n a b)

theorem normM_add_normM (x y : ℕ) : normM (x + normM y) = normM (x + y) := by
  rw [Nat.add_comm, normM_normM_add, Nat.add_comm]

theorem addN_normSol (n : ℕ) (a b : List ℕ) : addN n a (normSol b) = normSol (addL n a b) := by
  simp only [addN, normSol, addL, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  rw [← normSol, getD_normSol, normM_add_normM]

/-- Normalization of a unary multiset. -/
theorem normSolU_polytime : ComputableInPolyTime normSol encSol encSol :=
  normSol_polytime.comp (toBinaryList id')

@[fun_prop] theorem normSolU' {f : α → List ℕ} (hf : ComputableInPolyTime f input encSol) :
    ComputableInPolyTime (fun a ↦ normSol (f a)) input encSol :=
  normSolU_polytime.comp hf

theorem addL_polytime : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ addL p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encSol) encSol) encSol := by
  unfold addL
  simp only [getD_eq_getDN]
  polytime

theorem addN_polytime : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List ℕ ↦ addN p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary encSol) encSol) encSol :=
  normSolU_polytime.comp addL_polytime

@[fun_prop] theorem addN' {n : α → ℕ} {f g : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hf : ComputableInPolyTime f input encSol)
    (hg : ComputableInPolyTime g input encSol) :
    ComputableInPolyTime (fun a ↦ addN (n a) (f a) (g a)) input encSol :=
  addN_polytime.comp (g := fun a ↦ ((n a, f a), g a)) ((hn.prod hf).prod hg)

theorem normBin_polytime : ComputableInPolyTime normBin encBin encBin := by
  have e : normBin = fun b ↦ (⟨b.x, b.y, b.U, normSol b.m0, normSol b.m1⟩ : Bin) := rfl
  rw [e]
  polytime

@[fun_prop] theorem normBin' {f : α → Bin} (hf : ComputableInPolyTime f input encBin) :
    ComputableInPolyTime (fun a ↦ normBin (f a)) input encBin :=
  normBin_polytime.comp hf


/-! ### One normalized group step -/

/-- The normalized raw link of a two-site group (sites, vertices, normalized realizations). -/
def twoBinN (A : JoinQuery → Option (List Bool)) (n : ℕ) (ri : RingIn) (g : Group) : Bin :=
  ⟨ri.cyc.idxOf (farD g.net), ri.cyc.idxOf (farE g.net), g.U,
    normSol (grpSolL n g (twoNames A g.net false)), normSol (grpSolL n g (twoNames A g.net true))⟩

/-- The normalized step of a group, on list-level data. -/
def stepL (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg)
    (g : Group) : Cfg :=
  if g.var then
    if farE g.net = farD g.net then
      ⟨cf.fixU ++ g.U,
        addN Gx.edges.length cf.fixd
          (normSol (grpSolL Gx.edges.length g (oneNames A g.net))),
        cf.bins.map normBin, cf.vars⟩
    else if twoFar g.net then
      if (grpSolL Gx.edges.length g (twoNames A g.net true)).sum <
          (grpSolL Gx.edges.length g (twoNames A g.net false)).sum then
        ⟨cf.fixU, normSol cf.fixd, twoBinN A Gx.edges.length ri g :: cf.bins.map normBin, cf.vars⟩
      else
        ⟨cf.fixU ++ g.U, addN Gx.edges.length cf.fixd (twoBinN A Gx.edges.length ri g).m0,
          cf.bins.map normBin, cf.vars⟩
    else ⟨cf.fixU, normSol cf.fixd, cf.bins.map normBin, g :: cf.vars⟩
  else ⟨cf.fixU ++ g.U, addN Gx.edges.length cf.fixd g.fix, cf.bins.map normBin, cf.vars⟩

theorem twoBin_eq (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (g : Group) :
    twoBin A Gx ri g = ⟨ri.cyc.idxOf (farD g.net), ri.cyc.idxOf (farE g.net), g.U,
      grpSolL Gx.edges.length g (twoNames A g.net false),
      grpSolL Gx.edges.length g (twoNames A g.net true)⟩ := by
  simp only [twoBin, selTwo_eq, grpSol_listSel]

theorem normBin_twoBin (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (g : Group) : normBin (twoBin A Gx ri g) = twoBinN A Gx.edges.length ri g := by
  rw [twoBin_eq]; rfl

theorem addStep_eq (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg)
    (g : Group) : addStep A Gx ri cf g = stepL A Gx ri cf g := by
  unfold addStep addGroup stepL
  have hC0 : (twoBin A Gx ri g).C0 = (grpSolL Gx.edges.length g (twoNames A g.net false)).sum := by
    rw [twoBin_eq]; rfl
  have hC1 : (twoBin A Gx ri g).C1 = (grpSolL Gx.edges.length g (twoNames A g.net true)).sum := by
    rw [twoBin_eq]; rfl
  rw [hC0, hC1]
  split_ifs
  · simp only [preNorm, addN_normSol, selOne_eq, grpSol_listSel]
  · simp only [preNorm, List.map_cons, normBin_twoBin]
  · have e : (twoBinN A Gx.edges.length ri g).m0 =
        normSol (grpSolL Gx.edges.length g (twoNames A g.net false)) := rfl
    simp only [preNorm, e, addN_normSol, twoBin_eq]
  · rfl
  · rfl


/-! ### The step in polynomial time -/

@[fun_prop] theorem grpSolL' {n : α → ℕ} {g : α → Group} {nm : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hg : ComputableInPolyTime g input encGroup)
    (hnm : ComputableInPolyTime nm input encUnaryList) :
    ComputableInPolyTime (fun a ↦ grpSolL (n a) (g a) (nm a)) input (encList encNat) :=
  grpSolL_polytime.comp (g := fun a ↦ ((n a, g a), nm a)) ((hn.prod hg).prod hnm)

@[fun_prop] theorem oneNames' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ oneNames A (f a)) input encUnaryList :=
  (oneNames_polytime hA).comp hf

@[fun_prop] theorem twoNames' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {f : α → Net} {b : α → Bool} (hf : ComputableInPolyTime f input encNet)
    (hb : ComputableInPolyTime b input encBool) :
    ComputableInPolyTime (fun a ↦ twoNames A (f a) (b a)) input encUnaryList :=
  (twoNames_polytime hA).comp (g := fun a ↦ (f a, b a)) (hf.prod hb)

theorem twoBinN_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : (ℕ × RingIn) × Group ↦ twoBinN A p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRingIn) encGroup) encBin := by
  unfold twoBinN
  polytime

@[fun_prop] theorem twoBinN' (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList))
    {n : α → ℕ} {r : α → RingIn} {g : α → Group} (hn : ComputableInPolyTime n input encUnary)
    (hr : ComputableInPolyTime r input encRingIn) (hg : ComputableInPolyTime g input encGroup) :
    ComputableInPolyTime (fun a ↦ twoBinN A (n a) (r a) (g a)) input encBin :=
  (twoBinN_polytime hA).comp (g := fun a ↦ ((n a, r a), g a)) ((hn.prod hr).prod hg)

theorem stepL_polytime (hA : ComputableInPolyTime A encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime (fun p : ((MGraph × RingIn) × Cfg) × Group ↦
      stepL A p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encMGraph encRingIn) encCfg) encGroup) encCfg := by
  unfold stepL
  polytime


end SP

end Ring

end GraphicTSP
