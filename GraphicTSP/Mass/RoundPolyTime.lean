module

public import GraphicTSP.Mass.Menu
public import GraphicTSP.Mass.CombinePolyTime
public import GraphicTSP.Block.TreePolyTime
public import GraphicTSP.Covers.UnitsPolyTime.Basic
public import GraphicTSP.Found.Graph.OpsPolyTime
public import GraphicTSP.Block.CirclePolyTime

/-!
# The unit-level functions of the rounding in polynomial time

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
unit-level functions of `Mass/Walk.lean`, `Mass/Facts.lean`, `Mass/UnitNets.lean`,
`Mass/Round.lean`, `Mass/RingUnit.lean`, `Mass/Fold.lean`, `Mass/Small.lean` and `Mass/Menu.lean`.
Each function `foo` has a certificate `foo_polytime` on the tuple of its arguments and a
composable `@[fun_prop]` form `foo'`. Numbers (vertices, edges, units, tags) are unary. All
declarations are in the sub-namespace `GraphicTSP.Mass.RPT`.

* **The walk of a unit**: `edgeIdx` (componentwise comparisons, `findIdx` as `idxOf`), `noLoops`,
  `UnitW.steps`, `uSteps`, `uRoot`, `fvFlags`, `uFlags`, `uEdges`.
* **Units, pieces, host, incidences**: `unitAt`, `List.dedup` (`rpt_dedup_eq`, a filter over the
  positions), `UnitW.V`, `Cover.V`, `pieceC` (through `BlockTree.descSet`), `UnitW.artSteps`,
  `Cover.artEdges`, `hostOf`, `crosses`, `incAt`, `incOf`.
* **Networks**: `treeNet`, `stepUse'` (for a selection computed from the input), `linkIncs`,
  `unitNet`, `tcNet`, and the normalized tree-credit result `normRes (tcRes J …)`
  (`tcResN_polytime`, through `closedResN`).
* **The ring input, fixed groups**: `ringIn`, `cleanG`.
* **Values and tests**: `Net.value`, `Group.charge`, `Res.beta` (`rpt_beta_eq`, without `match`),
  `Res.eff`, `normRes` on unary multiplicities, `UnitW.k`, `UnitW.nv`, `UnitW.d`, `reqTopB`,
  `thirdsB`, `ownedB`, `kidB`, `groupsB`.
* **Menus**: `mixA`, `mixMenu`, `pick'` (for a test computed from the input).
-/

@[expose] public section

namespace GraphicTSP.Mass.RPT

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### The walk of a unit -/

theorem rpt_edgeIdx_eq (Gx : MGraph) (p : ℕ × ℕ) : edgeIdx Gx p =
    (Gx.edges.map fun q ↦ (q.1 == p.1 && q.2 == p.2) || (q.1 == p.2 && q.2 == p.1)).idxOf true :=
  findIdx_eq_idxOf_map _ _

theorem edgeIdx_polytime : ComputableInPolyTime (fun x : MGraph × (ℕ × ℕ) ↦ edgeIdx x.1 x.2)
    (encPair encMGraph encDart) encUnary := by
  simp only [rpt_edgeIdx_eq]
  polytime

@[fun_prop] theorem edgeIdx' {f : α → MGraph} {g : α → ℕ × ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encDart) :
    ComputableInPolyTime (fun a ↦ edgeIdx (f a) (g a)) input encUnary :=
  edgeIdx_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem noLoops_polytime : ComputableInPolyTime noLoops (encList encDart) (encList encDart) := by
  unfold noLoops
  polytime

@[fun_prop] theorem noLoops' {f : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ noLoops (f a)) input (encList encDart) :=
  noLoops_polytime.comp hf

theorem steps_polytime : ComputableInPolyTime UnitW.steps encUnitW (encList encDart) := by
  unfold UnitW.steps
  polytime

@[fun_prop] theorem steps' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ (f a).steps) input (encList encDart) :=
  steps_polytime.comp hf

theorem uSteps_polytime : ComputableInPolyTime uSteps encUnitW (encList encDart) := by
  unfold uSteps
  fun_prop

@[fun_prop] theorem uSteps' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ uSteps (f a)) input (encList encDart) :=
  uSteps_polytime.comp hf

theorem uRoot_polytime : ComputableInPolyTime uRoot encUnitW encUnary := by
  unfold uRoot
  exact listHeadDWithInput (by polytime) (const 0)

@[fun_prop] theorem uRoot' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ uRoot (f a)) input encUnary :=
  uRoot_polytime.comp hf

theorem fvFlags_polytime : ComputableInPolyTime (fun x : ℕ × List (ℕ × ℕ) ↦ fvFlags x.1 x.2)
    (encPair encUnary (encList encDart)) encBoolList := by
  unfold fvFlags
  polytime

@[fun_prop] theorem fvFlags' {f : α → ℕ} {g : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ fvFlags (f a) (g a)) input encBoolList :=
  fvFlags_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem uFlags_polytime : ComputableInPolyTime uFlags encUnitW encBoolList := by
  unfold uFlags
  fun_prop

@[fun_prop] theorem uFlags' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ uFlags (f a)) input encBoolList :=
  uFlags_polytime.comp hf

theorem uEdges_polytime : ComputableInPolyTime (fun x : MGraph × UnitW ↦ uEdges x.1 x.2)
    (encPair encMGraph encUnitW) encUnaryList := by
  unfold uEdges
  polytime

@[fun_prop] theorem uEdges' {f : α → MGraph} {g : α → UnitW}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnitW) :
    ComputableInPolyTime (fun a ↦ uEdges (f a) (g a)) input encUnaryList :=
  uEdges_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Units, pieces, the host graph and incidences -/

theorem unitAt_polytime : ComputableInPolyTime (fun x : Cover × ℕ ↦ unitAt x.1 x.2)
    (encPair encCover encUnary) encUnitW := by
  unfold unitAt
  exact listGetDWithInput (by polytime) (by polytime) _

@[fun_prop] theorem unitAt' {f : α → Cover} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encCover) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ unitAt (f a) (g a)) input encUnitW :=
  unitAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- `List.dedup` as a filter over the positions (an entry is kept when it does not occur later). -/
theorem rpt_dedup_eq (l : List ℕ) : l.dedup = ((List.range l.length).filter fun i ↦
    !(l.drop (i + 1)).contains (l.getD i 0)).map fun i ↦ l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    by_cases h : a ∈ l
    · simp [h, ih, Function.comp_def, List.dedup_cons_of_mem h]
    · simp [h, ih, Function.comp_def, List.dedup_cons_of_notMem h]

theorem dedup_polytime : ComputableInPolyTime (fun l : List ℕ ↦ l.dedup) encUnaryList
    encUnaryList := by
  simp only [rpt_dedup_eq, getD_eq_getDN]
  polytime

@[fun_prop] theorem dedup' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (f a).dedup) input encUnaryList :=
  dedup_polytime.comp hf

theorem unitV_polytime : ComputableInPolyTime UnitW.V encUnitW encUnaryList := by
  unfold UnitW.V
  exact dedup' (by polytime)

@[fun_prop] theorem unitV' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ (f a).V) input encUnaryList :=
  unitV_polytime.comp hf

theorem coverV_polytime : ComputableInPolyTime (fun x : Cover × ℕ ↦ x.1.V x.2)
    (encPair encCover encUnary) encUnaryList := by
  simp only [cover_V_eq]
  polytime

@[fun_prop] theorem coverV' {f : α → Cover} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encCover) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).V (g a)) input encUnaryList :=
  coverV_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem pieceC_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ ↦ pieceC x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encMGraph (encPair encCover encBTree)) encUnary) encUnaryList := by
  unfold pieceC
  polytime

@[fun_prop] theorem pieceC' {f : α → MGraph} {g : α → Cover} {h : α → BTree} {k : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ pieceC (f a) (g a) (h a) (k a)) input encUnaryList :=
  pieceC_polytime.comp (g := fun a ↦ ((f a, g a, h a), k a)) ((hf.prod (hg.prod hh)).prod hk)

theorem artSteps_polytime : ComputableInPolyTime UnitW.artSteps encUnitW (encList encDart) := by
  unfold UnitW.artSteps
  polytime

@[fun_prop] theorem artSteps' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ (f a).artSteps) input (encList encDart) :=
  artSteps_polytime.comp hf

theorem artEdges_polytime : ComputableInPolyTime Cover.artEdges encCover (encList encDart) := by
  unfold Cover.artEdges
  polytime

@[fun_prop] theorem artEdges' {f : α → Cover} (hf : ComputableInPolyTime f input encCover) :
    ComputableInPolyTime (fun a ↦ (f a).artEdges) input (encList encDart) :=
  artEdges_polytime.comp hf

theorem hostOf_polytime : ComputableInPolyTime (fun x : MGraph × Cover ↦ hostOf x.1 x.2)
    (encPair encMGraph encCover) encMGraph := by
  unfold hostOf
  polytime

@[fun_prop] theorem hostOf' {f : α → MGraph} {g : α → Cover}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover) :
    ComputableInPolyTime (fun a ↦ hostOf (f a) (g a)) input encMGraph :=
  hostOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem crosses_polytime : ComputableInPolyTime (fun x : (MGraph × List ℕ) × ℕ ↦
    crosses x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encUnaryList) encUnary) encBool := by
  unfold crosses
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop] theorem crosses' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ crosses (f a) (g a) (h a)) input encBool :=
  crosses_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem incAt_polytime : ComputableInPolyTime (fun x : (MGraph × List ℕ) × ℕ ↦
    incAt x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encUnaryList) encUnary) encInc := by
  unfold incAt
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop] theorem incAt' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ incAt (f a) (g a) (h a)) input encInc :=
  incAt_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem incOf_polytime : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ incOf x.1 x.2)
    (encPair encMGraph encUnaryList) (encList encInc) := by
  unfold incOf
  polytime

@[fun_prop] theorem incOf' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ incOf (f a) (g a)) input (encList encInc) :=
  incOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### The tree-credit network -/

/-- The arguments of `treeNet`: vertices, steps, host edges, tree flags, incidences, tag. -/
abbrev encTN : List ℕ × List (ℕ × ℕ) × List ℕ × List Bool × List Inc × ℕ ↪ List Bool :=
  encPair encUnaryList (encPair (encList encDart) (encPair encUnaryList (encPair encBoolList
    (encPair (encList encInc) encUnary))))

theorem treeNet_polytime : ComputableInPolyTime
    (fun x : List ℕ × List (ℕ × ℕ) × List ℕ × List Bool × List Inc × ℕ ↦
      treeNet x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) encTN encNet := by
  unfold treeNet
  simp only [getD_eq_getDB, getD_eq_getDN]
  polytime

@[fun_prop] theorem treeNet' {vs : α → List ℕ} {st : α → List (ℕ × ℕ)} {es : α → List ℕ}
    {tr : α → List Bool} {inc : α → List Inc} {t : α → ℕ}
    (hvs : ComputableInPolyTime vs input encUnaryList)
    (hst : ComputableInPolyTime st input (encList encDart))
    (hes : ComputableInPolyTime es input encUnaryList)
    (htr : ComputableInPolyTime tr input encBoolList)
    (hinc : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ treeNet (vs a) (st a) (es a) (tr a) (inc a) (t a)) input
      encNet :=
  treeNet_polytime.comp (g := fun a ↦ (vs a, st a, es a, tr a, inc a, t a))
    (hvs.prod (hst.prod (hes.prod (htr.prod (hinc.prod ht)))))

/-- The weight of a step under a selection `σ` computed in polynomial time from the input and the
name (the selection is a function, so only the composable form is stated). -/
@[fun_prop] theorem stepUse' {tr : α → List Bool} {t : α → ℕ} {σ : α → ℕ → Bool} {k : α → ℕ}
    (htr : ComputableInPolyTime tr input encBoolList) (ht : ComputableInPolyTime t input encUnary)
    (hσ : ComputableInPolyTime (fun p : α × ℕ ↦ σ p.1 p.2) (encPair input encUnary) encBool)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ stepUse (tr a) (t a) (σ a) (k a)) input encUnary := by
  have hs : ComputableInPolyTime (fun a ↦ σ a (freshName (t a) (k a))) input encBool :=
    hσ.comp (g := fun a ↦ (a, freshName (t a) (k a))) (id'.prod (by fun_prop))
  unfold stepUse
  simp only [getD_eq_getDB]
  polytime

/-! ### The tree-credit result of a unit -/

theorem linkIncs_polytime : ComputableInPolyTime linkIncs (encList encGroup) (encList encInc) := by
  unfold linkIncs
  polytime

@[fun_prop] theorem linkIncs' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ linkIncs (f a)) input (encList encInc) :=
  linkIncs_polytime.comp hf

theorem unitNet_polytime : ComputableInPolyTime
    (fun x : (MGraph × UnitW) × List Inc × ℕ ↦ unitNet x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encMGraph encUnitW) (encPair (encList encInc) encUnary)) encNet := by
  unfold unitNet
  fun_prop

@[fun_prop] theorem unitNet' {f : α → MGraph} {g : α → UnitW} {h : α → List Inc} {k : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnitW)
    (hh : ComputableInPolyTime h input (encList encInc))
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ unitNet (f a) (g a) (h a) (k a)) input encNet :=
  unitNet_polytime.comp (g := fun a ↦ ((f a, g a), h a, k a)) ((hf.prod hg).prod (hh.prod hk))

/-- The unit-level inputs `((G, C, T), w, gs)`. -/
abbrev encUIn : (MGraph × Cover × BTree) × ℕ × List Group ↪ List Bool :=
  encPair (encPair encMGraph (encPair encCover encBTree)) (encPair encUnary (encList encGroup))

theorem tcNet_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      tcNet x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn encNet := by
  unfold tcNet
  fun_prop

@[fun_prop] theorem tcNet' {f : α → MGraph} {g : α → Cover} {h : α → BTree} {k : α → ℕ}
    {l : α → List Group}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hk : ComputableInPolyTime k input encUnary)
    (hl : ComputableInPolyTime l input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ tcNet (f a) (g a) (h a) (k a) (l a)) input encNet :=
  tcNet_polytime.comp (g := fun a ↦ ((f a, g a, h a), k a, l a))
    ((hf.prod (hg.prod hh)).prod (hk.prod hl))

variable {J : JoinQuery → Option (List Bool)}

theorem normRes_tcRes_eq (J : JoinQuery → Option (List Bool)) (G : MGraph) (C : Cover)
    (T : BTree) (w : ℕ) (gs : List Group) :
    normRes (tcRes J G C T w gs) = closedResN J (hostOf G C) (combine (tcNet G C T w gs) gs) :=
  rfl

/-- **The normalized tree-credit result in polynomial time.** -/
theorem tcResN_polytime (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList)) :
    ComputableInPolyTime
      (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
        normRes (tcRes J x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)) encUIn encRes := by
  simp only [normRes_tcRes_eq]
  exact closedResN' hJ (by fun_prop) (by fun_prop)

@[fun_prop] theorem tcResN' (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    {f : α → MGraph} {g : α → Cover} {h : α → BTree} {k : α → ℕ} {l : α → List Group}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hk : ComputableInPolyTime k input encUnary)
    (hl : ComputableInPolyTime l input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ normRes (tcRes J (f a) (g a) (h a) (k a) (l a))) input
      encRes :=
  (tcResN_polytime hJ).comp (g := fun a ↦ ((f a, g a, h a), k a, l a))
    ((hf.prod (hg.prod hh)).prod (hk.prod hl))

/-! ### The ring input and fixed groups -/

theorem ringIn_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn encRingIn := by
  unfold ringIn
  fun_prop

@[fun_prop] theorem ringIn' {f : α → MGraph} {g : α → Cover} {h : α → BTree} {k : α → ℕ}
    {l : α → List Group}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hk : ComputableInPolyTime k input encUnary)
    (hl : ComputableInPolyTime l input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ ringIn (f a) (g a) (h a) (k a) (l a)) input encRingIn :=
  ringIn_polytime.comp (g := fun a ↦ ((f a, g a, h a), k a, l a))
    ((hf.prod (hg.prod hh)).prod (hk.prod hl))

theorem cleanG_polytime : ComputableInPolyTime cleanG encGroup encGroup := by
  unfold cleanG emptyNet
  polytime

@[fun_prop] theorem cleanG' {f : α → Group} (hf : ComputableInPolyTime f input encGroup) :
    ComputableInPolyTime (fun a ↦ cleanG (f a)) input encGroup :=
  cleanG_polytime.comp hf

/-! ### Values, charges and budgets -/

theorem value_polytime : ComputableInPolyTime Net.value encNet encRat := by
  unfold Net.value
  polytime

@[fun_prop] theorem value' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ (f a).value) input encRat :=
  value_polytime.comp hf

theorem charge_polytime : ComputableInPolyTime Group.charge encGroup encRat := by
  unfold Group.charge
  polytime

@[fun_prop] theorem charge' {f : α → Group} (hf : ComputableInPolyTime f input encGroup) :
    ComputableInPolyTime (fun a ↦ (f a).charge) input encRat :=
  charge_polytime.comp hf

theorem rpt_beta_eq (r : Res) : r.beta =
    if r.ty = .A then (if r.net.value + 4 / 3 ≤ ((r.closed.sum : ℕ) : ℚ) + 2 then
        ((r.closed.sum : ℕ) : ℚ) + 2 else r.net.value + 4 / 3)
    else if r.ty = .S then r.net.c0 + 4 / 3 else r.net.c0 + 5 / 3 := by
  unfold Res.beta
  rcases r with ⟨ty, net, closed, side, compat⟩
  cases ty <;> simp [max_def]

theorem beta_polytime : ComputableInPolyTime Res.beta encRes encRat := by
  rw [show Res.beta = _ from funext rpt_beta_eq]
  polytime

@[fun_prop] theorem beta' {f : α → Res} (hf : ComputableInPolyTime f input encRes) :
    ComputableInPolyTime (fun a ↦ (f a).beta) input encRat :=
  beta_polytime.comp hf

theorem eff_polytime : ComputableInPolyTime Res.eff encRes encRat := by
  unfold Res.eff
  polytime

@[fun_prop] theorem eff' {f : α → Res} (hf : ComputableInPolyTime f input encRes) :
    ComputableInPolyTime (fun a ↦ (f a).eff) input encRat :=
  eff_polytime.comp hf

/-! ### Normalized results on unary multiplicities -/

/-- Normalizing a result whose closed solution is written in unary (`encRes`). -/
theorem normRes_polytime : ComputableInPolyTime normRes encRes encRes := by
  unfold normRes normSol normM
  polytime

@[fun_prop] theorem normRes' {f : α → Res} (hf : ComputableInPolyTime f input encRes) :
    ComputableInPolyTime (fun a ↦ normRes (f a)) input encRes :=
  normRes_polytime.comp hf

/-! ### Runtime tests -/

theorem unitK_polytime : ComputableInPolyTime UnitW.k encUnitW encUnary := by
  unfold UnitW.k
  polytime

@[fun_prop] theorem unitK' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ (f a).k) input encUnary :=
  unitK_polytime.comp hf

theorem unitNv_polytime : ComputableInPolyTime UnitW.nv encUnitW encUnary := by
  unfold UnitW.nv
  polytime

@[fun_prop] theorem unitNv' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ (f a).nv) input encUnary :=
  unitNv_polytime.comp hf

theorem unitD_polytime : ComputableInPolyTime UnitW.d encUnitW encUnary := by
  unfold UnitW.d
  polytime

@[fun_prop] theorem unitD' {f : α → UnitW} (hf : ComputableInPolyTime f input encUnitW) :
    ComputableInPolyTime (fun a ↦ (f a).d) input encUnary :=
  unitD_polytime.comp hf

theorem reqTopB_polytime : ComputableInPolyTime (fun x : (UnitW × ℚ) × Res ↦
    reqTopB x.1.1 x.1.2 x.2) (encPair (encPair encUnitW encRat) encRes) encBool := by
  unfold reqTopB
  polytime

@[fun_prop] theorem reqTopB' {f : α → UnitW} {g : α → ℚ} {h : α → Res}
    (hf : ComputableInPolyTime f input encUnitW) (hg : ComputableInPolyTime g input encRat)
    (hh : ComputableInPolyTime h input encRes) :
    ComputableInPolyTime (fun a ↦ reqTopB (f a) (g a) (h a)) input encBool :=
  reqTopB_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem thirdsB_polytime : ComputableInPolyTime thirdsB encNet encBool := by
  unfold thirdsB
  polytime

@[fun_prop] theorem thirdsB' {f : α → Net} (hf : ComputableInPolyTime f input encNet) :
    ComputableInPolyTime (fun a ↦ thirdsB (f a)) input encBool :=
  thirdsB_polytime.comp hf

theorem ownedB_polytime : ComputableInPolyTime (fun x : Net × List ℕ ↦ ownedB x.1 x.2)
    (encPair encNet encUnaryList) encBool := by
  unfold ownedB
  polytime

@[fun_prop] theorem ownedB' {f : α → Net} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encNet) (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ ownedB (f a) (g a)) input encBool :=
  ownedB_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem kidB_polytime : ComputableInPolyTime kidB encKid encBool := by
  unfold kidB
  polytime

@[fun_prop] theorem kidB' {f : α → Kid} (hf : ComputableInPolyTime f input encKid) :
    ComputableInPolyTime (fun a ↦ kidB (f a)) input encBool :=
  kidB_polytime.comp hf

theorem groupsB_polytime : ComputableInPolyTime groupsB (encList encGroup) encBool := by
  unfold groupsB
  polytime

@[fun_prop] theorem groupsB' {f : α → List Group}
    (hf : ComputableInPolyTime f input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ groupsB (f a)) input encBool :=
  groupsB_polytime.comp hf

/-! ### Menus -/

theorem mixA_polytime : ComputableInPolyTime (fun x : Res × Res ↦ mixA x.1 x.2)
    (encPair encRes encRes) encRes := by
  unfold mixA
  polytime

@[fun_prop] theorem mixA' {f g : α → Res} (hf : ComputableInPolyTime f input encRes)
    (hg : ComputableInPolyTime g input encRes) :
    ComputableInPolyTime (fun a ↦ mixA (f a) (g a)) input encRes :=
  mixA_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem mixMenu_polytime : ComputableInPolyTime mixMenu (encList encRes) (encList encRes) := by
  unfold mixMenu
  polytime

@[fun_prop] theorem mixMenu' {f : α → List Res}
    (hf : ComputableInPolyTime f input (encList encRes)) :
    ComputableInPolyTime (fun a ↦ mixMenu (f a)) input (encList encRes) :=
  mixMenu_polytime.comp hf

/-- `pick` with a test computed from the input. -/
@[fun_prop] theorem pick' {p : α → Res → Bool} {cands : α → List Res} {dflt : α → Res}
    (hp : ComputableInPolyTime (fun x : α × Res ↦ p x.1 x.2) (encPair input encRes) encBool)
    (hc : ComputableInPolyTime cands input (encList encRes))
    (hd : ComputableInPolyTime dflt input encRes) :
    ComputableInPolyTime (fun a ↦ pick (p a) (cands a) (dflt a)) input encRes := by
  unfold pick
  exact optionGetDWithInput (findWithInput hc hp) hd

end GraphicTSP.Mass.RPT
