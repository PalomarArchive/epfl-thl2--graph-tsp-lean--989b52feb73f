module

public import GraphicTSP.Found.ListGraph.Reach
public import GraphicTSP.Found.Tree.PolyTime

/-!
# Simple graphs as edge lists: polynomial-time certificates

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
data and the decision procedures of `Found/ListGraph/Defs.lean` and `Found/ListGraph/Reach.lean`.
Vertex numbers are unary; they are at most the length of the encoded input.

* **Encodings**: `encE` (edge lists), `encVs` (vertex lists), `encQ` (the parameters of a search).
* **List helpers** (composable `@[fun_prop]` rules): `flatten'`, `take1'`, `listIsEmpty'`,
  `listDrop'`, `listTake'`, `getElemGetD'`, `unaryMin'`, `unaryMax'`, and the sum of a unary list
  (`sum_polytime`, `listSum'`).
* **Sizes**: `length_encVs_le`, `length_encE_le`; in unary every number is at most the length of
  its encoding (`le_length_encVs`, `le_length_encE`).
* **Primitives**: `adjB`, `blockedB`, `delVerts`, `nbrsIn`, `degIn`, `reachStep`; `reach` is
  `W.length` rounds of `reachStep` whose states are sublists of `W` (`iterateWith_spec`); then
  `compOf`, `connB`, `bridgesIn`.
-/

@[expose] public section

namespace GraphicTSP.ListGraph

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Encodings -/

/-- Edge lists, with the vertex numbers in unary. -/
abbrev encE : EdgeList ↪ List Bool := encList (encPair encUnary encUnary)

/-- Vertex lists, in unary. -/
abbrev encVs : List ℕ ↪ List Bool := encList encUnary

/-- A computed list, flattened. -/
@[fun_prop] theorem flatten' {β : Type} {enc : β ↪ List Bool} {l : α → List (List β)}
    (hl : ComputableInPolyTime l input (encList (encList enc))) :
    ComputableInPolyTime (fun x ↦ (l x).flatten) input (encList enc) :=
  ((ComputableInPolyTime.flatten enc).comp hl)

/-- The first entry of a computed list (`take 1`). -/
@[fun_prop] theorem take1' {β : Type} {enc : β ↪ List Bool} {l : α → List β}
    (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun x ↦ (l x).take 1) input (encList enc) :=
  (ComputableInPolyTime.listTakeWithInput hl
    (ComputableInPolyTime.const 1))

/-- Emptiness of a computed list. -/
@[fun_prop] theorem listIsEmpty' {β : Type} {enc : β ↪ List Bool} {l : α → List β}
    (hl : ComputableInPolyTime l input (encList enc)) :
    ComputableInPolyTime (fun x ↦ (l x).isEmpty) input encBool :=
  ((ComputableInPolyTime.listIsEmpty' enc).comp hl)

/-- A computed list without its first entries. -/
@[fun_prop] theorem listDrop' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {n : α → ℕ}
    (hl : ComputableInPolyTime l input (encList enc)) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).drop (n x)) input (encList enc) :=
  (ComputableInPolyTime.listDropWithInput hl hn)

/-- The first entries of a computed list. -/
@[fun_prop] theorem listTake' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {n : α → ℕ}
    (hl : ComputableInPolyTime l input (encList enc)) (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x ↦ (l x).take (n x)) input (encList enc) :=
  (ComputableInPolyTime.listTakeWithInput hl hn)

/-- An entry of a computed list, with a fixed fallback (the form `getD` takes under `simp`). -/
@[fun_prop] theorem getElemGetD' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {n : α → ℕ}
    (d : β) (hl : ComputableInPolyTime l input (encList enc))
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x ↦ (l x)[n x]?.getD d) input enc :=
  (ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.getElem? (encA := enc) hl hn)
    (ComputableInPolyTime.const d))

/-- The smaller of two computed unary numbers. -/
@[fun_prop] theorem unaryMin' {m n : α → ℕ} (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x ↦ min (m x) (n x)) input encUnary :=
  (ComputableInPolyTime.unary_min.comp (hm.prod hn))

/-- The larger of two computed unary numbers. -/
@[fun_prop] theorem unaryMax' {m n : α → ℕ} (hm : ComputableInPolyTime m input encUnary)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x ↦ max (m x) (n x)) input encUnary :=
  (ComputableInPolyTime.unary_max.comp (hm.prod hn))

/-- The sum of a list of naturals is the length of the concatenated unary words. -/
theorem sum_eq_length_flatMap (l : List ℕ) :
    l.sum = (l.flatMap fun n ↦ List.replicate n true).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_replicate, List.sum_cons, ih]

/-- The sum of a list of unary naturals. -/
theorem sum_polytime : ComputableInPolyTime List.sum encVs encUnary := by
  have h : (List.sum : List ℕ → ℕ) = fun l ↦ (l.flatMap fun n ↦ List.replicate n true).length :=
    funext sum_eq_length_flatMap
  rw [h]
  exact ((ComputableInPolyTime.length_list encBool).comp
    (ComputableInPolyTime.flatMapWithInput (f := fun _ n ↦ List.replicate n true)
      ComputableInPolyTime.id' (ComputableInPolyTime.replicate
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const true))))

/-- The sum of a computed list of unary naturals. -/
@[fun_prop] theorem listSum' {l : α → List ℕ} (hl : ComputableInPolyTime l input encVs) :
    ComputableInPolyTime (fun x ↦ (l x).sum) input encUnary :=
  sum_polytime.comp hl

/-! ### Sizes -/

@[simp] theorem length_encUnary (n : ℕ) : (encUnary n).length = n := by
  simp [encUnary_apply]

theorem length_encVs (l : List ℕ) : (encVs l).length = (l.map fun x ↦ 2 * x + 1).sum := by
  simp [length_encList]

theorem length_encVs_le (l : List ℕ) {M : ℕ} (h : ∀ x ∈ l, x ≤ M) :
    (encVs l).length ≤ l.length * (2 * M + 1) :=
  Tree.length_encList_le_mul encUnary l fun x hx ↦ by simpa using h x hx

theorem le_length_encVs {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ (encVs l).length := by
  have := length_le_encList_of_mem encUnary h
  simpa using this

theorem length_le_length_encVs (l : List ℕ) : l.length ≤ (encVs l).length :=
  length_le_length_encList encUnary l

theorem length_encE_le (Γ : EdgeList) {M : ℕ} (h : ∀ p ∈ Γ, p.1 ≤ M ∧ p.2 ≤ M) :
    (encE Γ).length ≤ Γ.length * (2 * (3 * M + 1) + 1) :=
  Tree.length_encList_le_mul _ Γ fun p hp ↦ by
    rw [length_encPair]
    simp only [length_encUnary]
    have := h p hp
    omega

theorem le_length_encE {Γ : EdgeList} {p : ℕ × ℕ} (h : p ∈ Γ) :
    p.1 ≤ (encE Γ).length ∧ p.2 ≤ (encE Γ).length := by
  change p.1 ≤ (encList (encPair encUnary encUnary) Γ).length ∧
    p.2 ≤ (encList (encPair encUnary encUnary) Γ).length
  have := length_le_encList_of_mem (encPair encUnary encUnary) h
  rw [length_encPair] at this
  simp only [length_encUnary] at this
  omega

/-! ### Graphs and vertex lists -/

theorem adjB_polytime : ComputableInPolyTime (fun p : EdgeList × ℕ × ℕ ↦ adjB p.1 p.2.1 p.2.2)
    (encPair encE (encPair encUnary encUnary)) encBool := by
  unfold adjB
  polytime

@[fun_prop] theorem adjB' {Γ : α → EdgeList} {x y : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ adjB (Γ a) (x a) (y a)) input encBool :=
  adjB_polytime.comp (g := fun a ↦ (Γ a, x a, y a)) (hΓ.prod (hx.prod hy))

theorem blockedB_polytime :
    ComputableInPolyTime (fun p : EdgeList × ℕ × ℕ ↦ blockedB p.1 p.2.1 p.2.2)
      (encPair encE (encPair encUnary encUnary)) encBool := by
  unfold blockedB
  polytime

@[fun_prop] theorem blockedB' {F : α → EdgeList} {x y : α → ℕ}
    (hF : ComputableInPolyTime F input encE) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ blockedB (F a) (x a) (y a)) input encBool :=
  blockedB_polytime.comp (g := fun a ↦ (F a, x a, y a)) (hF.prod (hx.prod hy))

theorem delVerts_polytime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ delVerts p.1 p.2)
    (encPair encVs encVs) encVs := by
  unfold delVerts
  polytime

@[fun_prop] theorem delVerts' {W xs : α → List ℕ} (hW : ComputableInPolyTime W input encVs)
    (hxs : ComputableInPolyTime xs input encVs) :
    ComputableInPolyTime (fun a ↦ delVerts (W a) (xs a)) input encVs :=
  delVerts_polytime.comp (g := fun a ↦ (W a, xs a)) (hW.prod hxs)

theorem nbrsIn_polytime :
    ComputableInPolyTime (fun p : EdgeList × List ℕ × ℕ ↦ nbrsIn p.1 p.2.1 p.2.2)
      (encPair encE (encPair encVs encUnary)) encVs := by
  unfold nbrsIn
  polytime

@[fun_prop] theorem nbrsIn' {Γ : α → EdgeList} {W : α → List ℕ} {x : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ nbrsIn (Γ a) (W a) (x a)) input encVs :=
  nbrsIn_polytime.comp (g := fun a ↦ (Γ a, W a, x a)) (hΓ.prod (hW.prod hx))

theorem degIn_polytime :
    ComputableInPolyTime (fun p : EdgeList × List ℕ × ℕ ↦ degIn p.1 p.2.1 p.2.2)
      (encPair encE (encPair encVs encUnary)) encUnary := by
  unfold degIn
  polytime

@[fun_prop] theorem degIn' {Γ : α → EdgeList} {W : α → List ℕ} {x : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ degIn (Γ a) (W a) (x a)) input encUnary :=
  degIn_polytime.comp (g := fun a ↦ (Γ a, W a, x a)) (hΓ.prod (hW.prod hx))

/-! ### The search -/

theorem reachStep_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ × EdgeList) × List ℕ ↦ reachStep p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair (encPair encE (encPair encVs encE)) encVs) encVs := by
  unfold reachStep
  polytime

/-- The parameters of the search. -/
abbrev encQ : EdgeList × List ℕ × EdgeList ↪ List Bool := encPair encE (encPair encVs encE)

theorem length_encVs_le_of_sublist {l l' : List ℕ} (h : l.Sublist l') :
    (encVs l).length ≤ (encVs l').length :=
  (h.flatMap _).length_le

/-- `reach` is `W.length` rounds of `reachStep`; the states are sublists of `W`. -/
theorem reach_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ × EdgeList) × List ℕ ↦ reach p.1.1 p.1.2.1 p.1.2.2 p.2)
    (encPair encQ encVs) encVs := by
  unfold reach
  have hW : ComputableInPolyTime (fun p : (EdgeList × List ℕ × EdgeList) × List ℕ ↦ p.1.2.1)
      (encPair encQ encVs) encVs := by polytime
  have hcount : ComputableInPolyTime
      (fun p : (EdgeList × List ℕ × EdgeList) × List ℕ ↦ p.1.2.1.length)
      (encPair encQ encVs) encUnary := by polytime
  have hinit : ComputableInPolyTime
      (fun p : (EdgeList × List ℕ × EdgeList) × List ℕ ↦ p.1.2.1.filter fun y ↦ p.2.contains y)
      (encPair encQ encVs) encVs := by polytime
  have hpar : ComputableInPolyTime (fun p : (EdgeList × List ℕ × EdgeList) × List ℕ ↦ p.1)
      (encPair encQ encVs) encQ := by polytime
  exact (iterateWith_spec (encState := encVs) (par := fun p ↦ p.1)
    (count := fun p ↦ p.1.2.1.length) (init := fun p ↦ p.1.2.1.filter fun y ↦ p.2.contains y)
    (step := fun q R ↦ reachStep q.1 q.2.1 q.2.2 R) hpar hcount hinit reachStep_polytime
    (fun p _ R ↦ R.Sublist p.1.2.1) (fun _ ↦ List.filter_sublist)
    (fun p _ R _ _ ↦ by unfold reachStep; exact List.filter_sublist) hW.polyBounded_length
    (fun _ _ _ _ h ↦ length_encVs_le_of_sublist h)).1

@[fun_prop] theorem reach' {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {S : α → List ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hS : ComputableInPolyTime S input encVs) :
    ComputableInPolyTime (fun x ↦ reach (Γ x) (W x) (F x) (S x)) input encVs :=
  reach_polytime.comp (g := fun x ↦ ((Γ x, W x, F x), S x)) ((hΓ.prod (hW.prod hF)).prod hS)

@[fun_prop] theorem compOf' {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {y : α → ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun x ↦ compOf (Γ x) (W x) (F x) (y x)) input encVs := by
  unfold compOf
  polytime

theorem connB_polytime : ComputableInPolyTime
    (fun p : EdgeList × List ℕ × EdgeList ↦ connB p.1 p.2.1 p.2.2) encQ encBool := by
  unfold connB
  polytime

@[fun_prop] theorem connB' {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hF : ComputableInPolyTime F input encE) :
    ComputableInPolyTime (fun x ↦ connB (Γ x) (W x) (F x)) input encBool :=
  connB_polytime.comp (g := fun x ↦ (Γ x, W x, F x)) (hΓ.prod (hW.prod hF))

theorem bridgesIn_polytime : ComputableInPolyTime
    (fun p : EdgeList × List ℕ ↦ bridgesIn p.1 p.2) (encPair encE encVs) encE := by
  unfold bridgesIn bridgeB
  polytime

@[fun_prop] theorem bridgesIn' {Γ : α → EdgeList} {W : α → List ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs) :
    ComputableInPolyTime (fun x ↦ bridgesIn (Γ x) (W x)) input encE :=
  bridgesIn_polytime.comp (g := fun x ↦ (Γ x, W x)) (hΓ.prod hW)

end GraphicTSP.ListGraph
