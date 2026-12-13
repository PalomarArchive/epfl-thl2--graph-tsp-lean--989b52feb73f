module

public import GraphicTSP.Mass.SmallUnitExactPT
public import GraphicTSP.Mass.DecompPolyTime

/-!
# The small-subtree candidates in polynomial time

Turing-machine polynomial-time certificates of the small-subtree candidates `smallCands`
(`Mass/SmallUnitPass.lean`), in the style of `Mass/RoundPolyTime.lean`: each function `foo` has a
certificate `foo_polytime` on the tuple of its arguments (where useful) and a composable
`@[fun_prop]` form `foo'`. All declarations are in the sub-namespace `GraphicTSP.Mass.SUPT`.

* The runtime test of the small-piece requirement: `suSubL`, `suSubMarked`, `suReqB`.
* The menu: `suRingCands` (given a certificate of `cycFixRes`), `suMenu`, `suUnit` (given
  certificates of the minimum join `J`, the ring algorithm `R` and the pendant candidates `P`).
* The pass below `w`: `suBlocks`; the fold over a prefix of `k` blocks for every fixed `k`
  (`suPass'`, by induction on `k`: the pass below a small root has at most thirty blocks, so it
  is a composition of thirty polynomial-time steps); `suGs`.
* **`smallCands'`**: the candidates, for any groups (they are not used), and
  **`smallCands_polytime`** in the form the assembly `spec_of_parts` takes (`encWUIn`).
-/

@[expose] public section

namespace GraphicTSP.Mass.SUPT

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT

variable {α : Type} {input : α ↪ List Bool}

/-! ### The requirement test -/

theorem suSubL_polytime : ComputableInPolyTime (fun x : (BTree × Cover) × ℕ ↦
    suSubL x.1.1 x.1.2 x.2) encTCU encRat := by
  unfold suSubL
  polytime

@[fun_prop] theorem suSubL' {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ suSubL (f a) (g a) (h a)) input encRat :=
  suSubL_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem suSubMarked_polytime : ComputableInPolyTime (fun x : ((BTree × Cover) × ℕ) × Bool ↦
    suSubMarked x.2 x.1.1.1 x.1.1.2 x.1.2) (encPair encTCU encBool) encBool := by
  unfold suSubMarked
  polytime

@[fun_prop] theorem suSubMarked' {k : α → Bool} {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    (hk : ComputableInPolyTime k input encBool) (hf : ComputableInPolyTime f input encBTree)
    (hg : ComputableInPolyTime g input encCover) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ suSubMarked (k a) (f a) (g a) (h a)) input encBool :=
  suSubMarked_polytime.comp (g := fun a ↦ (((f a, g a), h a), k a))
    (((hf.prod hg).prod hh).prod hk)

theorem suReqB_polytime : ComputableInPolyTime (fun x : (Bool × (BTree × Cover) × ℕ) × Res ↦
    suReqB x.1.1 x.1.2.1.1 x.1.2.1.2 x.1.2.2 x.2) (encPair (encPair encBool encTCU) encRes)
    encBool := by
  unfold suReqB
  fun_prop

@[fun_prop] theorem suReqB' {k : α → Bool} {f : α → BTree} {g : α → Cover} {h : α → ℕ}
    {r : α → Res} (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encUnary) (hr : ComputableInPolyTime r input encRes) :
    ComputableInPolyTime (fun a ↦ suReqB (k a) (f a) (g a) (h a) (r a)) input encBool :=
  suReqB_polytime.comp (g := fun a ↦ ((k a, (f a, g a), h a), r a))
    ((hk.prod ((hf.prod hg).prod hh)).prod hr)

/-! ### The menu -/

section Menu

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
  (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
  (hCF : ComputableInPolyTime (fun x : (MGraph × RingIn) × List Res ↦
    cycFixRes J x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encRingIn) (encList encRes))
    (encList encRes))
  (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
    P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))

include hR hCF in
theorem suRingCands_polytime :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      suRingCands J R x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes) := by
  have hri : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      (hostOf x.1.1 x.1.2.1, ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 (x.2.2.map cleanG))) encUIn
      (encPair encMGraph encRingIn) :=
    ComputableInPolyTime.prod (by fun_prop) (by fun_prop)
  have h := hR.comp hri
  have hc := hCF.comp (hri.prod h)
  have hall : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      x.2.2.all fun g ↦ !g.var) encUIn encBool := by
    polytime
  have hif := ComputableInPolyTime.ite (encC := encBool) hall hc (const [])
  have hm := mixMenu' (listAppend' hif h)
  have := normRes_polytime
  unfold suRingCands
  exact ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (by polytime) (const [])

include hJ hR hCF hP in
theorem suMenu_polytime :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      suMenu J R P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes) := by
  unfold suMenu
  exact cons' (tcResN_polytime hJ) (listAppend' (listAppend' (listAppend'
    (splitCands_polytime splitD_polytimeD swNet_polytimeD hJ) hP)
    (suRingCands_polytime hR hCF))
    (suExactCands' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))

include hJ hR hCF hP in
theorem suUnit_polytime :
    ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      suUnit J R P x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn encRes := by
  have hU : ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      x.2) encWUIn encUIn := snd _ _
  unfold suUnit
  exact pick' (by fun_prop) ((suMenu_polytime hJ hR hCF hP).comp hU)
    ((tcResN_polytime hJ).comp hU)

include hJ hR hCF hP in
@[fun_prop] theorem suUnit' {k : α → Bool} {f : α → MGraph} {g : α → Cover} {h : α → BTree}
    {w : α → ℕ} {l : α → List Group} (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hw : ComputableInPolyTime w input encUnary)
    (hl : ComputableInPolyTime l input (encList encGroup)) :
    ComputableInPolyTime (fun a ↦ suUnit J R P (k a) (f a) (g a) (h a) (w a) (l a)) input
      encRes :=
  (suUnit_polytime hJ hR hCF hP).comp (g := fun a ↦ (k a, (f a, g a, h a), w a, l a))
    (hk.prod ((hf.prod (hg.prod hh)).prod (hw.prod hl)))

end Menu

/-! ### The pass below a unit -/

theorem suBlocks_polytime : ComputableInPolyTime (fun x : BTree × ℕ × ℕ ↦
    suBlocks x.1 x.2.1 x.2.2) (encPair encBTree (encPair encUnary encUnary))
    (encList encBBlock) := by
  unfold suBlocks
  polytime

@[fun_prop] theorem suBlocks' {f : α → BTree} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encBTree) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ suBlocks (f a) (g a) (h a)) input (encList encBBlock) :=
  suBlocks_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-- One more block of a fold over a prefix. -/
theorem su_foldl_take_succ {β γ : Type} (f : β → γ → β) (b : β) (L : List γ) (d : γ) (k : ℕ) :
    (L.take (k + 1)).foldl f b = if decide (k < L.length) then
      f ((L.take k).foldl f b) (L.getD k d) else (L.take k).foldl f b := by
  rw [List.take_add_one, List.foldl_append]
  by_cases h : k < L.length
  · rw [List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
    simp [h]
  · rw [List.getElem?_eq_none (not_lt.1 h)]
    simp [h]

section Pass

variable {RB : MGraph × BlockIn → List Group} {G : α → MGraph} {C : α → Cover} {T : α → BTree}
  {U : α → ℕ → List Group → Res} {L : α → List BBlock}
  (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))
  (hU : ComputableInPolyTime (fun p : α × ℕ × List Group ↦ U p.1 p.2.1 p.2.2)
    (encPair input (encPair encUnary (encList encGroup))) encRes)
  (hG : ComputableInPolyTime G input encMGraph) (hC : ComputableInPolyTime C input encCover)
  (hT : ComputableInPolyTime T input encBTree)

include hRB hU hG hC hT in
/-- **The pass over a fixed number `k` of blocks in polynomial time** (a composition of `k`
polynomial-time steps). -/
theorem suPass' (hL : ComputableInPolyTime L input (encList encBBlock)) : ∀ k : ℕ,
    ComputableInPolyTime (fun a ↦ ((L a).take k).foldl (bstep RB (G a) (C a) (T a) (U a)) [])
      input encPend
  | 0 => by
    simp only [List.take_zero, List.foldl_nil]
    exact const []
  | k + 1 => by
    simp only [su_foldl_take_succ _ _ _ noBlock]
    have ih := suPass' hL k
    exact ComputableInPolyTime.ite (encC := encBool) (by fun_prop)
      (bstep' hU hG hC hT ih (listGetDWithInput hL (const k) noBlock) hRB) ih

include hRB hU hG hC hT in
@[fun_prop] theorem suGs' {w : α → ℕ} (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun a ↦ suGs RB (G a) (C a) (T a) (U a) (w a)) input
      (encList encGroup) := by
  unfold suGs
  exact gsAt' (suPass' hRB hU hG hC hT (suBlocks' hT (by fun_prop) hw) 30) hw

end Pass

/-! ### The candidates -/

section Cands

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res} {RB : MGraph × BlockIn → List Group}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
  (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
  (hCF : ComputableInPolyTime (fun x : (MGraph × RingIn) × List Res ↦
    cycFixRes J x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encRingIn) (encList encRes))
    (encList encRes))
  (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
    P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
  (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup))

theorem su_suSmallCands_eq (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) :
    suSmallCands J R P RB walk G C T w =
      if decide ((suBlocks T C.units.length w).length ≤ 30) then
        [suUnit J R P walk G C T w (suGs RB G C T (suUnit J R P walk G C T) w)]
      else [] := by
  unfold suSmallCands
  by_cases h : (suBlocks T C.units.length w).length ≤ 30 <;> simp [h]

include hJ hR hCF hP hRB in
/-- **The small-subtree candidates in polynomial time**, for any groups (they are not used). -/
@[fun_prop] theorem smallCands' {k : α → Bool} {f : α → MGraph} {g : α → Cover}
    {h : α → BTree} {w : α → ℕ} (l : α → List Group) (hk : ComputableInPolyTime k input encBool)
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encCover)
    (hh : ComputableInPolyTime h input encBTree) (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun a ↦ smallCands J R P RB (k a) (f a) (g a) (h a) (w a) (l a))
      input (encList encRes) := by
  have hU : ComputableInPolyTime (fun p : α × ℕ × List Group ↦
      suUnit J R P (k p.1) (f p.1) (g p.1) (h p.1) p.2.1 p.2.2)
      (encPair input (encPair encUnary (encList encGroup))) encRes :=
    suUnit' hJ hR hCF hP (hk.comp (fst _ _)) (hf.comp (fst _ _)) (hg.comp (fst _ _))
      (hh.comp (fst _ _)) (by fun_prop) (by fun_prop)
  have hgs := suGs' (U := fun a ↦ suUnit J R P (k a) (f a) (g a) (h a)) hRB hU hf hg hh hw
  have hu := suUnit' hJ hR hCF hP hk hf hg hh hw hgs
  unfold smallCands
  simp only [su_suSmallCands_eq]
  exact listAppend' (suExcCands' hf hg hh hw)
    (ComputableInPolyTime.ite (encC := encBool) (by fun_prop) (cons' hu (const [])) (const []))

end Cands

end SUPT

open Turing.MultiTapeTM RPT

/-- **The small-subtree candidates are computed in polynomial time** (the form `spec_of_parts`
takes), given certificates of the minimum join `J`, of the ring algorithm `R`, of `cycFixRes`, of
the pendant candidates `P` and of the block rounding `RB`. -/
theorem smallCands_polytime {J : JoinQuery → Option (List Bool)}
    {R : MGraph × RingIn → List Res} {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
    {RB : MGraph × BlockIn → List Group}
    (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
    (hR : ComputableInPolyTime R (encPair encMGraph encRingIn) (encList encRes))
    (hCF : ComputableInPolyTime (fun x : (MGraph × RingIn) × List Res ↦
      cycFixRes J x.1.1 x.1.2 x.2) (encPair (encPair encMGraph encRingIn) (encList encRes))
      (encList encRes))
    (hP : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      P x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes))
    (hRB : ComputableInPolyTime RB (encPair encMGraph encBlockIn) (encList encGroup)) :
    ComputableInPolyTime (fun x : Bool × (MGraph × Cover × BTree) × ℕ × List Group ↦
      smallCands J R P RB x.1 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1 x.2.2.2) encWUIn
      (encList encRes) :=
  SUPT.smallCands' hJ hR hCF hP hRB _ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)

end GraphicTSP.Mass
