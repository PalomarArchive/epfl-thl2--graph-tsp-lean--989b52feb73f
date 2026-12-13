module

public import GraphicTSP.Mass.SmallUnitPass
public import GraphicTSP.Mass.RoundPolyTime2

/-!
# The exact candidates of small pieces in polynomial time

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
exact candidates of small pieces: `suExcCands` (`Mass/SmallUnit.lean`, the tree bound of a small
subtree with an exceptional unit) and `suExactCands` (`Mass/SmallUnitPass.lean`, the exact menu of
a piece), with the table functions of `Mass/Small.lean` they use. Each function `foo` has a
composable `@[fun_prop]` form `foo'`, and, when all its arguments are data, a certificate
`foo_polytime` on the tuple of its arguments. Numbers are unary, multiplicity changes binary
integers, coefficients rationals. All declarations are in the sub-namespace
`GraphicTSP.Mass.SUPT`.

* **Ports and guards**: `portsOf` (through `RPT.dedup'`), `sigsAt`, `rowGuard`, `solDelta`,
  `portAt`.
* **Tables computed from the input**: for a table `sol : α → List ℕ → List ℕ` with a certificate
  of `fun p : α × List ℕ ↦ sol p.1 p.2` (hypothesis `hs`): `tableRules'`, `exactNet'`,
  `tableMax'` (the `max` fold through `Net.foldlMax_polytime` of `Block`), `splitBound'`,
  `cheapPairs'`, `splitNet'`, `exactA'`, `exactS'`, `exactP'` and **`exactMenu'`**
  (MGraph connectivity through `PolyTime.isConnectedB'`).
* **The table of a piece**: `suTab` (through `exactConn'` of `Found` at the cap `suCap`),
  `suRowsB`; `suTabC'`, the table of the piece of `w` as a function of the input.
* **Main results**: **`suExcCands'`** and **`suExactCands'`** (with `suExcB'`, `suExcNet'`,
  `suExcRes'`, `suArtOutB'`, `suTabB'`, `suOwnRes'`), and their tuple forms
  `suExcCands_polytime`, `suExactCands_polytime` on `encSU`.
-/

@[expose] public section

namespace GraphicTSP.Mass.SUPT

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime RPT

variable {α : Type} {input : α ↪ List Bool}

/-! ### Ports, signals, guards -/

theorem portsOf_polytime : ComputableInPolyTime portsOf (encList encInc) encUnaryList := by
  unfold portsOf
  exact dedup' (by polytime)

@[fun_prop] theorem portsOf' {f : α → List Inc}
    (hf : ComputableInPolyTime f input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ portsOf (f a)) input encUnaryList :=
  portsOf_polytime.comp hf

theorem sigsAt_polytime : ComputableInPolyTime (fun x : List Inc × ℕ ↦ sigsAt x.1 x.2)
    (encPair (encList encInc) encUnary) encUnaryList := by
  unfold sigsAt
  polytime

@[fun_prop] theorem sigsAt' {f : α → List Inc} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encInc))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ sigsAt (f a) (g a)) input encUnaryList :=
  sigsAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem rowGuard_polytime : ComputableInPolyTime (fun x : List Inc × List ℕ ↦ rowGuard x.1 x.2)
    (encPair (encList encInc) encUnaryList) (encList encClause) := by
  unfold rowGuard
  polytime

@[fun_prop] theorem rowGuard' {f : α → List Inc} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encInc))
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ rowGuard (f a) (g a)) input (encList encClause) :=
  rowGuard_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem solDelta_polytime : ComputableInPolyTime solDelta encUnaryList encDelta := by
  unfold solDelta
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem solDelta' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ solDelta (f a)) input encDelta :=
  solDelta_polytime.comp hf

theorem portAt_polytime : ComputableInPolyTime (fun x : List Inc × ℕ ↦ portAt x.1 x.2)
    (encPair (encList encInc) encUnary) encUnary := by
  unfold portAt
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem portAt' {f : α → List Inc} {g : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encInc))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ portAt (f a) (g a)) input encUnary :=
  portAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Largest entries and even rows -/

/-- The `max` fold from the right as a left fold. -/
theorem supt_foldr_max_eq (l : List ℕ) : l.foldr max 0 = l.foldl max 0 := by
  rw [Net.foldl_max_eq]
  simp

@[fun_prop] theorem foldrMax' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (f a).foldr max 0) input encUnary := by
  simp only [supt_foldr_max_eq]
  exact (Net.foldlMax_polytime 0).comp hf

theorem evenRows_polytime : ComputableInPolyTime evenRows (encList encInc)
    (encList encUnaryList) := by
  unfold evenRows
  exact filterWithInput (Enum.subsetsUpTo' (portsOf' id') 5) (by polytime)

@[fun_prop] theorem evenRows' {inc : α → List Inc}
    (hinc : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ evenRows (inc a)) input (encList encUnaryList) :=
  evenRows_polytime.comp hinc

/-! ### Tables computed from the input -/

section Table

variable {sol : α → List ℕ → List ℕ} {inc : α → List Inc}

/-- The table rules of a table computed from the input. -/
@[fun_prop] theorem tableRules'
    (hs : ComputableInPolyTime (fun p : α × List ℕ ↦ sol p.1 p.2) (encPair input encUnaryList)
      encUnaryList)
    (hinc : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ tableRules (sol a) (inc a)) input (encList encRule) := by
  unfold tableRules
  refine mapWithInput (Enum.subsetsUpTo' (portsOf' hinc) 5) ?_
  have h1 := rowGuard' (hinc.comp (fst input encUnaryList)) (snd input encUnaryList)
  have h2 := solDelta' hs
  polytime

@[fun_prop] theorem exactNet' {c : α → ℚ}
    (hs : ComputableInPolyTime (fun p : α × List ℕ ↦ sol p.1 p.2) (encPair input encUnaryList)
      encUnaryList)
    (hinc : ComputableInPolyTime inc input (encList encInc))
    (hc : ComputableInPolyTime c input encRat) :
    ComputableInPolyTime (fun a ↦ exactNet (sol a) (inc a) (c a)) input encNet := by
  have h := tableRules' hs hinc
  unfold exactNet
  polytime

variable (hs : ComputableInPolyTime (fun p : α × List ℕ ↦ sol p.1 p.2)
    (encPair input encUnaryList) encUnaryList)
  (hinc : ComputableInPolyTime inc input (encList encInc))
include hs hinc

@[fun_prop] theorem tableMax' :
    ComputableInPolyTime (fun a ↦ tableMax (sol a) (inc a)) input encUnary := by
  unfold tableMax
  refine foldrMax' (mapWithInput (evenRows' hinc) ?_)
  polytime

@[fun_prop] theorem splitBound' {sd : α → ℕ → Bool}
    (hsd : ComputableInPolyTime (fun p : α × ℕ ↦ sd p.1 p.2) (encPair input encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ splitBound (sol a) (inc a) (sd a)) input encUnary := by
  have h1 := tableMax' hs hinc
  unfold splitBound
  have hf : ComputableInPolyTime (fun a ↦ (evenRows (inc a)).filter fun X ↦
      ((X.filter (sd a)).length % 2 == 1)) input (encList encUnaryList) := by
    refine filterWithInput (evenRows' hinc) ?_
    have : ComputableInPolyTime (fun q : α × List ℕ ↦ q.2.filter (sd q.1))
        (encPair input encUnaryList) encUnaryList :=
      filterWithInput (snd _ _) (hsd.comp ((fst _ _).fst'.prod (snd _ _)))
    polytime
  have h2 := foldrMax' (mapWithInput hf (f := fun a X ↦ (sol a X).sum + 1) (by polytime))
  polytime

@[fun_prop] theorem cheapPairs' {b : α → ℕ} (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun a ↦ cheapPairs (sol a) (inc a) (b a)) input
      (encList (encPair encUnary encUnary)) := by
  unfold cheapPairs
  refine flatMapWithInput (by polytime) ?_
  have hi : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ inc q.1.1)
      (encPair (encPair input encUnary) encUnary) (encList encInc) := hinc.comp (fst _ _).fst'
  have hsol : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦
      sol q.1.1 [portAt (inc q.1.1) q.1.2, portAt (inc q.1.1) q.2])
      (encPair (encPair input encUnary) encUnary) encUnaryList :=
    hs.comp ((fst _ _).fst'.prod (by polytime))
  have hb' : ComputableInPolyTime (fun q : (α × ℕ) × ℕ ↦ b q.1.1)
      (encPair (encPair input encUnary) encUnary) encUnary := hb.comp (fst _ _).fst'
  refine mapWithInput (filterWithInput (by polytime) (by polytime)) (by polytime)

@[fun_prop] theorem splitNet' {sd : α → ℕ → Bool} {t : α → ℕ} {c : α → ℚ}
    (hsd : ComputableInPolyTime (fun p : α × ℕ ↦ sd p.1 p.2) (encPair input encUnary) encBool)
    (ht : ComputableInPolyTime t input encUnary) (hc : ComputableInPolyTime c input encRat) :
    ComputableInPolyTime (fun a ↦ splitNet (sol a) (inc a) (sd a) (t a) (c a)) input encNet := by
  have h := tableRules' hs hinc
  have hatt : ComputableInPolyTime (fun a ↦ (inc a).map fun j ↦ if sd a j.port then 1 else 0)
      input encUnaryList := by
    refine mapWithInput hinc ?_
    have := hsd.comp (g := fun q : α × Inc ↦ (q.1, q.2.port)) ((fst _ _).prod (by polytime))
    polytime
  unfold splitNet
  polytime

@[fun_prop] theorem exactA' {c : α → ℚ} (hc : ComputableInPolyTime c input encRat) :
    ComputableInPolyTime (fun a ↦ exactA (sol a) (inc a) (c a)) input encRes := by
  have h := exactNet' hs hinc hc
  have h0 : ComputableInPolyTime (fun a ↦ sol a []) input encUnaryList :=
    hs.comp (id'.prod (const []))
  unfold exactA
  polytime

@[fun_prop] theorem exactS' {sd : α → ℕ → Bool} {t : α → ℕ} {c : α → ℚ}
    (hsd : ComputableInPolyTime (fun p : α × ℕ ↦ sd p.1 p.2) (encPair input encUnary) encBool)
    (ht : ComputableInPolyTime t input encUnary) (hc : ComputableInPolyTime c input encRat) :
    ComputableInPolyTime (fun a ↦ exactS (sol a) (inc a) (sd a) (t a) (c a)) input encRes := by
  have h := splitNet' hs hinc hsd ht hc
  have hside : ComputableInPolyTime (fun a ↦ (inc a).map fun j ↦ sd a j.port)
      input encBoolList :=
    mapWithInput hinc (hsd.comp (g := fun q : α × Inc ↦ (q.1, q.2.port))
      ((fst _ _).prod (by polytime)))
  unfold exactS
  polytime

@[fun_prop] theorem exactP' {c : α → ℚ} {cp : α → List (ℕ × ℕ)}
    (hc : ComputableInPolyTime c input encRat)
    (hcp : ComputableInPolyTime cp input (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun a ↦ exactP (sol a) (inc a) (c a) (cp a)) input encRes := by
  have h := exactNet' hs hinc hc
  unfold exactP
  polytime

/-- **The exact menu** of a table computed from the input. -/
@[fun_prop] theorem exactMenu' {t : α → ℕ} (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ exactMenu (sol a) (inc a) (t a)) input (encList encRes) := by
  have hA := exactA' hs hinc (Net.ratOfUnary' (tableMax' hs hinc))
  have hs1 : ComputableInPolyTime (fun q : (α × List ℕ) × List ℕ ↦ sol q.1.1 q.2)
      (encPair (encPair input encUnaryList) encUnaryList) encUnaryList :=
    hs.comp ((fst _ _).fst'.prod (snd _ _))
  have hi1 : ComputableInPolyTime (fun q : α × List ℕ ↦ inc q.1)
      (encPair input encUnaryList) (encList encInc) := hinc.comp (fst _ _)
  have hsd : ComputableInPolyTime (fun r : (α × List ℕ) × ℕ ↦ r.1.2.contains r.2)
      (encPair (encPair input encUnaryList) encUnary) encBool := by
    polytime
  have hS : ComputableInPolyTime (fun a ↦ ((Enum.subsetsUpTo (portsOf (inc a)) 5).filter
      fun Y ↦ !Y.isEmpty && decide (Y.length < (portsOf (inc a)).length)).map fun Y ↦
        exactS (sol a) (inc a) (fun p ↦ Y.contains p) (t a)
          (splitBound (sol a) (inc a) fun p ↦ Y.contains p)) input (encList encRes) := by
    refine mapWithInput (filterWithInput (Enum.subsetsUpTo' (portsOf' hinc) 5) ?_) ?_
    · have := portsOf' hi1
      polytime
    · exact exactS' hs1 hi1 hsd (ht.comp (fst _ _))
        (Net.ratOfUnary' (splitBound' hs1 hi1 hsd))
  have hs2 : ComputableInPolyTime (fun q : (α × ℕ) × List ℕ ↦ sol q.1.1 q.2)
      (encPair (encPair input encUnary) encUnaryList) encUnaryList :=
    hs.comp ((fst _ _).fst'.prod (snd _ _))
  have hi2 : ComputableInPolyTime (fun q : α × ℕ ↦ inc q.1)
      (encPair input encUnary) (encList encInc) := hinc.comp (fst _ _)
  have hcp := cheapPairs' (sol := fun q X ↦ sol q.1 X) hs2 hi2 (snd _ _)
  have hm := tableMax' hs hinc
  have hP : ComputableInPolyTime (fun a ↦
      ([tableMax (sol a) (inc a), tableMax (sol a) (inc a) + 1].filter fun b ↦
        decide (2 ≤ (inc a).length) &&
          MGraph.isConnectedB ⟨List.range (inc a).length, cheapPairs (sol a) (inc a) b⟩).map
      fun (b : ℕ) ↦ exactP (sol a) (inc a) (b : ℚ) (cheapPairs (sol a) (inc a) b)) input
      (encList encRes) := by
    refine mapWithInput (filterWithInput (by polytime) (by polytime)) ?_
    exact exactP' hs2 hi2 (Net.ratOfUnary' (snd _ _)) hcp
  unfold exactMenu
  polytime

end Table

/-! ### The exact table of a piece -/

theorem suTab_polytime : ComputableInPolyTime
    (fun x : ((MGraph × List (ℕ × ℕ)) × List ℕ) × List ℕ ↦ suTab x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair encMGraph (encList encDart)) encUnaryList) encUnaryList)
    encUnaryList := by
  unfold suTab
  have h : ComputableInPolyTime (fun x : ((MGraph × List (ℕ × ℕ)) × List ℕ) × List ℕ ↦
      exactConn suCap (x.1.1.1, x.1.2, x.2))
      (encPair (encPair (encPair encMGraph (encList encDart)) encUnaryList) encUnaryList)
      (encOption encSol) := exactConn' suCap (by polytime)
  polytime

@[fun_prop] theorem suTab' {G : α → MGraph} {A : α → List (ℕ × ℕ)} {W X : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph)
    (hA : ComputableInPolyTime A input (encList encDart))
    (hW : ComputableInPolyTime W input encUnaryList)
    (hX : ComputableInPolyTime X input encUnaryList) :
    ComputableInPolyTime (fun a ↦ suTab (G a) (A a) (W a) (X a)) input encUnaryList :=
  suTab_polytime.comp (g := fun a ↦ (((G a, A a), W a), X a)) (((hG.prod hA).prod hW).prod hX)

theorem suRowsB_polytime : ComputableInPolyTime
    (fun x : (MGraph × List ℕ) × List Inc ↦ suRowsB x.1.1 x.1.2 x.2)
    (encPair (encPair encMGraph encUnaryList) (encList encInc)) encBool := by
  unfold suRowsB
  refine allWithInput (evenRows' (snd _ _)) ?_
  have h : ComputableInPolyTime (fun q : ((MGraph × List ℕ) × List Inc) × List ℕ ↦
      exactConn suCap (q.1.1.1, q.1.1.2, q.2))
      (encPair (encPair (encPair encMGraph encUnaryList) (encList encInc)) encUnaryList)
      (encOption encSol) := exactConn' suCap (by polytime)
  polytime

@[fun_prop] theorem suRowsB' {G : α → MGraph} {W : α → List ℕ} {inc : α → List Inc}
    (hG : ComputableInPolyTime G input encMGraph)
    (hW : ComputableInPolyTime W input encUnaryList)
    (hinc : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ suRowsB (G a) (W a) (inc a)) input encBool :=
  suRowsB_polytime.comp (g := fun a ↦ ((G a, W a), inc a)) ((hG.prod hW).prod hinc)

/-! ### The exceptional candidate -/

section Unit

variable {G : α → MGraph} {C : α → Cover} {T : α → BTree} {w : α → ℕ}
  (hG : ComputableInPolyTime G input encMGraph) (hC : ComputableInPolyTime C input encCover)
  (hT : ComputableInPolyTime T input encBTree) (hw : ComputableInPolyTime w input encUnary)
include hG hC hT hw

/-- The table of the piece of `w` as a function of the input and the prescription. -/
theorem suTabC' : ComputableInPolyTime (fun p : α × List ℕ ↦
    suTab (G p.1) (C p.1).artEdges (pieceC (G p.1) (C p.1) (T p.1) (w p.1)) p.2)
    (encPair input encUnaryList) encUnaryList := by
  have := hG.comp (fst input encUnaryList)
  have := hC.comp (fst input encUnaryList)
  have := hT.comp (fst input encUnaryList)
  have := hw.comp (fst input encUnaryList)
  fun_prop

omit hG hT in
/-- The first actual vertex of the unit `w`. -/
theorem suFirstV' : ComputableInPolyTime (fun a ↦ ((C a).V (w a)).headD 0) input encUnary :=
  listHeadDWithInput (by fun_prop) (const 0)

/-- The incidences of the piece of `w`. -/
theorem suIncC' : ComputableInPolyTime (fun a ↦
    incOf (hostOf (G a) (C a)) (pieceC (G a) (C a) (T a) (w a))) input (encList encInc) := by
  fun_prop

@[fun_prop] theorem suExcB' :
    ComputableInPolyTime (fun a ↦ suExcB (G a) (C a) (T a) (w a)) input encBool := by
  have h1 := suIncC' hG hC hT hw
  unfold suExcB
  polytime

@[fun_prop] theorem suExcNet' :
    ComputableInPolyTime (fun a ↦ suExcNet (G a) (C a) (T a) (w a)) input encNet := by
  have hs := suTabC' hG hC hT hw
  have hi := suIncC' hG hC hT hw
  unfold suExcNet
  exact ownNet' (suFirstV' hC hw) (exactNet' hs hi (Net.ratOfUnary' (tableMax' hs hi)))

@[fun_prop] theorem suExcRes' :
    ComputableInPolyTime (fun a ↦ suExcRes (G a) (C a) (T a) (w a)) input encRes := by
  have h1 := suExcNet' hG hC hT hw
  have h2 : ComputableInPolyTime (fun a ↦
      suTab (G a) (C a).artEdges (pieceC (G a) (C a) (T a) (w a)) []) input encUnaryList := by
    fun_prop
  unfold suExcRes
  polytime

/-- **The exceptional candidates in polynomial time.** -/
@[fun_prop] theorem suExcCands' :
    ComputableInPolyTime (fun a ↦ suExcCands (G a) (C a) (T a) (w a)) input
      (encList encRes) := by
  have h1 := suExcB' hG hC hT hw
  have h2 := suExcRes' hG hC hT hw
  unfold suExcCands
  polytime

end Unit

/-! ### The exact menu of a piece -/

theorem suArtOutB_polytime : ComputableInPolyTime (fun x : Cover × List ℕ ↦ suArtOutB x.1 x.2)
    (encPair encCover encUnaryList) encBool := by
  unfold suArtOutB
  polytime

@[fun_prop] theorem suArtOutB' {C : α → Cover} {W : α → List ℕ}
    (hC : ComputableInPolyTime C input encCover)
    (hW : ComputableInPolyTime W input encUnaryList) :
    ComputableInPolyTime (fun a ↦ suArtOutB (C a) (W a)) input encBool :=
  suArtOutB_polytime.comp (g := fun a ↦ (C a, W a)) (hC.prod hW)

theorem suTabB_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover) × List ℕ ↦ suTabB x.1.1 x.1.2 x.2)
    (encPair (encPair encMGraph encCover) encUnaryList) encBool := by
  unfold suTabB suCap
  polytime

@[fun_prop] theorem suTabB' {G : α → MGraph} {C : α → Cover} {W : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hC : ComputableInPolyTime C input encCover)
    (hW : ComputableInPolyTime W input encUnaryList) :
    ComputableInPolyTime (fun a ↦ suTabB (G a) (C a) (W a)) input encBool :=
  suTabB_polytime.comp (g := fun a ↦ ((G a, C a), W a)) ((hG.prod hC).prod hW)

theorem suOwnRes_polytime : ComputableInPolyTime (fun x : ℕ × Res ↦ suOwnRes x.1 x.2)
    (encPair encUnary encRes) encRes := by
  unfold suOwnRes
  polytime

@[fun_prop] theorem suOwnRes' {v : α → ℕ} {r : α → Res}
    (hv : ComputableInPolyTime v input encUnary) (hr : ComputableInPolyTime r input encRes) :
    ComputableInPolyTime (fun a ↦ suOwnRes (v a) (r a)) input encRes :=
  suOwnRes_polytime.comp (g := fun a ↦ (v a, r a)) (hv.prod hr)

section Unit

variable {G : α → MGraph} {C : α → Cover} {T : α → BTree} {w : α → ℕ}
  (hG : ComputableInPolyTime G input encMGraph) (hC : ComputableInPolyTime C input encCover)
  (hT : ComputableInPolyTime T input encBTree) (hw : ComputableInPolyTime w input encUnary)
include hG hC hT hw

/-- **The exact candidates of a piece in polynomial time.** -/
@[fun_prop] theorem suExactCands' :
    ComputableInPolyTime (fun a ↦ suExactCands (G a) (C a) (T a) (w a)) input
      (encList encRes) := by
  have hs := suTabC' hG hC hT hw
  have hi := suIncC' hG hC hT hw
  have hM := exactMenu' (sol := fun a ↦ suTab (G a) (C a).artEdges
    (pieceC (G a) (C a) (T a) (w a))) hs hi (t := fun a ↦ freshName (2 * w a) 0) (by fun_prop)
  have hmap := mapWithInput hM (f := fun a ↦ suOwnRes ((C a).V (w a) |>.headD 0))
    (suOwnRes' ((suFirstV' hC hw).comp (fst _ _)) (snd _ _))
  unfold suExactCands
  polytime

end Unit

/-! ### Tuple forms -/

/-- The unit-level inputs `((G, C, T), w)`. -/
abbrev encSU : (MGraph × Cover × BTree) × ℕ ↪ List Bool :=
  encPair (encPair encMGraph (encPair encCover encBTree)) encUnary

theorem suExcB_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ ↦ suExcB x.1.1 x.1.2.1 x.1.2.2 x.2) encSU encBool :=
  suExcB' (by polytime) (by polytime) (by polytime) (by polytime)

theorem suExcRes_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ ↦ suExcRes x.1.1 x.1.2.1 x.1.2.2 x.2) encSU encRes :=
  suExcRes' (by polytime) (by polytime) (by polytime) (by polytime)

theorem suExcCands_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ ↦ suExcCands x.1.1 x.1.2.1 x.1.2.2 x.2) encSU
    (encList encRes) :=
  suExcCands' (by polytime) (by polytime) (by polytime) (by polytime)

theorem suExactCands_polytime : ComputableInPolyTime
    (fun x : (MGraph × Cover × BTree) × ℕ ↦ suExactCands x.1.1 x.1.2.1 x.1.2.2 x.2) encSU
    (encList encRes) :=
  suExactCands' (by polytime) (by polytime) (by polytime) (by polytime)

end GraphicTSP.Mass.SUPT
