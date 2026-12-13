module

public import GraphicTSP.Found.Matching.Edmonds.PolyTime.BasicBin

/-!
# Polynomial-time certificates for the blossom algorithm, binary costs: one iteration

Costs are binary naturals (`encNat`) and duals binary integers (`encIntBin`); see
`Edmonds/PolyTime/BasicBin.lean`. Certificates for the dual change, the four events and the
clamped step of Edmonds' blossom algorithm (`Edmonds/Defs.lean`), each with a composable
`@[fun_prop]` form. Inputs are an instance, a state and possibly numbers (`encIS`, `encISN`).

* **Dual change**: `isPerfect`, `candidates` (binary slacks and their halves), `alpha` (a fold of
  binary `min` from `B`: `alpha_eq_foldl`, with bounded growth: the accumulator is `B` or a
  candidate), `dualUpdate` (`mapIdx` as a map over `zipIdx`, binary additions).
* **Root paths**: `rootPath` is the loop `rootStep^[n]` (`rootPath_eq_iterate`); each round
  appends two nodes and two edges, all at most the encoded input (`length_rootStep_le`), so
  `iterateWith_of_bounded_growth` applies (`rootLoop_polytime`). Then `sameTree`.
* **Events**: `grow`, `flipMates`, `augment`; `shrink` through the named pieces `shrinkPX`,
  `shrinkPY`, `shrinkBase`, `shrinkKids`, `shrinkCirc` (`shrink_eq`, by `rfl`); `expand` through
  `orientNodes`, `orientEdges`, `expLabel`, `expTedge`, `expMate` and the named pieces `expT`,
  `expMM`, `expCm`, `expI₀`, `expRev`, `expK`, `expC`, `expQ` (`expand_eq`, by `rfl`); `event`
  with `Option.elim` in place of `match` (`event_eq`).
* **Main results**: `step₀_polytime`, `clampS_polytime` (the duals are clamped to `[-K, K]` by
  binary comparisons), `step_polytime`, and the state-size bound `length_encState_step_le`: every
  state in the range of `step` is clamped, so its encoded length is at most
  `stateBound L (L + m) K.size`, a polynomial in the instance (the duals cost their bit length).
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds.Bin

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

variable {fI : α → Inst} {fs : α → State} {g h : α → ℕ}

/-! ### The dual change -/

theorem isPerfect_polytime : ComputableInPolyTime (fun p : Inst × State ↦ isPerfect p.1 p.2)
    encIS encBool := by
  unfold isPerfect
  polytime

@[fun_prop]
theorem isPerfect' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ isPerfect (fI a) (fs a)) input encBool :=
  isPerfect_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

theorem candidates_polytime : ComputableInPolyTime (fun p : Inst × State ↦ candidates p.1 p.2)
    encIS encZs := by
  unfold candidates
  polytime

@[fun_prop]
theorem candidates' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ candidates (fI a) (fs a)) input encZs :=
  candidates_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

theorem foldl_min_eq (l : List ℤ) (a b : ℤ) : l.foldl min (min a b) = min a (l.foldl min b) := by
  induction l generalizing b with
  | nil => rfl
  | cons c l ih => simp only [List.foldl_cons, min_assoc, ih]

theorem min_minD_eq_foldl (l : List ℤ) (b : ℤ) : min b (l.min?.getD b) = l.foldl min b := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
    rw [List.min?_cons, List.foldl_cons, foldl_min_eq, ← ih a]
    cases l.min? <;> simp

theorem alpha_eq_foldl (I : Inst) (s : State) :
    alpha I s = (candidates I s).foldl min (I.B : ℤ) := by
  unfold alpha
  exact min_minD_eq_foldl _ _

theorem alpha_polytime : ComputableInPolyTime (fun p : Inst × State ↦ alpha p.1 p.2) encIS
    encIntBin := by
  simp only [alpha_eq_foldl]
  have hstep : ComputableInPolyTime (fun q : ((Inst × State) × ℤ) × ℤ ↦ min q.1.2 q.2)
      (encPair (encPair encIS encIntBin) encIntBin) encIntBin := by polytime
  refine foldlWith_of_bounded_growth (par := id) (step := fun _ acc z ↦ min acc z) id'
    candidates_polytime (by polytime) hstep candidates_polytime.polyBounded_length ?_
  intro x acc z hz
  have : (encIntBin z).length ≤ (encZs (candidates x.1 x.2)).length :=
    length_le_encList_of_mem encIntBin hz
  rcases min_choice acc z with h | h <;> rw [h] <;> omega

@[fun_prop]
theorem alpha' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ alpha (fI a) (fs a)) input encIntBin :=
  alpha_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

/-- Inputs: an instance, a state and an integer. -/
abbrev encISZ : Inst × State × ℤ ↪ List Bool := encPair encInst (encPair encState encIntBin)

theorem dualUpdate_polytime : ComputableInPolyTime (fun p : Inst × State × ℤ ↦
    dualUpdate p.1 p.2.1 p.2.2) encISZ encState := by
  unfold dualUpdate
  simp only [mapIdx_eq_map_zipIdx]
  polytime

@[fun_prop]
theorem dualUpdate' {z : α → ℤ} (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hz : ComputableInPolyTime z input encIntBin) :
    ComputableInPolyTime (fun a ↦ dualUpdate (fI a) (fs a) (z a)) input encState :=
  dualUpdate_polytime.comp (g := fun a ↦ (fI a, fs a, z a)) (hI.prod (hs.prod hz))

/-! ### Root paths -/

/-- The state of the root path loop: the current node, the nodes and the edges so far. -/
abbrev encRoot : ℕ × List ℕ × List ℕ ↪ List Bool := encPair encUnary (encPair encNs encNs)

/-- The root path step with a test instead of a `match`. -/
theorem rootStep_eq (I : Inst) (s : State) (p : ℕ × List ℕ × List ℕ) : rootStep I s p =
    if s.mate.getD p.1 0 = 0 then p
    else (treeParent I s (partner I s p.1),
      p.2.1 ++ [partner I s p.1, treeParent I s (partner I s p.1)],
      p.2.2 ++ [s.mate.getD p.1 0 - 1, s.tedge.getD (partner I s p.1) 0 - 1]) := by
  unfold rootStep State.mateE State.tedgeE
  simp only [getD_ptr]
  cases h : s.mate.getD p.1 0 with
  | zero => rfl
  | succ e => simp only [ptr_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]

theorem rootStep_polytime : ComputableInPolyTime (fun q : (Inst × State) × (ℕ × List ℕ × List ℕ) ↦
    rootStep q.1.1 q.1.2 q.2) (encPair encIS encRoot) encRoot := by
  simp only [rootStep_eq]
  fun_prop

theorem length_rootStep_le (I : Inst) (s : State) (p : ℕ × List ℕ × List ℕ) :
    (encRoot (rootStep I s p)).length ≤
      (encRoot p).length + (20 * ((encInst I).length + (encState s).length) + 10) := by
  have h1 : s.mate.getD p.1 0 - 1 ≤ (encState s).length :=
    (Nat.sub_le _ _).trans ((getD_le_length_encNs _ _).trans (length_mate_le s))
  have h2 : s.tedge.getD (partner I s p.1) 0 - 1 ≤ (encState s).length :=
    (Nat.sub_le _ _).trans ((getD_le_length_encNs _ _).trans (length_tedge_le s))
  have h5 : partner I s p.1 ≤ (encInst I).length + (encState s).length := other_le I s _ _
  have h6 : treeParent I s (partner I s p.1) ≤ (encInst I).length + (encState s).length :=
    other_le I s _ _
  rw [rootStep_eq]
  split_ifs
  · omega
  · simp only [encRoot, length_encPair, length_encNs_append, length_encNs_cons, length_encNs_nil,
      encUnary_apply, List.length_replicate]
    omega

/-- The root path loop. -/
theorem rootLoop_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    (rootStep p.1 p.2.1)^[p.1.n] (p.2.2, [p.2.2], [])) encISN encRoot := by
  have hpar : ComputableInPolyTime (fun p : Inst × State × ℕ ↦ (p.1, p.2.1)) encISN encIS := by
    polytime
  have hcount : ComputableInPolyTime (fun p : Inst × State × ℕ ↦ p.1.n) encISN encUnary := by
    polytime
  have hinit : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
      ((p.2.2, [p.2.2], []) : ℕ × List ℕ × List ℕ)) encISN encRoot := by
    polytime
  have h := iterateWith_of_bounded_growth (par := fun p : Inst × State × ℕ ↦ (p.1, p.2.1))
    (count := fun p ↦ p.1.n) (init := fun p ↦ ((p.2.2, [p.2.2], []) : ℕ × List ℕ × List ℕ))
    (step := fun q ↦ rootStep q.1 q.2) hpar hcount hinit rootStep_polytime
    (growth := fun p ↦ 20 * (encISN p).length + 10)
    (((PolyBounded.const 20).mul .self).add (.const 10))
    (fun p r ↦ (length_rootStep_le p.1 p.2.1 r).trans (by
      have : (encInst p.1).length + (encState p.2.1).length ≤ (encISN p).length := by
        simp only [length_encPair]
        omega
      omega))
  exact h

theorem rootPath_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    rootPath p.1 p.2.1 p.2.2) encISN (encPair encNs encNs) := by
  simp only [rootPath_eq_iterate]
  have h := rootLoop_polytime
  polytime

@[fun_prop]
theorem rootPath' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ rootPath (fI a) (fs a) (g a)) input (encPair encNs encNs) :=
  rootPath_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem sameTree_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    sameTree p.1 p.2.1 p.2.2) encISN encBool := by
  unfold sameTree
  polytime

@[fun_prop]
theorem sameTree' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ sameTree (fI a) (fs a) (g a)) input encBool :=
  sameTree_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

/-! ### Grow and augment -/

theorem grow_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    grow p.1 p.2.1 p.2.2) encISN encState := by
  unfold grow
  polytime

@[fun_prop]
theorem grow' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ grow (fI a) (fs a) (g a)) input encState :=
  grow_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem flipMates_polytime : ComputableInPolyTime (fun p : ℕ × (List ℕ × List ℕ) × List ℕ ↦
    flipMates p.1 p.2.1 p.2.2) (encPair encUnary (encPair (encPair encNs encNs) encNs)) encNs := by
  unfold flipMates
  refine mapIdx' ((snd _ _).comp (snd _ _)) ?_
  have hpos : ComputableInPolyTime (fun q : (ℕ × (List ℕ × List ℕ) × List ℕ) × (ℕ × ℕ) ↦
      q.1.2.1.1.idxOf q.2.2 + q.1.2.1.1.idxOf q.2.2 % 2)
      (encPair (encPair encUnary (encPair (encPair encNs encNs) encNs)) (encPair encUnary encUnary))
      encUnary := by
    polytime
  refine ite_decide (by polytime) (unary_add' (listGetDWithInput (by polytime) hpos 0) (const 1))
    (by polytime)

@[fun_prop]
theorem flipMates' {P : α → List ℕ × List ℕ} {l : α → List ℕ}
    (hg : ComputableInPolyTime g input encUnary)
    (hP : ComputableInPolyTime P input (encPair encNs encNs))
    (hl : ComputableInPolyTime l input encNs) :
    ComputableInPolyTime (fun a ↦ flipMates (g a) (P a) (l a)) input encNs :=
  flipMates_polytime.comp (g := fun a ↦ (g a, P a, l a)) (hg.prod (hP.prod hl))

theorem augment_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    augment p.1 p.2.1 p.2.2) encISN encState := by
  unfold augment
  polytime

@[fun_prop]
theorem augment' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ augment (fI a) (fs a) (g a)) input encState :=
  augment_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

/-! ### Shrink -/

/-- The root path of the first end of `E[j]` (as in `shrink`). -/
def shrinkPX (I : Inst) (s : State) (j : ℕ) : List ℕ × List ℕ := rootPath I s (s.top (I.edge j).1)

/-- The root path of the second end of `E[j]` (as in `shrink`). -/
def shrinkPY (I : Inst) (s : State) (j : ℕ) : List ℕ × List ℕ := rootPath I s (s.top (I.edge j).2)

/-- The base of the new blossom (as in `shrink`). -/
def shrinkBase (I : Inst) (s : State) (j : ℕ) : ℕ :=
  ((shrinkPX I s j).1.find? (· ∈ (shrinkPY I s j).1)).getD (s.top (I.edge j).1)

/-- The children of the new blossom (as in `shrink`). -/
def shrinkKids (I : Inst) (s : State) (j : ℕ) : List ℕ :=
  ((shrinkPX I s j).1.take ((shrinkPX I s j).1.idxOf (shrinkBase I s j) + 1)).reverse ++
    (shrinkPY I s j).1.take ((shrinkPY I s j).1.idxOf (shrinkBase I s j))

/-- The circuit edges of the new blossom (as in `shrink`). -/
def shrinkCirc (I : Inst) (s : State) (j : ℕ) : List ℕ :=
  ((shrinkPX I s j).2.take ((shrinkPX I s j).1.idxOf (shrinkBase I s j))).reverse ++ [j] ++
    (shrinkPY I s j).2.take ((shrinkPY I s j).1.idxOf (shrinkBase I s j))

theorem shrink_eq (I : Inst) (s : State) (j : ℕ) : shrink I s j =
    { nb := s.nb + 1
      parent := (s.parent.mapIdx fun x p ↦ if x ∈ shrinkKids I s j then I.n + s.nb + 1 else p) ++
        [0]
      kids := s.kids ++ [shrinkKids I s j]
      circ := s.circ ++ [shrinkCirc I s j]
      alive := s.alive ++ [true]
      dual := s.dual ++ [0]
      mate := s.mate ++ [s.mate.getD (shrinkBase I s j) 0]
      label := s.label ++ [1]
      tedge := s.tedge ++ [0] } := rfl

@[fun_prop]
theorem shrinkPX' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ shrinkPX (fI a) (fs a) (g a)) input (encPair encNs encNs) := by
  unfold shrinkPX
  polytime

@[fun_prop]
theorem shrinkPY' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ shrinkPY (fI a) (fs a) (g a)) input (encPair encNs encNs) := by
  unfold shrinkPY
  polytime

theorem shrinkBase_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    shrinkBase p.1 p.2.1 p.2.2) encISN encUnary := by
  unfold shrinkBase
  polytime

@[fun_prop]
theorem shrinkBase' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ shrinkBase (fI a) (fs a) (g a)) input encUnary :=
  shrinkBase_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem shrinkKids_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    shrinkKids p.1 p.2.1 p.2.2) encISN encNs := by
  unfold shrinkKids
  polytime

@[fun_prop]
theorem shrinkKids' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ shrinkKids (fI a) (fs a) (g a)) input encNs :=
  shrinkKids_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem shrinkCirc_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    shrinkCirc p.1 p.2.1 p.2.2) encISN encNs := by
  unfold shrinkCirc
  polytime

@[fun_prop]
theorem shrinkCirc' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ shrinkCirc (fI a) (fs a) (g a)) input encNs :=
  shrinkCirc_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem shrink_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    shrink p.1 p.2.1 p.2.2) encISN encState := by
  simp only [shrink_eq]
  have hpar : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
      p.2.1.parent.mapIdx fun x q ↦ if x ∈ shrinkKids p.1 p.2.1 p.2.2 then p.1.n + p.2.1.nb + 1
        else q) encISN encNs :=
    mapIdx' (by polytime) (by polytime)
  refine State.mk' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> polytime

@[fun_prop]
theorem shrink' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ shrink (fI a) (fs a) (g a)) input encState :=
  shrink_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

/-! ### Expand -/

section Expand

variable {β : Type} {enc : β ↪ List Bool} {l : α → List β} {k : α → ℕ} {r : α → Bool}

@[fun_prop]
theorem orientNodes' (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) (hr : ComputableInPolyTime r input encBool) :
    ComputableInPolyTime (fun a ↦ orientNodes (l a) (k a) (r a)) input (encList enc) := by
  unfold orientNodes
  have hrot := rotate' hl hk
  exact ite hr (listAppend' (take' hrot (const 1)) (reverse' (drop' hrot (const 1)))) hrot

@[fun_prop]
theorem orientEdges' (hl : ComputableInPolyTime l input (encList enc))
    (hk : ComputableInPolyTime k input encUnary) (hr : ComputableInPolyTime r input encBool) :
    ComputableInPolyTime (fun a ↦ orientEdges (l a) (k a) (r a)) input (encList enc) := by
  unfold orientEdges
  have hrot := rotate' hl hk
  exact ite hr (reverse' hrot) hrot

end Expand

@[fun_prop]
theorem expLabel' (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ expLabel (g a) (h a)) input encUnary := by
  unfold expLabel
  polytime

@[fun_prop]
theorem expTedge' {t q : α → ℕ} {C : α → List ℕ} (ht : ComputableInPolyTime t input encUnary)
    (hC : ComputableInPolyTime C input encNs) (hq : ComputableInPolyTime q input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expTedge (t a) (C a) (q a) (g a)) input encUnary := by
  unfold expTedge
  polytime

@[fun_prop]
theorem expMate' {t q : α → ℕ} {C : α → List ℕ} (ht : ComputableInPolyTime t input encUnary)
    (hC : ComputableInPolyTime C input encNs) (hq : ComputableInPolyTime q input encUnary)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expMate (t a) (C a) (q a) (g a)) input encUnary := by
  unfold expMate
  polytime

/-- The tree edge of the expanded blossom (as in `expand`). -/
def expT (s : State) (U : ℕ) : ℕ := (s.tedgeE U).getD 0

/-- The mate edge of the expanded blossom (as in `expand`). -/
def expMM (s : State) (U : ℕ) : ℕ := (s.mateE U).getD 0

/-- The child entered by the mate edge (as in `expand`). -/
def expCm (I : Inst) (s : State) (U : ℕ) : ℕ := childToward s U (endIn I s (expMM s U) U)

/-- The position of the child entered by the tree edge (as in `expand`). -/
def expI₀ (I : Inst) (s : State) (U : ℕ) : ℕ :=
  (s.kidsOf U).idxOf (childToward s U (endIn I s (expT s U) U))

/-- The orientation of the circuit (as in `expand`). -/
def expRev (I : Inst) (s : State) (U : ℕ) : Bool :=
  decide (((s.kidsOf U).rotate (expI₀ I s U)).idxOf (expCm I s U) % 2 = 1)

/-- The oriented children (as in `expand`). -/
def expK (I : Inst) (s : State) (U : ℕ) : List ℕ :=
  orientNodes (s.kidsOf U) (expI₀ I s U) (expRev I s U)

/-- The oriented circuit edges (as in `expand`). -/
def expC (I : Inst) (s : State) (U : ℕ) : List ℕ :=
  orientEdges (s.circOf U) (expI₀ I s U) (expRev I s U)

/-- The position of the child entered by the mate edge in the oriented children. -/
def expQ (I : Inst) (s : State) (U : ℕ) : ℕ := (expK I s U).idxOf (expCm I s U)

theorem expand_eq (I : Inst) (s : State) (U : ℕ) : expand I s U =
    { s with
      parent := s.parent.mapIdx fun x p ↦ if x ∈ s.kidsOf U then 0 else p
      alive := s.alive.set U false
      label := s.label.mapIdx fun x l ↦
        if x ∈ s.kidsOf U then expLabel (expQ I s U) ((expK I s U).idxOf x) else l
      tedge := s.tedge.mapIdx fun x e ↦
        if x ∈ s.kidsOf U then expTedge (expT s U) (expC I s U) (expQ I s U)
          ((expK I s U).idxOf x) else e
      mate := s.mate.mapIdx fun x e ↦
        if x ∈ s.kidsOf U then expMate (expMM s U) (expC I s U) (expQ I s U)
          ((expK I s U).idxOf x) else e } := rfl

@[fun_prop]
theorem expT' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expT (fs a) (g a)) input encUnary := by
  unfold expT State.tedgeE
  simp only [getD_ptr]
  polytime

@[fun_prop]
theorem expMM' (hs : ComputableInPolyTime fs input encState)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expMM (fs a) (g a)) input encUnary := by
  unfold expMM State.mateE
  simp only [getD_ptr]
  polytime

@[fun_prop]
theorem expCm' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expCm (fI a) (fs a) (g a)) input encUnary := by
  unfold expCm
  polytime

@[fun_prop]
theorem expI₀' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expI₀ (fI a) (fs a) (g a)) input encUnary := by
  unfold expI₀
  polytime

@[fun_prop]
theorem expRev' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expRev (fI a) (fs a) (g a)) input encBool := by
  unfold expRev
  polytime

@[fun_prop]
theorem expK' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expK (fI a) (fs a) (g a)) input encNs := by
  unfold expK
  polytime

@[fun_prop]
theorem expC' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expC (fI a) (fs a) (g a)) input encNs := by
  unfold expC
  polytime

@[fun_prop]
theorem expQ' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expQ (fI a) (fs a) (g a)) input encUnary := by
  unfold expQ
  polytime

theorem expand_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    expand p.1 p.2.1 p.2.2) encISN encState := by
  simp only [expand_eq]
  have hpar : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
      p.2.1.parent.mapIdx fun x q ↦ if x ∈ p.2.1.kidsOf p.2.2 then 0 else q) encISN encNs :=
    mapIdx' (by polytime) (by polytime)
  have hlab : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
      p.2.1.label.mapIdx fun x l ↦ if x ∈ p.2.1.kidsOf p.2.2 then
        expLabel (expQ p.1 p.2.1 p.2.2) ((expK p.1 p.2.1 p.2.2).idxOf x) else l) encISN encNs :=
    mapIdx' (by polytime) (by polytime)
  have hted : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
      p.2.1.tedge.mapIdx fun x e ↦ if x ∈ p.2.1.kidsOf p.2.2 then
        expTedge (expT p.2.1 p.2.2) (expC p.1 p.2.1 p.2.2) (expQ p.1 p.2.1 p.2.2)
          ((expK p.1 p.2.1 p.2.2).idxOf x) else e) encISN encNs :=
    mapIdx' (by polytime) (by polytime)
  have hmate : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
      p.2.1.mate.mapIdx fun x e ↦ if x ∈ p.2.1.kidsOf p.2.2 then
        expMate (expMM p.2.1 p.2.2) (expC p.1 p.2.1 p.2.2) (expQ p.1 p.2.1 p.2.2)
          ((expK p.1 p.2.1 p.2.2).idxOf x) else e) encISN encNs :=
    mapIdx' (by polytime) (by polytime)
  polytime

@[fun_prop]
theorem expand' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ expand (fI a) (fs a) (g a)) input encState :=
  expand_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

/-! ### The event and the step -/

/-- The event with eliminators instead of `match`es. -/
theorem event_eq (I : Inst) (s : State) : event I s =
    ((List.range I.m).find? (fun j ↦ evenFree I s j ∧ slack I s j = 0)).elim
      (((List.range I.m).find? (fun j ↦ evenEven I s j ∧ slack I s j = 0)).elim
        (((s.surface I).find? (fun U ↦ I.n ≤ U ∧ s.lab U = 2 ∧ s.pi U = 0)).elim s
          (expand I s))
        (fun j ↦ if sameTree I s j then shrink I s j else augment I s j))
      (grow I s) := by
  unfold event
  cases (List.range I.m).find? (fun j ↦ evenFree I s j ∧ slack I s j = 0) with
  | some j => rfl
  | none =>
    cases (List.range I.m).find? (fun j ↦ evenEven I s j ∧ slack I s j = 0) with
    | some j => rfl
    | none =>
      cases (s.surface I).find? (fun U ↦ I.n ≤ U ∧ s.lab U = 2 ∧ s.pi U = 0) <;> rfl

theorem event_polytime : ComputableInPolyTime (fun p : Inst × State ↦ event p.1 p.2) encIS
    encState := by
  simp only [event_eq]
  have h1 : ComputableInPolyTime (fun p : Inst × State ↦
      (List.range p.1.m).find? (fun j ↦ evenFree p.1 p.2 j ∧ slack p.1 p.2 j = 0)) encIS
      (encOption encUnary) := by polytime
  have h2 : ComputableInPolyTime (fun p : Inst × State ↦
      (List.range p.1.m).find? (fun j ↦ evenEven p.1 p.2 j ∧ slack p.1 p.2 j = 0)) encIS
      (encOption encUnary) := by polytime
  have h3 : ComputableInPolyTime (fun p : Inst × State ↦
      (p.2.surface p.1).find? (fun U ↦ p.1.n ≤ U ∧ p.2.lab U = 2 ∧ p.2.pi U = 0)) encIS
      (encOption encUnary) := by polytime
  have he : ComputableInPolyTime (fun p : Inst × State ↦
      (((p.2.surface p.1).find? (fun U ↦ p.1.n ≤ U ∧ p.2.lab U = 2 ∧ p.2.pi U = 0)).elim p.2
        (expand p.1 p.2))) encIS encState :=
    elimOption' h3 (snd _ _) (by polytime)
  have hs : ComputableInPolyTime (fun q : (Inst × State) × ℕ ↦
      if sameTree q.1.1 q.1.2 q.2 then shrink q.1.1 q.1.2 q.2 else augment q.1.1 q.1.2 q.2)
      (encPair encIS encUnary) encState := by polytime
  exact elimOption' h1 (elimOption' h2 he hs) (by polytime)

@[fun_prop]
theorem event' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ event (fI a) (fs a)) input encState :=
  event_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

theorem step₀_polytime : ComputableInPolyTime (fun p : Inst × State ↦ step₀ p.1 p.2) encIS
    encState := by
  unfold step₀
  polytime

@[fun_prop]
theorem step₀' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ step₀ (fI a) (fs a)) input encState :=
  step₀_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

@[fun_prop]
theorem clampList' {L b : α → ℕ} {l : α → List ℕ} (hL : ComputableInPolyTime L input encUnary)
    (hb : ComputableInPolyTime b input encUnary) (hl : ComputableInPolyTime l input encNs) :
    ComputableInPolyTime (fun a ↦ clampList (L a) (b a) (l a)) input encNs := by
  unfold clampList
  exact mapWithInput (take' hl hL) (unary_min' (snd _ _) (hb.comp (fst _ _)))

theorem clampS_polytime : ComputableInPolyTime (fun p : Inst × State ↦ clampS p.1 p.2) encIS
    encState := by
  unfold clampS
  have hk : ComputableInPolyTime (fun p : Inst × State ↦
      (p.2.kids.take p.1.L).map (clampList p.1.L (p.1.L + p.1.m))) encIS encNss := by
    polytime
  have hc : ComputableInPolyTime (fun p : Inst × State ↦
      (p.2.circ.take p.1.L).map (clampList p.1.L (p.1.L + p.1.m))) encIS encNss := by
    polytime
  have hd : ComputableInPolyTime (fun p : Inst × State ↦
      (p.2.dual.take p.1.L).map fun z ↦ max (-(p.1.K : ℤ)) (min (p.1.K : ℤ) z)) encIS
      encZs := by
    polytime
  exact State.mk' (by polytime) (by polytime) hk hc (by polytime) hd (by polytime) (by polytime)
    (by polytime)

@[fun_prop]
theorem clampS' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ clampS (fI a) (fs a)) input encState :=
  clampS_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

/-- **One iteration** of the blossom algorithm is computed in polynomial time. -/
theorem step_polytime : ComputableInPolyTime (fun p : Inst × State ↦ step p.1 p.2) encIS
    encState := by
  unfold step
  polytime

/-- **The state-size bound**: the encoded length of a state in the range of `step` is at most
`stateBound L (L + m) K.size`; no invariant of the algorithm is used. -/
theorem length_encState_step_le (I : Inst) (s : State) :
    (encState (step I s)).length ≤ stateBound I.L (I.L + I.m) I.K.size :=
  length_encState_clampS_le I _

@[fun_prop]
theorem step' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) :
    ComputableInPolyTime (fun a ↦ step (fI a) (fs a)) input encState :=
  step_polytime.comp (g := fun a ↦ (fI a, fs a)) (hI.prod hs)

end GraphicTSP.Matching.Edmonds.Bin
