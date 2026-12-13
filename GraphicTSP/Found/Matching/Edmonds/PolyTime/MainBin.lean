module

public import GraphicTSP.Found.Matching.Edmonds.PolyTime.StepBin
public import GraphicTSP.Found.Spec

/-!
# Polynomial-time certificates for the blossom algorithm, binary costs: the loop and the output

The polynomial-time half of `IsCertPMAlgBin edmondsAlg` (Theorem 2.9), for the input encoding
`encWeightedBin` (costs in binary).

* **The instance**: `relabel_polytime`, `toInst_polytime` (from `encWeightedBin`: the doubled
  costs and their bound `B = 2 ∑ c` by binary arithmetic).
* **The main loop**: `run (toInst x) = (step I)^[fuel] (init I)` is certified by cslib-frontier's
  plain `iterateWith` with the captured parameter `I = toInst x` and the unary count
  `fuel = (2n + 1)(n + 1)`, independent of the costs. Every iterate is the initial state or in the
  range of `step`, hence bounded (`stateLe_init`, `stateLe_clampS`): its encoded length is at most
  `stateBound L (L + m) K.size`, a polynomial in the input length since `K = fuel · B` has
  polynomially many bits (`stateBound_polytime`). No correctness invariant is used
  (`run_polytime`).
* **The final expansion**: `finalMate` is a fold over the pairs of consecutive ancestors with a
  single natural accumulator; `descend` returns its accumulator or a circuit edge, so the growth is
  bounded by the encoded state (`descend_le`). Then `output`.
* **Main result**: `edmondsAlg_polytimeBin : ComputableInPolyTime edmondsAlg encWeightedBin
  encBoolList`.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds.Bin

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

variable {fI : α → Inst} {fs : α → State} {g h : α → ℕ}

/-! ### The instance -/

/-- An instance built from computed fields. -/
@[fun_prop]
theorem Inst.mk' {f₁ f₄ : α → ℕ} {f₂ : α → List (ℕ × ℕ)} {f₃ : α → List ℕ}
    (h₁ : ComputableInPolyTime f₁ input encUnary) (h₂ : ComputableInPolyTime f₂ input encEdges)
    (h₃ : ComputableInPolyTime f₃ input encWs) (h₄ : ComputableInPolyTime f₄ input encNat) :
    ComputableInPolyTime (fun a ↦ Inst.mk (f₁ a) (f₂ a) (f₃ a) (f₄ a)) input encInst :=
  inst_mk_polytime.comp (g := fun a ↦ (f₁ a, f₂ a, f₃ a, f₄ a)) (h₁.prod (h₂.prod (h₃.prod h₄)))

theorem relabel_polytime : ComputableInPolyTime relabel encMGraph encEdges := by
  unfold relabel
  polytime

@[fun_prop]
theorem relabel' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ relabel (f a)) input encEdges :=
  relabel_polytime.comp hf

theorem toInst_polytime : ComputableInPolyTime toInst encWeightedBin encInst := by
  unfold toInst
  polytime

/-! ### The main loop -/

theorem init_polytime : ComputableInPolyTime init encInst encState := by
  unfold init
  polytime

theorem stateBound_polytime : ComputableInPolyTime (fun x : MGraph × List ℕ ↦
    stateBound (toInst x).L ((toInst x).L + (toInst x).m) (toInst x).K.size) encWeightedBin
    encUnary := by
  have h := toInst_polytime
  have hK : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ (toInst x).K.size) encWeightedBin
      encUnary :=
    binary_size.comp (Inst.K' h)
  unfold stateBound
  fun_prop

theorem length_iterate_step_le (I : Inst) (i : ℕ) :
    (encState ((step I)^[i] (init I))).length ≤ stateBound I.L (I.L + I.m) I.K.size := by
  cases i with
  | zero => exact length_encState_le (stateLe_init I)
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact length_encState_step_le I _

/-- **The main loop** runs in polynomial time: the states are clamped (`stateLe_clampS`). -/
theorem run_polytime : ComputableInPolyTime (fun x ↦ run (toInst x)) encWeightedBin encState := by
  have hcount : ComputableInPolyTime (fun x ↦ (toInst x).fuel) encWeightedBin encUnary :=
    Inst.fuel' toInst_polytime
  have hinit : ComputableInPolyTime (fun x ↦ init (toInst x)) encWeightedBin encState :=
    init_polytime.comp toInst_polytime
  have h := ComputableInPolyTime.iterateWith (par := toInst)
    (count := fun x ↦ (toInst x).fuel) (init := fun x ↦ init (toInst x)) (step := step)
    toInst_polytime hcount hinit step_polytime stateBound_polytime.polyBounded
    (fun x i _ ↦ length_iterate_step_le (toInst x) i)
  exact h

/-! ### The final expansion and the output -/

@[fun_prop]
theorem pairPos' (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ pairPos (g a)) input encUnary := by
  unfold pairPos
  polytime

/-- Inputs: an instance, a state and three numbers. -/
abbrev encISNNN : Inst × State × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encInst (encPair encState (encPair encUnary (encPair encUnary encUnary)))

theorem descend_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ × ℕ × ℕ ↦
    descend p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encISNNN encUnary := by
  unfold descend
  polytime

@[fun_prop]
theorem descend' {k : α → ℕ} (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ descend (fI a) (fs a) (g a) (h a) (k a)) input encUnary :=
  descend_polytime.comp (g := fun a ↦ (fI a, fs a, g a, h a, k a))
    (hI.prod (hs.prod (hg.prod (hh.prod hk))))

theorem length_circOf_le (s : State) (X : ℕ) :
    (encNs (s.circOf X)).length ≤ (encState s).length := by
  refine le_trans ?_ (length_circ_le s)
  unfold State.circOf
  rw [List.getD_eq_getElem?_getD]
  cases hX : s.circ[X]? with
  | none => simp
  | some l => exact length_le_encList_of_mem encNs (List.mem_of_getElem? hX)

theorem descend_le (I : Inst) (s : State) (e X d : ℕ) :
    descend I s e X d ≤ e + (encState s).length := by
  have := (getD_le_length_encNs (s.circOf X) ((((s.kidsOf X).idxOf
    (childToward s X (endIn I s e X))) + pairPos ((((s.kidsOf X).idxOf d) + (s.kidsOf X).length -
    (s.kidsOf X).idxOf (childToward s X (endIn I s e X))) % (s.kidsOf X).length)) %
    (s.kidsOf X).length)).trans (length_circOf_le s X)
  unfold descend
  dsimp only
  split_ifs <;> omega

theorem finalMate_eq (I : Inst) (s : State) (v : ℕ) : finalMate I s v =
    ((s.anc v).reverse.zip (s.anc v).reverse.tail).foldl (fun e p ↦ descend I s e p.1 p.2)
      (s.mate.getD (s.top v) 0 - 1) := by
  unfold finalMate State.mateE
  rw [getD_ptr]

/-- The pairs of consecutive ancestors, from the top down. -/
theorem ancPairs_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    (p.2.1.anc p.2.2).reverse.zip (p.2.1.anc p.2.2).reverse.tail) encISN
    (encList (encPair encUnary encUnary)) := by
  have h : ComputableInPolyTime (fun p : Inst × State × ℕ ↦ (p.2.1.anc p.2.2).reverse) encISN
      encNs := reverse' (by polytime)
  exact (zip encUnary encUnary).comp (g := fun p : Inst × State × ℕ ↦
    ((p.2.1.anc p.2.2).reverse, (p.2.1.anc p.2.2).reverse.tail)) (h.prod (tail' h))

theorem finalMateInit_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    p.2.1.mate.getD (p.2.1.top p.2.2) 0 - 1) encISN encUnary := by
  polytime

theorem descendStep_polytime : ComputableInPolyTime (fun q : ((Inst × State) × ℕ) × (ℕ × ℕ) ↦
    descend q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
    (encPair (encPair encIS encUnary) (encPair encUnary encUnary)) encUnary := by
  polytime

theorem length_descend_le (p : Inst × State × ℕ) (e : ℕ) (q : ℕ × ℕ) :
    (encUnary (descend p.1 p.2.1 e q.1 q.2)).length ≤ (encUnary e).length + (encISN p).length := by
  have h1 := descend_le p.1 p.2.1 e q.1 q.2
  have h2 : (encState p.2.1).length ≤ (encISN p).length := by
    simp only [length_encPair]
    omega
  simp only [encUnary_apply, List.length_replicate]
  omega

theorem finalMate_polytime : ComputableInPolyTime (fun p : Inst × State × ℕ ↦
    finalMate p.1 p.2.1 p.2.2) encISN encUnary := by
  simp only [finalMate_eq]
  exact foldlWith_of_bounded_growth (encIn := encISN) (encA := encPair encUnary encUnary)
    (encB := encUnary) (encL := encList (encPair encUnary encUnary)) (encP := encIS)
    (par := fun p ↦ (p.1, p.2.1))
    (list := fun p ↦ (p.2.1.anc p.2.2).reverse.zip (p.2.1.anc p.2.2).reverse.tail)
    (init := fun p ↦ p.2.1.mate.getD (p.2.1.top p.2.2) 0 - 1)
    (step := fun r e q ↦ descend r.1 r.2 e q.1 q.2) (by polytime) ancPairs_polytime
    finalMateInit_polytime descendStep_polytime (growth := fun p ↦ (encISN p).length) .self
    (fun p e q _ ↦ length_descend_le p e q)

@[fun_prop]
theorem finalMate' (hI : ComputableInPolyTime fI input encInst)
    (hs : ComputableInPolyTime fs input encState) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ finalMate (fI a) (fs a) (g a)) input encUnary :=
  finalMate_polytime.comp (g := fun a ↦ (fI a, fs a, g a)) (hI.prod (hs.prod hg))

theorem output_polytime : ComputableInPolyTime (fun p : Inst × State ↦ output p.1 p.2) encIS
    (encList encBool) := by
  unfold output
  polytime

/-- **Edmonds' weighted blossom algorithm runs in polynomial time in the bit length of the costs**:
the polynomial-time half of `IsCertPMAlgBin edmondsAlg`. -/
theorem _root_.GraphicTSP.Matching.edmondsAlg_polytimeBin :
    ComputableInPolyTime edmondsAlg encWeightedBin encBoolList := by
  have h := output_polytime.comp (g := fun x ↦ (toInst x, run (toInst x)))
    (toInst_polytime.prod run_polytime)
  exact h

end GraphicTSP.Matching.Edmonds.Bin
