module

public import GraphicTSP.Reduce.Expand
public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Polynomial-time certificates: the reduction's graph operations

Turing-machine polynomial-time certificates for the operations the reduction applies at a node:
the contraction `MGraph.contract` (`Reduce/Contract.lean`), the contraction lift `liftC` with the
capped exact solver (`Reduce/Lift.lean`), the split lift `unionLift` (`Reduce/Split.lean`), and
the multiplicity normalization `normL` (`Reduce/Expand.lean`). Each helper has a composable
`@[fun_prop]` form so that the `polytime` tactic can use it inside larger programs.

## Main results

* `contract_polytime`, `liftC_polytime`, `unionLift_polytime`, `normL_polytime`.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Normalization -/

theorem redN_polytime : ComputableInPolyTime redN encUnary encUnary := by
  unfold redN
  polytime

@[fun_prop]
theorem redN' {f : α → ℕ} (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a ↦ redN (f a)) input encUnary :=
  redN_polytime.comp hf

/-- **Normalization runs in polynomial time.** -/
theorem normL_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ normL p.1 p.2)
    encGL (encList encUnary) := by
  unfold normL
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem normL' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ normL (f a) (g a)) input (encList encUnary) :=
  normL_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Contraction -/

theorem cmap_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ × ℕ ↦ cmap p.1 p.2.1 p.2.2)
    (encPair (encList encUnary) (encPair encUnary encUnary)) encUnary := by
  unfold cmap
  polytime

@[fun_prop]
theorem cmap' {f : α → List ℕ} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input (encList encUnary))
    (hg : ComputableInPolyTime g input encUnary) (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ cmap (f a) (g a) (h a)) input encUnary :=
  cmap_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem samePair_polytime : ComputableInPolyTime (fun p : (ℕ × ℕ) × (ℕ × ℕ) ↦ samePair p.1 p.2)
    (encPair encDart encDart) encBool := by
  unfold samePair
  polytime

@[fun_prop]
theorem samePair' {f g : α → ℕ × ℕ} (hf : ComputableInPolyTime f input encDart)
    (hg : ComputableInPolyTime g input encDart) :
    ComputableInPolyTime (fun a ↦ samePair (f a) (g a)) input encBool :=
  samePair_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- Input encoding of a graph, a vertex list and two numbers. -/
abbrev encGLNN : MGraph × List ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encMGraph (encPair (encList encUnary) (encPair encUnary encUnary))

/-- Input encoding of a graph, a vertex list and a number. -/
abbrev encGLN : MGraph × List ℕ × ℕ ↪ List Bool :=
  encPair encMGraph (encPair (encList encUnary) encUnary)

theorem cedge_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × ℕ × ℕ ↦
    p.1.cedge p.2.1 p.2.2.1 p.2.2.2) encGLNN encDart := by
  unfold MGraph.cedge cmap
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem cedge' {f : α → MGraph} {g : α → List ℕ} {h k : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).cedge (g a) (h a) (k a)) input encDart :=
  cedge_polytime.comp (g := fun a ↦ (f a, g a, h a, k a)) (hf.prod (hg.prod (hh.prod hk)))

theorem cKeep_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × ℕ × ℕ ↦
    p.1.cKeep p.2.1 p.2.2.1 p.2.2.2) encGLNN encBool := by
  unfold MGraph.cKeep MGraph.cedge samePair cmap
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem cKeep' {f : α → MGraph} {g : α → List ℕ} {h k : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).cKeep (g a) (h a) (k a)) input encBool :=
  cKeep_polytime.comp (g := fun a ↦ (f a, g a, h a, k a)) (hf.prod (hg.prod (hh.prod hk)))

theorem contractIdx_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × ℕ ↦
    p.1.contractIdx p.2.1 p.2.2) encGLN (encList encUnary) := by
  unfold MGraph.contractIdx
  polytime

@[fun_prop]
theorem contractIdx' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).contractIdx (g a) (h a)) input (encList encUnary) :=
  contractIdx_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-- **Contraction runs in polynomial time.** -/
theorem contract_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × ℕ ↦
    p.1.contract p.2.1 p.2.2) encGLN encMGraph := by
  unfold MGraph.contract
  polytime

@[fun_prop]
theorem contract' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).contract (g a) (h a)) input encMGraph :=
  contract_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-! ### The contraction lift -/

theorem addL_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦
    addL p.1 p.2.1 p.2.2) encGLL (encList encUnary) := by
  unfold addL
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem addL' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ addL (f a) (g a) (h a)) input (encList encUnary) :=
  addL_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem degL_polytime : ComputableInPolyTime (fun p : (MGraph × List ℕ) × ℕ ↦
    degL p.1.1 p.1.2 p.2) (encPair encGL encUnary) encUnary := by
  unfold degL
  simp only [getD_eq_getDN, getD_edges_eq_endsN]
  polytime

@[fun_prop]
theorem degL' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ degL (f a) (g a) (h a)) input encUnary :=
  degL_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-- Input encoding of a graph, a vertex list with a representative, and a solution. -/
abbrev encLift : MGraph × (List ℕ × ℕ) × List ℕ ↪ List Bool :=
  encPair encMGraph (encPair (encPair (encList encUnary) encUnary) (encList encUnary))

theorem cLift_polytime : ComputableInPolyTime (fun p : MGraph × (List ℕ × ℕ) × List ℕ ↦
    cLift p.1 p.2.1.1 p.2.1.2 p.2.2) encLift (encList encUnary) := by
  unfold cLift
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem cLift' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ} {k : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary)
    (hk : ComputableInPolyTime k input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ cLift (f a) (g a) (h a) (k a)) input (encList encUnary) :=
  cLift_polytime.comp (g := fun a ↦ (f a, (g a, h a), k a)) (hf.prod ((hg.prod hh).prod hk))

theorem liftOdd_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦
    liftOdd p.1 p.2.1 p.2.2) encGLL (encList encUnary) := by
  unfold liftOdd
  polytime

@[fun_prop]
theorem liftOdd' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ liftOdd (f a) (g a) (h a)) input (encList encUnary) :=
  liftOdd_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem liftTarget_polytime : ComputableInPolyTime liftTarget (encList encUnary)
    (encList encUnary) := by
  unfold liftTarget
  polytime

@[fun_prop]
theorem liftTarget' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ liftTarget (f a)) input (encList encUnary) :=
  liftTarget_polytime.comp hf

/-- **The contraction lift runs in polynomial time**, with the capped exact solver. -/
theorem liftC_polytime (cap : ℕ) : ComputableInPolyTime (fun p : MGraph × (List ℕ × ℕ) × List ℕ ↦
    liftC (exactConn cap) p.1 p.2.1.1 p.2.1.2 p.2.2) encLift (encList encUnary) := by
  unfold liftC
  polytime

@[fun_prop]
theorem liftC' (cap : ℕ) {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ} {k : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary)
    (hk : ComputableInPolyTime k input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ liftC (exactConn cap) (f a) (g a) (h a) (k a)) input
      (encList encUnary) :=
  (liftC_polytime cap).comp (g := fun a ↦ (f a, (g a, h a), k a)) (hf.prod ((hg.prod hh).prod hk))

/-! ### The split lift -/

/-- Input encoding of a graph with two pairs of lists. -/
abbrev encUnion : MGraph × (List ℕ × List ℕ) × (List ℕ × List ℕ) ↪ List Bool :=
  encPair encMGraph (encPair (encPair (encList encUnary) (encList encUnary))
    (encPair (encList encUnary) (encList encUnary)))

/-- **The split lift runs in polynomial time.** -/
theorem unionLift_polytime : ComputableInPolyTime
    (fun p : MGraph × (List ℕ × List ℕ) × (List ℕ × List ℕ) ↦
      unionLift p.1 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2) encUnion (encList encUnary) := by
  unfold unionLift
  polytime

@[fun_prop]
theorem unionLift' {f : α → MGraph} {g h k m : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary))
    (hk : ComputableInPolyTime k input (encList encUnary))
    (hm : ComputableInPolyTime m input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ unionLift (f a) (g a) (h a) (k a) (m a)) input
      (encList encUnary) :=
  unionLift_polytime.comp (g := fun a ↦ (f a, (g a, h a), (k a, m a)))
    (hf.prod ((hg.prod hh).prod (hk.prod hm)))

end GraphicTSP.Reduce
