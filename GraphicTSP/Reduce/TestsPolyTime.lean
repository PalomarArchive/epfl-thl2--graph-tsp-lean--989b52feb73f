module

public import GraphicTSP.Reduce.Separator
public import GraphicTSP.Reduce.GreedyPolyTime
public import GraphicTSP.Found.Graph.OpsPolyTime
public import GraphicTSP.Found.Graph.Check

/-!
# Polynomial-time certificates: the reduction's tests

Turing-machine polynomial-time certificates for the two searches the reduction runs at a node
(`Reduce/Tests.lean`, `Reduce/Separator.lean`): the search for a cheap contraction
`findContraction K` (sets of at most `K + 5` vertices, each tested with the capped exact solver)
and the search for a separator `findSeparator K` (connected sets of at most five vertices, each
tested with the greedy split rule). Both enumerate polynomially many candidates for fixed `K`.

## Main results

* `findContraction_polytime`, `findSeparator_polytime`, with composable forms
  `findContraction'`, `findSeparator'`.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### The contraction test -/

/-- A `max` fold of unary naturals, in unary (as in cslib-frontier's `unary_foldl_max`). -/
theorem foldlMax_polytime (init : ℕ) :
    ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max init) (encList encUnary) encUnary := by
  refine foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (list := id) (init := fun _ ↦ init) (step := max)
    id' (const init) unary_max (B := fun l ↦ init + (encList encUnary l).length)
    ((PolyBounded.const init).add .self) (fun l i _ ↦ ?_)
  simp only [encUnary_apply, List.length_replicate]
  refine (List.max_le_iff (l := _ :: _) (by simp)).mpr ?_
  simp only [List.mem_cons, forall_eq_or_imp]
  refine ⟨Nat.le_add_right _ _, fun x hx ↦ ?_⟩
  have hsz := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
    l x (List.mem_of_mem_take hx)
  simp only [encUnary_apply, List.length_replicate] at hsz
  omega

@[fun_prop]
theorem foldl_max_zero' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).foldl max 0) input encUnary :=
  (foldlMax_polytime 0).comp hf

@[fun_prop]
theorem labels' {f : α → MGraph} {g : α → List ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ Exact.labels (f a) (g a)) input (encList encUnary) :=
  Exact.labels_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem ellFeasB_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦
    ellFeasB p.1 p.2.1 p.2.2) encGLL encBool := by
  unfold ellFeasB Exact.degL MGraph.labelOf
  simp only [getD_eq_getDN]
  polytime

@[fun_prop]
theorem ellFeasB' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ ellFeasB (f a) (g a) (h a)) input encBool :=
  ellFeasB_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem ellVal_polytime (cap : ℕ) : ComputableInPolyTime (fun p : MGraph × List ℕ ↦
    ellVal p.1 cap p.2) encGL encUnary := by
  unfold ellVal
  polytime

@[fun_prop]
theorem ellVal' (cap : ℕ) {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ ellVal (f a) cap (g a)) input encUnary :=
  (ellVal_polytime cap).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem cWVal_polytime (cap : ℕ) : ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦
    cWVal p.1 cap p.2.1 p.2.2) encGLL encUnary := by
  unfold cWVal
  polytime

@[fun_prop]
theorem cWVal' (cap : ℕ) {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ cWVal (f a) cap (g a) (h a)) input encUnary :=
  (cWVal_polytime cap).comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem uVal_polytime (cap r : ℕ) : ComputableInPolyTime (fun p : MGraph × List ℕ ↦
    uVal p.1 cap r p.2) encGL encUnary := by
  unfold uVal
  polytime

@[fun_prop]
theorem uVal' (cap r : ℕ) {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ uVal (f a) cap r (g a)) input encUnary :=
  (uVal_polytime cap r).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem cheapB_polytime (K : ℕ) : ComputableInPolyTime (fun p : MGraph × List ℕ ↦
    cheapB p.1 K p.2) encGL encBool := by
  unfold cheapB
  polytime

@[fun_prop]
theorem cheapB' (K : ℕ) {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ cheapB (f a) K (g a)) input encBool :=
  (cheapB_polytime K).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **The contraction search runs in polynomial time** (for fixed `K`). -/
theorem findContraction_polytime (K : ℕ) :
    ComputableInPolyTime (findContraction K) encMGraph (encOption (encList encUnary)) := by
  unfold findContraction
  exact Search.firstSat' (p := fun G W ↦ cheapB G K W = true)
    (Enum.subsetsUpTo' (by polytime) (K + 5)) (by simp only [Bool.decide_eq_true]; polytime)

@[fun_prop]
theorem findContraction' (K : ℕ) {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ findContraction K (f a)) input (encOption (encList encUnary)) :=
  (findContraction_polytime K).comp hf

/-! ### The separator test -/

theorem compsIn_polytime : ComputableInPolyTime compsIn encMGraph encComps := by
  unfold compsIn
  polytime

@[fun_prop]
theorem compsIn' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ compsIn (f a)) input encComps :=
  compsIn_polytime.comp hf

theorem outside_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ outside p.1 p.2) encGL
    (encList encUnary) := by
  unfold outside
  polytime

@[fun_prop]
theorem outside' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ outside (f a) (g a)) input (encList encUnary) :=
  outside_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem compsOf_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ compsOf p.1 p.2) encGL
    encComps := by
  unfold compsOf
  polytime

@[fun_prop]
theorem compsOf' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ compsOf (f a) (g a)) input encComps :=
  compsOf_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem sepB_polytime (K : ℕ) : ComputableInPolyTime (fun p : MGraph × List ℕ ↦
    sepB p.1 K p.2) encGL encBool := by
  unfold sepB
  polytime

@[fun_prop]
theorem sepB' (K : ℕ) {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ sepB (f a) K (g a)) input encBool :=
  (sepB_polytime K).comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The separator search: the first separator candidate. -/
theorem firstSep_polytime (K : ℕ) : ComputableInPolyTime
    (fun G : MGraph ↦ Search.firstSat (fun S ↦ sepB G K S = true) (Enum.subsetsUpTo G.verts 5))
    encMGraph (encOption (encList encUnary)) :=
  Search.firstSat' (p := fun G S ↦ sepB G K S = true)
    (Enum.subsetsUpTo' (by polytime) 5) (by simp only [Bool.decide_eq_true]; polytime)

/-- Separator triples: the separator and the two sides. -/
abbrev encSep : List ℕ × List ℕ × List ℕ ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))

theorem findSeparator_eq (K : ℕ) (G : MGraph) : findSeparator K G =
    (Search.firstSat (fun S ↦ sepB G K S = true) (Enum.subsetsUpTo G.verts 5)).elim none
      fun S ↦ (greedySplit K (compsOf G S)).map fun PQ ↦ (S, PQ.1.flatten, PQ.2.flatten) := by
  unfold findSeparator
  cases Search.firstSat (fun S ↦ sepB G K S = true) (Enum.subsetsUpTo G.verts 5) <;> rfl

/-- **The separator search runs in polynomial time** (for fixed `K`). -/
theorem findSeparator_polytime (K : ℕ) :
    ComputableInPolyTime (findSeparator K) encMGraph (encOption encSep) := by
  rw [show findSeparator K = _ from funext (findSeparator_eq K)]
  exact optionElimWithInput (firstSep_polytime K) (const none) (by polytime)

@[fun_prop]
theorem findSeparator' (K : ℕ) {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ findSeparator K (f a)) input (encOption encSep) :=
  (findSeparator_polytime K).comp hf

end GraphicTSP.Reduce
