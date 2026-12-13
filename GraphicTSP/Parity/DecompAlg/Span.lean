module

public import GraphicTSP.Parity.DecompAlg.Dist
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
public import CslibFrontier.Foundations.Data.List.EraseDups

/-!
# Polynomial time of the decomposition: the trees and one shortening step

Certificates for the list helpers (`pathEdges`, `sameE`, `nrm`, `ecount`, `seg`, `argminBy`), the
first tree (`kruskalStep`, `stree`: a fold whose edge list is a sublist of the edges read so far),
`greedyZ` (a fold whose state is a sublist of `V(T)`), `span`, the violation search (`mkd`,
`runOK`, `isViol`, `candidates`, `findViol`) and the shortening step (`lastIdx`, `firstIdxAfter`,
`stP`, …, `stNew`, `shortenStep`), each with a composable `@[fun_prop]` form.

`ecount` counts distinct entries with `List.dedup`; it is restated with `eraseDupsBy`, which has a
rule (`ecount_eq_eraseDupsBy`).
-/

@[expose] public section

namespace GraphicTSP.Decomp.Alg

open Turing.MultiTapeTM ComputableInPolyTime ListGraph PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Edge lists -/

@[fun_prop] theorem pathEdges' {l : α → List ℕ} (hl : ComputableInPolyTime l input encVs) :
    ComputableInPolyTime (fun a ↦ pathEdges (l a)) input encE := by
  unfold pathEdges
  polytime

@[fun_prop] theorem sameE' {e f : α → ℕ × ℕ}
    (he : ComputableInPolyTime e input (encPair encUnary encUnary))
    (hf : ComputableInPolyTime f input (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a ↦ sameE (e a) (f a)) input encBool := by
  unfold sameE
  polytime

@[fun_prop] theorem nrm' {e : α → ℕ × ℕ}
    (he : ComputableInPolyTime e input (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a ↦ nrm (e a)) input (encPair encUnary encUnary) := by
  unfold nrm
  polytime

theorem ecount_eq_eraseDupsBy (E : EdgeList) :
    ecount E = (((E.filter fun p ↦ p.1 != p.2).map nrm).eraseDupsBy (· == ·)).length := by
  unfold ecount
  rw [← List.card_toFinset, ← List.length_eraseDups]
  rfl

@[fun_prop] theorem ecount' {E : α → EdgeList} (hE : ComputableInPolyTime E input encE) :
    ComputableInPolyTime (fun a ↦ ecount (E a)) input encUnary := by
  simp only [ecount_eq_eraseDupsBy]
  polytime

@[fun_prop] theorem seg' {l : α → List ℕ} {i j : α → ℕ}
    (hl : ComputableInPolyTime l input encVs) (hi : ComputableInPolyTime i input encUnary)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ seg (l a) (i a) (j a)) input encVs := by
  unfold seg
  polytime

theorem length_pathEdges_le (l : List ℕ) : (pathEdges l).length ≤ l.length := by
  simp [pathEdges]

theorem mem_of_mem_pathEdges {l : List ℕ} {e : ℕ × ℕ} (h : e ∈ pathEdges l) :
    e.1 ∈ l ∧ e.2 ∈ l := by
  unfold pathEdges at h
  exact ⟨List.of_mem_zip h |>.1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

theorem length_seg_le (l : List ℕ) (i j : ℕ) : (seg l i j).length ≤ l.length := by
  simp only [seg, List.length_take, List.length_drop]
  omega

theorem mem_of_mem_seg {l : List ℕ} {i j v : ℕ} (h : v ∈ seg l i j) : v ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

/-! ### First minimizers -/

/-- `argminBy f l` is an entry of `l`, or `0`. -/
theorem argminBy_mem (f : ℕ → ℕ) (l : List ℕ) : argminBy f l ∈ l ∨ argminBy f l = 0 := by
  unfold argminBy
  have key : ∀ (m : List ℕ) (b : ℕ), (b ∈ l ∨ b = 0) → (∀ x ∈ m, x ∈ l) →
      (m.foldl (fun b x ↦ if f x < f b then x else b) b ∈ l ∨
        m.foldl (fun b x ↦ if f x < f b then x else b) b = 0) := by
    intro m
    induction m with
    | nil => intro b hb _; exact hb
    | cons x m ih =>
      intro b hb hm
      rw [List.foldl_cons]
      refine ih _ ?_ fun y hy ↦ hm y (List.mem_cons_of_mem _ hy)
      split_ifs
      · exact Or.inl (hm x List.mem_cons_self)
      · exact hb
  refine key l _ ?_ fun _ h ↦ h
  cases l with
  | nil => exact Or.inr rfl
  | cons x l => exact Or.inl List.mem_cons_self

/-- **First minimizers** of a key capturing the input. -/
@[fun_prop] theorem argminBy' {f : α → ℕ → ℕ} {l : α → List ℕ}
    (hl : ComputableInPolyTime l input encVs)
    (hf : ComputableInPolyTime (fun p : α × ℕ ↦ f p.1 p.2) (encPair input encUnary) encUnary) :
    ComputableInPolyTime (fun a ↦ argminBy (f a) (l a)) input encUnary := by
  unfold argminBy
  obtain ⟨c, d, hc⟩ := hl.polyBounded_length.exists_le
  have hstep : ComputableInPolyTime
      (fun p : (α × ℕ) × ℕ ↦ if f p.1.1 p.2 < f p.1.1 p.1.2 then p.2 else p.1.2)
      (encPair (encPair input encUnary) encUnary) encUnary := by
    have h1 : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ f p.1.1 p.2)
        (encPair (encPair input encUnary) encUnary) encUnary :=
      hf.comp (g := fun p : (α × ℕ) × ℕ ↦ (p.1.1, p.2)) (by polytime)
    have h2 : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ f p.1.1 p.1.2)
        (encPair (encPair input encUnary) encUnary) encUnary :=
      hf.comp (g := fun p : (α × ℕ) × ℕ ↦ (p.1.1, p.1.2)) (by polytime)
    polytime
  refine foldl_bounded (par := fun a ↦ a) (list := l) (init := fun a ↦ (l a).headD 0)
    (step := fun a b x ↦ if f a x < f a b then x else b) ComputableInPolyTime.id' hl
    (by polytime) hstep (fun a _ b ↦ b ∈ l a ∨ b = 0) (fun a ↦ ?_) ?_ c d ?_
  · cases h : l a with
    | nil => exact Or.inr rfl
    | cons x m => exact Or.inl (by simp)
  · intro a m b v hpre hb
    split_ifs
    · exact Or.inl (hpre.subset (by simp))
    · exact hb
  · intro a m b _ hb
    rcases hb with hb | rfl
    · have := le_length_encVs hb
      simp only [PolyTime.length_encUnary]
      exact this.trans (hc a)
    · simp

/-! ### The first tree (Kruskal) -/

/-- Sublists have shorter encodings. -/
theorem length_encList_le_of_sublist {β : Type} {enc : β ↪ List Bool} {l l' : List β}
    (h : l.Sublist l') : (encList enc l).length ≤ (encList enc l').length :=
  (h.flatMap _).length_le

theorem kruskalStep_polytime : ComputableInPolyTime
    (fun p : (List ℕ × EdgeList) × (ℕ × ℕ) ↦ kruskalStep p.1.1 p.1.2 p.2)
    (encPair (encPair encVs encE) (encPair encUnary encUnary)) encE := by
  unfold kruskalStep
  polytime

theorem stree_E_polytime : ComputableInPolyTime
    (fun G : MGraph ↦ G.edges.foldl (kruskalStep G.verts) []) encMGraph encE := by
  refine foldl_bounded (par := fun G : MGraph ↦ G.verts) (list := fun G ↦ G.edges)
    (init := fun _ ↦ []) (step := kruskalStep) (by polytime) (by polytime) (by polytime)
    kruskalStep_polytime (fun _ l E ↦ E.Sublist l) (fun _ ↦ List.Sublist.slnil) ?_ 1 1 ?_
  · intro G l E v _ hE
    unfold kruskalStep
    split_ifs
    · exact hE.trans (List.sublist_append_left _ _)
    · exact List.Sublist.append hE (List.Sublist.refl [v])
  · intro G l E hl hE
    have h1 : (encE E).length ≤ (encE G.edges).length :=
      length_encList_le_of_sublist (hE.trans hl.sublist)
    have h2 : (encE G.edges).length ≤ (encMGraph G).length := by
      rw [encMGraph_apply]
      exact length_le_right (e₁ := encList encUnary) (e₂ := encList encDart) (G.verts, G.edges)
    simp only [pow_one, one_mul]
    omega

@[fun_prop] theorem stree' {G : α → MGraph} (hG : ComputableInPolyTime G input encMGraph) :
    ComputableInPolyTime (fun a ↦ stree (G a)) input encTr := by
  unfold stree
  have := stree_E_polytime.comp hG
  polytime

/-! ### Folded `all` and `any` -/

/-- `List.all`, kept folded for `polytime` (whose normalization turns `l.all p = true` into a
bounded quantifier). -/
def allF {β : Type} (l : List β) (p : β → Bool) : Bool := l.all p

/-- `List.any`, kept folded for `polytime`. -/
def anyF {β : Type} (l : List β) (p : β → Bool) : Bool := l.any p

@[fun_prop] theorem allF' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {p : α → β → Bool}
    (hl : ComputableInPolyTime l input (encList enc))
    (hp : ComputableInPolyTime (fun x : α × β ↦ p x.1 x.2) (encPair input enc) encBool) :
    ComputableInPolyTime (fun a ↦ allF (l a) (p a)) input encBool :=
  allWithInput hl hp

@[fun_prop] theorem anyF' {β : Type} {enc : β ↪ List Bool} {l : α → List β} {p : α → β → Bool}
    (hl : ComputableInPolyTime l input (encList enc))
    (hp : ComputableInPolyTime (fun x : α × β ↦ p x.1 x.2) (encPair input enc) encBool) :
    ComputableInPolyTime (fun a ↦ anyF (l a) (p a)) input encBool :=
  anyWithInput hl hp

/-! ### Greedy maximal separated sets -/

/-- The input of `greedyZ`. -/
abbrev encGTN : MGraph × Tr × ℕ ↪ List Bool := encPair encMGraph (encPair encTr encUnary)

theorem greedyZ_polytime : ComputableInPolyTime
    (fun p : MGraph × Tr × ℕ ↦ greedyZ p.1 p.2.1 p.2.2) encGTN encVs := by
  unfold greedyZ
  have hstep : ComputableInPolyTime
      (fun p : ((MGraph × Tr × ℕ) × List ℕ) × ℕ ↦
        if allF p.1.2 (fun z ↦ p.1.1.2.2 < tdist p.1.1.1 p.1.1.2.1.E z p.2) then p.1.2 ++ [p.2]
        else p.1.2)
      (encPair (encPair encGTN encVs) encUnary) encVs := by
    polytime
  refine foldl_bounded (par := fun p : MGraph × Tr × ℕ ↦ p) (list := fun p ↦ p.2.1.V)
    (init := fun _ ↦ []) (step := fun p Z v ↦
      if allF Z (fun z ↦ p.2.2 < tdist p.1 p.2.1.E z v) then Z ++ [v] else Z)
    ComputableInPolyTime.id' (by polytime) (by polytime) hstep (fun _ l Z ↦ Z.Sublist l)
    (fun _ ↦ List.Sublist.slnil) ?_ 1 1 ?_
  · intro p l Z v _ hZ
    split_ifs
    · exact List.Sublist.append hZ (List.Sublist.refl [v])
    · exact hZ.trans (List.sublist_append_left _ _)
  · intro p l Z hl hZ
    have h1 : (encVs Z).length ≤ (encVs p.2.1.V).length :=
      length_encVs_le_of_sublist (hZ.trans hl.sublist)
    have h2 : (encVs p.2.1.V).length ≤ (encTr p.2.1).length := encTr_V_length_le _
    have h3 : (encTr p.2.1).length ≤ (encGTN p).length :=
      (length_le_left p.2).trans (length_le_right p)
    simp only [pow_one, one_mul]
    omega

@[fun_prop] theorem greedyZ' {G : α → MGraph} {T : α → Tr} {ρ : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hT : ComputableInPolyTime T input encTr)
    (hρ : ComputableInPolyTime ρ input encUnary) :
    ComputableInPolyTime (fun a ↦ greedyZ (G a) (T a) (ρ a)) input encVs :=
  greedyZ_polytime.comp (g := fun a ↦ (G a, T a, ρ a)) (hG.prod (hT.prod hρ))

/-! ### `span` -/

@[fun_prop] theorem onPath' {p : α → List ℕ} {e : α → ℕ × ℕ}
    (hp : ComputableInPolyTime p input encVs)
    (he : ComputableInPolyTime e input (encPair encUnary encUnary)) :
    ComputableInPolyTime (fun a ↦ onPath (p a) (e a)) input encBool := by
  unfold onPath
  polytime

@[fun_prop] theorem spanPaths' {G : α → MGraph} {E : α → EdgeList} {Z : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hE : ComputableInPolyTime E input encE)
    (hZ : ComputableInPolyTime Z input encVs) :
    ComputableInPolyTime (fun a ↦ spanPaths (G a) (E a) (Z a)) input (encList encVs) := by
  unfold spanPaths
  polytime

@[fun_prop] theorem span' {G : α → MGraph} {E : α → EdgeList} {Z : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hE : ComputableInPolyTime E input encE)
    (hZ : ComputableInPolyTime Z input encVs) :
    ComputableInPolyTime (fun a ↦ span (G a) (E a) (Z a)) input encTr := by
  unfold span
  polytime

/-! ### The violations -/

@[fun_prop] theorem mkd' {G : α → MGraph} {Z : α → List ℕ} {E : α → EdgeList} {v : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hZ : ComputableInPolyTime Z input encVs)
    (hE : ComputableInPolyTime E input encE) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ mkd (G a) (Z a) (E a) (v a)) input encBool := by
  unfold mkd
  polytime

theorem runOK_eq (G : MGraph) (Z : List ℕ) (E : EdgeList) (p : List ℕ) (i j : ℕ) :
    runOK G Z E p i j = allF (List.range p.length)
      (fun t ↦ !decide (i < t ∧ t < j) || !mkd G Z E (getDN p t)) := rfl

@[fun_prop] theorem runOK' {G : α → MGraph} {Z : α → List ℕ} {E : α → EdgeList}
    {p : α → List ℕ} {i j : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hZ : ComputableInPolyTime Z input encVs)
    (hE : ComputableInPolyTime E input encE) (hp : ComputableInPolyTime p input encVs)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ runOK (G a) (Z a) (E a) (p a) (i a) (j a)) input encBool := by
  simp only [runOK_eq]
  polytime

/-- Quadruples of unary numbers. -/
abbrev encQuad : ℕ × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary encUnary))

@[fun_prop] theorem isViol' {G : α → MGraph} {Z : α → List ℕ} {S : α → Tr}
    {c : α → ℕ × ℕ × ℕ × ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hZ : ComputableInPolyTime Z input encVs)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ isViol (G a) (Z a) (S a) (c a)) input encBool := by
  unfold isViol
  polytime

@[fun_prop] theorem candidates' {G : α → MGraph} {S : α → Tr}
    (hG : ComputableInPolyTime G input encMGraph) (hS : ComputableInPolyTime S input encTr) :
    ComputableInPolyTime (fun a ↦ candidates (G a) (S a)) input (encList encQuad) := by
  unfold candidates
  polytime

@[fun_prop] theorem findViol' {G : α → MGraph} {Z : α → List ℕ} {S : α → Tr}
    (hG : ComputableInPolyTime G input encMGraph) (hZ : ComputableInPolyTime Z input encVs)
    (hS : ComputableInPolyTime S input encTr) :
    ComputableInPolyTime (fun a ↦ findViol (G a) (Z a) (S a)) input (encOption encQuad) := by
  unfold findViol
  polytime

theorem mem_of_findViol {G : MGraph} {Z : List ℕ} {S : Tr} {c : ℕ × ℕ × ℕ × ℕ}
    (h : findViol G Z S = some c) : c.1 ∈ S.V := by
  have hc := List.mem_of_find?_eq_some h
  simp only [candidates, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨x, hx, y, -, i, -, j, -, rfl⟩ := hc
  exact hx

/-! ### The shortening step -/

theorem getLastD_eq_headD_reverse (l : List ℕ) (d : ℕ) : l.getLastD d = l.reverse.headD d := by
  simp [List.headD_eq_head?_getD]

theorem lastIdx_eq (P : ℕ → Bool) (l : List ℕ) :
    lastIdx P l = ((List.range l.length).filter fun t ↦ P (getDN l t)).reverse.headD 0 := by
  rw [lastIdx, getLastD_eq_headD_reverse]
  rfl

@[fun_prop] theorem lastIdx' {P : α → ℕ → Bool} {l : α → List ℕ}
    (hP : ComputableInPolyTime (fun x : α × ℕ ↦ P x.1 x.2) (encPair input encUnary) encBool)
    (hl : ComputableInPolyTime l input encVs) :
    ComputableInPolyTime (fun a ↦ lastIdx (P a) (l a)) input encUnary := by
  simp only [lastIdx_eq]
  have h : ComputableInPolyTime (fun x : α × ℕ ↦ P x.1 (getDN (l x.1) x.2))
      (encPair input encUnary) encBool :=
    hP.comp (g := fun x : α × ℕ ↦ (x.1, getDN (l x.1) x.2)) (by polytime)
  have hf := filterWithInput (test := fun a t ↦ P a (getDN (l a) t))
    (list := fun a ↦ List.range (l a).length) (by polytime) h
  polytime

theorem firstIdxAfter_eq (P : ℕ → Bool) (l : List ℕ) (i : ℕ) :
    firstIdxAfter P l i =
      ((List.range l.length).find? fun t ↦ decide (i < t) && P (getDN l t)).getD 0 := rfl

@[fun_prop] theorem firstIdxAfter' {P : α → ℕ → Bool} {l : α → List ℕ} {i : α → ℕ}
    (hP : ComputableInPolyTime (fun x : α × ℕ ↦ P x.1 x.2) (encPair input encUnary) encBool)
    (hl : ComputableInPolyTime l input encVs) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a ↦ firstIdxAfter (P a) (l a) (i a)) input encUnary := by
  simp only [firstIdxAfter_eq]
  have h : ComputableInPolyTime (fun x : α × ℕ ↦ P x.1 (getDN (l x.1) x.2))
      (encPair input encUnary) encBool :=
    hP.comp (g := fun x : α × ℕ ↦ (x.1, getDN (l x.1) x.2)) (by polytime)
  have hf := findWithInput (test := fun a t ↦ decide (i a < t) && P a (getDN (l a) t))
    (list := fun a ↦ List.range (l a).length) (by polytime) (by polytime)
  polytime

section Step

variable {G : α → MGraph} {Z : α → List ℕ} {S : α → Tr} {c : α → ℕ × ℕ × ℕ × ℕ}

@[fun_prop] theorem stP' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stP (G a) (S a) (c a)) input encVs := by
  unfold stP
  polytime

@[fun_prop] theorem stRun' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stRun (G a) (S a) (c a)) input encE := by
  unfold stRun
  polytime

@[fun_prop] theorem stEm' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stEm (G a) (S a) (c a)) input encE := by
  unfold stEm
  polytime

@[fun_prop] theorem stC1' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stC1 (G a) (S a) (c a)) input encVs := by
  unfold stC1
  polytime

@[fun_prop] theorem stC2' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stC2 (G a) (S a) (c a)) input encVs := by
  unfold stC2
  polytime

@[fun_prop] theorem stQ' (hG : ComputableInPolyTime G input encMGraph)
    (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stQ (G a) (c a)) input encVs := by
  unfold stQ
  polytime

@[fun_prop] theorem stIx' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stIx (G a) (S a) (c a)) input encUnary := by
  unfold stIx
  exact lastIdx' (P := fun a v ↦ (stC1 (G a) (S a) (c a)).contains v) (by polytime) (by polytime)

@[fun_prop] theorem stIy' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stIy (G a) (S a) (c a)) input encUnary := by
  unfold stIy
  exact firstIdxAfter' (P := fun a v ↦ (stC2 (G a) (S a) (c a)).contains v) (by polytime)
    (by polytime) (by polytime)

@[fun_prop] theorem stNew' (hG : ComputableInPolyTime G input encMGraph)
    (hS : ComputableInPolyTime S input encTr) (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ stNew (G a) (S a) (c a)) input encE := by
  unfold stNew
  polytime

@[fun_prop] theorem shortenStep' (hG : ComputableInPolyTime G input encMGraph)
    (hZ : ComputableInPolyTime Z input encVs) (hS : ComputableInPolyTime S input encTr)
    (hc : ComputableInPolyTime c input encQuad) :
    ComputableInPolyTime (fun a ↦ shortenStep (G a) (Z a) (S a) (c a)) input encTr := by
  unfold shortenStep
  polytime

end Step

end GraphicTSP.Decomp.Alg
