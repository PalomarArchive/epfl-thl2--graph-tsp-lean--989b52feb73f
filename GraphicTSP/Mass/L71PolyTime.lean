module

public import GraphicTSP.Mass.PendantUnit
public import GraphicTSP.Mass.PendantPolyTime
public import GraphicTSP.Mass.CombineSize
public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Repeated visits and the doubled pendant edge: polynomial time

Polynomial-time certificates, each with a composable `@[fun_prop]` form.

* The cuts of the cycle decomposition: `repAt`, `firstRep`, `cutA`, `cutC`, `cutR`.
* **The cycle decomposition** `decomp`, as a bounded loop (`dStep`, `decomp_eq_iterate`): the
  state is the rest of the walk and the constituents found so far, all sublists of the input.
  With it, the hypothesis `hdec` of `Mass/PendantPolyTime.lean` is discharged: `splitD`,
  `pendPair` and the pendant candidates `Pend.pendCands` are polynomial.
* `swMin`; the runtime tests `stepB`, `walkB`, `nodupB`, `pendOKB`.
* **The pendant candidates** `pCore` and `pCands` (the plug-in `P` of the menu), in the input
  shape `encUIn` of the menu, given certificates of the minimum-join algorithm `J`, of the
  candidates `X` of the remaining case and of the unit data `pData` (host, actual vertices, walk,
  walk edges, outer incidences of the piece; `Mass/RoundPolyTime.lean` certifies these functions).
* **The size of the split walk**: `netSize (swNet vs D inc t)` is at most a polynomial of the
  encoded unit data (`netSize_swNet_le`).
-/

@[expose] public section

namespace GraphicTSP.Mass.PendU

open MGraph Nets Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### The cuts -/

section Cuts

/-- A walk and a position. -/
abbrev encLN : List ℕ × ℕ ↪ List Bool := encPair encUnaryList encUnary

theorem repAt_polytime :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ repAt q.1 q.2) encLN encBool := by
  have h : (fun q : List ℕ × ℕ ↦ repAt q.1 q.2) =
      fun q ↦ (q.1.take q.2).contains (getDN q.1 q.2) := rfl
  rw [h]
  polytime

@[fun_prop] theorem repAt' {p : α → List ℕ} {b : α → ℕ}
    (hp : ComputableInPolyTime p input encUnaryList) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun a ↦ repAt (p a) (b a)) input encBool :=
  repAt_polytime.comp (g := fun a ↦ (p a, b a)) (hp.prod hb)

theorem firstRep_polytime : ComputableInPolyTime firstRep encUnaryList encUnary := by
  have h : firstRep = fun p ↦
      ((List.range p.length).map fun b ↦ (p.take b).contains (getDN p b)).idxOf true := by
    funext p
    exact findIdx_eq_idxOf_map _ _
  rw [h]
  polytime

@[fun_prop] theorem firstRep' {p : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList) :
    ComputableInPolyTime (fun a ↦ firstRep (p a)) input encUnary :=
  firstRep_polytime.comp hp

theorem cutA_polytime :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ cutA q.1 q.2) encLN encUnary := by
  have h : (fun q : List ℕ × ℕ ↦ cutA q.1 q.2) =
      fun q ↦ (q.1.take q.2).idxOf (getDN q.1 q.2) := rfl
  rw [h]
  polytime

@[fun_prop] theorem cutA' {p : α → List ℕ} {b : α → ℕ}
    (hp : ComputableInPolyTime p input encUnaryList) (hb : ComputableInPolyTime b input encUnary) :
    ComputableInPolyTime (fun a ↦ cutA (p a) (b a)) input encUnary :=
  cutA_polytime.comp (g := fun a ↦ (p a, b a)) (hp.prod hb)

/-- A list and two positions. -/
abbrev encLNN : List ℕ × ℕ × ℕ ↪ List Bool := encPair encUnaryList (encPair encUnary encUnary)

theorem cutC_polytime :
    ComputableInPolyTime (fun q : List ℕ × ℕ × ℕ ↦ cutC q.1 q.2.1 q.2.2) encLNN encUnaryList := by
  unfold cutC
  polytime

@[fun_prop] theorem cutC' {l : α → List ℕ} {x y : α → ℕ}
    (hl : ComputableInPolyTime l input encUnaryList) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ cutC (l a) (x a) (y a)) input encUnaryList :=
  cutC_polytime.comp (g := fun a ↦ (l a, x a, y a)) (hl.prod (hx.prod hy))

theorem cutR_polytime :
    ComputableInPolyTime (fun q : List ℕ × ℕ × ℕ ↦ cutR q.1 q.2.1 q.2.2) encLNN encUnaryList := by
  unfold cutR
  polytime

@[fun_prop] theorem cutR' {l : α → List ℕ} {x y : α → ℕ}
    (hl : ComputableInPolyTime l input encUnaryList) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ cutR (l a) (x a) (y a)) input encUnaryList :=
  cutR_polytime.comp (g := fun a ↦ (l a, x a, y a)) (hl.prod (hx.prod hy))

theorem cutA_le (p : List ℕ) (b : ℕ) : cutA p b ≤ b :=
  (List.idxOf_le_length).trans (List.length_take_le _ _)

theorem cutC_sublist (l : List ℕ) (x y : ℕ) : (cutC l x y).Sublist l :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem cutR_sublist (l : List ℕ) {x y : ℕ} (hxy : x ≤ y) : (cutR l x y).Sublist l := by
  unfold cutR
  have h : l.drop y = (l.drop x).drop (y - x) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h]
  conv_rhs => rw [← List.take_append_drop x l]
  exact (List.Sublist.refl _).append (List.drop_sublist _ _)

end Cuts

/-! ### The cycle decomposition as a bounded loop -/

section Decomp

/-- The state of the decomposition loop: the rest of the walk, and the constituents found. -/
abbrev encDS : (List ℕ × List ℕ) × List (List ℕ × List ℕ) ↪ List Bool :=
  encPair Pend.encWalk (encList Pend.encCon)

/-- **One cut of the decomposition loop**: cut the rest at its first repeated vertex. -/
def dStep (s : (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :
    (List ℕ × List ℕ) × List (List ℕ × List ℕ) :=
  if firstRep s.1.1 < s.1.1.length then
    ((cutR s.1.1 (cutA s.1.1 (firstRep s.1.1)) (firstRep s.1.1),
        cutR s.1.2 (cutA s.1.1 (firstRep s.1.1)) (firstRep s.1.1)),
      s.2 ++ [(cutC s.1.1 (cutA s.1.1 (firstRep s.1.1)) (firstRep s.1.1),
        cutC s.1.2 (cutA s.1.1 (firstRep s.1.1)) (firstRep s.1.1))])
  else s

theorem iterate_dStep (n : ℕ) : ∀ (p e : List ℕ) (acc : List (List ℕ × List ℕ)),
    (dStep^[n] ((p, e), acc)).2 ++ [(dStep^[n] ((p, e), acc)).1] = acc ++ decomp n p e := by
  induction n with
  | zero => intro p e acc; simp [decomp]
  | succ n ih =>
    intro p e acc
    rw [Function.iterate_succ_apply]
    by_cases h : firstRep p < p.length
    · have hs : dStep ((p, e), acc) =
          ((cutR p (cutA p (firstRep p)) (firstRep p), cutR e (cutA p (firstRep p)) (firstRep p)),
            acc ++ [(cutC p (cutA p (firstRep p)) (firstRep p),
              cutC e (cutA p (firstRep p)) (firstRep p))]) := by
        simp only [dStep, h, ↓reduceIte]
      rw [hs, ih]
      simp [decomp, h]
    · have hs : dStep ((p, e), acc) = ((p, e), acc) := by simp only [dStep, h, ↓reduceIte]
      rw [hs, Function.iterate_fixed hs]
      simp [decomp, h]

/-- **The decomposition is the loop** `dStep` run `|p|` times, followed by the rest. -/
theorem decomp_eq_iterate (q : List ℕ × List ℕ) : decomp q.1.length q.1 q.2 =
    (dStep^[q.1.length] (q, [])).2 ++ [(dStep^[q.1.length] (q, [])).1] := by
  have := iterate_dStep q.1.length q.1 q.2 []
  simpa using this.symm

theorem dStep_polytime : ComputableInPolyTime dStep encDS encDS := by
  unfold dStep
  polytime

/-- The invariant of the loop: everything is a sublist of the input, and at most `i`
constituents after `i` rounds. -/
def DInv (x : List ℕ × List ℕ) (i : ℕ) (s : (List ℕ × List ℕ) × List (List ℕ × List ℕ)) :
    Prop :=
  s.1.1.Sublist x.1 ∧ s.1.2.Sublist x.2 ∧ s.2.length ≤ i ∧
    ∀ c ∈ s.2, c.1.Sublist x.1 ∧ c.2.Sublist x.2

theorem dInv_step {x : List ℕ × List ℕ} {i : ℕ} {s : (List ℕ × List ℕ) × List (List ℕ × List ℕ)}
    (h : DInv x i s) : DInv x (i + 1) (dStep s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold dStep
  split_ifs with hf
  · have ha := cutA_le s.1.1 (firstRep s.1.1)
    refine ⟨(cutR_sublist _ ha).trans h1, (cutR_sublist _ ha).trans h2, by simp; omega,
      fun c hc ↦ ?_⟩
    rcases List.mem_append.1 hc with hc | hc
    · exact h4 c hc
    · rw [List.mem_singleton] at hc
      subst hc
      exact ⟨(cutC_sublist _ _ _).trans h1, (cutC_sublist _ _ _).trans h2⟩
  · exact ⟨h1, h2, by omega, h4⟩

theorem length_encDS_le {x : List ℕ × List ℕ} {i : ℕ} (hi : i ≤ x.1.length)
    {s : (List ℕ × List ℕ) × List (List ℕ × List ℕ)} (h : DInv x i s) :
    (encDS s).length ≤ 3 * ((Pend.encWalk x).length + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set N := (Pend.encWalk x).length with hN
  have hw : ∀ c : List ℕ × List ℕ, c.1.Sublist x.1 → c.2.Sublist x.2 →
      (Pend.encWalk c).length ≤ N := by
    intro c hc1 hc2
    have e1 := length_encList_sublist encUnary hc1
    have e2 := length_encList_sublist encUnary hc2
    rw [hN]
    simp only [Pend.encWalk, length_encPair, encUnaryList_eq] at e1 e2 ⊢
    omega
  have hs1 := hw s.1 h1 h2
  have hL := length_encList_le Pend.encCon s.2 (b := N) fun c hc ↦ hw c (h4 c hc).1 (h4 c hc).2
  have hx : x.1.length ≤ N := by
    have := length_le_length_encList encUnary x.1
    rw [hN]
    simp only [Pend.encWalk, length_encPair, encUnaryList_eq]
    omega
  have hlen : s.2.length ≤ N := by omega
  have hm : s.2.length * (2 * N + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul_right _ hlen
  have e : (encDS s).length =
      2 * (Pend.encWalk s.1).length + 1 + (encList Pend.encCon s.2).length := length_encPair _
  rw [e]
  nlinarith

/-- **The cycle decomposition is computed in polynomial time.** -/
theorem decomp_polytime : ComputableInPolyTime
    (fun q : List ℕ × List ℕ ↦ decomp q.1.length q.1 q.2) Pend.encWalk
      (encList Pend.encCon) := by
  have hit : ComputableInPolyTime
      (fun q : List ℕ × List ℕ ↦ dStep^[q.1.length] (q, []))
      Pend.encWalk encDS :=
    iterate_bounded (encPar := encUnit) (par := fun _ ↦ ()) (count := fun q ↦ q.1.length)
      (init := fun q ↦ (q, [])) (step := fun _ ↦ dStep) (by polytime) (by polytime)
      (by polytime) (dStep_polytime.comp (snd _ _)) (fun x i s ↦ DInv x i s)
      (fun x ↦ ⟨List.Sublist.refl _, List.Sublist.refl _, by simp, by simp⟩)
      (fun _ _ _ _ h ↦ dInv_step h) 3 2 fun _ _ _ hi h ↦ length_encDS_le hi h
  simp only [decomp_eq_iterate]
  have h1 := ComputableInPolyTime.snd' hit
  have h2 := ComputableInPolyTime.fst' hit
  polytime

@[fun_prop] theorem decomp' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ decomp (p a).length (p a) (e a)) input
      (encList Pend.encCon) :=
  decomp_polytime.comp (g := fun a ↦ (p a, e a)) (hp.prod he)

theorem swMin_polytime : ComputableInPolyTime swMin Pend.encCon encUnary := by
  unfold swMin
  polytime

@[fun_prop] theorem swMin' {f : α → List ℕ × List ℕ}
    (hf : ComputableInPolyTime f input Pend.encCon) :
    ComputableInPolyTime (fun a ↦ swMin (f a)) input encUnary :=
  swMin_polytime.comp hf

/-- **The constituents of the split walk** in polynomial time (the hypothesis `hD` of
`unitResP_polytime`). -/
theorem splitD_polytime : ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ splitD q.1 q.2)
    Pend.encWalk (encList Pend.encCon) :=
  Pend.splitD_polytime decomp_polytime

@[fun_prop] theorem splitD' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ splitD (p a) (e a)) input (encList Pend.encCon) :=
  Pend.splitD' decomp_polytime hp he

theorem pendPair_polytime : ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ pendPair q.1 q.2)
    Pend.encWalk (encPair Pend.encCon Pend.encCon) :=
  Pend.pendPair_polytime decomp_polytime

@[fun_prop] theorem pendPair' {p e : α → List ℕ} (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ pendPair (p a) (e a)) input (encPair Pend.encCon Pend.encCon) :=
  Pend.pendPair' decomp_polytime hp he

end Decomp

/-! ### The runtime tests -/

section Tests

theorem stepB_polytime : ComputableInPolyTime
    (fun x : MGraph × ℕ × ℕ × ℕ ↦ stepB x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encMGraph (encPair encUnary (encPair encUnary encUnary))) encBool := by
  unfold stepB
  simp only [getD_edges_eq_endsN]
  polytime

@[fun_prop] theorem stepB' {G : α → MGraph} {x y j : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun a ↦ stepB (G a) (x a) (y a) (j a)) input encBool :=
  stepB_polytime.comp (g := fun a ↦ (G a, x a, y a, j a)) (hG.prod (hx.prod (hy.prod hj)))

theorem walkB_polytime : ComputableInPolyTime
    (fun x : MGraph × List ℕ × List ℕ ↦ walkB x.1 x.2.1 x.2.2)
    (encPair encMGraph Pend.encWalk) encBool := by
  unfold walkB
  simp only [getD_eq_getDN]
  polytime

@[fun_prop] theorem walkB' {G : α → MGraph} {p e : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime e input encUnaryList) :
    ComputableInPolyTime (fun a ↦ walkB (G a) (p a) (e a)) input encBool :=
  walkB_polytime.comp (g := fun a ↦ (G a, p a, e a)) (hG.prod (hp.prod he))

theorem nodupB_polytime : ComputableInPolyTime nodupB encUnaryList encBool := by
  unfold nodupB
  polytime

@[fun_prop] theorem nodupB' {l : α → List ℕ} (hl : ComputableInPolyTime l input encUnaryList) :
    ComputableInPolyTime (fun a ↦ nodupB (l a)) input encBool :=
  nodupB_polytime.comp hl

/-- Inputs of the pendant test. -/
abbrev encPT : MGraph × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ↪ List Bool :=
  encPair encMGraph (encPair Pend.encWalk (encPair Pend.encCon Pend.encCon))

theorem pendOKB_polytime : ComputableInPolyTime
    (fun x : MGraph × (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ) ↦
      pendOKB x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) encPT encBool := by
  unfold pendOKB
  polytime

@[fun_prop] theorem pendOKB' {G : α → MGraph} {p V : α → List ℕ} {c C : α → List ℕ × List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hp : ComputableInPolyTime p input encUnaryList)
    (hV : ComputableInPolyTime V input encUnaryList)
    (hc : ComputableInPolyTime c input Pend.encCon)
    (hC : ComputableInPolyTime C input Pend.encCon) :
    ComputableInPolyTime (fun a ↦ pendOKB (G a) (p a) (V a) (c a) (C a)) input encBool :=
  pendOKB_polytime.comp (g := fun a ↦ (G a, (p a, V a), c a, C a))
    (hG.prod ((hp.prod hV).prod (hc.prod hC)))

end Tests

/-! ### The pendant candidates -/

section Cands

variable {J : JoinQuery → Option (List Bool)}
  (hJ : ComputableInPolyTime J encJoinQuery (encOption encBoolList))
include hJ

/-- **The core candidates** are computed in polynomial time. -/
@[fun_prop] theorem pCore' {Gx : α → MGraph} {V p es : α → List ℕ} {gs : α → List Group}
    {inc : α → List Inc} {t : α → ℕ}
    (hG : ComputableInPolyTime Gx input encMGraph) (hV : ComputableInPolyTime V input encUnaryList)
    (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime es input encUnaryList)
    (hg : ComputableInPolyTime gs input (encList encGroup))
    (hi : ComputableInPolyTime inc input (encList encInc))
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ pCore J (Gx a) (V a) (p a) (es a) (gs a) (inc a) (t a))
      input (encList encRes) := by
  have hP := pendPair' hp he
  have h1 := Pend.pendCands' hJ decomp_polytime hG hV hp he hg hi ht
  have h2 := Pend.unitRes' hJ hG hV (splitD' hp he) hg hi ht
  have h3 := pendOKB' hG hp hV (ComputableInPolyTime.fst' hP) (ComputableInPolyTime.snd' hP)
  have h4 := walkB' hG hp he
  unfold pCore
  polytime

/-- **The unit data** of the pendant candidates: host, actual vertices, walk, walk edges and
outer incidences of the piece. -/
def pData (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) :
    MGraph × List ℕ × List ℕ × List ℕ × List Inc :=
  (hostOf G C, (unitAt C w).V, (unitAt C w).pos, uEdges (hostOf G C) (unitAt C w),
    incOf (hostOf G C) (pieceC G C T w))

/-- Encoding of the unit data. -/
abbrev encPData : MGraph × List ℕ × List ℕ × List ℕ × List Inc ↪ List Bool :=
  encPair encMGraph (encPair encUnaryList (encPair encUnaryList (encPair encUnaryList
    (encList encInc))))

/-- The unit-level inputs `((G, C, T), w, gs)` (the same as `RPT.encUIn`). -/
abbrev encUIn : (MGraph × Cover × BTree) × ℕ × List Group ↪ List Bool :=
  encPair (encPair encMGraph (encPair encCover encBTree)) (encPair encUnary (encList encGroup))

omit hJ in
theorem pCands_eq (X : MGraph → Cover → BTree → ℕ → List Group → List Res) (G : MGraph)
    (C : Cover) (T : BTree) (w : ℕ) (gs : List Group) : pCands J X G C T w gs =
      pCore J (pData G C T w).1 (pData G C T w).2.1 (pData G C T w).2.2.1
        (pData G C T w).2.2.2.1 gs (pData G C T w).2.2.2.2 (2 * w) ++ X G C T w gs := rfl

/-- **The plug-in `P` of the menu in polynomial time**, given certificates of the unit data and of
the candidates of the remaining case. -/
theorem pCands_polytime {X : MGraph → Cover → BTree → ℕ → List Group → List Res}
    (hdat : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      pData x.1.1 x.1.2.1 x.1.2.2 x.2.1) encUIn encPData)
    (hX : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      X x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes)) :
    ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      pCands J X x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) encUIn (encList encRes) := by
  simp only [pCands_eq]
  have hg : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦ x.2.2)
      encUIn (encList encGroup) := by polytime
  have hw : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦ x.2.1)
      encUIn encUnary := by polytime
  have h1 := pCore' hJ (ComputableInPolyTime.fst' hdat)
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hdat))
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hdat)))
    (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' hdat))))
    hg
    (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' hdat))))
    (by polytime : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ × List Group ↦
      2 * x.2.1) encUIn encUnary)
  exact listAppend' h1 hX

end Cands

/-! ### The size of the split walk -/

section Size

theorem attW_le_length_encNet (M : Net) : M.attW ≤ (encNet M).length := by
  have := Net.length_encNet M
  unfold Net.attW
  omega

theorem netSize_le (M : Net) : netSize M ≤ 3 * (encNet M).length := by
  have := attW_le_length_encNet M
  unfold netSize
  omega

/-- **The size of the split walk**: `netSize (swNet vs D inc t)` is at most a polynomial
of the encoded unit data `(vs, D, inc, t)`. -/
theorem netSize_swNet_le : ∃ c d : ℕ, ∀ x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ),
    netSize (swNet x.1.1 x.1.2 x.2.1 x.2.2) ≤ c * ((Pend.encSW x).length + 1) ^ d := by
  obtain ⟨c, d, h⟩ := (Pend.swNet_polytime.polyBounded_length).exists_le
  exact ⟨3 * c, d, fun x ↦ (netSize_le _).trans (by have := h x; nlinarith)⟩

end Size

end GraphicTSP.Mass.PendU
