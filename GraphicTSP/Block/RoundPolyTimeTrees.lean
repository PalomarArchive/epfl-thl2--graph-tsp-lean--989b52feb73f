module

public import GraphicTSP.Block.RoundPolyTimeStage2

/-!
# Polynomial time of the trees of a block and of both stages (§5.9)

* **Growing**: `grow` is an iteration on the pair (tree, steps) (`grow_eq_iterate`); a generic
  certificate `grow_pt` for parameters computed in polynomial time, with node numbers at most the
  encoded input length.
* **Anchors**: `anchorF` is an iteration on the pair (vertex, result) (`anchorF_eq_iterate`).
* **The trees**: `kidsOf`, `spanT`, `reachedV`, `forestT`, `markB`.
* **Both stages**: `reach` with the cleaned oracle.
-/

@[expose] public section

namespace GraphicTSP.Block.RPT

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round Ears

variable {α : Type} {input : α ↪ List Bool}

/-- Growing steps `(k, a, b)`. -/
abbrev encGT : ℕ × ℕ × ℕ ↪ List Bool := encPair encUnary encDart

/-! ### Growing -/

section GrowPT

/-- The test of the candidate edge `k` in one growing step, with Boolean conditions. -/
def growTry (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) (T : List ℕ) (k : ℕ) : Option (ℕ × ℕ × ℕ) :=
  bif Ek k && T.contains (en k).1 && !T.contains (en k).2 && X (en k).2 then
    some (k, (en k).1, (en k).2)
  else bif Ek k && T.contains (en k).2 && !T.contains (en k).1 && X (en k).1 then
    some (k, (en k).2, (en k).1)
  else none

theorem growStep_eq (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) (T : List ℕ) :
    growStep ne en Ek X T =
      ((List.range ne).find? fun k ↦ (growTry en Ek X T k).isSome).elim none
        (growTry en Ek X T) := by
  unfold growStep
  have : (fun k ↦ if Ek k = true ∧ (en k).1 ∈ T ∧ (en k).2 ∉ T ∧ X (en k).2 = true then
      some (k, (en k).1, (en k).2)
    else if Ek k = true ∧ (en k).2 ∈ T ∧ (en k).1 ∉ T ∧ X (en k).1 = true then
      some (k, (en k).2, (en k).1)
    else none) = growTry en Ek X T := by
    funext k
    unfold growTry
    cases a : Ek k <;> cases b : X (en k).2 <;> cases c : X (en k).1 <;>
      by_cases d : (en k).1 ∈ T <;> by_cases e : (en k).2 ∈ T <;> simp_all
  rw [this, findSome?_eq_bind]
  cases (List.range ne).find? fun k ↦ (growTry en Ek X T k).isSome <;> rfl

/-- One round of growing, on the pair (tree, steps). -/
def gStep (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) (s : List ℕ × List (ℕ × ℕ × ℕ)) :
    List ℕ × List (ℕ × ℕ × ℕ) :=
  (growStep ne en Ek X s.1).elim s fun t ↦ (s.1 ++ [t.2.2], s.2 ++ [t])

theorem grow_eq_iterate_aux (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) :
    ∀ (f : ℕ) (T : List ℕ) (acc : List (ℕ × ℕ × ℕ)),
      ((gStep ne en Ek X)^[f] (T, acc)).2 = acc ++ grow ne en Ek X f T
  | 0, T, acc => by simp [grow]
  | f + 1, T, acc => by
    rw [Function.iterate_succ_apply]
    cases h : growStep ne en Ek X T with
    | none =>
      have hfix : gStep ne en Ek X (T, acc) = (T, acc) := by simp [gStep, h]
      rw [hfix, Function.iterate_fixed hfix]
      simp [grow, h]
    | some t =>
      have hs : gStep ne en Ek X (T, acc) = (T ++ [t.2.2], acc ++ [t]) := by simp [gStep, h]
      rw [hs, grow_eq_iterate_aux ne en Ek X f]
      simp [grow, h]

theorem grow_eq_iterate (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) (f : ℕ) (T : List ℕ) :
    grow ne en Ek X f T = ((gStep ne en Ek X)^[f] (T, [])).2 := by
  rw [grow_eq_iterate_aux]; rfl

theorem growStep_mem {ne : ℕ} {en : ℕ → ℕ × ℕ} {Ek X : ℕ → Bool} {T : List ℕ} {t : ℕ × ℕ × ℕ}
    (h : growStep ne en Ek X T = some t) :
    t.1 < ne ∧ ((t.2.1 = (en t.1).1 ∧ t.2.2 = (en t.1).2) ∨
      (t.2.1 = (en t.1).2 ∧ t.2.2 = (en t.1).1)) := by
  rw [growStep_eq] at h
  cases hf : (List.range ne).find? fun k ↦ (growTry en Ek X T k).isSome with
  | none => rw [hf] at h; cases h
  | some k =>
    rw [hf] at h
    have hk := List.mem_range.1 (List.mem_of_find?_eq_some hf)
    simp only [Option.elim_some] at h
    unfold growTry at h
    cases h1 : (Ek k && T.contains (en k).1 && !T.contains (en k).2 && X (en k).2) <;>
      cases h2 : (Ek k && T.contains (en k).2 && !T.contains (en k).1 && X (en k).1) <;>
      simp only [h1, h2, Bool.cond_true, Bool.cond_false, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> simp [hk]

variable {π : Type} {encPar : π ↪ List Bool} {ne fuel : π → ℕ} {en : π → ℕ → ℕ × ℕ}
  {Ek X : π → ℕ → Bool} {T0 : π → List ℕ}

theorem growStep_pt (hne : ComputableInPolyTime ne encPar encUnary)
    (hen : ComputableInPolyTime (fun q : π × ℕ ↦ en q.1 q.2) (encPair encPar encUnary) encDart)
    (hEk : ComputableInPolyTime (fun q : π × ℕ ↦ Ek q.1 q.2) (encPair encPar encUnary) encBool)
    (hX : ComputableInPolyTime (fun q : π × ℕ ↦ X q.1 q.2) (encPair encPar encUnary) encBool) :
    ComputableInPolyTime (fun q : π × List ℕ ↦ growStep (ne q.1) (en q.1) (Ek q.1) (X q.1) q.2)
      (encPair encPar encUnaryList) (encOption encGT) := by
  simp only [growStep_eq]
  have hp : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ (r.1.1, r.2))
      (encPair (encPair encPar encUnaryList) encUnary) (encPair encPar encUnary) :=
    ((fst _ _).comp (fst _ _)).prod (snd _ _)
  have he : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ en r.1.1 r.2)
      (encPair (encPair encPar encUnaryList) encUnary) encDart := hen.comp hp
  have hk : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ Ek r.1.1 r.2)
      (encPair (encPair encPar encUnaryList) encUnary) encBool := hEk.comp hp
  have hT : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ r.1.2)
      (encPair (encPair encPar encUnaryList) encUnary) encUnaryList := (snd _ _).comp (fst _ _)
  have he1 : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ (en r.1.1 r.2).1)
      (encPair (encPair encPar encUnaryList) encUnary) encUnary := (fst _ _).comp he
  have he2 : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ (en r.1.1 r.2).2)
      (encPair (encPair encPar encUnaryList) encUnary) encUnary := (snd _ _).comp he
  have hx1 : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ X r.1.1 (en r.1.1 r.2).1)
      (encPair (encPair encPar encUnaryList) encUnary) encBool :=
    hX.comp (((fst _ _).comp (fst _ _)).prod he1)
  have hx2 : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ X r.1.1 (en r.1.1 r.2).2)
      (encPair (encPair encPar encUnaryList) encUnary) encBool :=
    hX.comp (((fst _ _).comp (fst _ _)).prod he2)
  have hc1 : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ r.1.2.contains (en r.1.1 r.2).1)
      (encPair (encPair encPar encUnaryList) encUnary) encBool := by polytime
  have hc2 : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ r.1.2.contains (en r.1.1 r.2).2)
      (encPair (encPair encPar encUnaryList) encUnary) encBool := by polytime
  have hk' : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦ r.2)
      (encPair (encPair encPar encUnaryList) encUnary) encUnary := snd _ _
  have hb : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦
      growTry (en r.1.1) (Ek r.1.1) (X r.1.1) r.1.2 r.2)
      (encPair (encPair encPar encUnaryList) encUnary) (encOption encGT) := by
    unfold growTry
    polytime
  have hr : ComputableInPolyTime (fun q : π × List ℕ ↦ List.range (ne q.1))
      (encPair encPar encUnaryList) encUnaryList := by
    have := hne.comp (fst encPar encUnaryList)
    polytime
  have hs : ComputableInPolyTime (fun r : (π × List ℕ) × ℕ ↦
      (growTry (en r.1.1) (Ek r.1.1) (X r.1.1) r.1.2 r.2).isSome)
      (encPair (encPair encPar encUnaryList) encUnary) encBool := optionIsSome hb
  have hfd := findWithInput (test := fun q k ↦ (growTry (en q.1) (Ek q.1) (X q.1) q.2 k).isSome)
    hr hs
  exact optionElim' hfd (const none) hb

/-- The encoding of the state of growing. -/
abbrev encGS : List ℕ × List (ℕ × ℕ × ℕ) ↪ List Bool := encPair encUnaryList (encList encGT)

theorem gStep_pt (hne : ComputableInPolyTime ne encPar encUnary)
    (hen : ComputableInPolyTime (fun q : π × ℕ ↦ en q.1 q.2) (encPair encPar encUnary) encDart)
    (hEk : ComputableInPolyTime (fun q : π × ℕ ↦ Ek q.1 q.2) (encPair encPar encUnary) encBool)
    (hX : ComputableInPolyTime (fun q : π × ℕ ↦ X q.1 q.2) (encPair encPar encUnary) encBool) :
    ComputableInPolyTime (fun q : π × (List ℕ × List (ℕ × ℕ × ℕ)) ↦
      gStep (ne q.1) (en q.1) (Ek q.1) (X q.1) q.2) (encPair encPar encGS) encGS := by
  have hg := growStep_pt hne hen hEk hX
  have hv : ComputableInPolyTime (fun q : π × (List ℕ × List (ℕ × ℕ × ℕ)) ↦
      growStep (ne q.1) (en q.1) (Ek q.1) (X q.1) q.2.1) (encPair encPar encGS)
      (encOption encGT) :=
    hg.comp (g := fun q : π × (List ℕ × List (ℕ × ℕ × ℕ)) ↦ (q.1, q.2.1))
      ((fst _ _).prod ((fst _ _).comp (snd _ _)))
  have hs : ComputableInPolyTime (fun q : π × (List ℕ × List (ℕ × ℕ × ℕ)) ↦ q.2)
      (encPair encPar encGS) encGS := snd _ _
  have hb : ComputableInPolyTime (fun p : (π × (List ℕ × List (ℕ × ℕ × ℕ))) × (ℕ × ℕ × ℕ) ↦
      (p.1.2.1 ++ [p.2.2.2], p.1.2.2 ++ [p.2])) (encPair (encPair encPar encGS) encGT) encGS := by
    polytime
  unfold gStep
  exact optionElim' hv hs hb

theorem gStep_bound {M : ℕ} {ne' : ℕ} {en' : ℕ → ℕ × ℕ} {Ek' X' : ℕ → Bool}
    (hne : ne' ≤ M) (hen : ∀ k, (en' k).1 ≤ M ∧ (en' k).2 ≤ M) {s : List ℕ × List (ℕ × ℕ × ℕ)}
    (hs1 : Bd M s.1) (hs2 : ∀ t ∈ s.2, t.1 ≤ M ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M) :
    Bd M (gStep ne' en' Ek' X' s).1 ∧
      (∀ t ∈ (gStep ne' en' Ek' X' s).2, t.1 ≤ M ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M) ∧
      (gStep ne' en' Ek' X' s).1.length ≤ s.1.length + 1 ∧
      (gStep ne' en' Ek' X' s).2.length ≤ s.2.length + 1 := by
  unfold gStep
  cases h : growStep ne' en' Ek' X' s.1 with
  | none => exact ⟨hs1, hs2, by simp, by simp⟩
  | some t =>
    obtain ⟨hk, ht⟩ := growStep_mem h
    have h3 : t.1 ≤ M ∧ t.2.1 ≤ M ∧ t.2.2 ≤ M := by
      have := hen t.1
      rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> exact ⟨by omega, by omega, by omega⟩
    simp only [Option.elim_some, List.length_append, List.length_singleton]
    refine ⟨bd_append.2 ⟨hs1, by simpa [Bd] using h3.2.2⟩, fun u hu ↦ ?_, le_rfl, le_rfl⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact hs2 u hu
    · rw [List.mem_singleton.1 hu]; exact h3

theorem encGT_length (t : ℕ × ℕ × ℕ) :
    (encGT t).length = 2 * t.1 + 1 + (2 * t.2.1 + 1 + t.2.2) := by
  simp [encGT]

/-- **Growing** with parameters computed in polynomial time runs in polynomial time, if the
number of edges, the fuel, the ends of the edges and the start are bounded by the encoded input
length `N` (the start: at most `N + 1` nodes of at most `N`). -/
theorem grow_pt (hne : ComputableInPolyTime ne encPar encUnary)
    (hfuel : ComputableInPolyTime fuel encPar encUnary)
    (hT0 : ComputableInPolyTime T0 encPar encUnaryList)
    (hen : ComputableInPolyTime (fun q : π × ℕ ↦ en q.1 q.2) (encPair encPar encUnary) encDart)
    (hEk : ComputableInPolyTime (fun q : π × ℕ ↦ Ek q.1 q.2) (encPair encPar encUnary) encBool)
    (hX : ComputableInPolyTime (fun q : π × ℕ ↦ X q.1 q.2) (encPair encPar encUnary) encBool)
    (bne : ∀ p, ne p ≤ (encPar p).length) (bfuel : ∀ p, fuel p ≤ (encPar p).length + 1)
    (ben : ∀ p k, (en p k).1 ≤ (encPar p).length ∧ (en p k).2 ≤ (encPar p).length)
    (bT0 : ∀ p, Bd (encPar p).length (T0 p) ∧ (T0 p).length ≤ (encPar p).length + 1) :
    ComputableInPolyTime (fun p ↦ grow (ne p) (en p) (Ek p) (X p) (fuel p) (T0 p)) encPar
      (encList encGT) := by
  simp only [grow_eq_iterate]
  have hit : ComputableInPolyTime
      (fun p ↦ (gStep (ne p) (en p) (Ek p) (X p))^[fuel p] (T0 p, [])) encPar encGS := by
    refine iterate_bounded (par := id) (count := fuel) (init := fun p ↦ (T0 p, []))
      (step := fun q s ↦ gStep (ne q) (en q) (Ek q) (X q) s) id' hfuel
      (hT0.prod (const [])) (gStep_pt hne hen hEk hX)
      (fun p i s ↦ Bd (encPar p).length s.1 ∧
        (∀ t ∈ s.2, t.1 ≤ (encPar p).length ∧ t.2.1 ≤ (encPar p).length ∧
          t.2.2 ≤ (encPar p).length) ∧
        s.1.length ≤ (encPar p).length + 1 + i ∧ s.2.length ≤ i)
      (fun p ↦ ⟨(bT0 p).1, by simp, by simpa using (bT0 p).2, by simp⟩) ?_ 100 3 ?_
    · intro p i s _ ⟨h1, h2, h3, h4⟩
      dsimp only [id]
      obtain ⟨g1, g2, g3, g4⟩ := gStep_bound (Ek' := Ek p) (X' := X p) (bne p) (ben p) h1 h2
      exact ⟨g1, g2, by omega, by omega⟩
    · intro p i s hi ⟨h1, h2, h3, h4⟩
      set N := (encPar p).length
      have hi' := bfuel p
      have e1 := length_encList_unary_le s.1 h1 (L := 2 * N + 2) (by omega)
      have e2 : (encList encGT s.2).length ≤ (N + 1) * (2 * (6 * N + 2) + 1) := by
        refine length_encList_le' encGT s.2 (fun t ht ↦ ?_) (by omega)
        rw [encGT_length]
        have := h2 t ht
        omega
      simp only [encGS, length_encPair]
      have : (2 * N + 2) * (2 * N + 1) ≤ 4 * (N + 1) ^ 2 := by nlinarith
      have : (N + 1) * (2 * (6 * N + 2) + 1) ≤ 13 * (N + 1) ^ 2 := by nlinarith
      have : (N + 1) ^ 2 ≤ (N + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have : (encList encUnary s.1).length = (encUnaryList s.1).length := rfl
      omega
  exact (snd _ _).comp hit

end GrowPT

/-! ### Anchors -/

section AnchorPT

/-- One round of the anchor search, on the pair (vertex, result). -/
def aStep (T0 : List ℕ) (F : List (ℕ × ℕ × ℕ)) (s : ℕ × Option (ℕ × ℕ)) : ℕ × Option (ℕ × ℕ) :=
  s.2.elim ((F.find? fun t ↦ t.2.2 == s.1).elim (s.1, some (0, s.1)) fun t ↦
    bif T0.contains t.2.1 then (s.1, some (t.2.1, s.1)) else (t.2.1, none)) fun _ ↦ s

theorem anchorF_eq_iterate (T0 : List ℕ) (F : List (ℕ × ℕ × ℕ)) :
    ∀ f v, anchorF T0 F f v =
      ((aStep T0 F)^[f] (v, none)).2.getD (0, ((aStep T0 F)^[f] (v, none)).1)
  | 0, v => rfl
  | f + 1, v => by
    rw [Function.iterate_succ_apply]
    unfold anchorF
    cases h : F.find? (fun t ↦ t.2.2 == v) with
    | none =>
      have hs : aStep T0 F (v, none) = (v, some (0, v)) := by simp [aStep, h]
      have hfix : aStep T0 F (v, some (0, v)) = (v, some (0, v)) := rfl
      rw [hs, Function.iterate_fixed hfix]
      rfl
    | some t =>
      by_cases ht : t.2.1 ∈ T0
      · have hs : aStep T0 F (v, none) = (v, some (t.2.1, v)) := by simp [aStep, h, ht]
        have hfix : aStep T0 F (v, some (t.2.1, v)) = (v, some (t.2.1, v)) := rfl
        rw [hs, Function.iterate_fixed hfix]
        simp [ht]
      · have hs : aStep T0 F (v, none) = (t.2.1, none) := by simp [aStep, h, ht]
        rw [hs, ← anchorF_eq_iterate T0 F f]
        simp [ht]

/-- The state of the anchor search. -/
abbrev encAS : ℕ × Option (ℕ × ℕ) ↪ List Bool := encPair encUnary (encOption encDart)

/-- The parameters of the anchor search. -/
abbrev encAP : List ℕ × List (ℕ × ℕ × ℕ) ↪ List Bool := encPair encUnaryList (encList encGT)

theorem aStep_polytime : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) ×
    (ℕ × Option (ℕ × ℕ)) ↦ aStep p.1.1 p.1.2 p.2) (encPair encAP encAS) encAS := by
  have hs : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) ×
      (ℕ × Option (ℕ × ℕ)) ↦ p.2) (encPair encAP encAS) encAS := snd _ _
  have hf : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) ×
      (ℕ × Option (ℕ × ℕ)) ↦ p.1.2.find? fun t ↦ t.2.2 == p.2.1) (encPair encAP encAS)
      (encOption encGT) := by polytime
  have hb : ComputableInPolyTime (fun q : ((List ℕ × List (ℕ × ℕ × ℕ)) ×
      (ℕ × Option (ℕ × ℕ))) × (ℕ × ℕ × ℕ) ↦
      bif q.1.1.1.contains q.2.2.1 then (q.1.2.1, some (q.2.2.1, q.1.2.1)) else (q.2.2.1, none))
      (encPair (encPair encAP encAS) encGT) encAS := by polytime
  have hfb : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) ×
      (ℕ × Option (ℕ × ℕ)) ↦ (p.1.2.find? fun t ↦ t.2.2 == p.2.1).elim
        (p.2.1, some (0, p.2.1)) fun t ↦
        bif p.1.1.contains t.2.1 then (p.2.1, some (t.2.1, p.2.1)) else (t.2.1, none))
      (encPair encAP encAS) encAS :=
    optionElim' hf (by polytime) hb
  have ho : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) ×
      (ℕ × Option (ℕ × ℕ)) ↦ p.2.2) (encPair encAP encAS) (encOption encDart) :=
    (snd _ _).comp (snd _ _)
  unfold aStep
  exact optionElim' (body := fun p _ ↦ p.2) ho hfb ((snd _ _).comp (fst _ _))

theorem aStep_bound {M : ℕ} {T0 : List ℕ} {F : List (ℕ × ℕ × ℕ)}
    (hF : ∀ t ∈ F, t.2.1 ≤ M) {s : ℕ × Option (ℕ × ℕ)} (h1 : s.1 ≤ M)
    (h2 : ∀ r, s.2 = some r → r.1 ≤ M ∧ r.2 ≤ M) :
    (aStep T0 F s).1 ≤ M ∧ ∀ r, (aStep T0 F s).2 = some r → r.1 ≤ M ∧ r.2 ≤ M := by
  obtain ⟨v, o⟩ := s
  cases o with
  | some r => exact ⟨h1, h2⟩
  | none =>
    unfold aStep
    dsimp only at h1 ⊢
    cases h : F.find? (fun t ↦ t.2.2 == v) with
    | none =>
      simp only [Option.elim_none, Option.some.injEq]
      exact ⟨h1, by rintro _ rfl; simp [h1]⟩
    | some t =>
      have ht := hF t (List.mem_of_find?_eq_some h)
      cases hc : T0.contains t.2.1
      · simp only [Option.elim_none, Option.elim_some, hc, Bool.cond_false, reduceCtorEq]
        exact ⟨ht, by simp⟩
      · simp only [Option.elim_none, Option.elim_some, hc, Bool.cond_true, Option.some.injEq]
        exact ⟨h1, by rintro _ rfl; exact ⟨ht, h1⟩⟩

/-- **Anchors** run in polynomial time. -/
theorem anchor_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦ anchor p.1.1 p.1.2 p.2)
    (encPair encAP encUnary) encDart := by
  unfold anchor
  simp only [anchorF_eq_iterate]
  have hit : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦
      (aStep p.1.1 p.1.2)^[p.1.2.length] (p.2, none)) (encPair encAP encUnary) encAS := by
    have hc : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦ p.1.2.length)
        (encPair encAP encUnary) encUnary := by polytime
    have hi : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦
        ((p.2, none) : ℕ × Option (ℕ × ℕ))) (encPair encAP encUnary) encAS := by polytime
    refine iterate_bounded (par := fun p ↦ p.1) (count := fun p ↦ p.1.2.length)
      (init := fun p ↦ (p.2, none)) (step := fun q s ↦ aStep q.1 q.2 s) (fst _ _)
      hc hi aStep_polytime
      (fun p _ s ↦ s.1 ≤ (encPair encAP encUnary p).length ∧
        ∀ r, s.2 = some r → r.1 ≤ (encPair encAP encUnary p).length ∧
          r.2 ≤ (encPair encAP encUnary p).length)
      (fun p ↦ ⟨by simp, by simp⟩) ?_ 10 1 ?_
    · intro p i s _ ⟨h1, h2⟩
      refine aStep_bound (fun t ht ↦ ?_) h1 h2
      have := length_le_encList_of_mem encGT ht
      simp only [encGT_length] at this
      simp only [length_encPair]
      omega
    · intro p i s _ ⟨h1, h2⟩
      obtain ⟨v, o⟩ := s
      dsimp only at h1 h2
      cases o with
      | none =>
        have : (encAS (v, none)).length ≤ 2 * v + 2 := by simp [encAS]
        rw [pow_one]
        omega
      | some r =>
        obtain ⟨g1, g2⟩ := h2 r rfl
        have : (encAS (v, some r)).length = 2 * v + 1 + (2 * r.1 + 1 + r.2 + 1) := by
          simp [encAS]
        rw [this, pow_one]
        omega
  have hv : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦
      ((aStep p.1.1 p.1.2)^[p.1.2.length] (p.2, none)).1) (encPair encAP encUnary) encUnary :=
    (fst _ _).comp hit
  have ho : ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ × ℕ)) × ℕ ↦
      ((aStep p.1.1 p.1.2)^[p.1.2.length] (p.2, none)).2) (encPair encAP encUnary)
      (encOption encDart) := (snd _ _).comp hit
  have hd : ∀ (o : Option (ℕ × ℕ)) (d : ℕ × ℕ), o.getD d = o.elim d fun r ↦ r := by
    intro o d; cases o <;> rfl
  simp only [hd]
  exact optionElim' (body := fun _ (r : ℕ × ℕ) ↦ r) ho ((const 0).prod hv) (snd _ _)

@[fun_prop] theorem anchor' {f : α → List ℕ} {g : α → List (ℕ × ℕ × ℕ)} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input (encList encGT))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ anchor (f a) (g a) (h a)) input encDart :=
  anchor_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

end AnchorPT

/-! ### The trees of a block -/

section TreesPT

@[fun_prop] theorem kidsOf' {f : α → MGraph} {g : α → ℕ} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ kidsOf (f a) (g a) (h a)) input encUnaryList := by
  unfold kidsOf
  polytime

@[fun_prop] theorem reachedV' {f : α → MGraph} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ reachedV (f a) (h a)) input encUnaryList := by
  unfold reachedV
  polytime

/-- The parameters of the spanning tree. -/
abbrev encSP : (MGraph × ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair encMGraph encUnary) encUnaryList

theorem headD_kidsOf_le (Q : MGraph) (ρ : ℕ) (R : List ℕ) :
    (kidsOf Q ρ R).headD 0 ≤ (encMGraph Q).length := by
  cases hk : kidsOf Q ρ R with
  | nil => simp
  | cons a l =>
    have ha : a ∈ kidsOf Q ρ R := by rw [hk]; exact List.mem_cons_self
    unfold kidsOf at ha
    simpa using le_length_of_mem_verts (List.mem_filter.1 ha).1

/-- **The spanning tree** of the reached vertices runs in polynomial time. -/
theorem spanT_polytime : ComputableInPolyTime (fun p : (MGraph × ℕ) × List ℕ ↦
    spanT p.1.1 p.1.2 p.2) encSP (encList encGT) := by
  unfold spanT
  have hEk : ComputableInPolyTime (fun q : ((MGraph × ℕ) × List ℕ) × ℕ ↦
      spanEk q.1.1.1 q.1.1.2 q.1.2 q.2) (encPair encSP encUnary) encBool := by
    unfold spanEk
    polytime
  have hX : ComputableInPolyTime (fun q : ((MGraph × ℕ) × List ℕ) × ℕ ↦
      spanX q.1.1.2 q.1.2 q.2) (encPair encSP encUnary) encBool := by
    unfold spanX
    polytime
  have hen : ComputableInPolyTime (fun q : ((MGraph × ℕ) × List ℕ) × ℕ ↦ qe q.1.1.1 q.2)
      (encPair encSP encUnary) encDart := by polytime
  have hne : ComputableInPolyTime (fun p : (MGraph × ℕ) × List ℕ ↦ p.1.1.edges.length)
      encSP encUnary := by polytime
  have hfu : ComputableInPolyTime (fun p : (MGraph × ℕ) × List ℕ ↦ p.1.1.verts.length + 1)
      encSP encUnary := by polytime
  have hT : ComputableInPolyTime (fun p : (MGraph × ℕ) × List ℕ ↦
      [(kidsOf p.1.1 p.1.2 p.2).headD 0]) encSP encUnaryList := by polytime
  refine grow_pt (π := (MGraph × ℕ) × List ℕ) (encPar := encSP)
    (ne := fun p ↦ p.1.1.edges.length) (fuel := fun p ↦ p.1.1.verts.length + 1)
    (en := fun p ↦ qe p.1.1) (Ek := fun p ↦ spanEk p.1.1 p.1.2 p.2)
    (X := fun p ↦ spanX p.1.2 p.2) (T0 := fun p ↦ [(kidsOf p.1.1 p.1.2 p.2).headD 0])
    hne hfu hT hen hEk hX ?_ ?_ ?_ ?_
  · intro p
    have := length_edges_le p.1.1
    simp only [encSP, length_encPair]
    omega
  · intro p
    have := length_verts_le p.1.1
    simp only [encSP, length_encPair]
    omega
  · intro p k
    have := qe_le p.1.1 k
    simp only [encSP, length_encPair]
    omega
  · intro p
    have := headD_kidsOf_le p.1.1 p.1.2 p.2
    refine ⟨fun x hx ↦ ?_, by simp⟩
    rw [List.mem_singleton.1 hx]
    simp only [encSP, length_encPair]
    omega

@[fun_prop] theorem spanT' {f : α → MGraph} {g : α → ℕ} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ spanT (f a) (g a) (h a)) input (encList encGT) :=
  spanT_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-- The parameters of the forest. -/
abbrev encFP : MGraph × List ℕ ↪ List Bool := encPair encMGraph encUnaryList

/-- **The forest** of the unreached vertices runs in polynomial time. -/
theorem forestT_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ forestT p.1 p.2)
    encFP (encList encGT) := by
  unfold forestT
  have hEk : ComputableInPolyTime (fun _ : (MGraph × List ℕ) × ℕ ↦ true)
      (encPair encFP encUnary) encBool := const true
  have hX : ComputableInPolyTime (fun q : (MGraph × List ℕ) × ℕ ↦ forestX q.1.1 q.1.2 q.2)
      (encPair encFP encUnary) encBool := by
    unfold forestX
    polytime
  have hen : ComputableInPolyTime (fun q : (MGraph × List ℕ) × ℕ ↦ qe q.1.1 q.2)
      (encPair encFP encUnary) encDart := by polytime
  have hne : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.edges.length)
      encFP encUnary := by polytime
  have hfu : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.verts.length + 1)
      encFP encUnary := by polytime
  have hT : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ reachedV p.1 p.2) encFP
      encUnaryList := by polytime
  refine grow_pt (π := MGraph × List ℕ) (encPar := encFP)
    (ne := fun p ↦ p.1.edges.length) (fuel := fun p ↦ p.1.verts.length + 1)
    (en := fun p ↦ qe p.1) (Ek := fun _ _ ↦ true) (X := fun p ↦ forestX p.1 p.2)
    (T0 := fun p ↦ reachedV p.1 p.2) hne hfu hT hen hEk hX ?_ ?_ ?_ ?_
  · intro p
    have := length_edges_le p.1
    simp only [encFP, length_encPair]
    omega
  · intro p
    have := length_verts_le p.1
    simp only [encFP, length_encPair]
    omega
  · intro p k
    have := qe_le p.1 k
    simp only [encFP, length_encPair]
    omega
  · intro p
    have h1 := length_verts_le p.1
    have h2 : (reachedV p.1 p.2).length ≤ p.1.verts.length := List.length_filter_le _ _
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have := le_length_of_mem_verts (List.mem_filter.1 hx).1
      simp only [encFP, length_encPair]
      omega
    · simp only [encFP, length_encPair]
      omega

@[fun_prop] theorem forestT' {f : α → MGraph} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ forestT (f a) (h a)) input (encList encGT) :=
  forestT_polytime.comp (g := fun a ↦ (f a, h a)) (hf.prod hh)

theorem markB_eq (Q : MGraph) (R : List ℕ) (d : ℕ × List (ℕ × ℕ)) :
    markB Q R d = d.2.any fun p ↦ R.contains p.1 && R.contains p.2 &&
      (fanT Q d.1).all fun x ↦ !R.contains x || x == p.1 || x == p.2 := by
  unfold markB
  congr 1
  funext p
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun x hx ↦ ?_⟩
    by_cases hR : x ∈ R
    · rcases h3 x hx hR with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · left; left; simpa using hR
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun x hx hR ↦ ?_⟩
    rcases h3 x hx with (h | h) | h
    · simp [hR] at h
    · exact Or.inl h
    · exact Or.inr h

@[fun_prop] theorem markB' {f : α → MGraph} {h : α → List ℕ} {g : α → ℕ × List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input encMGraph)
    (hh : ComputableInPolyTime h input encUnaryList) (hg : ComputableInPolyTime g input encPv) :
    ComputableInPolyTime (fun a ↦ markB (f a) (h a) (g a)) input encBool := by
  simp only [markB_eq]
  polytime

end TreesPT

/-! ### Both stages -/

section ReachPT

variable {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}

@[fun_prop] theorem stage1' (hP : ComputableInPolyTime P encPathsIn encPO) {Q : α → MGraph}
    {ρ : α → ℕ} {Sd : α → List (ℕ × List ℕ × List ℕ)}
    (hQ : ComputableInPolyTime Q input encMGraph) (hρ : ComputableInPolyTime ρ input encUnary)
    (hSd : ComputableInPolyTime Sd input (encList encSv)) :
    ComputableInPolyTime (fun a ↦ stage1 (safeP P) (Q a) (ρ a) (Sd a)) input encSt :=
  (stage1_polytime hP).comp (g := fun a ↦ ((Q a, ρ a), Sd a)) ((hQ.prod hρ).prod hSd)

/-- The input of both stages. -/
abbrev encRIn : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) × List (ℕ × List (ℕ × ℕ)) ↪
    List Bool :=
  encPair encS1In encPd

/-- **Both stages** with the cleaned oracle run in polynomial time. -/
theorem reach_polytime (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ reach (safeP P) x.1.1.1 x.1.1.2 x.1.2 x.2) encRIn encSt := by
  have hQ : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ x.1.1.1) encRIn encMGraph := by polytime
  have hρ : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ x.1.1.2) encRIn encUnary := by polytime
  have hS : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ x.1.2) encRIn (encList encSv) := by polytime
  have hPd : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ x.2) encRIn encPd := snd _ _
  have h1 := stage1' hP hQ hρ hS
  have h11 : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ (stage1 (safeP P) x.1.1.1 x.1.1.2 x.1.2).1) encRIn
      encUnaryList := (fst _ _).comp h1
  have h12 : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ (stage1 (safeP P) x.1.1.1 x.1.1.2 x.1.2).2) encRIn
      encUnary := (snd _ _).comp h1
  have h2 := stage2' hP hQ hρ h11 hPd
  have h3 := reachedOf' h11 h2
  have h4 : ComputableInPolyTime (fun x : ((MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) ×
      List (ℕ × List (ℕ × ℕ)) ↦ (stage1 (safeP P) x.1.1.1 x.1.1.2 x.1.2).2 +
        (stage2 (safeP P) x.1.1.1 x.1.1.2 (stage1 (safeP P) x.1.1.1 x.1.1.2 x.1.2).1
          x.2).length) encRIn encUnary := by polytime
  exact h3.prod h4

@[fun_prop] theorem reach' (hP : ComputableInPolyTime P encPathsIn encPO) {Q : α → MGraph}
    {ρ : α → ℕ} {Sd : α → List (ℕ × List ℕ × List ℕ)} {Pd : α → List (ℕ × List (ℕ × ℕ))}
    (hQ : ComputableInPolyTime Q input encMGraph) (hρ : ComputableInPolyTime ρ input encUnary)
    (hSd : ComputableInPolyTime Sd input (encList encSv))
    (hPd : ComputableInPolyTime Pd input encPd) :
    ComputableInPolyTime (fun a ↦ reach (safeP P) (Q a) (ρ a) (Sd a) (Pd a)) input encSt :=
  (reach_polytime hP).comp (g := fun a ↦ (((Q a, ρ a), Sd a), Pd a))
    (((hQ.prod hρ).prod hSd).prod hPd)

end ReachPT

end GraphicTSP.Block.RPT
