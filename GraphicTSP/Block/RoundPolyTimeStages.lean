module

public import GraphicTSP.Block.RoundPolyTimeEars

/-!
# Polynomial time of the two stages (§5.9)

Certificates for the stages of `Block/Stages.lean`, with the cleaned oracle `safeP P` of a
polynomial-time disjoint-paths algorithm `P`. Every node number met is at most `M = 2 N + 1`, `N`
the encoded length of the input of the loop (`Bd`), and the ears of the cleaned oracle are short
(`turnEar_bound`, `extendEar_bound`, `completeEar_bound`), so the states of the loops stay
polynomial.

* **First stage**: `stage1` is a fold of `stage1Step` (`foldl_bounded`); each step adds at most
  `2 M + 5` nodes.
* **Second stage**: `settle` and `stage2Loop` are iterations (`settle_eq_iterate`,
  `stage2Loop_eq_iterate`); `settle` keeps a prefix of the ears and lengthens the proposal by at
  most `2 M + 4` per round; `stage2Loop` appends one ear per round.
-/

@[expose] public section

namespace GraphicTSP.Block.RPT

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round Ears

variable {α : Type} {input : α ↪ List Bool}

/-- Split data `(v, A, B)`. -/
abbrev encSv : ℕ × List ℕ × List ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnaryList encUnaryList)

/-- Pair data `(w, C)`. -/
abbrev encPv : ℕ × List (ℕ × ℕ) ↪ List Bool := encPair encUnary (encList encDart)

/-- The reached list and the number of ears. -/
abbrev encSt : List ℕ × ℕ ↪ List Bool := encPair encUnaryList encUnary

/-! ### Numbers of the input -/

theorem nodesQ_bd (Q : MGraph) : Bd (2 * (encMGraph Q).length + 1) (nodesQ Q) := by
  intro x hx
  simp only [nodesQ, List.mem_append, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
  · have := le_length_of_mem_verts hv
    omega
  · have := length_edges_le Q
    omega

theorem qe_le (Q : MGraph) (e : ℕ) :
    (qe Q e).1 ≤ (encMGraph Q).length ∧ (qe Q e).2 ≤ (encMGraph Q).length :=
  endsN_le Q e

theorem otherEnd_le (Q : MGraph) (e v : ℕ) : otherEnd Q e v ≤ (encMGraph Q).length := by
  unfold otherEnd
  split_ifs
  · exact (qe_le Q e).2
  · exact (qe_le Q e).1

theorem le_of_mem_unaryList {l : List ℕ} {z : ℕ} (h : z ∈ l) : z ≤ (encUnaryList l).length :=
  le_length_of_mem_encList h

theorem headD_le_enc (l : List ℕ) : l.headD 0 ≤ (encUnaryList l).length := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l => exact le_of_mem_unaryList (by simp)

/-! ### The first stage -/

theorem sidePairs_polytime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ sidePairs p.1 p.2)
    (encPair encUnaryList encUnaryList) (encList encDart) := by
  unfold sidePairs
  exact flatMapWithInput (by polytime) (mapWithInput (by polytime) (by polytime))

@[fun_prop] theorem sidePairs' {f g : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ sidePairs (f a) (g a)) input (encList encDart) :=
  sidePairs_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

@[fun_prop] theorem hasSide' {f g : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ hasSide (f a) (g a)) input encBool := by
  unfold hasSide
  exact anyWithInput hg (by polytime)

@[fun_prop] theorem otherEnd' {f : α → MGraph} {g h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ otherEnd (f a) (g a) (h a)) input encUnary := by
  unfold otherEnd
  have := qe' hf hg
  polytime

/-- The edge along which the first stage completes at a reached split vertex. -/
def s1E (st : List ℕ × ℕ) (sv : ℕ × List ℕ × List ℕ) : ℕ :=
  if hasSide st.1 sv.2.1 then sv.2.2.headD 0 else sv.2.1.headD 0

@[fun_prop] theorem s1E' {f : α → List ℕ × ℕ} {g : α → ℕ × List ℕ × List ℕ}
    (hf : ComputableInPolyTime f input encSt) (hg : ComputableInPolyTime g input encSv) :
    ComputableInPolyTime (fun a ↦ s1E (f a) (g a)) input encUnary := by
  unfold s1E
  have h1 := hasSide' (input := input) (f := fun a ↦ (f a).1) (g := fun a ↦ (g a).2.1)
    (by polytime) (by polytime)
  polytime

/-- The ear added by the first stage, appended to the state. -/
def addEar (st : List ℕ × ℕ) (E : List ℕ) : List ℕ × ℕ := (st.1 ++ Ears.inner E, st.2 + 1)

theorem stage1Step_eq (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)
    (ρ : ℕ) (st : List ℕ × ℕ) (sv : ℕ × List ℕ × List ℕ) : stage1Step P Q ρ st sv =
      if 2 * sv.1 ∈ st.1 then
        if hasSide st.1 sv.2.1 && hasSide st.1 sv.2.2 then st
        else (completeEar P Q st.1 sv.1 (s1E st sv) (otherEnd Q (s1E st sv) sv.1)).elim st
          (addEar st)
      else (turnEar P Q ρ st.1 sv.1 (sidePairs sv.2.1 sv.2.2)).elim st (addEar st) := by
  unfold stage1Step s1E
  dsimp only
  split_ifs
  · rfl
  all_goals split
  all_goals rename_i h
  all_goals rw [h]; rfl

/-- The input of a step of the first stage. -/
abbrev encS1 : ((MGraph × ℕ) × (List ℕ × ℕ)) × (ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encPair (encPair (encPair encMGraph encUnary) encSt) encSv

theorem stage1Step_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) × (ℕ × List ℕ × List ℕ) ↦
      stage1Step P p.1.1.1 p.1.1.2 p.1.2 p.2) encS1 encSt := by
  simp only [stage1Step_eq]
  have hadd : ComputableInPolyTime
      (fun q : (((MGraph × ℕ) × (List ℕ × ℕ)) × (ℕ × List ℕ × List ℕ)) × List ℕ ↦
        addEar q.1.1.2 q.2) (encPair encS1 encUnaryList) encSt := by
    unfold addEar
    have := inner' (input := encPair encS1 encUnaryList) (snd _ _)
    polytime
  have hQ : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.1.1.1) encS1 encMGraph := by polytime
  have hρ : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.1.1.2) encS1 encUnary := by polytime
  have hst : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.1.2) encS1 encSt := by polytime
  have hR : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.1.2.1) encS1 encUnaryList := by polytime
  have hsv : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.2) encS1 encSv := by polytime
  have hv : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.2.1) encS1 encUnary := by polytime
  have hA : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.2.2.1) encS1 encUnaryList := by polytime
  have hB : ComputableInPolyTime (fun p : ((MGraph × ℕ) × (List ℕ × ℕ)) ×
      (ℕ × List ℕ × List ℕ) ↦ p.2.2.2) encS1 encUnaryList := by polytime
  have he := s1E' hst hsv
  have hc := optionElim' (body := fun p E ↦ addEar p.1.2 E)
    (completeEar' hP hQ hR hv he (otherEnd' hQ he hv)) hst hadd
  have ht := optionElim' (body := fun p E ↦ addEar p.1.2 E)
    (turnEar' hP hQ hρ hR hv (sidePairs' hA hB)) hst hadd
  have h1 := hasSide' hR hA
  have h2 := hasSide' hR hB
  polytime

@[fun_prop] theorem stage1Step' {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) {Q : α → MGraph} {ρ : α → ℕ}
    {st : α → List ℕ × ℕ} {sv : α → ℕ × List ℕ × List ℕ}
    (hQ : ComputableInPolyTime Q input encMGraph) (hρ : ComputableInPolyTime ρ input encUnary)
    (hst : ComputableInPolyTime st input encSt) (hsv : ComputableInPolyTime sv input encSv) :
    ComputableInPolyTime (fun a ↦ stage1Step P (Q a) (ρ a) (st a) (sv a)) input encSt :=
  (stage1Step_polytime hP).comp (g := fun a ↦ (((Q a, ρ a), st a), sv a))
    (((hQ.prod hρ).prod hst).prod hsv)

/-- **A step of the first stage** with the cleaned oracle adds at most `2 M + 5` nodes, all at
most `M`. -/
theorem stage1Step_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M ρ : ℕ} {st : List ℕ × ℕ} {sv : ℕ × List ℕ × List ℕ} (hQ : Bd M (nodesQ Q))
    (hρ : 2 * ρ ≤ M) (hv : 2 * sv.1 ≤ M) (hA : ∀ e ∈ sv.2.1, 2 * e + 1 ≤ M)
    (hB : ∀ e ∈ sv.2.2, 2 * e + 1 ≤ M) (hu : ∀ e, 2 * otherEnd Q e sv.1 ≤ M) (hM : 1 ≤ M)
    (hst : Bd M st.1) :
    Bd M (stage1Step (safeP P) Q ρ st sv).1 ∧
      (stage1Step (safeP P) Q ρ st sv).1.length ≤ st.1.length + (2 * M + 5) ∧
      (stage1Step (safeP P) Q ρ st sv).2 ≤ st.2 + 1 := by
  have hadd : ∀ E, Bd M E → E.length ≤ 2 * M + 7 →
      Bd M (addEar st E).1 ∧ (addEar st E).1.length ≤ st.1.length + (2 * M + 5) ∧
        (addEar st E).2 ≤ st.2 + 1 := by
    intro E hE hl
    obtain ⟨hi, hil⟩ := inner_bd hE
    refine ⟨bd_append.2 ⟨hst, hi⟩, ?_, by simp [addEar]⟩
    simp only [addEar, List.length_append]
    have : (Ears.inner E).length ≤ E.length - 2 := by
      unfold Ears.inner
      simp only [List.length_dropLast, List.length_tail]
      omega
    omega
  have hstay : Bd M st.1 ∧ st.1.length ≤ st.1.length + (2 * M + 5) ∧ st.2 ≤ st.2 + 1 :=
    ⟨hst, by omega, by omega⟩
  rw [stage1Step_eq]
  split_ifs
  · exact hstay
  · cases h : completeEar (safeP P) Q st.1 sv.1 (s1E st sv) (otherEnd Q (s1E st sv) sv.1) with
    | none => exact hstay
    | some E =>
      have he : 2 * s1E st sv + 1 ≤ M := by
        unfold s1E
        split_ifs
        · cases hb : sv.2.2 with
          | nil => simp; omega
          | cons a l => simpa using hB a (by simp [hb])
        · cases ha : sv.2.1 with
          | nil => simp; omega
          | cons a l => simpa using hA a (by simp [ha])
      obtain ⟨b, l⟩ := completeEar_bound h hQ hv he (hu _)
      exact hadd E b (by omega)
  · cases h : turnEar (safeP P) Q ρ st.1 sv.1 (sidePairs sv.2.1 sv.2.2) with
    | none => exact hstay
    | some E =>
      have hC : ∀ p ∈ sidePairs sv.2.1 sv.2.2, p.1 ≤ M ∧ p.2 ≤ M := by
        intro p hp
        simp only [sidePairs, List.mem_flatMap, List.mem_map] at hp
        obtain ⟨e, he, e', he', rfl⟩ := hp
        exact ⟨hA e he, hB e' he'⟩
      exact hadd E (turnEar_bound h hQ hv hC hρ).1 (turnEar_bound h hQ hv hC hρ).2

/-- The input of the first stage: the quotient, the parent and the split data. -/
abbrev encS1In : (MGraph × ℕ) × List (ℕ × List ℕ × List ℕ) ↪ List Bool :=
  encPair (encPair encMGraph encUnary) (encList encSv)

theorem s1In_le (x : (MGraph × ℕ) × List (ℕ × List ℕ × List ℕ)) :
    (encMGraph x.1.1).length ≤ (encS1In x).length ∧ x.1.2 ≤ (encS1In x).length ∧
      (encList encSv x.2).length ≤ (encS1In x).length := by
  simp only [encS1In, length_encPair, length_encUnary]
  omega

theorem sv_le {v : ℕ × List ℕ × List ℕ} : v.1 ≤ (encSv v).length ∧
    (∀ e ∈ v.2.1, e ≤ (encSv v).length) ∧ ∀ e ∈ v.2.2, e ≤ (encSv v).length := by
  simp only [encSv, length_encPair, length_encUnary]
  refine ⟨by omega, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · have := le_of_mem_unaryList he; omega
  · have := le_of_mem_unaryList he; omega

/-- **The first stage** with the cleaned oracle runs in polynomial time. -/
theorem stage1_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun x : (MGraph × ℕ) × List (ℕ × List ℕ × List ℕ) ↦
      stage1 (safeP P) x.1.1 x.1.2 x.2) encS1In encSt := by
  unfold stage1
  refine foldl_bounded (par := fun x : (MGraph × ℕ) × List (ℕ × List ℕ × List ℕ) ↦ x.1)
    (list := fun x ↦ x.2) (init := fun x ↦ ([2 * x.1.2], 0))
    (step := fun q st sv ↦ stage1Step (safeP P) q.1 q.2 st sv) (by polytime) (by polytime)
    (by polytime) (stage1Step_polytime (safeP_polytime hP))
    (fun x l s ↦ Bd (2 * (encS1In x).length + 1) s.1 ∧
      s.1.length ≤ 1 + l.length * (2 * (2 * (encS1In x).length + 1) + 5) ∧ s.2 ≤ l.length)
    ?_ ?_ 100 3 ?_
  · intro x
    refine ⟨?_, by simp, by simp⟩
    have := (s1In_le x).2.1
    simp only [bd_cons]
    exact ⟨by omega, bd_nil _⟩
  · intro x l s v hpre ⟨hs1, hs2, hs3⟩
    set N := (encS1In x).length
    have hvm : v ∈ x.2 := hpre.subset (List.mem_append_right _ (List.mem_singleton_self v))
    obtain ⟨hQN, hρN, hSN⟩ := s1In_le x
    have hvN : (encSv v).length ≤ N := (length_le_encList_of_mem encSv hvm).trans hSN
    obtain ⟨hv1, hA, hB⟩ := sv_le (v := v)
    have hQ' : Bd (2 * N + 1) (nodesQ x.1.1) := fun y hy ↦ (nodesQ_bd x.1.1 y hy).trans (by omega)
    obtain ⟨b1, b2, b3⟩ := stage1Step_bound (P := P) (Q := x.1.1) (ρ := x.1.2) (st := s)
      (sv := v) hQ' (by omega) (by omega)
      (fun e he ↦ by have := hA e he; omega)
      (fun e he ↦ by have := hB e he; omega)
      (fun e ↦ by have := otherEnd_le x.1.1 e v.1; omega) (by omega) hs1
    refine ⟨b1, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      rw [Nat.add_mul, one_mul]
      omega
    · simp only [List.length_append, List.length_singleton]
      omega
  · intro x l s hpre ⟨hs1, hs2, hs3⟩
    set N := (encS1In x).length
    have hlN : l.length ≤ N :=
      hpre.length_le.trans ((length_le_length_encList encSv x.2).trans (s1In_le x).2.2)
    have hL : s.1.length ≤ 1 + N * (4 * N + 7) := by
      have : l.length * (2 * (2 * N + 1) + 5) ≤ N * (4 * N + 7) :=
        Nat.mul_le_mul hlN (by omega)
      omega
    have h1 : (encUnaryList s.1).length ≤ (1 + N * (4 * N + 7)) * (2 * (2 * N + 1) + 1) :=
      length_encList_unary_le s.1 hs1 hL
    rw [length_encPair]
    simp only [length_encUnary]
    have h3 : s.2 ≤ N := hs3.trans hlN
    nlinarith [Nat.zero_le N]

end GraphicTSP.Block.RPT
