module

public import GraphicTSP.Block.RoundPolyTimeStages

/-!
# Polynomial time of the second stage (§5.9)

Certificates for the second stage of `Block/Stages.lean` with the cleaned oracle `safeP P`.

* `encERec`: the encoding of an ear record (nodes, class, mark).
* `firing` with its class and ends computed first (`firingC`, `firing_eq`).
* `settle` is the iteration of `setStep` (`settle_eq_iterate`): it keeps a prefix of the ears and
  lengthens the proposal by at most `2 M + 4` per round (`setStep_bound`), so with fuel `f` the
  states stay polynomial (`settle_polytime`).
* `stage2Loop` is the iteration of `s2Step` (`stage2Loop_eq_iterate`): each round appends at most
  one ear, of at most `2 M + 7 + (F + 1)(2 M + 4)` nodes for `F` rounds (`s2Step_bound`), so
  `stage2` runs in polynomial time (`stage2_polytime`).
-/

@[expose] public section

namespace GraphicTSP.Block.RPT

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round Ears

variable {α : Type} {input : α ↪ List Bool}

/-- Encoding of an ear record of the second stage. -/
enc_structure encERec : ERec where
  nodes : encUnaryList, cls : encUnary, mark : encUnary

/-- The state of `settle`: the ears and the proposal. -/
abbrev encLE : List ERec × List ℕ ↪ List Bool := encPair (encList encERec) encUnaryList

/-! ### Reached lists, classes and the tests -/

@[fun_prop] theorem reachedOf' {f : α → List ℕ} {g : α → List ERec}
    (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input (encList encERec)) :
    ComputableInPolyTime (fun a ↦ reachedOf (f a) (g a)) input encUnaryList := by
  unfold reachedOf
  have : ComputableInPolyTime (fun e : ERec ↦ Ears.inner e.nodes) encERec encUnaryList :=
    inner' (by polytime)
  polytime

@[fun_prop] theorem clsOf' {f g : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ clsOf (f a) (g a)) input encUnary := by
  unfold clsOf
  simp only [List.countP_eq_length_filter]
  polytime

/-- The tests of the second stage, given the class `c` and the ends `a`, `b` of the proposal. -/
def firingC (c a b : ℕ) (L : List ERec) : Option ℕ :=
  if L.any (fun e ↦ decide (e.cls < c)) then some (L.findIdx fun e ↦ decide (e.cls < c))
  else if decide (c ≤ 2) && L.any (fun e ↦ decide (e.cls = c ∧ (e.mark = a ∨ e.mark = b))) then
    some (L.findIdx fun e ↦ decide (e.cls = c ∧ (e.mark = a ∨ e.mark = b)))
  else if decide (c = 1) && L.any (fun e ↦ decide (e.cls = 2 ∧ e.mark = a)) &&
      L.any (fun e ↦ decide (e.cls = 2 ∧ e.mark = b)) then
    some (L.findIdx fun e ↦ decide (e.cls = 2 ∧ (e.mark = a ∨ e.mark = b)))
  else none

theorem getLastD_eq_lastN (E : List ℕ) : E.getLastD 0 = lastN E := by
  unfold lastN
  rw [List.getLastD_eq_getLast?]

theorem firing_eq (Pn : List ℕ) (L : List ERec) (E : List ℕ) :
    firing Pn L E = firingC (clsOf Pn (Ears.inner E)) (E.headD 0) (lastN E) L := by
  unfold firing firingC
  rw [getLastD_eq_lastN]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem firingC_polytime : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × List ERec ↦
    firingC p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair (encPair encUnary (encPair encUnary encUnary))
      (encList encERec)) (encOption encUnary) := by
  unfold firingC
  simp only [findIdx_eq_idxOf_map]
  refine ite' (by polytime) (by polytime) (ite' (by polytime) (by polytime)
    (ite' (by polytime) (by polytime) (by polytime)))

@[fun_prop] theorem firing' {f : α → List ℕ} {g : α → List ERec} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input (encList encERec))
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ firing (f a) (g a) (h a)) input (encOption encUnary) := by
  simp only [firing_eq]
  have h1 := clsOf' hf (inner' hh)
  have h2 : ComputableInPolyTime (fun a ↦ (h a).headD 0) input encUnary := headD' 0 hh
  have h3 := lastN' hh
  exact firingC_polytime.comp (g := fun a ↦ ((clsOf (f a) (Ears.inner (h a)), (h a).headD 0,
    lastN (h a)), g a)) ((h1.prod (h2.prod h3)).prod hg)

/-! ### Settling a proposal -/

/-- One round of `settle`. -/
def setStep (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph) (ρ : ℕ)
    (R0 Pn : List ℕ) (st : List ERec × List ℕ) : List ERec × List ℕ :=
  (firing Pn st.1 st.2).elim st fun j ↦
    (extendEar P Q ρ (reachedOf R0 st.1) (reachedOf R0 (st.1.take j)) st.2).elim st
      fun E' ↦ (st.1.take j, E')

theorem settle_eq_iterate (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)
    (ρ : ℕ) (R0 Pn : List ℕ) :
    ∀ f L E, settle P Q ρ R0 Pn f L E = (setStep P Q ρ R0 Pn)^[f] (L, E)
  | 0, _, _ => rfl
  | f + 1, L, E => by
    rw [Function.iterate_succ_apply]
    unfold settle
    cases hfi : firing Pn L E with
    | none =>
      have hs : setStep P Q ρ R0 Pn (L, E) = (L, E) := by simp [setStep, hfi]
      rw [hs, Function.iterate_fixed hs]
    | some j =>
      cases hx : extendEar P Q ρ (reachedOf R0 L) (reachedOf R0 (L.take j)) E with
      | none =>
        have hs : setStep P Q ρ R0 Pn (L, E) = (L, E) := by simp [setStep, hfi, hx]
        rw [hs, Function.iterate_fixed hs]
        simp only [hx]
      | some E' =>
        have hs : setStep P Q ρ R0 Pn (L, E) = (L.take j, E') := by simp [setStep, hfi, hx]
        rw [hs, ← settle_eq_iterate P Q ρ R0 Pn f]
        simp only [hx]

/-- The parameters of `settle`: the quotient, the parent, the first reached list and the pair
nodes. -/
abbrev encSetPar : ((MGraph × ℕ) × List ℕ) × List ℕ ↪ List Bool :=
  encPair (encPair (encPair encMGraph encUnary) encUnaryList) encUnaryList

theorem setStep_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun p : (((MGraph × ℕ) × List ℕ) × List ℕ) × (List ERec × List ℕ) ↦
      setStep P p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) (encPair encSetPar encLE) encLE := by
  unfold setStep
  have hfi : ComputableInPolyTime (fun p : (((MGraph × ℕ) × List ℕ) × List ℕ) ×
      (List ERec × List ℕ) ↦ firing p.1.2 p.2.1 p.2.2) (encPair encSetPar encLE)
      (encOption encUnary) := firing' (by polytime) (by polytime) (by polytime)
  have hx : ComputableInPolyTime (fun q : ((((MGraph × ℕ) × List ℕ) × List ℕ) ×
      (List ERec × List ℕ)) × ℕ ↦ extendEar P q.1.1.1.1.1 q.1.1.1.1.2
        (reachedOf q.1.1.1.2 q.1.2.1) (reachedOf q.1.1.1.2 (q.1.2.1.take q.2)) q.1.2.2)
      (encPair (encPair encSetPar encLE) encUnary) encOL :=
    extendEar' hP (by polytime) (by polytime) (reachedOf' (by polytime) (by polytime))
      (reachedOf' (by polytime) (by polytime)) (by polytime)
  have hb : ComputableInPolyTime (fun q : ((((MGraph × ℕ) × List ℕ) × List ℕ) ×
      (List ERec × List ℕ)) × ℕ ↦
        (extendEar P q.1.1.1.1.1 q.1.1.1.1.2 (reachedOf q.1.1.1.2 q.1.2.1)
          (reachedOf q.1.1.1.2 (q.1.2.1.take q.2)) q.1.2.2).elim q.1.2
          fun E' ↦ (q.1.2.1.take q.2, E'))
      (encPair (encPair encSetPar encLE) encUnary) encLE :=
    optionElim' (body := fun q E' ↦ (q.1.2.1.take q.2, E')) hx (by polytime) (by polytime)
  exact optionElim' (body := fun p j ↦ (extendEar P p.1.1.1.1 p.1.1.1.2 (reachedOf p.1.1.2 p.2.1)
      (reachedOf p.1.1.2 (p.2.1.take j)) p.2.2).elim p.2 fun E' ↦ (p.2.1.take j, E'))
    hfi (snd _ _) hb

/-- A round of `settle` with the cleaned oracle keeps a prefix of the ears and lengthens the
proposal by at most `2 M + 4`. -/
theorem setStep_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M ρ : ℕ} {R0 Pn : List ℕ} {L0 : List ERec} (hR0 : Bd M R0)
    (hL0 : ∀ e ∈ L0, Bd M e.nodes) (hρ : 2 * ρ ≤ M) {st : List ERec × List ℕ}
    (hst : st.1 <+: L0) (hE : Bd M st.2) :
    (setStep (safeP P) Q ρ R0 Pn st).1 <+: L0 ∧ Bd M (setStep (safeP P) Q ρ R0 Pn st).2 ∧
      (setStep (safeP P) Q ρ R0 Pn st).2.length ≤ st.2.length + (2 * M + 4) := by
  have hR : Bd M (reachedOf R0 st.1) := by
    unfold reachedOf
    refine bd_append.2 ⟨hR0, fun x hx ↦ ?_⟩
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    exact (inner_bd (hL0 e (hst.subset he))).1 x hx
  unfold setStep
  cases hfi : firing Pn st.1 st.2 with
  | none => exact ⟨hst, hE, by simp⟩
  | some j =>
    simp only [Option.elim_some]
    cases hx : extendEar (safeP P) Q ρ (reachedOf R0 st.1) (reachedOf R0 (st.1.take j)) st.2 with
    | none => exact ⟨hst, hE, by simp⟩
    | some E' =>
      obtain ⟨b, l⟩ := extendEar_bound hx hR hE hρ
      exact ⟨(List.take_prefix j st.1).trans hst, b, by simp only [Option.elim_some]; omega⟩

theorem setStep_iter_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M ρ : ℕ} {R0 Pn : List ℕ} {L0 : List ERec} (hR0 : Bd M R0)
    (hL0 : ∀ e ∈ L0, Bd M e.nodes) (hρ : 2 * ρ ≤ M) {E0 : List ℕ} (hE0 : Bd M E0) :
    ∀ i, ((setStep (safeP P) Q ρ R0 Pn)^[i] (L0, E0)).1 <+: L0 ∧
      Bd M ((setStep (safeP P) Q ρ R0 Pn)^[i] (L0, E0)).2 ∧
      ((setStep (safeP P) Q ρ R0 Pn)^[i] (L0, E0)).2.length ≤ E0.length + i * (2 * M + 4)
  | 0 => ⟨List.prefix_refl _, hE0, by simp⟩
  | i + 1 => by
    obtain ⟨h1, h2, h3⟩ := setStep_iter_bound hR0 hL0 hρ hE0 i
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3⟩ := setStep_bound (P := P) (Q := Q) (Pn := Pn) hR0 hL0 hρ h1 h2
    exact ⟨g1, g2, by rw [Nat.succ_mul]; omega⟩

/-- The input of `settle`: its parameters, the fuel, the ears and the proposal. -/
abbrev encSetIn : ((((MGraph × ℕ) × List ℕ) × List ℕ) × ℕ × List ERec × List ℕ) ↪ List Bool :=
  encPair encSetPar (encPair encUnary encLE)

theorem erec_le {e : ERec} : ∀ z ∈ e.nodes, z ≤ (encERec e).length := by
  intro z hz
  have := le_of_mem_unaryList hz
  simp only [encERec_apply, length_encPair]
  omega

theorem setIn_le (x : (((MGraph × ℕ) × List ℕ) × List ℕ) × ℕ × List ERec × List ℕ) :
    (encMGraph x.1.1.1.1).length ≤ (encSetIn x).length ∧ x.1.1.1.2 ≤ (encSetIn x).length ∧
      (encUnaryList x.1.1.2).length ≤ (encSetIn x).length ∧ x.2.1 ≤ (encSetIn x).length ∧
      (encList encERec x.2.2.1).length ≤ (encSetIn x).length ∧
      (encUnaryList x.2.2.2).length ≤ (encSetIn x).length := by
  simp only [encSetIn, encSetPar, encLE, length_encPair, length_encUnary]
  omega

/-- **Settling** with the cleaned oracle runs in polynomial time. -/
theorem settle_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun x : (((MGraph × ℕ) × List ℕ) × List ℕ) × ℕ × List ERec × List ℕ ↦
      settle (safeP P) x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2.1 x.2.2.1 x.2.2.2) encSetIn encLE := by
  simp only [settle_eq_iterate]
  refine iterate_bounded
    (par := fun x : (((MGraph × ℕ) × List ℕ) × List ℕ) × ℕ × List ERec × List ℕ ↦ x.1)
    (count := fun x ↦ x.2.1) (init := fun x ↦ (x.2.2.1, x.2.2.2))
    (step := fun q st ↦ setStep (safeP P) q.1.1.1 q.1.1.2 q.1.2 q.2 st) (by polytime)
    (by polytime) (by polytime) (setStep_polytime (safeP_polytime hP))
    (fun x i s ↦ s = (setStep (safeP P) x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2)^[i] (x.2.2.1, x.2.2.2))
    (fun _ ↦ rfl) (fun x i s _ hs ↦ by rw [hs, Function.iterate_succ_apply']) 100 3 ?_
  intro x i s hi hs
  subst hs
  set N := (encSetIn x).length
  obtain ⟨hQN, hρN, hRN, hfN, hLN, hEN⟩ := setIn_le x
  have hR0 : Bd (2 * N + 1) x.1.1.2 := fun z hz ↦ by have := le_of_mem_unaryList hz; omega
  have hL0 : ∀ e ∈ x.2.2.1, Bd (2 * N + 1) e.nodes := fun e he z hz ↦ by
    have := erec_le z hz
    have := length_le_encList_of_mem encERec he
    omega
  have hE0 : Bd (2 * N + 1) x.2.2.2 := fun z hz ↦ by have := le_of_mem_unaryList hz; omega
  obtain ⟨h1, h2, h3⟩ := setStep_iter_bound (P := P) (Q := x.1.1.1.1) (ρ := x.1.1.1.2)
    (Pn := x.1.2) hR0 hL0 (by omega) hE0 i
  set s := (setStep (safeP P) x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2)^[i] (x.2.2.1, x.2.2.2)
  have hs1 : (encList encERec s.1).length ≤ N :=
    (Net.length_encList_le_of_sublist _ h1.sublist).trans hLN
  have hE0l : x.2.2.2.length ≤ N := (length_le_length_encList encUnary _).trans hEN
  have hL : s.2.length ≤ N + N * (2 * (2 * N + 1) + 4) := by
    have : i * (2 * (2 * N + 1) + 4) ≤ N * (2 * (2 * N + 1) + 4) :=
      Nat.mul_le_mul_right _ (hi.trans hfN)
    omega
  have hs2 : (encUnaryList s.2).length ≤ (N + N * (2 * (2 * N + 1) + 4)) * (2 * (2 * N + 1) + 1) :=
    length_encList_unary_le s.2 h2 hL
  rw [length_encPair]
  nlinarith [Nat.zero_le N]

@[fun_prop] theorem settle' {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) {Q : α → MGraph} {ρ f : α → ℕ}
    {R0 Pn E : α → List ℕ} {L : α → List ERec}
    (hQ : ComputableInPolyTime Q input encMGraph) (hρ : ComputableInPolyTime ρ input encUnary)
    (hR0 : ComputableInPolyTime R0 input encUnaryList)
    (hPn : ComputableInPolyTime Pn input encUnaryList) (hf : ComputableInPolyTime f input encUnary)
    (hL : ComputableInPolyTime L input (encList encERec))
    (hE : ComputableInPolyTime E input encUnaryList) :
    ComputableInPolyTime (fun a ↦ settle (safeP P) (Q a) (ρ a) (R0 a) (Pn a) (f a) (L a) (E a))
      input encLE :=
  (settle_polytime hP).comp (g := fun a ↦ ((((Q a, ρ a), R0 a), Pn a), f a, L a, E a))
    ((((hQ.prod hρ).prod hR0).prod hPn).prod (hf.prod (hL.prod hE)))

/-! ### The second stage loop -/

/-- The pair data. -/
abbrev encPd : List (ℕ × List (ℕ × ℕ)) ↪ List Bool := encList encPv

@[fun_prop] theorem pnodes' {f : α → List (ℕ × List (ℕ × ℕ))}
    (hf : ComputableInPolyTime f input encPd) :
    ComputableInPolyTime (fun a ↦ pnodes (f a)) input encUnaryList := by
  unfold pnodes
  polytime

/-- Append the settled proposal `LE` as an ear with mark `2 w`. -/
def appendEar (Pn : List ℕ) (w : ℕ) (LE : List ERec × List ℕ) : List ERec :=
  LE.1 ++ [⟨LE.2, clsOf Pn (Ears.inner LE.2), 2 * w⟩]

@[fun_prop] theorem appendEar' {f : α → List ℕ} {g : α → ℕ} {h : α → List ERec × List ℕ}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encLE) :
    ComputableInPolyTime (fun a ↦ appendEar (f a) (g a) (h a)) input (encList encERec) := by
  unfold appendEar
  have := clsOf' hf (inner' (input := input) (f := fun a ↦ (h a).2) (by polytime))
  polytime

/-- One round of the second stage. -/
def s2Step (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph) (ρ : ℕ)
    (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ))) (L : List ERec) : List ERec :=
  (Pd.find? (fun d ↦ 2 * d.1 ∉ reachedOf R0 L)).elim L fun d ↦
    (turnEar P Q ρ (reachedOf R0 L) d.1 d.2).elim L fun E ↦
      appendEar (pnodes Pd) d.1 (settle P Q ρ R0 (pnodes Pd) (L.length + 1) L E)

theorem stage2Loop_eq_iterate (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (Q : MGraph) (ρ : ℕ) (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ))) :
    ∀ f L, stage2Loop P Q ρ R0 Pd f L = (s2Step P Q ρ R0 Pd)^[f] L
  | 0, _ => rfl
  | f + 1, L => by
    rw [Function.iterate_succ_apply]
    unfold stage2Loop
    cases hd : Pd.find? (fun d ↦ 2 * d.1 ∉ reachedOf R0 L) with
    | none =>
      have hs : s2Step P Q ρ R0 Pd L = L := by unfold s2Step; rw [hd]; rfl
      rw [hs, Function.iterate_fixed hs]
    | some d =>
      cases hE : turnEar P Q ρ (reachedOf R0 L) d.1 d.2 with
      | none =>
        have hs : s2Step P Q ρ R0 Pd L = L := by
          unfold s2Step; rw [hd]; simp only [Option.elim_some, hE, Option.elim_none]
        rw [hs, Function.iterate_fixed hs]
        simp only [hE]
      | some E =>
        have hs : s2Step P Q ρ R0 Pd L =
            appendEar (pnodes Pd) d.1 (settle P Q ρ R0 (pnodes Pd) (L.length + 1) L E) := by
          unfold s2Step; rw [hd]; simp only [Option.elim_some, hE]
        rw [hs, ← stage2Loop_eq_iterate P Q ρ R0 Pd f]
        simp only [hE, appendEar]

/-- The parameters of the second stage: the quotient, the parent, the first reached list and the
pair data. -/
abbrev encS2Par : ((MGraph × ℕ) × List ℕ) × List (ℕ × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair (encPair encMGraph encUnary) encUnaryList) encPd

theorem s2Step_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun p : (((MGraph × ℕ) × List ℕ) × List (ℕ × List (ℕ × ℕ))) ×
      List ERec ↦ s2Step (safeP P) p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair encS2Par (encList encERec)) (encList encERec) := by
  unfold s2Step
  have hfd : ComputableInPolyTime (fun p : (((MGraph × ℕ) × List ℕ) × List (ℕ × List (ℕ × ℕ))) ×
      List ERec ↦ p.1.2.find? (fun d ↦ 2 * d.1 ∉ reachedOf p.1.1.2 p.2))
      (encPair encS2Par (encList encERec)) (encOption encPv) := by
    refine findWithInput (by polytime) ?_
    have := reachedOf' (input := encPair (encPair encS2Par (encList encERec)) encPv)
      (f := fun q ↦ q.1.1.1.2) (g := fun q ↦ q.1.2) (by polytime) (by polytime)
    polytime
  have hb : ComputableInPolyTime (fun q : ((((MGraph × ℕ) × List ℕ) ×
      List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ)) ↦
        (turnEar (safeP P) q.1.1.1.1.1 q.1.1.1.1.2 (reachedOf q.1.1.1.2 q.1.2) q.2.1 q.2.2).elim
          q.1.2 fun E ↦ appendEar (pnodes q.1.1.2) q.2.1
            (settle (safeP P) q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 (pnodes q.1.1.2)
              (q.1.2.length + 1) q.1.2 E))
      (encPair (encPair encS2Par (encList encERec)) encPv) (encList encERec) := by
    have ht := turnEar' (safeP_polytime hP)
      (input := encPair (encPair encS2Par (encList encERec)) encPv)
      (f := fun q ↦ q.1.1.1.1.1) (g := fun q ↦ q.1.1.1.1.2) (h := fun q ↦ reachedOf q.1.1.1.2 q.1.2)
      (k := fun q ↦ q.2.1) (m := fun q ↦ q.2.2) (by polytime) (by polytime)
      (reachedOf' (by polytime) (by polytime)) (by polytime) (by polytime)
    have hL : ComputableInPolyTime (fun q : ((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ)) ↦ q.1.2)
        (encPair (encPair encS2Par (encList encERec)) encPv) (encList encERec) :=
      (snd _ _).comp (fst _ _)
    have hPd : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦ q.1.1.1.2)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList) encPd := by
      polytime
    have hQ : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦ q.1.1.1.1.1.1)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList) encMGraph := by
      polytime
    have hρ : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦ q.1.1.1.1.1.2)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList) encUnary := by
      polytime
    have hR0 : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦ q.1.1.1.1.2)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList)
        encUnaryList := by
      polytime
    have hLL : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦ q.1.1.2)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList)
        (encList encERec) := by
      polytime
    have hf : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦
          q.1.1.2.length + 1)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList) encUnary := by
      polytime
    have hw : ComputableInPolyTime (fun q : (((((MGraph × ℕ) × List ℕ) ×
        List (ℕ × List (ℕ × ℕ))) × List ERec) × (ℕ × List (ℕ × ℕ))) × List ℕ ↦ q.1.2.1)
        (encPair (encPair (encPair encS2Par (encList encERec)) encPv) encUnaryList) encUnary := by
      polytime
    exact optionElim' (body := fun q E ↦ appendEar (pnodes q.1.1.2) q.2.1
      (settle (safeP P) q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 (pnodes q.1.1.2)
        (q.1.2.length + 1) q.1.2 E)) ht hL
      (appendEar' (pnodes' hPd) hw
        (settle' hP hQ hρ hR0 (pnodes' hPd) hf hLL (snd _ _)))
  exact optionElim' hfd (snd _ _) hb

@[fun_prop] theorem s2Step' {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) {Q : α → MGraph} {ρ : α → ℕ}
    {R0 : α → List ℕ} {Pd : α → List (ℕ × List (ℕ × ℕ))} {L : α → List ERec}
    (hQ : ComputableInPolyTime Q input encMGraph) (hρ : ComputableInPolyTime ρ input encUnary)
    (hR0 : ComputableInPolyTime R0 input encUnaryList) (hPd : ComputableInPolyTime Pd input encPd)
    (hL : ComputableInPolyTime L input (encList encERec)) :
    ComputableInPolyTime (fun a ↦ s2Step (safeP P) (Q a) (ρ a) (R0 a) (Pd a) (L a)) input
      (encList encERec) :=
  (s2Step_polytime hP).comp (g := fun a ↦ ((((Q a, ρ a), R0 a), Pd a), L a))
    ((((hQ.prod hρ).prod hR0).prod hPd).prod hL)

/-- An ear record within bounds: nodes at most `M`, at most `B` of them, class at most `3`,
mark at most `M`. -/
def ERecB (M B : ℕ) (e : ERec) : Prop := Bd M e.nodes ∧ e.nodes.length ≤ B ∧ e.cls ≤ 3 ∧ e.mark ≤ M

theorem ERecB.mono {M B B' : ℕ} {e : ERec} (h : ERecB M B e) (hB : B ≤ B') : ERecB M B' e :=
  ⟨h.1, h.2.1.trans hB, h.2.2⟩

/-- **A round of the second stage** with the cleaned oracle appends at most one ear, of at most
`2 M + 7 + (|L| + 1)(2 M + 4)` nodes. -/
theorem s2Step_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M ρ B : ℕ} {R0 : List ℕ} {Pd : List (ℕ × List (ℕ × ℕ))} (hQ : Bd M (nodesQ Q))
    (hρ : 2 * ρ ≤ M) (hR0 : Bd M R0) (hPd : ∀ d ∈ Pd, 2 * d.1 ≤ M ∧ ∀ p ∈ d.2, p.1 ≤ M ∧ p.2 ≤ M)
    {L : List ERec} (hL : ∀ e ∈ L, ERecB M B e)
    (hB : 2 * M + 7 + (L.length + 1) * (2 * M + 4) ≤ B) :
    (s2Step (safeP P) Q ρ R0 Pd L).length ≤ L.length + 1 ∧
      ∀ e ∈ s2Step (safeP P) Q ρ R0 Pd L, ERecB M B e := by
  unfold s2Step
  cases hd : Pd.find? (fun d ↦ 2 * d.1 ∉ reachedOf R0 L) with
  | none => exact ⟨by simp, hL⟩
  | some d =>
    obtain ⟨hd1, hd2⟩ := hPd d (List.mem_of_find?_eq_some hd)
    simp only [Option.elim_some]
    cases hE : turnEar (safeP P) Q ρ (reachedOf R0 L) d.1 d.2 with
    | none => exact ⟨by simp, hL⟩
    | some E =>
      simp only [Option.elim_some]
      obtain ⟨bE, lE⟩ := turnEar_bound hE hQ hd1 hd2 hρ
      rw [settle_eq_iterate]
      obtain ⟨h1, h2, h3⟩ := setStep_iter_bound (P := P) (Q := Q) (ρ := ρ) (Pn := pnodes Pd)
        hR0 (fun e he ↦ (hL e he).1) hρ bE (L.length + 1)
      unfold appendEar
      refine ⟨?_, fun e he ↦ ?_⟩
      · simp only [List.length_append, List.length_singleton]
        have := h1.length_le
        omega
      · rcases List.mem_append.1 he with he | he
        · exact hL e (h1.subset he)
        · rcases List.mem_singleton.1 he with rfl
          refine ⟨h2, ?_, clsOf_le_three _ _, hd1⟩
          dsimp only
          omega

theorem erec_length (e : ERec) : (encERec e).length =
    2 * (encUnaryList e.nodes).length + 1 + 2 * e.cls + 1 + e.mark := by
  simp only [encERec_apply, length_encPair, length_encUnary]
  omega

theorem s2Par_le (x : ((MGraph × ℕ) × List ℕ) × List (ℕ × List (ℕ × ℕ))) :
    (encMGraph x.1.1.1).length ≤ (encS2Par x).length ∧ x.1.1.2 ≤ (encS2Par x).length ∧
      (encUnaryList x.1.2).length ≤ (encS2Par x).length ∧
      (encPd x.2).length ≤ (encS2Par x).length := by
  simp only [encS2Par, length_encPair, length_encUnary]
  omega

theorem pv_le {d : ℕ × List (ℕ × ℕ)} : d.1 ≤ (encPv d).length ∧
    ∀ p ∈ d.2, p.1 ≤ (encPv d).length ∧ p.2 ≤ (encPv d).length := by
  simp only [encPv, length_encPair, length_encUnary]
  refine ⟨by omega, fun p hp ↦ ?_⟩
  have := length_le_encList_of_mem encDart hp
  rw [length_encDart] at this
  omega

/-- **The second stage** with the cleaned oracle runs in polynomial time. -/
theorem stage2_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun x : ((MGraph × ℕ) × List ℕ) × List (ℕ × List (ℕ × ℕ)) ↦
      stage2 (safeP P) x.1.1.1 x.1.1.2 x.1.2 x.2) encS2Par (encList encERec) := by
  unfold stage2
  simp only [stage2Loop_eq_iterate]
  refine iterate_bounded (par := fun x : ((MGraph × ℕ) × List ℕ) × List (ℕ × List (ℕ × ℕ)) ↦ x)
    (count := fun x ↦ (x.2.length + 1) ^ 3 + 1) (init := fun _ ↦ [])
    (step := fun q L ↦ s2Step (safeP P) q.1.1.1 q.1.1.2 q.1.2 q.2 L) id' (by polytime)
    (const []) (s2Step_polytime hP)
    (fun x i L ↦ L.length ≤ i ∧ ∀ e ∈ L, ERecB (2 * (encS2Par x).length + 1)
      (2 * (2 * (encS2Par x).length + 1) + 7 + i * (2 * (2 * (encS2Par x).length + 1) + 4)) e)
    (fun x ↦ ⟨by simp, by simp⟩) ?_ 1000 8 ?_
  · intro x i L _ ⟨hl, he⟩
    set N := (encS2Par x).length
    obtain ⟨hQN, hρN, hRN, hPdN⟩ := s2Par_le x
    have hQ : Bd (2 * N + 1) (nodesQ x.1.1.1) := fun y hy ↦ (nodesQ_bd _ y hy).trans (by omega)
    have hR0 : Bd (2 * N + 1) x.1.2 := fun z hz ↦ by have := le_of_mem_unaryList hz; omega
    have hPd : ∀ d ∈ x.2, 2 * d.1 ≤ 2 * N + 1 ∧
        ∀ p ∈ d.2, p.1 ≤ 2 * N + 1 ∧ p.2 ≤ 2 * N + 1 := by
      intro d hd
      have h1 := (length_le_encList_of_mem encPv hd).trans hPdN
      obtain ⟨g1, g2⟩ := pv_le (d := d)
      exact ⟨by omega, fun p hp ↦ ⟨by have := (g2 p hp).1; omega, by have := (g2 p hp).2; omega⟩⟩
    obtain ⟨g1, g2⟩ := s2Step_bound (P := P) (Q := x.1.1.1) (ρ := x.1.1.2)
      (B := 2 * (2 * N + 1) + 7 + (i + 1) * (2 * (2 * N + 1) + 4)) hQ (by omega) hR0 hPd
      (L := L) (fun e h ↦ (he e h).mono (by nlinarith))
      (by nlinarith)
    exact ⟨by omega, g2⟩
  · intro x i L hi ⟨hl, he⟩
    set N := (encS2Par x).length
    obtain ⟨hQN, hρN, hRN, hPdN⟩ := s2Par_le x
    set K := N + 1 with hK
    have hK1 : 1 ≤ K := by omega
    have hPdl : x.2.length + 1 ≤ K := by
      have : x.2.length ≤ (encPd x.2).length := length_le_length_encList encPv x.2
      omega
    have hK3 : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK1
    have hi' : i ≤ 2 * K ^ 3 := by
      have : (x.2.length + 1) ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hPdl 3
      omega
    have hK4 : K ^ 4 = K ^ 3 * K := pow_succ K 3
    have hK5 : K ^ 5 = K ^ 4 * K := pow_succ K 4
    have hK8 : K ^ 8 = K ^ 3 * K ^ 5 := by rw [← pow_add]
    have hKK4 : K ≤ K ^ 4 := by
      calc K = K ^ 1 := (pow_one K).symm
        _ ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by norm_num)
    have hKK5 : 1 ≤ K ^ 5 := Nat.one_le_pow _ _ hK1
    have hB : 2 * (2 * N + 1) + 7 + i * (2 * (2 * N + 1) + 4) ≤ 21 * K ^ 4 := by
      have h1 : i * (2 * (2 * N + 1) + 4) ≤ 2 * K ^ 3 * (6 * K) :=
        Nat.mul_le_mul hi' (by omega)
      have h2 : 2 * K ^ 3 * (6 * K) = 12 * K ^ 4 := by rw [hK4]; ring
      omega
    have hnodes : ∀ e ∈ L, (encUnaryList e.nodes).length ≤ 84 * K ^ 5 := by
      intro e heL
      obtain ⟨b1, b2, -⟩ := he e heL
      have h1 := length_encList_unary_le e.nodes b1 (b2.trans hB)
      have h2 : 21 * K ^ 4 * (2 * (2 * N + 1) + 1) ≤ 21 * K ^ 4 * (4 * K) :=
        Nat.mul_le_mul_left _ (by omega)
      have h3 : 21 * K ^ 4 * (4 * K) = 84 * K ^ 5 := by rw [hK5]; ring
      exact h1.trans (h2.trans h3.le)
    have hrec : ∀ e ∈ L, (encERec e).length ≤ 178 * K ^ 5 := by
      intro e heL
      rw [erec_length]
      have h1 := hnodes e heL
      obtain ⟨-, -, c3, c4⟩ := he e heL
      have : K ≤ K ^ 5 := by
        calc K = K ^ 1 := (pow_one K).symm
          _ ≤ K ^ 5 := Nat.pow_le_pow_right hK1 (by norm_num)
      omega
    have h1 := length_encList_le' encERec L hrec (hl.trans hi')
    have h2 : 2 * K ^ 3 * (2 * (178 * K ^ 5) + 1) ≤ 1000 * K ^ 8 := by
      rw [hK8]
      nlinarith
    exact h1.trans h2

@[fun_prop] theorem stage2' {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) {Q : α → MGraph} {ρ : α → ℕ}
    {R0 : α → List ℕ} {Pd : α → List (ℕ × List (ℕ × ℕ))}
    (hQ : ComputableInPolyTime Q input encMGraph) (hρ : ComputableInPolyTime ρ input encUnary)
    (hR0 : ComputableInPolyTime R0 input encUnaryList) (hPd : ComputableInPolyTime Pd input encPd) :
    ComputableInPolyTime (fun a ↦ stage2 (safeP P) (Q a) (ρ a) (R0 a) (Pd a)) input
      (encList encERec) :=
  (stage2_polytime hP).comp (g := fun a ↦ (((Q a, ρ a), R0 a), Pd a))
    (((hQ.prod hρ).prod hR0).prod hPd)

end GraphicTSP.Block.RPT
