module

public import GraphicTSP.Six.Alg.Basic
public import GraphicTSP.Six.Prize.Greedy

/-!
# Polynomial time of the six-cycle algorithm: the two greedy searches

Turing-machine polynomial-time certificates for the two greedy searches of
`Six/Prize/Defs.lean` and the walks built from them, for fixed parameters `prm : SixParams`.

* **Loops.** `loop find upd f s` is the `f`-th iterate of `loopStep find upd` (`loop_eq_iterate`),
  which updates the state with the value found, or keeps it when nothing is found. Both greedy
  searches run `N + 1` rounds (`N` the number of cycles), so they are certified with
  `PolyTime.iterate_bounded`, given an invariant that bounds the encoded states.
* **First greedy** (`greedyPaths`, the path search): the test `pathOK`, the search `findPath` over
  the lists of at most `L + 1` alive indices (cslib-frontier's `ComputableInPolyTime.listsUpTo`,
  polynomial for a fixed length bound), the update `pathUpd`. Invariant `PathsBound`: alive indices
  below `N`, at most `N` of them, at most `i` selected paths after `i` rounds, each of at most
  `L + 1` indices below `N`; encoded states of length at most `(4L + 10)(M + 1)²` for inputs of
  length `M` (`length_encPS_le`). Then `manyWalks`.
* **Second greedy** (`greedyRepl`, the replacement search): `chi`, `newCount`, the candidates
  `candidates` (nested `listsUpTo`, of polynomial size for fixed `K`), the test `candOK`, the update
  `replUpd`. Invariant `ReplBound`: at most `iK` covered indices below `N`, at most `i` accepted
  candidates, each of at most `K` indices below `N` and `K` walks of at most `6K` vertices of the
  family; encoded states of length at most `54 (K + 1)² (M + 1)²` (`length_encRS_le`). Then
  `fewWalks`.
-/

@[expose] public section

namespace GraphicTSP.SixPrize

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Matching

variable {α : Type} {input : α ↪ List Bool}

/-! ### Loops with fuel as iterations -/

/-- One round of `loop`: the update with the value found, or the state itself. -/
def loopStep {σ β : Type} (find : σ → Option β) (upd : σ → β → σ) (s : σ) : σ :=
  (find s).elim s (upd s)

/-- A loop with fuel `f` is the `f`-th iterate of its round. -/
theorem loop_eq_iterate {σ β : Type} (find : σ → Option β) (upd : σ → β → σ) :
    ∀ (f : ℕ) (s : σ), loop find upd f s = (loopStep find upd)^[f] s
  | 0, _ => rfl
  | f + 1, s => by
    rw [Function.iterate_succ_apply]
    cases h : find s with
    | none =>
      have hs : loopStep find upd s = s := by simp [loopStep, h]
      rw [hs, Function.iterate_fixed hs]
      simp [loop, h]
    | some a =>
      have hs : loopStep find upd s = upd s a := by simp [loopStep, h]
      rw [hs, ← loop_eq_iterate find upd f (upd s a)]
      simp [loop, h]

/-- The number of cycles is at most the length of the encoded input. -/
theorem length_cyc_le (x : MGraph × List (List ℕ)) : x.2.length ≤ (encGC x).length :=
  (length_le_length_encList _ _).trans (length_le_encPair_right _ _ _)

/-! ### The first greedy -/

/-- The state of the first greedy: the alive indices and the selected paths. -/
abbrev encPS : List ℕ × List (List ℕ) ↪ List Bool := encPair (encList encUnary) encCyc

theorem pathOK_polytime (prm : SixParams) :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × List ℕ ↦ pathOK p.1.1 p.1.2 prm p.2)
      (encPair encGC (encList encUnary)) encBool := by
  unfold pathOK
  simp only [← nodupB_eq]
  polytime

@[fun_prop]
theorem pathOK' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)} {p : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hp : ComputableInPolyTime p input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pathOK (G a) (c a) prm (p a)) input encBool :=
  (pathOK_polytime prm).comp (g := fun a ↦ ((G a, c a), p a)) ((hG.prod hc).prod hp)

theorem findPath_polytime (prm : SixParams) :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × List ℕ ↦
      findPath p.1.1 p.1.2 prm p.2) (encPair encGC (encList encUnary))
      (encOption (encList encUnary)) := by
  unfold findPath
  exact findWithInput (ComputableInPolyTime.listsUpTo (snd _ _) _) (by fun_prop)

@[fun_prop]
theorem findPath' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)} {p : α → List ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc)
    (hp : ComputableInPolyTime p input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ findPath (G a) (c a) prm (p a)) input
      (encOption (encList encUnary)) :=
  (findPath_polytime prm).comp (g := fun a ↦ ((G a, c a), p a)) ((hG.prod hc).prod hp)

theorem pathUpd_eq_memN (st : List ℕ × List (List ℕ)) (p : List ℕ) :
    pathUpd st p = (st.1.filter fun i ↦ !memN p i, st.2 ++ [p]) := rfl

theorem pathUpd_polytime :
    ComputableInPolyTime (fun q : (List ℕ × List (List ℕ)) × List ℕ ↦ pathUpd q.1 q.2)
      (encPair encPS (encList encUnary)) encPS := by
  simp only [pathUpd_eq_memN]
  polytime

@[fun_prop]
theorem pathUpd' {st : α → List ℕ × List (List ℕ)} {p : α → List ℕ}
    (hst : ComputableInPolyTime st input encPS)
    (hp : ComputableInPolyTime p input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ pathUpd (st a) (p a)) input encPS :=
  pathUpd_polytime.comp (g := fun a ↦ (st a, p a)) (hst.prod hp)

/-- One round of the first greedy, with the graph and the family as parameter. -/
def pathStep (prm : SixParams) (x : MGraph × List (List ℕ)) :
    List ℕ × List (List ℕ) → List ℕ × List (List ℕ) :=
  loopStep (fun st ↦ findPath x.1 x.2 prm st.1) pathUpd

theorem pathStep_eq (prm : SixParams) (x : MGraph × List (List ℕ))
    (s : List ℕ × List (List ℕ)) :
    pathStep prm x s = (findPath x.1 x.2 prm s.1).elim s (pathUpd s) := rfl

theorem greedyPaths_eq_iterate (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams) :
    greedyPaths G cyc prm =
      (pathStep prm (G, cyc))^[cyc.length + 1] (List.range cyc.length, []) :=
  loop_eq_iterate _ _ _ _

theorem pathStep_polytime (prm : SixParams) :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) × (List ℕ × List (List ℕ)) ↦
      pathStep prm p.1 p.2) (encPair encGC encPS) encPS := by
  unfold pathStep loopStep
  exact optionElimWithInput (by fun_prop) (snd _ _) (by fun_prop)

/-- The invariant of the first greedy after `i` rounds, for `N` cycles. -/
def PathsBound (prm : SixParams) (N i : ℕ) (s : List ℕ × List (List ℕ)) : Prop :=
  (∀ j ∈ s.1, j < N) ∧ s.1.length ≤ N ∧ s.2.length ≤ i ∧
    ∀ p ∈ s.2, p.length ≤ prm.L + 1 ∧ ∀ j ∈ p, j < N

theorem pathsBound_init (prm : SixParams) (N : ℕ) : PathsBound prm N 0 (List.range N, []) :=
  ⟨fun _ hj ↦ List.mem_range.1 hj, by simp, by simp, by simp⟩

theorem pathsBound_step (prm : SixParams) (x : MGraph × List (List ℕ)) {i : ℕ}
    {s : List ℕ × List (List ℕ)} (h : PathsBound prm x.2.length i s) :
    PathsBound prm x.2.length (i + 1) (pathStep prm x s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [pathStep_eq]
  rcases hf : findPath x.1 x.2 prm s.1 with _ | p
  · exact ⟨h1, h2, by simp only [Option.elim_none]; omega, h4⟩
  · have hp := List.mem_listsUpTo.1 (List.mem_of_find?_eq_some hf)
    simp only [Option.elim_some, pathUpd]
    refine ⟨fun j hj ↦ h1 j (List.mem_of_mem_filter hj),
      (List.length_filter_le _ _).trans h2, by simp; omega, fun q hq ↦ ?_⟩
    rcases List.mem_append.1 hq with hq | hq
    · exact h4 q hq
    · rw [List.mem_singleton.1 hq]
      exact ⟨hp.1, fun j hj ↦ h1 j (hp.2 j hj)⟩

/-- The states of the first greedy have encodings of quadratic length. -/
theorem length_encPS_le (prm : SixParams) {N i M : ℕ} {s : List ℕ × List (List ℕ)}
    (hN : N ≤ M) (hi : i ≤ M + 1) (h : PathsBound prm N i s) :
    (encPS s).length ≤ (4 * prm.L + 10) * (M + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 : (encList encUnary s.1).length ≤ M * (2 * M + 1) :=
    length_encList_unary_le s.1 (fun j hj ↦ by have := h1 j hj; omega) (h2.trans hN)
  have e2 : (encCyc s.2).length ≤ (M + 1) * (2 * ((prm.L + 1) * (2 * M + 1)) + 1) :=
    length_encList_le' (encList encUnary) s.2 (fun p hp ↦ length_encList_unary_le p
      (fun j hj ↦ by have := (h4 p hp).2 j hj; omega) (h4 p hp).1) (h3.trans hi)
  rw [length_encPair]
  calc 2 * (encList encUnary s.1).length + 1 + (encCyc s.2).length
      ≤ 2 * (M * (2 * M + 1)) + 1 + (M + 1) * (2 * ((prm.L + 1) * (2 * M + 1)) + 1) := by
        omega
    _ ≤ (4 * prm.L + 10) * (M + 1) ^ 2 := by
        ring_nf
        nlinarith [Nat.zero_le (prm.L * M), Nat.zero_le (M * M)]

/-- **The first greedy runs in polynomial time** (for fixed parameters). -/
theorem greedyPaths_polytime (prm : SixParams) :
    ComputableInPolyTime (fun x : MGraph × List (List ℕ) ↦ greedyPaths x.1 x.2 prm) encGC
      encPS := by
  simp only [greedyPaths_eq_iterate]
  refine iterate_bounded (par := fun x ↦ x) (count := fun x ↦ x.2.length + 1)
    (init := fun x ↦ (List.range x.2.length, [])) (step := pathStep prm) id' (by fun_prop)
    (by fun_prop) (pathStep_polytime prm) (fun x i s ↦ PathsBound prm x.2.length i s)
    (fun _ ↦ pathsBound_init prm _) (fun x _ _ _ h ↦ pathsBound_step prm x h)
    (4 * prm.L + 10) 2 (fun x i s hi h ↦ length_encPS_le prm (length_cyc_le x) ?_ h)
  have := length_cyc_le x
  omega

@[fun_prop]
theorem greedyPaths' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ greedyPaths (G a) (c a) prm) input encPS :=
  (greedyPaths_polytime prm).comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

/-- **The walks of the first candidate** are computed in polynomial time. -/
theorem manyWalks_polytime (prm : SixParams) :
    ComputableInPolyTime (fun x : MGraph × List (List ℕ) ↦ manyWalks x.1 x.2 prm) encGC
      encCyc := by
  unfold manyWalks
  fun_prop

@[fun_prop]
theorem manyWalks' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ manyWalks (G a) (c a) prm) input encCyc :=
  (manyWalks_polytime prm).comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

/-! ### The second greedy -/

/-- Candidate replacements `(S, ws)`. -/
abbrev encCand : List ℕ × List (List ℕ) ↪ List Bool := encPair (encList encUnary) encCyc

/-- The state of the second greedy: the covered indices and the accepted candidates. -/
abbrev encRS : List ℕ × List (List ℕ × List (List ℕ)) ↪ List Bool :=
  encPair (encList encUnary) (encList encCand)

theorem chi_polytime : ComputableInPolyTime chi encCyc encUnary := by
  unfold chi
  polytime

@[fun_prop]
theorem chi' {ws : α → List (List ℕ)} (hws : ComputableInPolyTime ws input encCyc) :
    ComputableInPolyTime (fun a ↦ chi (ws a)) input encUnary :=
  chi_polytime.comp hws

theorem newCount_eq_memN (cov S : List ℕ) :
    newCount cov S = (S.filter fun i ↦ !memN cov i).length := rfl

theorem newCount_polytime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ newCount p.1 p.2)
    (encPair (encList encUnary) (encList encUnary)) encUnary := by
  simp only [newCount_eq_memN]
  polytime

@[fun_prop]
theorem newCount' {cov S : α → List ℕ} (hcov : ComputableInPolyTime cov input (encList encUnary))
    (hS : ComputableInPolyTime S input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ newCount (cov a) (S a)) input encUnary :=
  newCount_polytime.comp (g := fun a ↦ (cov a, S a)) (hcov.prod hS)

/-- **The candidates** are listed in polynomial time (for fixed `K`). -/
theorem candidates_polytime (prm : SixParams) :
    ComputableInPolyTime (fun cyc ↦ candidates cyc prm) encCyc (encList encCand) := by
  unfold candidates
  refine flatMapWithInput (ComputableInPolyTime.listsUpTo (by fun_prop) _) ?_
  refine mapWithInput (ComputableInPolyTime.listsUpTo
    (ComputableInPolyTime.listsUpTo (by fun_prop) _) _) ?_
  fun_prop

@[fun_prop]
theorem candidates' (prm : SixParams) {c : α → List (List ℕ)}
    (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ candidates (c a) prm) input (encList encCand) :=
  (candidates_polytime prm).comp hc

/-- `candOK` with the `Nodup` test and the memberships folded. -/
theorem candOK_eq_nodupB (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams) (cov : List ℕ)
    (c : List ℕ × List (List ℕ)) : candOK G cyc prm cov c =
    (!c.1.isEmpty && nodupB c.1 && c.2.all (fun w ↦ !w.isEmpty && chainB G w) &&
      (cycVerts cyc c.1).all (fun v ↦ c.2.any fun w ↦ memN w v) &&
      decide (c.2.length * prm.uDen ≤ prm.uNum * c.1.length) &&
      decide (c.1.length + chi c.2 ≤ 8 * newCount cov c.1)) := by
  simp only [candOK, nodupB_eq, memN]

theorem candOK_polytime (prm : SixParams) :
    ComputableInPolyTime (fun q : ((MGraph × List (List ℕ)) × List ℕ) × (List ℕ × List (List ℕ)) ↦
      candOK q.1.1.1 q.1.1.2 prm q.1.2 q.2) (encPair (encPair encGC (encList encUnary)) encCand)
      encBool := by
  simp only [candOK_eq_nodupB]
  polytime

@[fun_prop]
theorem candOK' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)} {cov : α → List ℕ}
    {d : α → List ℕ × List (List ℕ)} (hG : ComputableInPolyTime G input encMGraph)
    (hc : ComputableInPolyTime c input encCyc)
    (hcov : ComputableInPolyTime cov input (encList encUnary))
    (hd : ComputableInPolyTime d input encCand) :
    ComputableInPolyTime (fun a ↦ candOK (G a) (c a) prm (cov a) (d a)) input encBool :=
  (candOK_polytime prm).comp (g := fun a ↦ (((G a, c a), cov a), d a))
    (((hG.prod hc).prod hcov).prod hd)

theorem replUpd_eq_memN (st : List ℕ × List (List ℕ × List (List ℕ)))
    (c : List ℕ × List (List ℕ)) :
    replUpd st c = (st.1 ++ c.1.filter (fun i ↦ !memN st.1 i), st.2 ++ [c]) := rfl

theorem replUpd_polytime :
    ComputableInPolyTime (fun q : (List ℕ × List (List ℕ × List (List ℕ))) ×
      (List ℕ × List (List ℕ)) ↦ replUpd q.1 q.2) (encPair encRS encCand) encRS := by
  simp only [replUpd_eq_memN]
  polytime

@[fun_prop]
theorem replUpd' {st : α → List ℕ × List (List ℕ × List (List ℕ))}
    {c : α → List ℕ × List (List ℕ)} (hst : ComputableInPolyTime st input encRS)
    (hc : ComputableInPolyTime c input encCand) :
    ComputableInPolyTime (fun a ↦ replUpd (st a) (c a)) input encRS :=
  replUpd_polytime.comp (g := fun a ↦ (st a, c a)) (hst.prod hc)

/-- One round of the second greedy, with the graph and the family as parameter. -/
def replStep (prm : SixParams) (x : MGraph × List (List ℕ)) :
    List ℕ × List (List ℕ × List (List ℕ)) → List ℕ × List (List ℕ × List (List ℕ)) :=
  loopStep (fun st ↦ (candidates x.2 prm).find? (candOK x.1 x.2 prm st.1)) replUpd

theorem replStep_eq (prm : SixParams) (x : MGraph × List (List ℕ))
    (s : List ℕ × List (List ℕ × List (List ℕ))) :
    replStep prm x s = ((candidates x.2 prm).find? (candOK x.1 x.2 prm s.1)).elim s (replUpd s) :=
  rfl

theorem greedyRepl_eq_iterate (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams) :
    greedyRepl G cyc prm = (replStep prm (G, cyc))^[cyc.length + 1] ([], []) :=
  loop_eq_iterate _ _ _ _

theorem replStep_polytime (prm : SixParams) :
    ComputableInPolyTime (fun p : (MGraph × List (List ℕ)) ×
      (List ℕ × List (List ℕ × List (List ℕ))) ↦ replStep prm p.1 p.2) (encPair encGC encRS)
      encRS := by
  unfold replStep loopStep
  exact optionElimWithInput (findWithInput (by fun_prop) (by fun_prop)) (snd _ _) (by fun_prop)

/-- A vertex of the cycles of `S` is at most the length of the encoded family. -/
theorem le_of_mem_cycVerts {cyc : List (List ℕ)} {S : List ℕ} {v : ℕ}
    (hv : v ∈ cycVerts cyc S) : v ≤ (encCyc cyc).length := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hv
  unfold cycAt at hj
  rw [List.getD_eq_getElem?_getD] at hj
  rcases h : cyc[j]? with _ | c
  · simp [h] at hj
  · simp only [h, Option.getD_some] at hj
    exact (le_length_of_mem_encList hj).trans
      (length_le_encList_of_mem _ (List.mem_of_getElem? h))

/-- The invariant of the second greedy after `i` rounds, for `N` cycles with vertices at most
`V`. -/
def ReplBound (prm : SixParams) (N V i : ℕ) (s : List ℕ × List (List ℕ × List (List ℕ))) :
    Prop :=
  (∀ j ∈ s.1, j < N) ∧ s.1.length ≤ i * prm.K ∧ s.2.length ≤ i ∧
    ∀ c ∈ s.2, (c.1.length ≤ prm.K ∧ ∀ j ∈ c.1, j < N) ∧ c.2.length ≤ prm.K ∧
      ∀ w ∈ c.2, w.length ≤ 6 * prm.K ∧ ∀ v ∈ w, v ≤ V

theorem replBound_init (prm : SixParams) (N V : ℕ) : ReplBound prm N V 0 ([], []) :=
  ⟨by simp, by simp, by simp, by simp⟩

theorem replBound_step (prm : SixParams) (x : MGraph × List (List ℕ)) {i : ℕ}
    {s : List ℕ × List (List ℕ × List (List ℕ))}
    (h : ReplBound prm x.2.length (encCyc x.2).length i s) :
    ReplBound prm x.2.length (encCyc x.2).length (i + 1) (replStep prm x s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [replStep_eq]
  rcases hf : (candidates x.2 prm).find? (candOK x.1 x.2 prm s.1) with _ | c
  · refine ⟨h1, ?_, by simp only [Option.elim_none]; omega, h4⟩
    simp only [Option.elim_none]
    nlinarith
  · obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := (mem_candidates _ _).1 (List.mem_of_find?_eq_some hf)
    simp only [Option.elim_some, replUpd]
    refine ⟨fun j hj ↦ ?_, ?_, by simp; omega, fun d hd ↦ ?_⟩
    · rcases List.mem_append.1 hj with hj | hj
      · exact h1 j hj
      · exact hc2 j (List.mem_of_mem_filter hj)
    · simp only [List.length_append]
      have := List.length_filter_le (fun i ↦ !s.1.contains i) c.1
      nlinarith
    · rcases List.mem_append.1 hd with hd | hd
      · exact h4 d hd
      · rw [List.mem_singleton.1 hd]
        exact ⟨⟨hc1, hc2⟩, hc3, fun w hw ↦ ⟨(hc4 w hw).1,
          fun v hv ↦ le_of_mem_cycVerts ((hc4 w hw).2 v hv)⟩⟩

/-- The states of the second greedy have encodings of quadratic length. -/
theorem length_encRS_le (prm : SixParams) {N V i M : ℕ}
    {s : List ℕ × List (List ℕ × List (List ℕ))} (hN : N ≤ M) (hV : V ≤ M) (hi : i ≤ M + 1)
    (h : ReplBound prm N V i s) :
    (encRS s).length ≤ 54 * (prm.K + 1) ^ 2 * (M + 1) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  set K := prm.K
  have e1 : (encList encUnary s.1).length ≤ ((M + 1) * K) * (2 * M + 1) :=
    length_encList_unary_le s.1 (fun j hj ↦ by have := h1 j hj; omega)
      (h2.trans (Nat.mul_le_mul_right _ hi))
  have ec : ∀ c ∈ s.2, (encCand c).length ≤
      2 * (K * (2 * M + 1)) + 1 + K * (2 * ((6 * K) * (2 * M + 1)) + 1) := by
    intro c hc
    obtain ⟨⟨hc1, hc2⟩, hc3, hc4⟩ := h4 c hc
    rw [length_encPair]
    have a1 : (encList encUnary c.1).length ≤ K * (2 * M + 1) :=
      length_encList_unary_le c.1 (fun j hj ↦ by have := hc2 j hj; omega) hc1
    have a2 : (encCyc c.2).length ≤ K * (2 * ((6 * K) * (2 * M + 1)) + 1) :=
      length_encList_le' (encList encUnary) c.2 (fun w hw ↦ length_encList_unary_le w
        (fun v hv ↦ ((hc4 w hw).2 v hv).trans hV) (hc4 w hw).1) hc3
    omega
  have e2 : (encList encCand s.2).length ≤
      (M + 1) * (2 * (2 * (K * (2 * M + 1)) + 1 + K * (2 * ((6 * K) * (2 * M + 1)) + 1)) + 1) :=
    length_encList_le' encCand s.2 ec (h3.trans hi)
  rw [length_encPair]
  calc 2 * (encList encUnary s.1).length + 1 + (encList encCand s.2).length
      ≤ 2 * (((M + 1) * K) * (2 * M + 1)) + 1 +
          (M + 1) * (2 * (2 * (K * (2 * M + 1)) + 1 + K * (2 * ((6 * K) * (2 * M + 1)) + 1)) +
            1) := by omega
    _ ≤ 54 * (K + 1) ^ 2 * (M + 1) ^ 2 := by
        ring_nf
        nlinarith [Nat.zero_le (K * K * M * M), Nat.zero_le (K * K * M), Nat.zero_le (K * M * M),
          Nat.zero_le (K * M), Nat.zero_le (K * K), Nat.zero_le (M * M)]

/-- **The second greedy runs in polynomial time** (for fixed parameters). -/
theorem greedyRepl_polytime (prm : SixParams) :
    ComputableInPolyTime (fun x : MGraph × List (List ℕ) ↦ greedyRepl x.1 x.2 prm) encGC
      encRS := by
  simp only [greedyRepl_eq_iterate]
  refine iterate_bounded (par := fun x ↦ x) (count := fun x ↦ x.2.length + 1)
    (init := fun _ ↦ ([], [])) (step := replStep prm) id' (by fun_prop)
    (const _) (replStep_polytime prm)
    (fun x i s ↦ ReplBound prm x.2.length (encCyc x.2).length i s)
    (fun _ ↦ replBound_init prm _ _) (fun x _ _ _ h ↦ replBound_step prm x h)
    (54 * (prm.K + 1) ^ 2) 2 (fun x i s hi h ↦ length_encRS_le prm (length_cyc_le x)
      (length_le_encPair_right _ _ _) ?_ h)
  have := length_cyc_le x
  omega

@[fun_prop]
theorem greedyRepl' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ greedyRepl (G a) (c a) prm) input encRS :=
  (greedyRepl_polytime prm).comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

theorem fewWalks_eq_memN (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams) :
    fewWalks G cyc prm = (greedyRepl G cyc prm).2.flatMap (·.2) ++
      ((List.range cyc.length).filter fun i ↦ !memN (greedyRepl G cyc prm).1 i).map
        (fun i ↦ closedCyc (cycAt cyc i)) ++ (outside G cyc).map fun v ↦ [v] := rfl

/-- **The walks of the second candidate** are computed in polynomial time. -/
theorem fewWalks_polytime (prm : SixParams) :
    ComputableInPolyTime (fun x : MGraph × List (List ℕ) ↦ fewWalks x.1 x.2 prm) encGC
      encCyc := by
  simp only [fewWalks_eq_memN]
  fun_prop

@[fun_prop]
theorem fewWalks' (prm : SixParams) {G : α → MGraph} {c : α → List (List ℕ)}
    (hG : ComputableInPolyTime G input encMGraph) (hc : ComputableInPolyTime c input encCyc) :
    ComputableInPolyTime (fun a ↦ fewWalks (G a) (c a) prm) input encCyc :=
  (fewWalks_polytime prm).comp (g := fun a ↦ (G a, c a)) (hG.prod hc)

end GraphicTSP.SixPrize
