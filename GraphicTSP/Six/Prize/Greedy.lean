module

public import GraphicTSP.Six.Prize.Ports

/-!
# The two greedy searches: invariants and exhaustion

* `loop_inv`, `loop_exhaust`: a loop with fuel keeps an invariant, and with enough fuel it stops
  only when `find` finds nothing (a potential bounded by `B` that every round increases).
* **First greedy** (`greedyPaths`): the alive indices and the selected paths together are a
  permutation of the cycle indices (`greedyPaths_perm`); every selected path passes `pathOK`
  (`greedyPaths_ok`) and has at most `L + 1` cycles; and no good path is left among the alive
  indices (`findPath_greedyPaths`, Lemma 10.18(a)).
* **Second greedy** (`greedyRepl`): the covered indices are those of the accepted candidates, each
  accepted candidate satisfies the static checks (`CandStatic`), the charges are paid
  (`∑ (|S| + chi ws) ≤ 8 · covered`), and no candidate is allowed at the end (`find_greedyRepl`,
  Lemma 10.18(c): the search runs to exhaustion).
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

/-! ### Loops with fuel -/

section Loop

variable {σ α : Type} {find : σ → Option α} {upd : σ → α → σ}

/-- A loop keeps an invariant. -/
theorem loop_inv (P : σ → Prop) (hP : ∀ s a, P s → find s = some a → P (upd s a)) :
    ∀ f s, P s → P (loop find upd f s) := by
  intro f
  induction f with
  | zero => exact fun s hs ↦ hs
  | succ f ih =>
    intro s hs
    unfold loop
    rcases h : find s with _ | a
    · exact hs
    · exact ih _ (hP s a hs h)

/-- **Exhaustion**: with a potential `μ ≤ B` increased by every round, a loop with more fuel than
`B − μ` ends in a state where `find` finds nothing. -/
theorem loop_exhaust (P : σ → Prop) (μ : σ → ℕ) (B : ℕ)
    (hP : ∀ s a, P s → find s = some a → P (upd s a))
    (hμ : ∀ s a, P s → find s = some a → μ s < μ (upd s a)) (hB : ∀ s, P s → μ s ≤ B) :
    ∀ f s, P s → B < f + μ s → find (loop find upd f s) = none := by
  intro f
  induction f with
  | zero => intro s hs hlt; have := hB s hs; omega
  | succ f ih =>
    intro s hs hlt
    unfold loop
    rcases h : find s with _ | a
    · exact h
    · have h1 := hμ s a hs h
      exact ih _ (hP s a hs h) (by omega)

end Loop

/-! ### The first greedy -/

section Paths

variable (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams)

/-- `pathOK` unfolded. -/
theorem pathOK_iff {p : List ℕ} :
    pathOK G cyc prm p = true ↔ p ≠ [] ∧ p.Nodup ∧
      (p.zip p.tail).all (fun q ↦ adjCyc G cyc q.1 q.2) = true ∧ prm.G₀ ≤ gtCount G cyc p := by
  simp only [pathOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, and_assoc]

/-- The zip test of a chain, by indices. -/
theorem zip_all_getD {R : ℕ → ℕ → Bool} {p : List ℕ}
    (h : (p.zip p.tail).all (fun q ↦ R q.1 q.2) = true) {k : ℕ} (hk : k + 1 < p.length) :
    R (p.getD k 0) (p.getD (k + 1) 0) = true := by
  rw [List.all_eq_true] at h
  have hk' : k < (p.zip p.tail).length := by simp; omega
  have := h _ (List.getElem_mem hk')
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
  simpa [List.getElem_zip] using this

/-- The zip test is the chain condition. -/
theorem zip_all_iff_isChain {R : ℕ → ℕ → Bool} {p : List ℕ} :
    (p.zip p.tail).all (fun q ↦ R q.1 q.2) = true ↔ p.IsChain fun x y ↦ R x y = true := by
  induction p with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
      rw [List.isChain_cons_cons, ih]

/-- The invariant of the first greedy. -/
def PathsInv (st : List ℕ × List (List ℕ)) : Prop :=
  (st.1 ++ st.2.flatten).Perm (List.range cyc.length) ∧
    ∀ p ∈ st.2, pathOK G cyc prm p = true ∧ p.length ≤ prm.L + 1

/-- A found path: its spec. -/
theorem findPath_spec {alive p : List ℕ} (h : findPath G cyc prm alive = some p) :
    pathOK G cyc prm p = true ∧ p.length ≤ prm.L + 1 ∧ ∀ i ∈ p, i ∈ alive := by
  have hm := List.mem_of_find?_eq_some h
  rw [List.mem_listsUpTo] at hm
  exact ⟨List.find?_some h, hm.1, hm.2⟩

theorem pathsInv_step (st : List ℕ × List (List ℕ)) (p : List ℕ) (hs : PathsInv G cyc prm st)
    (h : findPath G cyc prm st.1 = some p) : PathsInv G cyc prm (pathUpd st p) := by
  obtain ⟨hok, hlen, hsub⟩ := findPath_spec G cyc prm h
  obtain ⟨_, hnd, _, _⟩ := (pathOK_iff G cyc prm).1 hok
  obtain ⟨hperm, hall⟩ := hs
  refine ⟨?_, ?_⟩
  · refine List.Perm.trans ?_ hperm
    have hnd1 : st.1.Nodup := (hperm.nodup_iff.2 List.nodup_range).of_append_left
    have h1 : List.Perm st.1
        (st.1.filter (fun i ↦ p.contains i) ++ st.1.filter (fun i ↦ !p.contains i)) :=
      (List.filter_append_perm _ _).symm
    have h2 : List.Perm (st.1.filter (fun i ↦ p.contains i)) p := by
      rw [List.perm_ext_iff_of_nodup (hnd1.filter _) hnd]
      intro a
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub a h, h⟩⟩
    simp only [pathUpd, List.flatten_append, List.flatten_singleton]
    have h3 : List.Perm (st.1.filter (fun i ↦ !p.contains i) ++ (st.2.flatten ++ p))
        ((st.1.filter (fun i ↦ !p.contains i) ++ p) ++ st.2.flatten) := by
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    refine h3.trans (List.Perm.append_right _ ?_)
    exact (List.perm_append_comm.trans (h2.symm.append_right _)).trans h1.symm
  · intro q hq
    simp only [pathUpd, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hall q hq
    · exact ⟨hok, hlen⟩

theorem pathsInv_init : PathsInv G cyc prm (List.range cyc.length, []) := by
  simp [PathsInv]

/-- The invariant of the first greedy holds at the end. -/
theorem pathsInv_greedyPaths : PathsInv G cyc prm (greedyPaths G cyc prm) :=
  loop_inv _ (fun s a hs h ↦ pathsInv_step G cyc prm s a hs h) _ _ (pathsInv_init G cyc prm)

/-- **Exhaustion of the first greedy** (Lemma 10.18(a)): no good path is left among the alive
indices. -/
theorem findPath_greedyPaths : findPath G cyc prm (greedyPaths G cyc prm).1 = none := by
  refine loop_exhaust (PathsInv G cyc prm) (fun st ↦ st.2.flatten.length) cyc.length
    (fun s a hs h ↦ pathsInv_step G cyc prm s a hs h) ?_ ?_ _ _ (pathsInv_init G cyc prm)
    (by simp)
  · intro s p _ h
    obtain ⟨hok, -, -⟩ := findPath_spec G cyc prm h
    obtain ⟨hne, -⟩ := (pathOK_iff G cyc prm).1 hok
    simp only [pathUpd, List.flatten_append, List.flatten_singleton, List.length_append]
    have := List.length_pos_of_ne_nil hne
    omega
  · intro s hs
    have := hs.1.length_eq
    simp only [List.length_append, List.length_range] at this
    omega

end Paths

/-! ### The second greedy -/

section Repl

variable (G : MGraph) (cyc : List (List ℕ)) (prm : SixParams)

/-- The checks of a candidate that do not depend on the covered cycles. -/
structure CandStatic (c : List ℕ × List (List ℕ)) : Prop where
  ne : c.1 ≠ []
  nodup : c.1.Nodup
  walks : AreWalks G c.2
  cover : ∀ v ∈ cycVerts cyc c.1, ∃ w ∈ c.2, v ∈ w
  few : c.2.length * prm.uDen ≤ prm.uNum * c.1.length

/-- `candOK` unfolded. -/
theorem candOK_iff {cov : List ℕ} {c : List ℕ × List (List ℕ)} :
    candOK G cyc prm cov c = true ↔
      CandStatic G cyc prm c ∧ c.1.length + chi c.2 ≤ 8 * newCount cov c.1 := by
  constructor
  · intro h
    simp only [candOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨⟨⟨hne, hnd⟩, hw⟩, hcov⟩, hfew⟩, hch⟩ := h
    refine ⟨⟨hne, hnd, fun w hw' ↦ ?_, hcov, hfew⟩, hch⟩
    obtain ⟨h1, h2⟩ := hw w hw'
    exact ⟨by simpa [List.isEmpty_iff] using h1, chainB_iff.1 h2⟩
  · rintro ⟨⟨hne, hnd, hw, hcov, hfew⟩, hch⟩
    simp only [candOK, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.contains_iff_mem]
    refine ⟨⟨⟨⟨⟨hne, hnd⟩, fun w hw' ↦ ?_⟩, hcov⟩, hfew⟩, hch⟩
    obtain ⟨h1, h2⟩ := hw w hw'
    exact ⟨by simpa [List.isEmpty_iff] using h1, chainB_iff.2 h2⟩

/-- The candidates: `S` a list of at most `K` indices of cycles, `ws` at most `K` walks of at most
`6K` vertices of the cycles of `S`. -/
theorem mem_candidates {c : List ℕ × List (List ℕ)} :
    c ∈ candidates cyc prm ↔ (c.1.length ≤ prm.K ∧ ∀ i ∈ c.1, i < cyc.length) ∧
      c.2.length ≤ prm.K ∧ ∀ w ∈ c.2, w.length ≤ 6 * prm.K ∧ ∀ v ∈ w, v ∈ cycVerts cyc c.1 := by
  obtain ⟨S, ws⟩ := c
  simp only [candidates, List.mem_flatMap, List.mem_map, Prod.mk.injEq, List.mem_listsUpTo,
    List.mem_range]
  constructor
  · rintro ⟨S', hS', ws', hws', rfl, rfl⟩
    exact ⟨hS', hws'.1, fun w hw ↦ hws'.2 w hw⟩
  · rintro ⟨hS, hws, hw⟩
    exact ⟨S, hS, ws, ⟨hws, hw⟩, rfl, rfl⟩

/-- The invariant of the second greedy. -/
def ReplInv (st : List ℕ × List (List ℕ × List (List ℕ))) : Prop :=
  st.1.Nodup ∧ (∀ i ∈ st.1, i < cyc.length) ∧ (∀ i ∈ st.1, ∃ c ∈ st.2, i ∈ c.1) ∧
    (∀ c ∈ st.2, ∀ i ∈ c.1, i ∈ st.1) ∧ (∀ c ∈ st.2, CandStatic G cyc prm c) ∧
    (st.2.map fun c ↦ c.1.length + chi c.2).sum ≤ 8 * st.1.length ∧
    st.1.length ≤ (st.2.map fun c ↦ c.1.length).sum

/-- The new entries counted by `newCount`. -/
theorem newCount_eq (cov S : List ℕ) :
    newCount cov S = (S.filter fun i ↦ !cov.contains i).length := rfl

theorem replInv_step (st : List ℕ × List (List ℕ × List (List ℕ)))
    (c : List ℕ × List (List ℕ)) (hs : ReplInv G cyc prm st)
    (h : (candidates cyc prm).find? (candOK G cyc prm st.1) = some c) :
    ReplInv G cyc prm (replUpd st c) := by
  have hmem := (mem_candidates cyc prm).1 (List.mem_of_find?_eq_some h)
  obtain ⟨hst, hch⟩ := (candOK_iff G cyc prm).1 (List.find?_some h)
  obtain ⟨hnd, hlt, hcovered, hin, hstat, hsum, hlen⟩ := hs
  simp only [ReplInv, replUpd, List.mem_append, List.mem_singleton, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
    List.length_append]
  have hnew : newCount st.1 c.1 ≤ c.1.length := List.length_filter_le _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_append.2 ⟨hnd, hst.nodup.filter _, fun a ha b hb hab ↦ ?_⟩
    have : b ∉ st.1 := by simpa using (List.mem_filter.1 hb).2
    exact this (hab ▸ ha)
  · rintro i (hi | hi)
    · exact hlt i hi
    · exact hmem.1.2 i (List.mem_filter.1 hi).1
  · rintro i (hi | hi)
    · obtain ⟨c', hc', hic⟩ := hcovered i hi
      exact ⟨c', Or.inl hc', hic⟩
    · exact ⟨c, Or.inr rfl, (List.mem_filter.1 hi).1⟩
  · rintro c' (hc' | rfl) i hi
    · exact Or.inl (hin c' hc' i hi)
    · by_cases hc : i ∈ st.1
      · exact Or.inl hc
      · exact Or.inr (List.mem_filter.2 ⟨hi, by simpa using hc⟩)
  · rintro c' (hc' | rfl)
    · exact hstat c' hc'
    · exact hst
  · rw [← newCount_eq]
    omega
  · rw [← newCount_eq]
    omega

theorem replInv_init : ReplInv G cyc prm ([], []) := by
  simp [ReplInv]

/-- The invariant of the second greedy holds at the end. -/
theorem replInv_greedyRepl : ReplInv G cyc prm (greedyRepl G cyc prm) :=
  loop_inv _ (fun s a hs h ↦ replInv_step G cyc prm s a hs h) _ _ (replInv_init G cyc prm)

/-- Covered indices are at most the number of cycles. -/
theorem length_cov_le {st : List ℕ × List (List ℕ × List (List ℕ))} (hs : ReplInv G cyc prm st) :
    st.1.length ≤ cyc.length := by
  have hsub : st.1 ⊆ List.range cyc.length := fun i hi ↦ List.mem_range.2 (hs.2.1 i hi)
  exact (hs.1.subperm hsub).length_le.trans (by simp)

/-- **Exhaustion of the second greedy** (Lemma 10.18(c)): at the end no candidate is allowed. -/
theorem find_greedyRepl :
    (candidates cyc prm).find? (candOK G cyc prm (greedyRepl G cyc prm).1) = none := by
  refine loop_exhaust (σ := List ℕ × List (List ℕ × List (List ℕ)))
    (find := fun st ↦ (candidates cyc prm).find? (candOK G cyc prm st.1))
    (ReplInv G cyc prm) (fun st ↦ st.1.length) cyc.length
    (fun s a hs h ↦ replInv_step G cyc prm s a hs h) ?_ (fun s hs ↦ length_cov_le G cyc prm hs)
    _ _ (replInv_init G cyc prm) (by simp)
  intro s c _ h
  obtain ⟨hst, hch⟩ := (candOK_iff G cyc prm).1 (List.find?_some h)
  have := List.length_pos_of_ne_nil hst.ne
  simp only [replUpd, List.length_append]
  rw [← newCount_eq]
  omega

end Repl

end SixPrize

end GraphicTSP
