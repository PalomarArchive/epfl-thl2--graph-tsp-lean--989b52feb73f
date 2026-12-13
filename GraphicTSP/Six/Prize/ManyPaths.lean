module

public import GraphicTSP.Six.Prize.Family

/-!
# Many paths (Lemma 10.18(b))

The walks of the first greedy (`manyWalks`): one walk per selected path, the closed walks of the
alive cycles, and the vertices outside the cycles. For a valid family and `G₀ ≥ 1`
(`many_bound`), with `T` the total number of good turns of the selected paths and `sel` the number
of selected cycles:

* `price + T + 4N ≤ 2n` (Lemmas 10.16 and 10.17: the walk of a path of `s` cycles with `g` good
  turns has charge at most `8s − g`, a closed walk of a cycle `8`, an outside vertex `2`);
* at most two odd vertices per selected path;
* `G₀ · #paths ≤ T` and `G₀ · sel ≤ (L + 1) T` (each path has at least `G₀` good turns and at most
  `L + 1` cycles);
* `sel + #alive = N`.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph} {cyc : List (List ℕ)} {prm : SixParams}

/-- A path with at most two cycles has no internal turn. -/
theorem gtCount_eq_zero {p : List ℕ} (h : p.length ≤ 2) : gtCount G cyc p = 0 := by
  unfold gtCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro i _
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro h1 h2
  omega

/-- The walk of a nonempty path is nonempty. -/
theorem pathWalk_ne_nil {p : List ℕ} (hp : p ≠ []) : pathWalk G cyc p ≠ [] := by
  unfold pathWalk pieces
  rw [Ne, List.flatten_eq_nil_iff]
  intro h
  have h0 : 0 < p.length := List.length_pos_of_ne_nil hp
  exact piece_ne_nil _ _ _ (h _ (List.mem_map.2 ⟨0, List.mem_range.2 h0, rfl⟩))

/-- A closed cycle walk is closed. -/
theorem isOpen_closedCyc (c : List ℕ) : isOpen (closedCyc c) = false := by
  cases c with
  | nil => rfl
  | cons a t =>
    simp only [isOpen, closedCyc, List.take_succ_cons, List.take_zero, List.getLast?_concat,
      List.head?_append, List.head?_cons, Option.some_or]
    simp

/-- The facts of the first greedy for a valid family. -/
theorem greedyPaths_mem :
    (∀ i ∈ (greedyPaths G cyc prm).1, i < cyc.length) ∧
      (∀ p ∈ (greedyPaths G cyc prm).2, ∀ i ∈ p, i < cyc.length) ∧
      (∀ i < cyc.length, i ∈ (greedyPaths G cyc prm).1 ∨ ∃ p ∈ (greedyPaths G cyc prm).2, i ∈ p) ∧
      ((greedyPaths G cyc prm).2.map List.length).sum + (greedyPaths G cyc prm).1.length =
        cyc.length := by
  have hperm := (pathsInv_greedyPaths G cyc prm).1
  refine ⟨fun i hi ↦ ?_, fun p hp i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · exact List.mem_range.1 (hperm.subset (List.mem_append_left _ hi))
  · exact List.mem_range.1 (hperm.subset (List.mem_append_right _ (List.mem_flatten.2 ⟨p, hp, hi⟩)))
  · have := hperm.symm.subset (List.mem_range.2 hi)
    rcases List.mem_append.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_flatten.1 h)
  · have := hperm.length_eq
    simp only [List.length_append, List.length_flatten, List.length_range] at this
    omega

/-- The walks of the first greedy are walks. -/
theorem areWalks_manyWalks (hcyc : IsSixFamily G cyc) : AreWalks G (manyWalks G cyc prm) := by
  obtain ⟨halive, hpaths, -, -⟩ := greedyPaths_mem (G := G) (cyc := cyc) (prm := prm)
  have hok := (pathsInv_greedyPaths G cyc prm).2
  refine AreWalks.append (AreWalks.append ?_ ?_) ?_
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
    obtain ⟨hne, -, hadj, -⟩ := (pathOK_iff G cyc prm).1 (hok p hp).1
    exact ⟨pathWalk_ne_nil hne, pathWalk_isChain (pathCycOK hcyc (hpaths p hp))
      fun k hk ↦ zip_all_getD hadj hk⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    refine ⟨?_, cycAt_chain hcyc (halive i hi)⟩
    rw [Ne, ← List.length_eq_zero_iff]
    simp [closedCyc, cycAt_length hcyc (halive i hi)]
  · intro w hw
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨by simp, List.isChain_singleton _⟩

/-- The walks of the first greedy pass through every vertex. -/
theorem cover_manyWalks (hcyc : IsSixFamily G cyc) :
    ∀ v ∈ G.verts, ∃ w ∈ manyWalks G cyc prm, v ∈ w := by
  obtain ⟨-, hpaths, hcov, -⟩ := greedyPaths_mem (G := G) (cyc := cyc) (prm := prm)
  intro v hv
  by_cases hf : v ∈ cyc.flatten
  · obtain ⟨i, hi, hvi⟩ := mem_flatten_iff.1 hf
    rcases hcov i hi with h | ⟨p, hp, hip⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem h)),
        List.mem_append_left _ hvi⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp)),
        mem_pathWalk (pathCycOK hcyc (hpaths p hp)) hip hvi⟩
  · exact ⟨[v], List.mem_append_right _ (List.mem_map_of_mem (mem_outside.2 ⟨hv, hf⟩)),
      List.mem_singleton_self _⟩

/-- **Many paths** (Lemma 10.18(b)): the price and odd count of the walks of the first greedy. -/
theorem many_bound (hG : G.WF) (hcyc : IsSixFamily G cyc) (hG₀ : 1 ≤ prm.G₀) :
    G.price (wsMult G (manyWalks G cyc prm)) +
        ((greedyPaths G cyc prm).2.map (gtCount G cyc)).sum + 4 * cyc.length ≤ 2 * G.card ∧
      G.oddCount (wsMult G (manyWalks G cyc prm)) ≤ 2 * (greedyPaths G cyc prm).2.length ∧
      prm.G₀ * (greedyPaths G cyc prm).2.length ≤
        ((greedyPaths G cyc prm).2.map (gtCount G cyc)).sum ∧
      prm.G₀ * ((greedyPaths G cyc prm).2.map List.length).sum ≤
        (prm.L + 1) * ((greedyPaths G cyc prm).2.map (gtCount G cyc)).sum ∧
      ((greedyPaths G cyc prm).2.map List.length).sum + (greedyPaths G cyc prm).1.length =
        cyc.length := by
  obtain ⟨halive, -, -, hsum⟩ := greedyPaths_mem (G := G) (cyc := cyc) (prm := prm)
  have hok := (pathsInv_greedyPaths G cyc prm).2
  set paths := (greedyPaths G cyc prm).2 with hpaths
  set alive := (greedyPaths G cyc prm).1 with halive'
  have hws := areWalks_manyWalks (prm := prm) hcyc
  -- the cost of a selected path
  have hpath : ∀ p ∈ paths, (pathWalk G cyc p).length + 1 + gtCount G cyc p ≤ 8 * p.length ∧
      prm.G₀ ≤ gtCount G cyc p ∧ p.length ≤ prm.L + 1 := by
    intro p hp
    obtain ⟨-, -, -, hg⟩ := (pathOK_iff G cyc prm).1 (hok p hp).1
    have h2 : 2 ≤ p.length := by
      by_contra h
      rw [gtCount_eq_zero (by omega)] at hg
      omega
    have := length_pathWalk_le (G := G) (cyc := cyc) h2
    exact ⟨by omega, hg, (hok p hp).2⟩
  -- the charge of the walks
  have hchi : chi (manyWalks G cyc prm) + (paths.map (gtCount G cyc)).sum ≤
      8 * (paths.map List.length).sum + 8 * alive.length + 2 * (outside G cyc).length := by
    unfold manyWalks
    rw [← hpaths, ← halive', chi_append, chi_append]
    have h1 : chi (paths.map (pathWalk G cyc)) + (paths.map (gtCount G cyc)).sum ≤
        8 * (paths.map List.length).sum := by
      unfold chi
      rw [List.map_map, ← List.sum_map_add, ← List.sum_map_mul_left]
      exact List.sum_le_sum fun p hp ↦ (hpath p hp).1
    have h2 : chi (alive.map fun i ↦ closedCyc (cycAt cyc i)) = 8 * alive.length := by
      unfold chi
      rw [List.map_map]
      have : ∀ i ∈ alive, ((fun w : List ℕ ↦ w.length + 1) ∘ fun i ↦ closedCyc (cycAt cyc i)) i
          = 8 := fun i hi ↦ by simp [closedCyc, cycAt_length hcyc (halive i hi)]
      rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    have h3 : chi ((outside G cyc).map fun v ↦ [v]) = 2 * (outside G cyc).length := by
      unfold chi
      rw [List.map_map]
      have : ((fun w : List ℕ ↦ w.length + 1) ∘ fun v : ℕ ↦ [v]) = fun _ ↦ 2 := by
        funext v; rfl
      rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    omega
  have hprice := price_wsMult_le hws (cover_manyWalks (prm := prm) hcyc)
  have hout := length_outside_add hcyc
  refine ⟨by omega, ?_, ?_, ?_, hsum⟩
  · refine (oddCount_wsMult_le hG hws).trans ?_
    unfold manyWalks
    rw [← hpaths, ← halive', filter_isOpen_append_closed, filter_isOpen_append_closed]
    · have := List.length_filter_le isOpen (paths.map (pathWalk G cyc))
      rw [List.length_map] at this
      omega
    · intro w hw
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
      exact isOpen_closedCyc _
    · intro w hw
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      simp [isOpen]
  · have : (paths.map fun _ ↦ prm.G₀).sum ≤ (paths.map (gtCount G cyc)).sum :=
      List.sum_le_sum fun p hp ↦ (hpath p hp).2.1
    rwa [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm] at this
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun p hp ↦ ?_
    obtain ⟨-, hg, hl⟩ := hpath p hp
    calc prm.G₀ * p.length ≤ prm.G₀ * (prm.L + 1) := Nat.mul_le_mul_left _ hl
      _ = (prm.L + 1) * prm.G₀ := mul_comm _ _
      _ ≤ (prm.L + 1) * gtCount G cyc p := Nat.mul_le_mul_left _ hg

end SixPrize

end GraphicTSP
