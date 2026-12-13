module

public import GraphicTSP.Six.Prize.Tour

/-!
# The walks of the second greedy (Lemma 10.18(d))

The walks of the second greedy (`fewWalks`): the accepted replacement walks, the closed walks of
the uncovered cycles, and the vertices outside the cycles. For a valid family and `uNum = 1`
(`few_bound`), with `s = ∑ |S|` over the accepted candidates `(S, ws)`:

* `price + s + 4N ≤ 2n` (an accepted candidate costs at most `8 · new − |S|`, an uncovered cycle
  `8`, an outside vertex `2`);
* `uDen · odd ≤ 2 s` (only the accepted walks are open, and there are at most `|S| / uDen` of them
  per candidate);
* the covered cycles number at most `s`.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph} {cyc : List (List ℕ)} {prm : SixParams}

/-- The charge of a family of lists of walks. -/
theorem chi_flatMap {β : Type} (L : List β) (f : β → List (List ℕ)) :
    chi (L.flatMap f) = (L.map fun c ↦ chi (f c)).sum := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.flatMap_cons, chi_append, ih, List.map_cons, List.sum_cons]

/-- The walks of the second greedy are walks. -/
theorem areWalks_fewWalks (hcyc : IsSixFamily G cyc) : AreWalks G (fewWalks G cyc prm) := by
  obtain ⟨-, -, -, -, hstat, -, -⟩ := replInv_greedyRepl G cyc prm
  refine AreWalks.append (AreWalks.append ?_ ?_) ?_
  · intro w hw
    obtain ⟨c, hc, hwc⟩ := List.mem_flatMap.1 hw
    exact (hstat c hc).walks w hwc
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hw
    have hi' : i < cyc.length := List.mem_range.1 (List.mem_filter.1 hi).1
    refine ⟨?_, cycAt_chain hcyc hi'⟩
    rw [Ne, ← List.length_eq_zero_iff]
    simp [closedCyc, cycAt_length hcyc hi']
  · intro w hw
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨by simp, List.isChain_singleton _⟩

/-- The walks of the second greedy pass through every vertex. -/
theorem cover_fewWalks :
    ∀ v ∈ G.verts, ∃ w ∈ fewWalks G cyc prm, v ∈ w := by
  obtain ⟨-, -, hcovered, -, hstat, -, -⟩ := replInv_greedyRepl G cyc prm
  intro v hv
  by_cases hf : v ∈ cyc.flatten
  · obtain ⟨i, hi, hvi⟩ := mem_flatten_iff.1 hf
    by_cases hc : i ∈ (greedyRepl G cyc prm).1
    · obtain ⟨c, hc, hic⟩ := hcovered i hc
      obtain ⟨w, hw, hvw⟩ := (hstat c hc).cover v (List.mem_flatMap.2 ⟨i, hic, hvi⟩)
      exact ⟨w, List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨c, hc, hw⟩)), hvw⟩
    · have him : i ∈ (List.range cyc.length).filter
          (fun i ↦ !(greedyRepl G cyc prm).1.contains i) :=
        List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hc⟩
      exact ⟨_, List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (f := fun i ↦ closedCyc (cycAt cyc i)) him)),
        List.mem_append_left _ hvi⟩
  · exact ⟨[v], List.mem_append_right _ (List.mem_map_of_mem (mem_outside.2 ⟨hv, hf⟩)),
      List.mem_singleton_self _⟩

/-- **Few paths, the walks** (Lemma 10.18(d)): the price and odd count of the walks of the second
greedy. -/
theorem few_bound (hG : G.WF) (hcyc : IsSixFamily G cyc) (hu : prm.uNum = 1) :
    G.price (wsMult G (fewWalks G cyc prm)) +
        ((greedyRepl G cyc prm).2.map fun c ↦ c.1.length).sum + 4 * cyc.length ≤
        2 * G.card ∧
      prm.uDen * G.oddCount (wsMult G (fewWalks G cyc prm)) ≤
        2 * ((greedyRepl G cyc prm).2.map fun c ↦ c.1.length).sum ∧
      (greedyRepl G cyc prm).1.length ≤
        ((greedyRepl G cyc prm).2.map fun c ↦ c.1.length).sum := by
  obtain ⟨hnd, hlt, -, -, hstat, hsum, hlen⟩ := replInv_greedyRepl G cyc prm
  set acc := (greedyRepl G cyc prm).2 with hacc
  set cov := (greedyRepl G cyc prm).1 with hcov
  set unc := (List.range cyc.length).filter (fun i ↦ !cov.contains i) with hunc
  have hws := areWalks_fewWalks (prm := prm) hcyc
  -- uncovered cycles
  have hunc_len : unc.length + cov.length ≤ cyc.length := by
    have hsplit := List.length_eq_length_filter_add (l := List.range cyc.length)
      (fun i ↦ cov.contains i)
    have hin : cov.length ≤ ((List.range cyc.length).filter fun i ↦ cov.contains i).length :=
      (hnd.subperm fun i hi ↦ List.mem_filter.2 ⟨List.mem_range.2 (hlt i hi), by simpa using hi⟩
        ).length_le
    rw [List.length_range, ← hunc] at hsplit
    omega
  -- the charge of the walks
  have hchi : chi (fewWalks G cyc prm) + (acc.map fun c ↦ c.1.length).sum ≤
      8 * cov.length + 8 * unc.length + 2 * (outside G cyc).length := by
    unfold fewWalks
    rw [← hacc, ← hcov, ← hunc, chi_append, chi_append, chi_flatMap]
    have h1 : (acc.map fun c ↦ chi c.2).sum + (acc.map fun c ↦ c.1.length).sum ≤
        8 * cov.length := by
      rw [← List.sum_map_add]
      refine le_trans (le_of_eq ?_) hsum
      congr 1
      exact List.map_congr_left fun c _ ↦ Nat.add_comm _ _
    have h2 : chi (unc.map fun i ↦ closedCyc (cycAt cyc i)) = 8 * unc.length := by
      unfold chi
      rw [List.map_map]
      have : ∀ i ∈ unc, ((fun w : List ℕ ↦ w.length + 1) ∘ fun i ↦ closedCyc (cycAt cyc i)) i
          = 8 := fun i hi ↦ by
        simp [closedCyc, cycAt_length hcyc (List.mem_range.1 (List.mem_filter.1 hi).1)]
      rw [List.map_congr_left this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    have h3 : chi ((outside G cyc).map fun v ↦ [v]) = 2 * (outside G cyc).length := by
      unfold chi
      rw [List.map_map]
      have : ((fun w : List ℕ ↦ w.length + 1) ∘ fun v : ℕ ↦ [v]) = fun _ ↦ 2 := by
        funext v; rfl
      rw [this, List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
    omega
  have hprice := price_wsMult_le hws (cover_fewWalks (prm := prm))
  have hout := length_outside_add hcyc
  refine ⟨by omega, ?_, hlen⟩
  -- odd vertices: only the accepted walks are open
  have hopen : (fewWalks G cyc prm).filter isOpen = (acc.flatMap (·.2)).filter isOpen := by
    unfold fewWalks
    rw [← hacc, ← hcov, ← hunc, filter_isOpen_append_closed, filter_isOpen_append_closed]
    · intro w hw
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hw
      exact isOpen_closedCyc _
    · intro w hw
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
      simp [isOpen]
  have hodd := oddCount_wsMult_le hG hws
  rw [hopen] at hodd
  have h1 := List.length_filter_le isOpen (acc.flatMap (·.2))
  rw [List.length_flatMap] at h1
  have h2 : prm.uDen * (acc.map fun c ↦ c.2.length).sum ≤ (acc.map fun c ↦ c.1.length).sum := by
    rw [← List.sum_map_mul_left]
    refine List.sum_le_sum fun c hc ↦ ?_
    have := (hstat c hc).few
    rw [hu] at this
    linarith
  calc prm.uDen * G.oddCount (wsMult G (fewWalks G cyc prm))
      ≤ prm.uDen * (2 * (acc.map fun c ↦ c.2.length).sum) :=
        Nat.mul_le_mul_left _ (hodd.trans (Nat.mul_le_mul_left _ h1))
    _ ≤ 2 * (acc.map fun c ↦ c.1.length).sum := by linarith

end SixPrize

end GraphicTSP
