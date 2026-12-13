module

public import GraphicTSP.Six.Prize.Runs

/-!
# A shortest closed walk and its excess (for Lemma 10.19)

For a simple connected graph some closed walk `l` visiting every vertex has length `tsp`
(`exists_opt_walk`, Euler's theorem). For such a walk:

* `IsTourWalk.isChain'`: it is a walk;
* `length_eq_sum_count`: its length is `∑_v count v l`, so `n ≤ |l|` (`card_le_length`);
* **excess** (`card_rep_add_le`): a set of disjoint six-cycles each with a vertex visited more
  than once has at most `|l| − n` members.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph}

/-- **A shortest closed walk** exists on a simple connected graph. -/
theorem exists_opt_walk (hG : G.IsSimpleConn) : ∃ l, G.IsTourWalk l ∧ l.length = G.tsp := by
  obtain ⟨⟨hWF, -⟩, hconn, hcard⟩ := hG
  obtain ⟨m, hm, hsize⟩ := exists_isTour_size_eq ⟨_, isTour_two hconn⟩
  exact (exists_isTour_iff_exists_isTourWalk hWF hcard _).1 ⟨m, hm, hsize⟩

/-- A closed walk is a walk. -/
theorem IsTourWalk.isChain' {l : List ℕ} (hl : G.IsTourWalk l) : l.IsChain G.Adj :=
  hl.2.2.left_of_append

variable {l : List ℕ}

/-- The length of a closed walk is the sum of the visit counts of the vertices. -/
theorem length_eq_sum_count (hG : G.WF) (hl : G.IsTourWalk l) :
    l.length = ∑ v ∈ G.verts.toFinset, l.count v := by
  have h : l.countP (fun v ↦ decide (v ∈ G.verts)) = l.length :=
    List.countP_eq_length.2 fun x hx ↦ by simpa using hl.mem_verts hG x hx
  rw [← h, countP_mem_eq_sum_count]

/-- Every vertex is visited. -/
theorem count_pos (hl : G.IsTourWalk l) {v : ℕ} (hv : v ∈ G.verts) : 0 < l.count v :=
  List.count_pos_iff.2 (hl.2.1 v hv)

/-- The number of vertices of a well-formed graph. -/
theorem card_eq_toFinset (hG : G.WF) : G.card = G.verts.toFinset.card :=
  (List.toFinset_card_of_nodup hG.nodup).symm

/-- `|l| = n + ∑_v (count v l − 1)`. -/
theorem length_eq_card_add (hG : G.WF) (hl : G.IsTourWalk l) :
    l.length = G.card + ∑ v ∈ G.verts.toFinset, (l.count v - 1) := by
  rw [length_eq_sum_count hG hl, card_eq_toFinset hG, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have := count_pos hl (List.mem_toFinset.1 hv)
  omega

/-- A closed walk is at least as long as the number of vertices. -/
theorem card_le_length (hG : G.WF) (hl : G.IsTourWalk l) : G.card ≤ l.length := by
  rw [length_eq_card_add hG hl]
  exact Nat.le_add_right _ _

/-- **Excess**: disjoint six-cycles of the family, each with a vertex visited more than once,
number at most `|l| − n`. -/
theorem card_rep_add_le (hG : G.WF) {cyc : List (List ℕ)} (hcyc : IsSixFamily G cyc)
    (hl : G.IsTourWalk l) (R : Finset ℕ) (hR : ∀ i ∈ R, i < cyc.length)
    (hrep : ∀ i ∈ R, ∃ v ∈ cycAt cyc i, l.count v ≠ 1) : R.card + G.card ≤ l.length := by
  rw [length_eq_card_add hG hl, Nat.add_comm]
  refine Nat.add_le_add_left ?_ _
  have hdisj : (R : Set ℕ).PairwiseDisjoint fun i ↦ (cycAt cyc i).toFinset := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 fun v hvi hvj ↦ ?_
    exact not_mem_cycAt_of_ne hcyc (hR i hi) (hR j hj) hij (List.mem_toFinset.1 hvi)
      (List.mem_toFinset.1 hvj)
  have hsub : R.biUnion (fun i ↦ (cycAt cyc i).toFinset) ⊆ G.verts.toFinset := by
    intro v hv
    obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.1 hv
    exact List.mem_toFinset.2 (cycAt_sub hcyc (hR i hi) (List.mem_toFinset.1 hv))
  calc R.card = ∑ i ∈ R, 1 := Finset.card_eq_sum_ones R
    _ ≤ ∑ i ∈ R, ∑ v ∈ (cycAt cyc i).toFinset, (l.count v - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        obtain ⟨v, hv, hc⟩ := hrep i hi
        have hpos := count_pos hl (cycAt_sub hcyc (hR i hi) hv)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (List.mem_toFinset.2 hv))
        omega
    _ = ∑ v ∈ R.biUnion (fun i ↦ (cycAt cyc i).toFinset), (l.count v - 1) :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ v ∈ G.verts.toFinset, (l.count v - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _

end SixPrize

end GraphicTSP
