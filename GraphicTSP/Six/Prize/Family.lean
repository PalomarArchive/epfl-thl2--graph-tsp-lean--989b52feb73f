module

public import GraphicTSP.Six.Prize.Greedy

/-!
# Valid families of six-cycles

* `isSixFamilyB_iff`: the computable test decides `IsSixFamily`; hence `validate` always returns
  a valid family (`isSixFamily_validate`), the family itself when it is valid (`validate_eq`).
* For a valid family with `N` cycles: `cycAt cyc i` (`i < N`) is a six-cycle (`cycAt_length`,
  `cycAt_chain`), its vertices are vertices of `G` (`cycAt_sub`); cycles with distinct indices are
  disjoint (`not_mem_cycAt_of_ne`); every vertex on a cycle has a cycle index (`mem_flatten_iff`),
  computed by `cycOf` (`cycOf_eq`); the vertices outside the cycles number at most `n − 6N`
  (`length_outside_add`).
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph} {cyc : List (List ℕ)}

/-- The computable test decides validity. -/
theorem isSixFamilyB_iff : isSixFamilyB G cyc = true ↔ IsSixFamily G cyc := by
  simp only [isSixFamilyB, IsSixFamily, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    chainB_iff, decide_eq_true_eq, List.contains_iff_mem, List.subset_def, List.mem_flatten,
    and_assoc]

/-- `validate` returns a valid family. -/
theorem isSixFamily_validate (G : MGraph) (cyc : List (List ℕ)) :
    IsSixFamily G (validate G cyc) := by
  unfold validate
  split_ifs with h
  · exact isSixFamilyB_iff.1 h
  · simp [IsSixFamily]

/-- A valid family is kept by `validate`. -/
theorem validate_eq (h : IsSixFamily G cyc) : validate G cyc = cyc := by
  simp [validate, isSixFamilyB_iff.2 h]

/-- The cycles of a validated family have six vertices. -/
theorem length_of_mem_validate {c : List ℕ} (hc : c ∈ validate G cyc) : c.length = 6 :=
  ((isSixFamily_validate G cyc).1 c hc).1

/-- The `i`-th cycle is an entry of the family. -/
theorem cycAt_mem {i : ℕ} (hi : i < cyc.length) : cycAt cyc i ∈ cyc := by
  rw [cycAt, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

variable (hcyc : IsSixFamily G cyc)
include hcyc

theorem cycAt_length {i : ℕ} (hi : i < cyc.length) : (cycAt cyc i).length = 6 :=
  (hcyc.1 _ (cycAt_mem hi)).1

theorem cycAt_chain {i : ℕ} (hi : i < cyc.length) : (closedCyc (cycAt cyc i)).IsChain G.Adj :=
  (hcyc.1 _ (cycAt_mem hi)).2

theorem cycAt_sub {i : ℕ} (hi : i < cyc.length) {v : ℕ} (hv : v ∈ cycAt cyc i) :
    v ∈ G.verts :=
  hcyc.2.2 (List.mem_flatten.2 ⟨_, cycAt_mem hi, hv⟩)

/-- The cycles of the path `p` (indices below `N`) are valid. -/
theorem pathCycOK {p : List ℕ} (hp : ∀ i ∈ p, i < cyc.length) : PathCycOK G cyc p :=
  fun i hi ↦ ⟨cycAt_length hcyc (hp i hi), cycAt_chain hcyc (hp i hi)⟩

omit hcyc in
/-- A vertex on a cycle has a cycle index. -/
theorem mem_flatten_iff {v : ℕ} : v ∈ cyc.flatten ↔ ∃ i < cyc.length, v ∈ cycAt cyc i := by
  constructor
  · intro h
    obtain ⟨c, hc, hv⟩ := List.mem_flatten.1 h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    exact ⟨i, hi, by rwa [cycAt, List.getD_eq_getElem _ _ hi]⟩
  · rintro ⟨i, hi, hv⟩
    exact List.mem_flatten.2 ⟨_, cycAt_mem hi, hv⟩

/-- Cycles with distinct indices are disjoint. -/
theorem not_mem_cycAt_of_ne {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length) (hij : i ≠ j)
    {v : ℕ} (hvi : v ∈ cycAt cyc i) : v ∉ cycAt cyc j := by
  have hpw := (List.nodup_flatten.1 hcyc.2.1).2
  rw [List.pairwise_iff_getElem] at hpw
  rw [cycAt, List.getD_eq_getElem _ _ hi] at hvi
  rw [cycAt, List.getD_eq_getElem _ _ hj]
  rcases lt_or_gt_of_ne hij with h | h
  · exact fun hvj ↦ hpw i j hi hj h hvi hvj
  · exact fun hvj ↦ hpw j i hj hi h hvj hvi

/-- The index of the cycle through `v` (`N` if there is none). -/
def cycOf (cyc : List (List ℕ)) (v : ℕ) : ℕ := cyc.findIdx fun c ↦ c.contains v

/-- `cycOf` finds the cycle of a vertex. -/
theorem cycOf_eq {i : ℕ} (hi : i < cyc.length) {v : ℕ} (hv : v ∈ cycAt cyc i) :
    cycOf cyc v = i := by
  unfold cycOf
  rw [List.findIdx_eq hi]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [cycAt, List.getD_eq_getElem _ _ hi] at hv
    simpa using hv
  · have h := not_mem_cycAt_of_ne hcyc hi (hj.trans hi) (Nat.ne_of_gt hj) hv
    rw [cycAt, List.getD_eq_getElem _ _ (hj.trans hi)] at h
    simpa using h

/-- The vertices outside the cycles: at most `n − 6N`. -/
theorem length_outside_add : (outside G cyc).length + 6 * cyc.length ≤ G.card := by
  have hflat : cyc.flatten.length = 6 * cyc.length := by
    rw [List.length_flatten]
    have : cyc.map List.length = List.replicate cyc.length 6 := by
      rw [List.eq_replicate_iff]
      exact ⟨by simp, fun a ha ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        exact (hcyc.1 c hc).1⟩
    rw [this, List.sum_replicate, smul_eq_mul, mul_comm]
  have hin : cyc.flatten.length ≤ (G.verts.filter fun v ↦ cyc.flatten.contains v).length := by
    refine (hcyc.2.1.subperm fun v hv ↦ ?_).length_le
    exact List.mem_filter.2 ⟨hcyc.2.2 hv, by simpa using hv⟩
  have hsplit := List.length_eq_length_filter_add (l := G.verts)
    (fun v ↦ cyc.flatten.contains v)
  unfold outside card
  omega

omit hcyc in
/-- The vertices outside the cycles are outside the cycles. -/
theorem mem_outside {v : ℕ} : v ∈ outside G cyc ↔ v ∈ G.verts ∧ v ∉ cyc.flatten := by
  simp [outside]

end SixPrize

end GraphicTSP
