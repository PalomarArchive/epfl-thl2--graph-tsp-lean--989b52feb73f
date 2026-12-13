module

public import GraphicTSP.Found.Graph.Basic

/-!
# Reducing multiplicities of tours

Removing two copies of an edge used at least three times keeps a tour a tour: the degrees keep
their parities and the same edges are used. Doing this as often as possible gives
`reduce m e = 0` if `m e = 0`, `1` if `m e` is odd and `2` if `m e` is even and positive
(`reduce`, `reduce_apply_eq_zero`, `reduce_apply_of_odd`, `reduce_apply_of_even`).

* `IsTour.reduce`: `reduce m` is a tour if `m` is; `size_reduce_le`: it is not larger.
* `exists_isTour_size_eq_tsp_le_two`: if `G` has a tour, the least size `tsp` of a tour is the
  size of a tour with all multiplicities at most `2`.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-- The multiset `m` with the multiplicity of every edge used at least three times reduced by a
multiple of two to `1` or `2`: `0` stays `0`, odd multiplicities become `1`, positive even ones
become `2`. -/
def reduce (m : G.Edge → ℕ) : G.Edge → ℕ :=
  fun e ↦ if m e = 0 then 0 else if m e % 2 = 1 then 1 else 2

theorem reduce_apply_eq_zero {m : G.Edge → ℕ} {e : G.Edge} (h : m e = 0) : reduce m e = 0 := by
  simp [reduce, h]

theorem reduce_apply_of_odd {m : G.Edge → ℕ} {e : G.Edge} (h : Odd (m e)) : reduce m e = 1 := by
  have h1 : m e % 2 = 1 := Nat.odd_iff.1 h
  have h0 : m e ≠ 0 := by omega
  simp [reduce, h0, h1]

theorem reduce_apply_of_even {m : G.Edge → ℕ} {e : G.Edge} (h : Even (m e)) (hpos : 0 < m e) :
    reduce m e = 2 := by
  have h1 : m e % 2 = 0 := Nat.even_iff.1 h
  have h0 : m e ≠ 0 := by omega
  simp [reduce, h0, h1]

/-- Every multiplicity of `reduce m` is at most `2`. -/
theorem reduce_le_two (m : G.Edge → ℕ) (e : G.Edge) : reduce m e ≤ 2 := by
  unfold reduce
  split_ifs <;> omega

/-- `reduce m` uses the same edges as `m`. -/
theorem reduce_pos_iff {m : G.Edge → ℕ} {e : G.Edge} : 0 < reduce m e ↔ 0 < m e := by
  unfold reduce
  split_ifs <;> omega

/-- `reduce m` is below `m`. -/
theorem reduce_le (m : G.Edge → ℕ) : reduce m ≤ m := fun e ↦ by
  dsimp only [reduce]
  split_ifs <;> omega

/-- `m` is `reduce m` plus twice the multiset `(m - reduce m) / 2`. -/
theorem reduce_add_two_mul (m : G.Edge → ℕ) :
    reduce m + 2 • (fun e ↦ (m e - reduce m e) / 2) = m := by
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold reduce
  split_ifs <;> omega

/-- The degrees of `reduce m` have the same parities as those of `m`. -/
theorem even_degOf_reduce_iff (m : G.Edge → ℕ) (v : ℕ) :
    Even (G.degOf (reduce m) v) ↔ Even (G.degOf m v) := by
  conv_rhs => rw [← reduce_add_two_mul m]
  rw [degOf_add, degOf_smul]
  constructor
  · exact fun h ↦ h.add (even_two_mul _)
  · intro h
    exact (Nat.even_add.1 h).2 (even_two_mul _)

/-- **Reducing a tour gives a tour.** -/
theorem IsTour.reduce {m : G.Edge → ℕ} (hm : G.IsTour m) : G.IsTour (reduce m) :=
  ⟨fun v hv ↦ (even_degOf_reduce_iff m v).2 (hm.1 v hv),
    hm.2.mono fun _ he ↦ reduce_pos_iff.2 he⟩

/-- Reducing does not increase the size. -/
theorem size_reduce_le (m : G.Edge → ℕ) : G.size (reduce m) ≤ G.size m :=
  size_mono (reduce_le m)

/-- If `G` has a tour, some tour of size `tsp` uses every edge at most twice. -/
theorem exists_isTour_size_eq_tsp_le_two (h : ∃ m, G.IsTour m) :
    ∃ m, G.IsTour m ∧ G.size m = G.tsp ∧ ∀ e, m e ≤ 2 := by
  obtain ⟨m, hm, hsize⟩ := exists_isTour_size_eq h
  refine ⟨reduce m, hm.reduce, le_antisymm ?_ (tsp_le hm.reduce), reduce_le_two m⟩
  exact hsize ▸ size_reduce_le m

end MGraph

end GraphicTSP
