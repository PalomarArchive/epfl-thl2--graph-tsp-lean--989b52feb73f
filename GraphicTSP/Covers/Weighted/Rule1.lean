module

public import GraphicTSP.Covers.Weighted.Init

/-!
# Rule 1 of the reduction: a listed triangle with a common edge (Lemma 4.7)

If a listed triangle `xyz` has a common edge `xy`, its other edges `zx`, `zy` are colored with
different colors (otherwise the triangle lies on one side). Reserve the pair of their ends at `z`
and drop every listed triangle through `zx` or `zy`: with `xy` present and degrees at most two,
such a triangle other than `xyz` would give three edges at `x` or at `y`, and `xyz` itself is
blocked by the pair (`rule1`).

Also the facts on listed triangles used by all rules: no listed triangle lies on one side
(`Inv.not_side`), and the edges of a listed triangle are colored unless common.
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

variable {Γ : Ctx} {S : St}

/-- A listed triangle never lies on one side. -/
theorem Inv.not_side (hI : Inv Γ S) {a b c : ℕ} (ht : ({a, b, c} : Finset ℕ) ∈ S.L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (k : Bool) (h1 : ed a b ∈ sideSet Γ S k)
    (h2 : ed b c ∈ sideSet Γ S k) (h3 : ed a c ∈ sideSet Γ S k) : False :=
  (hI.side k).2.1 _ ht ((triIn_triple hab hac hbc).2 ⟨h1, h2, h3⟩)

/-- The edges of a listed triangle exist and are unpaired. -/
theorem Inv.edge_mem (hI : Inv Γ S) {t : Finset ℕ} (ht : t ∈ S.L) {a b : ℕ} (ha : a ∈ t)
    (hb : b ∈ t) (hab : a ≠ b) : (ed a b ∈ S.C ∨ ed a b ∈ S.K) ∧ Unpaired S.P (ed a b) :=
  (hI.list t ht).2 a ha b hb hab

theorem Inv.card_three (hI : Inv Γ S) {t : Finset ℕ} (ht : t ∈ S.L) : t.card = 3 :=
  (hI.list t ht).1

theorem side_of_C {k : Bool} {o : Obj} (h : o ∈ S.C) : o ∈ sideSet Γ S k :=
  mem_sideSet.2 (Or.inl h)

theorem side_of_K {k : Bool} {o : Obj} (h : o ∈ S.K) (hc : col Γ o = k) : o ∈ sideSet Γ S k :=
  mem_sideSet.2 (Or.inr ⟨h, hc⟩)

/-- A colored object is on its own side. -/
theorem side_col {o : Obj} (h : o ∈ S.C ∨ o ∈ S.K) (k : Bool) (hk : o ∈ S.K → col Γ o = k) :
    o ∈ sideSet Γ S k := by
  rcases h with h | h
  · exact side_of_C h
  · exact side_of_K h (hk h)

/-- **Rule 1** (common edge). -/
theorem rule1 (hI : Inv Γ S) {t : Finset ℕ} (ht : t ∈ S.L) {x y : ℕ} (hx : x ∈ t) (hy : y ∈ t)
    (hxy : x ≠ y) (hC : ed x y ∈ S.C) : ∃ S' : St, Inv Γ S' ∧ S'.L.card < S.L.card := by
  obtain ⟨z, hz, hzx, hzy, rfl⟩ := exists_third (hI.card_three ht) hx hy hxy
  obtain ⟨hzxm, hzxu⟩ := hI.edge_mem ht hz hx hzx
  obtain ⟨hzym, hzyu⟩ := hI.edge_mem ht hz hy hzy
  have hcxy : ∀ k, ed x y ∈ sideSet Γ S k := fun k ↦ side_of_C hC
  -- the other two edges are colored, with different colors
  have hzxK : ed z x ∈ S.K := by
    rcases hzxm with h | h
    · exfalso
      refine hI.not_side ht hxy (Ne.symm hzx) (Ne.symm hzy) (if ed z y ∈ S.K then
        col Γ (ed z y) else true) (hcxy _) ?_ ?_
      · rw [ed_comm y z]; exact side_col hzym _ fun hK ↦ by simp [hK]
      · rw [ed_comm x z]; exact side_of_C h
    · exact h
  have hzyK : ed z y ∈ S.K := by
    rcases hzym with h | h
    · exfalso
      refine hI.not_side ht hxy (Ne.symm hzx) (Ne.symm hzy) (col Γ (ed z x)) (hcxy _) ?_ ?_
      · rw [ed_comm y z]; exact side_of_C h
      · rw [ed_comm x z]; exact side_of_K hzxK rfl
    · exact h
  have hcol : col Γ (ed z x) ≠ col Γ (ed z y) := by
    intro hc
    refine hI.not_side ht hxy (Ne.symm hzx) (Ne.symm hzy) (col Γ (ed z x)) (hcxy _) ?_ ?_
    · rw [ed_comm y z]; exact side_of_K hzyK hc.symm
    · rw [ed_comm x z]; exact side_of_K hzxK rfl
  -- the new state
  set p : End × End := (endAt (ed z x) z, endAt (ed z y) z) with hp
  set L' := S.L.filter fun t' ↦ ¬ ((z ∈ t' ∧ x ∈ t') ∨ (z ∈ t' ∧ y ∈ t')) with hL'
  have hPOK : PairsOK Γ S.K (insert p S.P) :=
    hI.pairs.insert hzxK hzyK hcol
      (by simp only [hp]; rw [endV_endAt_ed (Or.inl rfl), endV_endAt_ed (Or.inl rfl)])
      (not_used_endAt hzxu z) (not_used_endAt hzyu z)
  refine ⟨{ S with P := insert p S.P, L := L' }, hI.step_pairs (subset_insert _ _)
    (filter_subset _ _) hPOK ?_ ?_, ?_⟩
  · intro t' ht' ht'L Q hCQ hdeg hpr hin
    have hnot : (z ∈ t' ∧ x ∈ t') ∨ (z ∈ t' ∧ y ∈ t') := by
      by_contra h
      exact ht'L (mem_filter.2 ⟨ht', h⟩)
    have h3 := hI.card_three ht'
    have hpair : ¬ (ed z x ∈ Q ∧ ed z y ∈ Q) := hpr p (mem_insert_self _ _)
    rcases hnot with ⟨hz', hx'⟩ | ⟨hz', hy'⟩
    · by_cases hy' : y ∈ t'
      · exact hpair ⟨hin.mem hz' hx' hzx, hin.mem hz' hy' hzy⟩
      · obtain ⟨u, hu, hux, huz, -⟩ := exists_third h3 hx' hz' hzx.symm
        have huy : u ≠ y := fun h ↦ hy' (h ▸ hu)
        exact not_three_edges (hdeg x) (hCQ hC) (hin.mem hx' hz' hzx.symm)
          (hin.mem hx' hu hux.symm) (Ne.symm hzy) huy.symm huz.symm
    · by_cases hx' : x ∈ t'
      · exact hpair ⟨hin.mem hz' hx' hzx, hin.mem hz' hy' hzy⟩
      · obtain ⟨u, hu, huy, huz, -⟩ := exists_third h3 hy' hz' hzy.symm
        have hux : u ≠ x := fun h ↦ hx' (h ▸ hu)
        exact not_three_edges (hdeg y) (by rw [ed_comm]; exact hCQ hC)
          (hin.mem hy' hz' hzy.symm) (hin.mem hy' hu huy.symm) (Ne.symm hzx) hux.symm huz.symm
  · intro t' ht' a ha b hb hab q hq
    rw [hL', mem_filter] at ht'
    rcases mem_insert.1 hq with rfl | hq
    · simp only [hp, endAt_fst]
      constructor
      · intro h
        rcases ed_eq_ed.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ht'.2 (Or.inl ⟨ha, hb⟩)
        · exact ht'.2 (Or.inl ⟨hb, ha⟩)
      · intro h
        rcases ed_eq_ed.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ht'.2 (Or.inr ⟨ha, hb⟩)
        · exact ht'.2 (Or.inr ⟨hb, ha⟩)
    · exact (hI.edge_mem ht'.1 ha hb hab).2 q hq
  · apply card_lt_card
    rw [hL']
    exact filter_ssubset.2 ⟨_, ht, by simp⟩

end GraphicTSP.Weighted
