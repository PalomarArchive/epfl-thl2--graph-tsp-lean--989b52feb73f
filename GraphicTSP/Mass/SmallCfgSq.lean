module

public import GraphicTSP.Mass.SmallCfgUnit
public import GraphicTSP.Found.Graph.Euler

/-!
# The shape of a doubled pendant edge on a square

A cycle decomposition with constituents of lengths `2, 4` on five actual vertices (Lemma 8.14,
the doubled pendant edge on a square with one repeated visit) is a digon `a z` and a
square `b₀ b₁ b₂ b₃` with `b₀ = a` and `z` off the square (`Shape24`, `exists_shape`).

The realization of a selection saves one edge when the selected steps at `z` are odd (the digon
is half selected) or when those at `b₁` and `b₃` together are odd (an odd number of square steps
is selected: `swSel_sq`, `sum_mult_four_odd`).
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets Finset

variable {Gx : MGraph} {t : ℕ}

/-! ### Selected steps on one constituent -/

theorem swSel_single (σ : ℕ → Bool) (v off : ℕ) (c : List ℕ × List ℕ) :
    swSel t σ v off [c] = (List.range c.1.length).countP (fun p ↦ Circle.sel t off σ p &&
      (Circle.pos c.1 p == v || Circle.pos c.1 ((p + 1) % c.1.length) == v)) := by
  simp [swSel]

theorem swSel_pair (σ : ℕ → Bool) (v off : ℕ) (c₁ c₂ : List ℕ × List ℕ) :
    swSel t σ v off [c₁, c₂] = swSel t σ v off [c₁] + swSel t σ v (off + c₁.1.length) [c₂] := by
  simp [swSel]

theorem size_swMult_pair (σ : ℕ → Bool) (off : ℕ) {c₁ c₂ : List ℕ × List ℕ}
    (h₁ : CycOK Gx c₁.1 c₁.2) :
    Gx.size (swMult Gx t σ off [c₁, c₂]) = Gx.size (swMult Gx t σ off [c₁]) +
      Gx.size (swMult Gx t σ (off + c₁.1.length) [c₂]) := by
  rw [size_swMult_cons σ off c₁ _ h₁, size_swMult_cons σ off c₁ _ h₁, swMult_nil]
  simp [MGraph.size]

theorem cfg_getD_mem {l : List ℕ} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- No selected step of a constituent meets a vertex off it. -/
theorem swSel_not_mem (σ : ℕ → Bool) (off : ℕ) {c : List ℕ × List ℕ} {v : ℕ} (hv : v ∉ c.1) :
    swSel t σ v off [c] = 0 := by
  rw [swSel_single]
  refine List.countP_eq_zero.2 fun p hp ↦ ?_
  have hp' := List.mem_range.1 hp
  have hl : 0 < c.1.length := by omega
  have h1 : Circle.pos c.1 p ≠ v := fun h ↦ hv (h ▸ cfg_getD_mem hp')
  have h2 : Circle.pos c.1 ((p + 1) % c.1.length) ≠ v := fun h ↦
    hv (h ▸ cfg_getD_mem (Nat.mod_lt _ hl))
  simp [h1, h2]

/-- **The square**: the steps selected at two opposite vertices together are all the selected
steps. -/
theorem swSel_sq (σ : ℕ → Bool) (off : ℕ) {c : List ℕ × List ℕ} {s₀ s₁ s₂ s₃ : ℕ}
    (hc : c.1 = [s₀, s₁, s₂, s₃]) (hnd : [s₀, s₁, s₂, s₃].Nodup) :
    swSel t σ s₀ off [c] + swSel t σ s₂ off [c] = (List.range 4).countP (Circle.sel t off σ) ∧
      swSel t σ s₁ off [c] + swSel t σ s₃ off [c] =
        (List.range 4).countP (Circle.sel t off σ) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩ := hnd
  rw [swSel_single, swSel_single, swSel_single, swSel_single, hc]
  simp only [List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.countP_append, List.countP_cons, List.countP_nil]
  simp [Circle.pos, h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03,
    Ne.symm h12, Ne.symm h13, Ne.symm h23]
  omega

/-- A digon with an odd number of selected steps at a vertex is realized by one edge. -/
theorem disc_dg (hG : Gx.WF) (σ : ℕ → Bool) (off : ℕ) {c : List ℕ × List ℕ} {v : ℕ}
    (hc : CycOK Gx c.1 c.2) (hl : c.1.length = 2) (h : swSel t σ v off [c] % 2 = 1) :
    Gx.size (swMult Gx t σ off [c]) + 1 ≤ 2 := by
  have := size_swMult_disc3 hG σ v off [c] (fun c' hc' ↦ by
    rw [List.mem_singleton.1 hc']; exact ⟨hc, by omega⟩) h
  simpa [swLen, hl] using this

/-- A square with an odd number of selected steps is realized by three edges. -/
theorem disc_sq (σ : ℕ → Bool) (off : ℕ) {c : List ℕ × List ℕ} (hc : CycOK Gx c.1 c.2)
    (hl : c.1.length = 4) (h : (List.range 4).countP (Circle.sel t off σ) % 2 = 1) :
    Gx.size (swMult Gx t σ off [c]) + 1 ≤ 4 := by
  rw [size_swMult_cons σ off c [] hc, swMult_nil, hl]
  have := sum_mult_four_odd _ h
  simp only [MGraph.size, Pi.zero_apply, Finset.sum_const_zero, add_zero]
  exact this

theorem size_single_le (σ : ℕ → Bool) (off : ℕ) {c : List ℕ × List ℕ} (hc : CycOK Gx c.1 c.2)
    (hl : c.1.length ≤ 4) : Gx.size (swMult Gx t σ off [c]) ≤ c.1.length := by
  have := size_swMult_le (t := t) σ off [c] fun c' hc' ↦ by
    rw [List.mem_singleton.1 hc']; exact ⟨hc, hl⟩
  simpa [swLen] using this

/-- Consecutive positions of a constituent are adjacent in the host graph. -/
theorem cyc_adj {c : List ℕ × List ℕ} (hc : CycOK Gx c.1 c.2) {i : ℕ} (hi : i < c.1.length) :
    Gx.Adj (Circle.pos c.1 i) (Circle.pos c.1 ((i + 1) % c.1.length)) := by
  have hlt := hc.lt i hi
  refine ⟨⟨_, hlt⟩, ?_⟩
  have he : Gx.ends ⟨_, hlt⟩ = Gx.edges.getD (c.2.getD i 0) (0, 0) := by
    rw [MGraph.ends, List.get_eq_getElem, List.getD_eq_getElem _ _ hlt]
  rw [Joins, he]
  exact hc.ends i hi

/-! ### The shape -/

/-- The steps selected at two vertices make up the selected steps of the square `sq`. -/
def SqQ (t : ℕ) (sq : List ℕ × List ℕ) (u v : ℕ) : Prop :=
  ∀ σ off, swSel t σ u off [sq] + swSel t σ v off [sq] = (List.range 4).countP (Circle.sel t off σ)

theorem SqQ.symm {sq : List ℕ × List ℕ} {u v : ℕ} (h : SqQ t sq u v) : SqQ t sq v u :=
  fun σ off ↦ by rw [add_comm]; exact h σ off

/-- The square `b₀ b₁ b₂ b₃` (up to rotation). -/
def SqR (Gx : MGraph) (t : ℕ) (sq : List ℕ × List ℕ) (b₀ b₁ b₂ b₃ : ℕ) : Prop :=
  [b₀, b₁, b₂, b₃].Nodup ∧ (∀ v, v ∈ sq.1 ↔ v = b₀ ∨ v = b₁ ∨ v = b₂ ∨ v = b₃) ∧
    (Gx.Adj b₀ b₁ ∧ Gx.Adj b₁ b₂ ∧ Gx.Adj b₂ b₃ ∧ Gx.Adj b₃ b₀) ∧ SqQ t sq b₀ b₂ ∧ SqQ t sq b₁ b₃

theorem SqR.rot {sq : List ℕ × List ℕ} {b₀ b₁ b₂ b₃ : ℕ} (h : SqR Gx t sq b₀ b₁ b₂ b₃) :
    SqR Gx t sq b₁ b₂ b₃ b₀ := by
  obtain ⟨hnd, hm, ⟨a1, a2, a3, a4⟩, q1, q2⟩ := h
  refine ⟨?_, fun v ↦ by rw [hm]; tauto, ⟨a2, a3, a4, a1⟩, q2, q1.symm⟩
  have : [b₁, b₂, b₃, b₀] = [b₀, b₁, b₂, b₃].rotate 1 := rfl
  rw [this]
  exact (List.rotate_perm _ 1).nodup_iff.2 hnd

theorem exists_sqR {sq : List ℕ × List ℕ} {b₀ b₁ b₂ b₃ a : ℕ} (h : SqR Gx t sq b₀ b₁ b₂ b₃)
    (ha : a ∈ sq.1) : ∃ c₁ c₂ c₃, SqR Gx t sq a c₁ c₂ c₃ := by
  rcases (h.2.1 a).1 ha with rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, h⟩
  · exact ⟨_, _, _, h.rot⟩
  · exact ⟨_, _, _, h.rot.rot⟩
  · exact ⟨_, _, _, h.rot.rot.rot⟩

theorem sqR_of {sq : List ℕ × List ℕ} (hc : CycOK Gx sq.1 sq.2) {s₀ s₁ s₂ s₃ : ℕ}
    (hs : sq.1 = [s₀, s₁, s₂, s₃]) (hnd : [s₀, s₁, s₂, s₃].Nodup) : SqR Gx t sq s₀ s₁ s₂ s₃ := by
  have hl : sq.1.length = 4 := by rw [hs]; rfl
  have adj : ∀ i < 4, Gx.Adj (Circle.pos sq.1 i) (Circle.pos sq.1 ((i + 1) % 4)) := fun i hi ↦ by
    have := cyc_adj hc (i := i) (by omega)
    rwa [hl] at this
  refine ⟨hnd, fun v ↦ by rw [hs]; simp, ⟨?_, ?_, ?_, ?_⟩,
    fun σ off ↦ (swSel_sq σ off hs hnd).1, fun σ off ↦ (swSel_sq σ off hs hnd).2⟩
  · simpa [Circle.pos, hs] using adj 0 (by norm_num)
  · simpa [Circle.pos, hs] using adj 1 (by norm_num)
  · simpa [Circle.pos, hs] using adj 2 (by norm_num)
  · simpa [Circle.pos, hs] using adj 3 (by norm_num)

/-- **The shape of a doubled pendant edge on a square**: the actual vertices `z, b₀, …, b₃`, the
square `b₀ b₁ b₂ b₃` and the digon `z b₀` in the host graph, and the discounts of the
realization. -/
structure Shape24 (Gx : MGraph) (t : ℕ) (D : List (List ℕ × List ℕ)) (V : List ℕ)
    (z b₀ b₁ b₂ b₃ : ℕ) : Prop where
  nodup : [z, b₀, b₁, b₂, b₃].Nodup
  mem : ∀ v, v ∈ V ↔ v = z ∨ v = b₀ ∨ v = b₁ ∨ v = b₂ ∨ v = b₃
  adj : Gx.Adj b₀ b₁ ∧ Gx.Adj b₁ b₂ ∧ Gx.Adj b₂ b₃ ∧ Gx.Adj b₃ b₀ ∧ Gx.Adj z b₀
  size : ∀ σ, Gx.size (swMult Gx t σ 0 D) ≤ 6
  disc : ∀ σ, swSel t σ z 0 D % 2 = 1 ∨ (swSel t σ b₁ 0 D + swSel t σ b₃ 0 D) % 2 = 1 →
    Gx.size (swMult Gx t σ 0 D) + 1 ≤ 6

/-- A digon and a square in either order. -/
theorem split24 {D : List (List ℕ × List ℕ)} (hD : ∀ c ∈ D, CycOK Gx c.1 c.2)
    (hlen : (D.map fun c ↦ c.1.length).Perm [2, 4]) :
    ∃ dg sq : List ℕ × List ℕ, ∃ od os : ℕ, dg.1.length = 2 ∧ sq.1.length = 4 ∧
      (∀ c, c ∈ D ↔ c = dg ∨ c = sq) ∧
      (∀ σ v, swSel t σ v 0 D = swSel t σ v od [dg] + swSel t σ v os [sq]) ∧
      ∀ σ, Gx.size (swMult Gx t σ 0 D) =
        Gx.size (swMult Gx t σ od [dg]) + Gx.size (swMult Gx t σ os [sq]) := by
  have h2 : D.length = 2 := by simpa using hlen.length_eq
  match D, h2, hD, hlen with
  | [c₁, c₂], _, hD, hlen =>
    have hc₁ := hD c₁ (by simp)
    have hc₂ := hD c₂ (by simp)
    have hm₁ : c₁.1.length ∈ [2, 4] := hlen.subset (by simp)
    have hm₂ : c₂.1.length ∈ [2, 4] := hlen.subset (by simp)
    have hs := hlen.sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
    rcases hm₁ with h₁ | h₁
    · refine ⟨c₁, c₂, 0, 2, h₁, by omega, fun c ↦ by simp, fun σ v ↦ ?_, fun σ ↦ ?_⟩
      · rw [swSel_pair, h₁]
      · rw [size_swMult_pair σ 0 hc₁, h₁]
    · refine ⟨c₂, c₁, 4, 0, by omega, h₁, fun c ↦ by simp [or_comm], fun σ v ↦ ?_,
        fun σ ↦ ?_⟩
      · rw [swSel_pair, h₁, add_comm]
      · rw [size_swMult_pair σ 0 hc₁, h₁, add_comm]

theorem exists_two_list {l : List ℕ} (h : l.length = 2) : ∃ u₀ u₁, l = [u₀, u₁] := by
  match l, h with
  | [u₀, u₁], _ => exact ⟨u₀, u₁, rfl⟩

theorem exists_four_list {l : List ℕ} (h : l.length = 4) : ∃ s₀ s₁ s₂ s₃, l = [s₀, s₁, s₂, s₃] := by
  match l, h with
  | [s₀, s₁, s₂, s₃], _ => exact ⟨s₀, s₁, s₂, s₃, rfl⟩

/-- **The shape exists** for a decomposition into a digon and a square on five actual
vertices. -/
theorem exists_shape (hG : Gx.WF) {V : List ℕ} {D : List (List ℕ × List ℕ)}
    (hD : SWOK Gx V D) (hcov : ∀ v ∈ V, ∃ c ∈ D, v ∈ c.1) (hnd : ∀ c ∈ D, c.1.Nodup)
    (hlen : (D.map fun c ↦ c.1.length).Perm [2, 4]) (hV : V.length = 5) :
    ∃ z b₀ b₁ b₂ b₃, Shape24 Gx t D V z b₀ b₁ b₂ b₃ := by
  obtain ⟨dg, sq, od, os, hl2, hl4, hmemD, hsel, hsize⟩ := split24 (t := t) hD.cyc hlen
  have hdgD : dg ∈ D := (hmemD dg).2 (Or.inl rfl)
  have hsqD : sq ∈ D := (hmemD sq).2 (Or.inr rfl)
  have hcdg := hD.cyc dg hdgD
  have hcsq := hD.cyc sq hsqD
  obtain ⟨u₀, u₁, hu⟩ := exists_two_list hl2
  obtain ⟨s₀, s₁, s₂, s₃, hs⟩ := exists_four_list hl4
  have hund : u₀ ≠ u₁ := by
    have := hnd dg hdgD
    rw [hu] at this
    simpa using this
  have hsnd : [s₀, s₁, s₂, s₃].Nodup := hs ▸ hnd sq hsqD
  have hR : SqR Gx t sq s₀ s₁ s₂ s₃ := sqR_of hcsq hs hsnd
  have hVsub : ∀ c ∈ D, ∀ v ∈ c.1, v ∈ V := hD.sub
  have hcovV : ∀ v ∈ V, v ∈ dg.1 ∨ v ∈ sq.1 := fun v hv ↦ by
    obtain ⟨c, hc, hvc⟩ := hcov v hv
    rcases (hmemD c).1 hc with rfl | rfl
    · exact Or.inl hvc
    · exact Or.inr hvc
  -- exactly one vertex of the digon is on the square
  have hdg_mem : ∀ v, v ∈ dg.1 ↔ v = u₀ ∨ v = u₁ := fun v ↦ by rw [hu]; simp
  have hone : (u₀ ∈ sq.1 ∧ u₁ ∉ sq.1) ∨ (u₁ ∈ sq.1 ∧ u₀ ∉ sq.1) := by
    by_cases h0 : u₀ ∈ sq.1 <;> by_cases h1 : u₁ ∈ sq.1
    · exfalso
      have hsub : V ⊆ sq.1 := fun v hv ↦ by
        rcases hcovV v hv with h | h
        · rcases (hdg_mem v).1 h with rfl | rfl <;> assumption
        · exact h
      have := hD.nodup.length_le_of_subset hsub
      omega
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h1, h0⟩
    · exfalso
      have hn : (u₀ :: u₁ :: sq.1).Nodup := by
        refine List.nodup_cons.2 ⟨by simp [hund, h0], List.nodup_cons.2 ⟨h1, hnd sq hsqD⟩⟩
      have hsub : (u₀ :: u₁ :: sq.1) ⊆ V := by
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hv
        · exact hVsub dg hdgD _ (by rw [hu]; simp)
        · exact hVsub dg hdgD _ (by rw [hu]; simp)
        · exact hVsub sq hsqD v hv
      have := hn.length_le_of_subset hsub
      simp only [List.length_cons, hl4] at this
      omega
  -- name the pendant vertex `z` and its neighbor `a` on the square
  obtain ⟨z, a, haz, hzsq, hasq, hdgm, hzdg⟩ : ∃ z a, a ≠ z ∧ z ∉ sq.1 ∧ a ∈ sq.1 ∧
      (∀ v, v ∈ dg.1 ↔ v = a ∨ v = z) ∧ Gx.Adj z a := by
    have h01 := cyc_adj hcdg (i := 0) (by omega)
    simp only [hu, Circle.pos, List.length_cons, List.length_nil] at h01
    simp only [List.getD_cons_zero, zero_add, List.getD_cons_succ] at h01
    rcases hone with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · exact ⟨u₁, u₀, hund, h1, h0, fun v ↦ by rw [hdg_mem], h01.symm⟩
    · exact ⟨u₀, u₁, Ne.symm hund, h0, h1, fun v ↦ by rw [hdg_mem]; tauto, h01⟩
  obtain ⟨b₁, b₂, b₃, hRb⟩ := exists_sqR hR hasq
  obtain ⟨hbnd, hbm, ⟨a01, a12, a23, a30⟩, -, hQ⟩ := hRb
  have hzb : ∀ v, v = a ∨ v = b₁ ∨ v = b₂ ∨ v = b₃ → v ≠ z := fun v hv h ↦
    hzsq ((hbm v).2 hv |> fun h' ↦ h ▸ h')
  have hb1 : b₁ ∉ dg.1 := by
    rw [hdgm]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hbnd
    exact fun h ↦ h.elim (fun h ↦ hbnd.1.1 h.symm) (hzb b₁ (by tauto))
  have hb3 : b₃ ∉ dg.1 := by
    rw [hdgm]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hbnd
    exact fun h ↦ h.elim (fun h ↦ hbnd.1.2.2 h.symm) (hzb b₃ (by tauto))
  refine ⟨z, a, b₁, b₂, b₃, ⟨?_, fun v ↦ ?_, ⟨a01, a12, a23, a30, hzdg⟩, fun σ ↦ ?_,
    fun σ h ↦ ?_⟩⟩
  · refine List.nodup_cons.2 ⟨fun h ↦ ?_, hbnd⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    exact hzb z (by tauto) rfl
  · constructor
    · intro hv
      rcases hcovV v hv with h | h
      · rcases (hdgm v).1 h with h | h <;> tauto
      · rcases (hbm v).1 h with h | h | h | h <;> tauto
    · intro hv
      rcases hv with rfl | hv
      · exact hVsub dg hdgD _ ((hdgm _).2 (Or.inr rfl))
      · exact hVsub sq hsqD _ ((hbm v).2 hv)
  · rw [hsize]
    have := size_single_le (t := t) σ od hcdg (by omega)
    have := size_single_le (t := t) σ os hcsq (by omega)
    omega
  · rw [hsize]
    have hd2 := size_single_le (t := t) σ od hcdg (by omega)
    have hs4 := size_single_le (t := t) σ os hcsq (by omega)
    rw [hl2] at hd2
    rw [hl4] at hs4
    rcases h with h | h
    · rw [hsel, swSel_not_mem σ os hzsq, add_zero] at h
      have := disc_dg hG σ od hcdg hl2 h
      omega
    · rw [hsel, hsel, swSel_not_mem σ od hb1, swSel_not_mem σ od hb3, zero_add, zero_add,
        hQ σ os] at h
      have := disc_sq σ os hcsq hl4 h
      omega

end GraphicTSP.Mass.SmallCfg
