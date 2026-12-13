module

public import GraphicTSP.Covers.SquareFree.Exchange

/-!
# Square-free 2-matchings: independent changes

Locality for Proposition 4.14 (Lemma 4.16). The constraints of a square-free 2-matching inside
an edge set `H` are the degree bounds at the vertices and the triangles and squares of `H`. Two
change sets `A` and `B` are **independent** (`Indep H A B`) when every constraint avoids one of
them.

* `feas4_four`: for `Z`, `A`, `B` inside `H` and independent `A`, `B`,
  `Z ⊕ A ⊕ B` and `Z` are feasible exactly when `Z ⊕ A` and `Z ⊕ B` are (each constraint sees
  the same two of the four sets on both sides).
* `phi_four`: the potential changes additively over independent changes.
* `indep_of_zone` (the radius-three argument): a change set within distance two of `u` is
  independent of any set of `H`-pairs each having a member at distance more than three from
  `u`, because every vertex of a triangle or square of `H` through a pair near `u` is within
  distance three of `u`.
* Independence is symmetric and passes to unions (`Indep.symm`, `Indep.biUnion_left`).
-/

@[expose] public section

namespace GraphicTSP

namespace SquareFree

open Finset

variable {G : MGraph}

/-! ### Constraints -/

/-- The constraints of a square-free 2-matching: degree at a vertex, a triangle, a square. -/
abbrev Con : Type := ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ × ℕ)

/-- `Y` satisfies the constraint `k`. -/
def Sat (Y : Finset (Sym2 ℕ)) : Con → Prop
  | .inl w => edeg Y w ≤ 2
  | .inr (.inl (a, b, c)) => ¬ (s(a, b) ∈ Y ∧ s(b, c) ∈ Y ∧ s(c, a) ∈ Y)
  | .inr (.inr (a, b, c, d)) =>
      a ≠ c → b ≠ d → ¬ (s(a, b) ∈ Y ∧ s(b, c) ∈ Y ∧ s(c, d) ∈ Y ∧ s(d, a) ∈ Y)

/-- The change set `B` avoids the constraint `k`. -/
def Free (B : Finset (Sym2 ℕ)) : Con → Prop
  | .inl w => ∀ e ∈ B, w ∉ e
  | .inr (.inl (a, b, c)) => s(a, b) ∉ B ∧ s(b, c) ∉ B ∧ s(c, a) ∉ B
  | .inr (.inr (a, b, c, d)) => s(a, b) ∉ B ∧ s(b, c) ∉ B ∧ s(c, d) ∉ B ∧ s(d, a) ∉ B

theorem feas4_iff_sat {Y : Finset (Sym2 ℕ)} (hY : Y ⊆ edgeSym G) :
    Feas4 G Y ↔ ∀ k, Sat Y k := by
  constructor
  · intro h k
    rcases k with w | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
    · exact h.deg_le w
    · exact fun ⟨h1, h2, h3⟩ ↦ h.noTri a b c h1 h2 h3
    · exact fun hac hbd ⟨h1, h2, h3, h4⟩ ↦ h.noSq a b c d hac hbd h1 h2 h3 h4
  · intro h
    exact ⟨hY, fun w ↦ h (.inl w), fun a b c h1 h2 h3 ↦ h (.inr (.inl (a, b, c))) ⟨h1, h2, h3⟩,
      fun a b c d hac hbd h1 h2 h3 h4 ↦ h (.inr (.inr (a, b, c, d))) hac hbd ⟨h1, h2, h3, h4⟩⟩

theorem mem_symmDiff_of_notMem {Y B : Finset (Sym2 ℕ)} {e : Sym2 ℕ} (h : e ∉ B) :
    e ∈ symmDiff Y B ↔ e ∈ Y := by
  rw [mem_symmDiff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact h1
    · exact absurd h1 h
  · exact fun h1 ↦ Or.inl ⟨h1, h⟩

/-- A change set that avoids a constraint does not change whether it holds. -/
theorem sat_symmDiff {Y B : Finset (Sym2 ℕ)} {k : Con} (h : Free B k) :
    Sat (symmDiff Y B) k ↔ Sat Y k := by
  rcases k with w | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
  · exact Iff.of_eq (congrArg (· ≤ 2) (edeg_symmDiff_of_forall h))
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [Sat, mem_symmDiff_of_notMem h1, mem_symmDiff_of_notMem h2,
      mem_symmDiff_of_notMem h3]
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [Sat, mem_symmDiff_of_notMem h1, mem_symmDiff_of_notMem h2,
      mem_symmDiff_of_notMem h3, mem_symmDiff_of_notMem h4]

/-! ### Independence -/

/-- `A` and `B` share no constraint of a 2-matching inside `H`: at every vertex one of them has
no pair, and every triangle and every square of `H` avoids one of them. -/
def Indep (H A B : Finset (Sym2 ℕ)) : Prop :=
  (∀ w, (∀ e ∈ A, w ∉ e) ∨ (∀ e ∈ B, w ∉ e)) ∧
  (∀ a b c, s(a, b) ∈ H → s(b, c) ∈ H → s(c, a) ∈ H →
    (s(a, b) ∉ A ∧ s(b, c) ∉ A ∧ s(c, a) ∉ A) ∨ (s(a, b) ∉ B ∧ s(b, c) ∉ B ∧ s(c, a) ∉ B)) ∧
  (∀ a b c d, s(a, b) ∈ H → s(b, c) ∈ H → s(c, d) ∈ H → s(d, a) ∈ H →
    (s(a, b) ∉ A ∧ s(b, c) ∉ A ∧ s(c, d) ∉ A ∧ s(d, a) ∉ A) ∨
      (s(a, b) ∉ B ∧ s(b, c) ∉ B ∧ s(c, d) ∉ B ∧ s(d, a) ∉ B))

variable {H : Finset (Sym2 ℕ)}

theorem Indep.symm {A B : Finset (Sym2 ℕ)} (h : Indep H A B) : Indep H B A :=
  ⟨fun w ↦ (h.1 w).symm, fun a b c h1 h2 h3 ↦ (h.2.1 a b c h1 h2 h3).symm,
    fun a b c d h1 h2 h3 h4 ↦ (h.2.2 a b c d h1 h2 h3 h4).symm⟩

theorem Indep.biUnion_left {ι : Type*} {T : Finset ι}
    {E : ι → Finset (Sym2 ℕ)} {B : Finset (Sym2 ℕ)} (h : ∀ i ∈ T, Indep H (E i) B) :
    Indep H (T.biUnion E) B := by
  refine ⟨fun w ↦ ?_, fun a b c h1 h2 h3 ↦ ?_, fun a b c d h1 h2 h3 h4 ↦ ?_⟩
  · by_cases hB : ∀ e ∈ B, w ∉ e
    · exact Or.inr hB
    · refine Or.inl fun e he ↦ ?_
      obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he
      exact ((h i hi).1 w).resolve_right hB e hei
  · by_cases hB : s(a, b) ∉ B ∧ s(b, c) ∉ B ∧ s(c, a) ∉ B
    · exact Or.inr hB
    · have hi : ∀ i ∈ T, s(a, b) ∉ E i ∧ s(b, c) ∉ E i ∧ s(c, a) ∉ E i :=
        fun i hi ↦ ((h i hi).2.1 a b c h1 h2 h3).resolve_right hB
      refine Or.inl ⟨?_, ?_, ?_⟩ <;> rw [mem_biUnion] <;> rintro ⟨i, hiT, hmem⟩
      · exact (hi i hiT).1 hmem
      · exact (hi i hiT).2.1 hmem
      · exact (hi i hiT).2.2 hmem
  · by_cases hB : s(a, b) ∉ B ∧ s(b, c) ∉ B ∧ s(c, d) ∉ B ∧ s(d, a) ∉ B
    · exact Or.inr hB
    · have hi : ∀ i ∈ T, s(a, b) ∉ E i ∧ s(b, c) ∉ E i ∧ s(c, d) ∉ E i ∧ s(d, a) ∉ E i :=
        fun i hi ↦ ((h i hi).2.2 a b c d h1 h2 h3 h4).resolve_right hB
      refine Or.inl ⟨?_, ?_, ?_, ?_⟩ <;> rw [mem_biUnion] <;> rintro ⟨i, hiT, hmem⟩
      · exact (hi i hiT).1 hmem
      · exact (hi i hiT).2.1 hmem
      · exact (hi i hiT).2.2.1 hmem
      · exact (hi i hiT).2.2.2 hmem

theorem Indep.biUnion_right {ι : Type*} {T : Finset ι}
    {E : ι → Finset (Sym2 ℕ)} {A : Finset (Sym2 ℕ)} (h : ∀ i ∈ T, Indep H A (E i)) :
    Indep H A (T.biUnion E) :=
  (Indep.biUnion_left fun i hi ↦ (h i hi).symm).symm

/-- Independent change sets are disjoint. -/
theorem Indep.disjoint {A B : Finset (Sym2 ℕ)} (h : Indep H A B) : Disjoint A B := by
  rw [disjoint_left]
  intro e heA heB
  induction e using Sym2.ind with
  | _ a b =>
    rcases h.1 a with h1 | h1
    · exact h1 _ heA (Sym2.mem_mk_left _ _)
    · exact h1 _ heB (Sym2.mem_mk_left _ _)

/-- Every constraint is avoided by one of two independent change sets, or holds for every set
inside `H`. -/
theorem Indep.free_or {A B : Finset (Sym2 ℕ)} (h : Indep H A B) (k : Con) :
    Free A k ∨ Free B k ∨ ∀ Y ⊆ H, Sat Y k := by
  rcases k with w | ⟨a, b, c⟩ | ⟨a, b, c, d⟩
  · rcases h.1 w with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · by_cases hH : s(a, b) ∈ H ∧ s(b, c) ∈ H ∧ s(c, a) ∈ H
    · rcases h.2.1 a b c hH.1 hH.2.1 hH.2.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr fun Y hY ⟨h1, h2, h3⟩ ↦ hH ⟨hY h1, hY h2, hY h3⟩)
  · by_cases hH : s(a, b) ∈ H ∧ s(b, c) ∈ H ∧ s(c, d) ∈ H ∧ s(d, a) ∈ H
    · rcases h.2.2 a b c d hH.1 hH.2.1 hH.2.2.1 hH.2.2.2 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr fun Y hY _ _ ⟨h1, h2, h3, h4⟩ ↦
        hH ⟨hY h1, hY h2, hY h3, hY h4⟩)

theorem symmDiff_subset_of {Y B : Finset (Sym2 ℕ)} (hY : Y ⊆ H) (hB : B ⊆ H) :
    symmDiff Y B ⊆ H :=
  symmDiff_le_sup.trans (union_subset hY hB)

/-- **The four-set lemma** (Lemma 4.16(i)): for independent changes inside `H`, the sets
`Z ⊕ A ⊕ B` and `Z` are feasible exactly when `Z ⊕ A` and `Z ⊕ B` are. -/
theorem feas4_four {Z A B : Finset (Sym2 ℕ)} (hH : H ⊆ edgeSym G) (hZ : Z ⊆ H) (hA : A ⊆ H)
    (hB : B ⊆ H) (hi : Indep H A B) :
    (Feas4 G (symmDiff (symmDiff Z A) B) ∧ Feas4 G Z) ↔
      (Feas4 G (symmDiff Z A) ∧ Feas4 G (symmDiff Z B)) := by
  have hZA := symmDiff_subset_of hZ hA
  have hZB := symmDiff_subset_of hZ hB
  have hZAB := symmDiff_subset_of hZA hB
  rw [feas4_iff_sat (hZAB.trans hH), feas4_iff_sat (hZ.trans hH), feas4_iff_sat (hZA.trans hH),
    feas4_iff_sat (hZB.trans hH)]
  have hcomm : symmDiff (symmDiff Z A) B = symmDiff (symmDiff Z B) A := symmDiff_right_comm _ _ _
  have key : ∀ k, ((Sat (symmDiff (symmDiff Z A) B) k ↔ Sat (symmDiff Z A) k) ∧
      (Sat Z k ↔ Sat (symmDiff Z B) k)) ∨
      ((Sat (symmDiff (symmDiff Z A) B) k ↔ Sat (symmDiff Z B) k) ∧
      (Sat Z k ↔ Sat (symmDiff Z A) k)) := by
    intro k
    rcases hi.free_or k with h | h | h
    · right
      rw [hcomm]
      exact ⟨sat_symmDiff h, (sat_symmDiff h).symm⟩
    · left
      exact ⟨sat_symmDiff h, (sat_symmDiff h).symm⟩
    · left
      exact ⟨iff_of_true (h _ hZAB) (h _ hZA), iff_of_true (h _ hZ) (h _ hZB)⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> rcases key k with ⟨a, b⟩ | ⟨a, b⟩
    · exact a.1 (h1 k)
    · exact b.1 (h2 k)
    · exact b.1 (h2 k)
    · exact a.1 (h1 k)
  · rintro ⟨h1, h2⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> rcases key k with ⟨a, b⟩ | ⟨a, b⟩
    · exact a.2 (h1 k)
    · exact a.2 (h2 k)
    · exact b.2 (h2 k)
    · exact b.2 (h1 k)

/-! ### The potential under independent changes -/

theorem inter_symmDiff {Y B O : Finset (Sym2 ℕ)} :
    symmDiff Y B ∩ O = symmDiff (Y ∩ O) (B ∩ O) := by
  ext e
  simp only [mem_inter, mem_symmDiff]
  tauto

theorem edeg_inter_symmDiff {Y B O : Finset (Sym2 ℕ)} {w : ℕ} (h : ∀ e ∈ B, w ∉ e) :
    edeg (symmDiff Y B ∩ O) w = edeg (Y ∩ O) w := by
  rw [inter_symmDiff]
  exact edeg_symmDiff_of_forall fun e he ↦ h e (mem_inter.1 he).1

theorem card_filter_four {V : Finset ℕ} {p₁ p₂ p₃ p₄ : ℕ → Prop} [DecidablePred p₁]
    [DecidablePred p₂] [DecidablePred p₃] [DecidablePred p₄]
    (h : ∀ w, ((p₁ w ↔ p₃ w) ∧ (p₂ w ↔ p₄ w)) ∨ ((p₁ w ↔ p₄ w) ∧ (p₂ w ↔ p₃ w))) :
    (V.filter p₁).card + (V.filter p₂).card = (V.filter p₃).card + (V.filter p₄).card := by
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun w _ ↦ ?_
  rcases h w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2]
  · simp only [h1, h2]
    omega

/-- **The potential is additive** over independent changes (Lemma 4.16(ii)). -/
theorem phi_four {O Z A B : Finset (Sym2 ℕ)} (hi : Indep H A B) :
    phi G O (symmDiff (symmDiff Z A) B) + phi G O Z =
      phi G O (symmDiff Z A) + phi G O (symmDiff Z B) := by
  unfold phi
  have h1 : (symmDiff (symmDiff Z A) B ∩ O).card + (Z ∩ O).card =
      (symmDiff Z A ∩ O).card + (symmDiff Z B ∩ O).card := by
    rw [inter_symmDiff, inter_symmDiff, inter_symmDiff]
    exact card_symmDiff_symmDiff _ (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left hi.disjoint))
  have h2 := card_filter_four (V := vset G)
    (p₁ := fun w ↦ edeg (symmDiff (symmDiff Z A) B ∩ O) w = 2)
    (p₂ := fun w ↦ edeg (Z ∩ O) w = 2) (p₃ := fun w ↦ edeg (symmDiff Z A ∩ O) w = 2)
    (p₄ := fun w ↦ edeg (symmDiff Z B ∩ O) w = 2) (fun w ↦ by
      rcases hi.1 w with hA | hB
      · right
        rw [symmDiff_right_comm, edeg_inter_symmDiff hA, edeg_inter_symmDiff hA]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · left
        rw [edeg_inter_symmDiff hB, edeg_inter_symmDiff hB]
        exact ⟨Iff.rfl, Iff.rfl⟩)
  omega

/-! ### The radius-three argument -/

/-- **Locality** (Lemma 4.16(iii)): a change set within distance two of `u` is independent of a
set of `H`-pairs each having a member at distance more than three from `u`. -/
theorem indep_of_zone {A B : Finset (Sym2 ℕ)} {u : ℕ} (hA : ∀ e ∈ A, ∀ y ∈ e, Near H 2 u y)
    (hBH : B ⊆ H) (hB : ∀ f ∈ B, ∃ y ∈ f, ¬ Near H 3 u y) : Indep H A B := by
  -- a pair of `B` cannot have both members near `u`
  have hfar : ∀ x y, Near H 3 u x → Near H 3 u y → s(x, y) ∉ B := by
    intro x y hx hy hxy
    obtain ⟨z, hz, hnz⟩ := hB _ hxy
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact hnz hx
    · exact hnz hy
  have h2 : ∀ x y, s(x, y) ∈ A → Near H 2 u x ∧ Near H 2 u y :=
    fun x y h ↦ ⟨hA _ h x (Sym2.mem_mk_left _ _), hA _ h y (Sym2.mem_mk_right _ _)⟩
  have h3 : ∀ {x}, Near H 2 u x → Near H 3 u x := fun h ↦ h.succ
  have hstep : ∀ {x z}, Near H 2 u x → s(x, z) ∈ H → Near H 3 u z := fun h hz ↦ h.step hz
  refine ⟨fun w ↦ ?_, fun a b c hab hbc hca ↦ ?_, fun a b c d hab hbc hcd hda ↦ ?_⟩
  · by_cases hw : ∃ e ∈ A, w ∈ e
    · obtain ⟨e, he, hwe⟩ := hw
      have hw2 := hA e he w hwe
      refine Or.inr fun f hf hwf ↦ ?_
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 hwf
      exact hfar w z (h3 hw2) (hstep hw2 (hBH hf)) hf
    · push Not at hw
      exact Or.inl hw
  · by_cases hAt : s(a, b) ∈ A ∨ s(b, c) ∈ A ∨ s(c, a) ∈ A
    · have hall : Near H 3 u a ∧ Near H 3 u b ∧ Near H 3 u c := by
        rcases hAt with h | h | h
        · obtain ⟨ha, hb⟩ := h2 _ _ h
          exact ⟨h3 ha, h3 hb, hstep hb hbc⟩
        · obtain ⟨hb, hc⟩ := h2 _ _ h
          exact ⟨hstep hc hca, h3 hb, h3 hc⟩
        · obtain ⟨hc, ha⟩ := h2 _ _ h
          exact ⟨h3 ha, hstep ha hab, h3 hc⟩
      obtain ⟨ha, hb, hc⟩ := hall
      exact Or.inr ⟨hfar _ _ ha hb, hfar _ _ hb hc, hfar _ _ hc ha⟩
    · push Not at hAt
      exact Or.inl hAt
  · have had : s(a, d) ∈ H := by rwa [Sym2.eq_swap]
    have hba : s(b, a) ∈ H := by rwa [Sym2.eq_swap]
    have hcb : s(c, b) ∈ H := by rwa [Sym2.eq_swap]
    have hdc : s(d, c) ∈ H := by rwa [Sym2.eq_swap]
    by_cases hAt : s(a, b) ∈ A ∨ s(b, c) ∈ A ∨ s(c, d) ∈ A ∨ s(d, a) ∈ A
    · have hall : Near H 3 u a ∧ Near H 3 u b ∧ Near H 3 u c ∧ Near H 3 u d := by
        rcases hAt with h | h | h | h
        · obtain ⟨ha, hb⟩ := h2 _ _ h
          exact ⟨h3 ha, h3 hb, hstep hb hbc, hstep ha had⟩
        · obtain ⟨hb, hc⟩ := h2 _ _ h
          exact ⟨hstep hb hba, h3 hb, h3 hc, hstep hc hcd⟩
        · obtain ⟨hc, hd⟩ := h2 _ _ h
          exact ⟨hstep hd hda, hstep hc hcb, h3 hc, h3 hd⟩
        · obtain ⟨hd, ha⟩ := h2 _ _ h
          exact ⟨h3 ha, hstep ha hab, hstep hd hdc, h3 hd⟩
      obtain ⟨ha, hb, hc, hd⟩ := hall
      exact Or.inr ⟨hfar _ _ ha hb, hfar _ _ hb hc, hfar _ _ hc hd, hfar _ _ hd ha⟩
    · push Not at hAt
      exact Or.inl hAt

end SquareFree

end GraphicTSP
