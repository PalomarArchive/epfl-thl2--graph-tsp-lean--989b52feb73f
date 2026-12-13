module

public import GraphicTSP.Mass.SmallCfgCore
public import GraphicTSP.Mass.SmallUnitStepD12

/-!
# The rows of the exact table of a small configuration (Lemma 8.12)

At a unit `x` whose cycle decomposition `sdD G C x` (`decomp` of the walk, Lemma 8.1, as in
`sdLens`) has constituents of length at most four:

* sizes of the split-walk realization: at most `k` (`size_swMult_le`), and at most `k − 1` when
  the selected steps at some vertex are odd and every constituent has length at most three
  (`size_swMult_disc3`: such a constituent is neither empty nor full, `sum_mult_le_three_sub`);
  a square with an odd number of selected steps saves one (`sum_mult_four_odd`);
* **`unit_rows`**: one closed selection `σ*` such that every even prescription `X` of the
  boundary of the piece costs at most `k + F − (k − s)`, with `s` the realization size of a
  selection whose selected steps differ in parity from those of `σ*` exactly at `X`.
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets Finset

variable {Gx : MGraph} {t : ℕ}

/-! ### Sizes of the split-walk realization -/

theorem size_swMult_cons (σ : ℕ → Bool) (off : ℕ) (c : List ℕ × List ℕ)
    (D : List (List ℕ × List ℕ)) (hc : CycOK Gx c.1 c.2) :
    Gx.size (swMult Gx t σ off (c :: D)) =
      (∑ i ∈ range c.1.length, Circle.mult c.1.length (Circle.sel t off σ) i) +
        Gx.size (swMult Gx t σ (off + c.1.length) D) := by
  rw [swMult_cons, MGraph.size_add, hc.size_lift]

theorem sum_mult_four (y : ℕ → Bool) : ∑ i ∈ range 4, Circle.mult 4 y i ≤ 4 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Circle.mult, List.range_succ,
    List.range_zero, List.nil_append, List.countP_append, List.countP_cons, List.countP_nil,
    List.all_append, List.all_cons, List.all_nil]
  cases y 0 <;> cases y 1 <;> cases y 2 <;> cases y 3 <;> decide

/-- A square with an odd number of selected steps is realized by three edges. -/
theorem sum_mult_four_odd (y : ℕ → Bool) (h : (List.range 4).countP y % 2 = 1) :
    ∑ i ∈ range 4, Circle.mult 4 y i + 1 ≤ 4 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.countP_append,
    List.countP_cons, List.countP_nil] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Circle.mult, List.range_succ,
    List.range_zero, List.nil_append, List.countP_append, List.countP_cons, List.countP_nil,
    List.all_append, List.all_cons, List.all_nil]
  cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> cases h3 : y 3 <;>
    simp only [h0, h1, h2, h3] at h <;> simp_all

theorem sum_mult_le_four {k : ℕ} (hk : k ≤ 4) (y : ℕ → Bool) :
    ∑ i ∈ range k, Circle.mult k y i ≤ k := by
  rcases Nat.lt_or_ge k 4 with h | h
  · exact sum_mult_le_three (by omega) y
  · obtain rfl : k = 4 := by omega
    exact sum_mult_four y

/-- The realization has size at most `k` when every constituent has length at most four. -/
theorem size_swMult_le (σ : ℕ → Bool) : ∀ (off : ℕ) (D : List (List ℕ × List ℕ)),
    (∀ c ∈ D, CycOK Gx c.1 c.2 ∧ c.1.length ≤ 4) → Gx.size (swMult Gx t σ off D) ≤ swLen D
  | off, [], _ => by rw [swMult_nil]; simp [MGraph.size, swLen]
  | off, c :: D, h => by
    rw [size_swMult_cons σ off c D (h c List.mem_cons_self).1, swLen_cons]
    have h1 := sum_mult_le_four (h c List.mem_cons_self).2 (Circle.sel t off σ)
    have h2 := size_swMult_le σ (off + c.1.length) D fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    omega

/-- A constituent with an odd number of selected steps at a vertex is neither empty nor full. -/
theorem sel_mixed {c : List ℕ × List ℕ} (hc : CycOK Gx c.1 c.2) (hG : Gx.WF) {off x : ℕ}
    {σ : ℕ → Bool} (h : ((List.range c.1.length).countP fun p ↦ Circle.sel t off σ p &&
      (Circle.pos c.1 p == x || Circle.pos c.1 ((p + 1) % c.1.length) == x)) % 2 = 1) :
    (∃ i < c.1.length, Circle.sel t off σ i = true) ∧
      ∃ i < c.1.length, Circle.sel t off σ i = false := by
  constructor
  · by_contra hno
    push Not at hno
    have : ((List.range c.1.length).countP fun p ↦ Circle.sel t off σ p &&
        (Circle.pos c.1 p == x || Circle.pos c.1 ((p + 1) % c.1.length) == x)) = 0 :=
      List.countP_eq_zero.2 fun p hp ↦ by
        have := hno p (List.mem_range.1 hp)
        simp [Bool.eq_false_iff.2 this]
    omega
  · by_contra hno
    push Not at hno
    have hall : ∀ p ∈ List.range c.1.length, Circle.sel t off σ p = true :=
      fun p hp ↦ by simpa using hno p (List.mem_range.1 hp)
    have e : ((List.range c.1.length).countP fun p ↦ Circle.sel t off σ p &&
        (Circle.pos c.1 p == x || Circle.pos c.1 ((p + 1) % c.1.length) == x)) =
        Pend.degL (swSteps c) x := by
      rw [Pend.degL, swSteps, List.countP_map]
      refine List.countP_congr fun p hp ↦ ?_
      simp [hall p hp]
    rw [e] at h
    obtain ⟨r, hr⟩ := Pend.even_degL_swSteps hc hG x
    omega

/-- **The central discount** (constituents of length at most three): an odd number of selected
steps at some vertex saves one edge. -/
theorem size_swMult_disc3 (hG : Gx.WF) (σ : ℕ → Bool) (x : ℕ) :
    ∀ (off : ℕ) (D : List (List ℕ × List ℕ)), (∀ c ∈ D, CycOK Gx c.1 c.2 ∧ c.1.length ≤ 3) →
      swSel t σ x off D % 2 = 1 → Gx.size (swMult Gx t σ off D) + 1 ≤ swLen D
  | off, [], _, h => by simp [swSel] at h
  | off, c :: D, hD, h => by
    have hc := hD c List.mem_cons_self
    have hD' : ∀ c' ∈ D, CycOK Gx c'.1 c'.2 ∧ c'.1.length ≤ 3 :=
      fun c' hc' ↦ hD c' (List.mem_cons_of_mem _ hc')
    rw [size_swMult_cons σ off c D hc.1, swLen_cons]
    rw [swSel] at h
    have hrest := size_swMult_le (t := t) σ (off + c.1.length) D fun c' hc' ↦
      ⟨(hD' c' hc').1, by have := (hD' c' hc').2; omega⟩
    by_cases hodd : ((List.range c.1.length).countP fun p ↦ Circle.sel t off σ p &&
        (Circle.pos c.1 p == x || Circle.pos c.1 ((p + 1) % c.1.length) == x)) % 2 = 1
    · obtain ⟨⟨i₁, hi₁, h₁⟩, ⟨i₂, hi₂, h₂⟩⟩ := sel_mixed hc.1 hG hodd
      have := sum_mult_le_three_sub hc.2 (Circle.sel t off σ) hi₁ hi₂ h₁ h₂
      omega
    · have h2 : swSel t σ x (off + c.1.length) D % 2 = 1 := by omega
      have := size_swMult_disc3 hG σ x (off + c.1.length) D hD' h2
      have := sum_mult_le_three hc.2 (Circle.sel t off σ)
      omega

/-! ### The rows of a small configuration -/

/-- The cycle decomposition of the walk of `x` (as in `sdLens`). -/
def sdD (G : MGraph) (C : Cover) (x : ℕ) : List (List ℕ × List ℕ) :=
  decomp (unitAt C x).pos.length (unitAt C x).pos (uEdges (hostOf G C) (unitAt C x))

theorem sdLens_eq (G : MGraph) (C : Cover) (x : ℕ) :
    sdLens G C x = (sdD G C x).map fun c ↦ c.1.length := rfl

variable {G : MGraph} {C : Cover} {T : BTree} {x : ℕ} {gs : List Group}

/-- The facts of the decomposition of a nonexceptional unit. -/
theorem sdD_facts (hG : G.WF) (hC : CoverOK G C) (hx : x < C.units.length)
    (hex : (unitAt C x).exc = false) :
    SWOK (hostOf G C) (unitAt C x).V (sdD G C x) ∧
      swLen (sdD G C x) = (unitAt C x).k ∧ ∀ c ∈ sdD G C x, c.1.Nodup := by
  have hW := walkOK_unit hG hC hx hex
  obtain ⟨hf, hnd⟩ := decomp_facts (unitAt C x).pos.length _ _ hW
  exact ⟨swok_decomp hW _, hf.sum, hnd le_rfl⟩

/-- The ports of a piece are its boundary vertices. -/
theorem mem_ports_iff (W : List ℕ) (u : ℕ) :
    u ∈ portsOf (incOf (hostOf G C) W) ↔ u ∈ (hostOf G C).bdry W :=
  mem_portsOf_iff_bdry incOK_incOf cross_mem_incOf

/-- **The rows of a small configuration**: one closed selection `σ*` of the unit network
combined with the groups, such that every even prescription `X` of the boundary of the piece
costs at most `k + F − (k − s)`, where `s` is the size of the unit's realization under a selection
whose selected steps differ in parity from those of `σ*` exactly at `X`. -/
theorem unit_rows (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hx : x < C.units.length)
    (hex : (unitAt C x).exc = false) (hin : UIn G C T x gs)
    (h4 : ∀ c ∈ sdD G C x, c.1.length ≤ 4) :
    ∃ σs : ℕ → Bool, ∀ X : List ℕ, X.Nodup → X ⊆ (hostOf G C).bdry (pieceC G C T x) →
      Even X.length → ∃ σ : ℕ → Bool,
        ((hostOf G C).cW (pieceC G C T x) X : ℚ) +
          ((unitAt C x).k - (hostOf G C).size (swMult (hostOf G C) (2 * x) σ 0 (sdD G C x))) ≤
            (unitAt C x).k + (gs.map Group.charge).sum ∧
        ∀ v, swSel (2 * x) σ v 0 (sdD G C x) % 2 =
          (swSel (2 * x) σs v 0 (sdD G C x) + if v ∈ X then 1 else 0) % 2 := by
  obtain ⟨hD, hlen, -⟩ := sdD_facts hG hC hx hex
  have hU := PendU.unitOK_of_uin hG hC hT hx hin
  obtain ⟨σs, hev, hext, hcost⟩ := exists_closedSel (t := 2 * x) hU hD
  rw [sum_swVal_le4 _ h4, hlen] at hcost
  have hmem : ∀ v, v ∈ (unitAt C x).V ++ gs.flatMap Group.U ↔ v ∈ pieceC G C T x := by
    intro v
    rw [← V_eq_unitAt]
    exact hin.perm.mem_iff
  refine ⟨σs, fun X hXn hXb hXe ↦ ?_⟩
  have hXp : ∀ p ∈ X, ∃ j ∈ incOf (hostOf G C) (pieceC G C T x), j.port = p := fun p hp ↦
    mem_portsOf.1 ((mem_ports_iff _ p).2 (hXb hp))
  obtain ⟨σ, hle, hpar⟩ := exists_real hU hD h4 hev hext hXn hXp hXe
  refine ⟨σ, ?_, hpar⟩
  rw [cW_congr_left hmem, hlen] at hle
  linarith

end GraphicTSP.Mass.SmallCfg
