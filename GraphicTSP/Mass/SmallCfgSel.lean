module

public import GraphicTSP.Mass.SmallCfgSlack
public import GraphicTSP.Mass.SplitWalk
public import GraphicTSP.Reduce.Transport

/-!
# Selections with a prescribed parity

* `incCnt l σ v`: the number of incidences of `l` at `v` whose bit `σ` selects.
* `portSel inc X`: one incidence selected at each port of `X` (the first one in `inc`);
  `incCnt_portSel`: it selects exactly one incidence at each port of `X` and none elsewhere.
* `swSel_eq_sum`: the selected steps of the split walk at `x`, as a sum over the step positions.
* `swSel_xor`: a selection that is the exclusive or of two others on the step names has, at every
  vertex, the parity of the sum of their selected steps.
* `exists_stepJoin`: on a split walk whose steps connect the actual vertices, every even set `X`
  of actual vertices is the odd set of some selection of steps (a join in the multigraph of the
  steps).
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets Finset

/-! ### Counting incidence bits -/

/-- The number of incidences of `l` at `v` whose bit is selected by `σ`. -/
def incCnt (l : List Inc) (σ : ℕ → Bool) (v : ℕ) : ℕ :=
  l.countP fun j ↦ j.port == v && σ (extName j.edge)

theorem incCnt_append (l₁ l₂ : List Inc) (σ : ℕ → Bool) (v : ℕ) :
    incCnt (l₁ ++ l₂) σ v = incCnt l₁ σ v + incCnt l₂ σ v := by
  simp [incCnt, List.countP_append]

theorem incCnt_congr {l : List Inc} {σ τ : ℕ → Bool}
    (h : ∀ j ∈ l, σ (extName j.edge) = τ (extName j.edge)) (v : ℕ) :
    incCnt l σ v = incCnt l τ v :=
  List.countP_congr fun j hj ↦ by rw [h j hj]

theorem incCnt_eq_zero {l : List Inc} {σ : ℕ → Bool} (h : ∀ j ∈ l, σ (extName j.edge) = false)
    (v : ℕ) : incCnt l σ v = 0 :=
  List.countP_eq_zero.2 fun j hj ↦ by simp [h j hj]

/-- The incidence part of the even condition of a network whose names are those of its
incidences. -/
theorem length_filter_att_ext (l : List Inc) (σ : ℕ → Bool) (x : ℕ) :
    (((l.map Inc.port).zip (l.map fun j ↦ extName j.edge)).filter
      fun p ↦ p.1 == x && σ p.2).length = incCnt l σ x := by
  rw [zip_map_map, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  rfl

/-! ### One incidence per port -/

/-- The first incidence of `inc` at the port `p`. -/
def pickInc (inc : List Inc) (p : ℕ) : Inc := (inc.find? fun j ↦ j.port == p).getD ⟨0, 0, 0⟩

/-- The bits of the first incidence at each port of `X`. -/
def portSel (inc : List Inc) (X : List ℕ) (s : ℕ) : Bool :=
  (X.map fun p ↦ extName (pickInc inc p).edge).contains s

theorem pickInc_spec {inc : List Inc} {p : ℕ} (h : ∃ j ∈ inc, j.port = p) :
    pickInc inc p ∈ inc ∧ (pickInc inc p).port = p := by
  obtain ⟨j, hj, hjp⟩ := h
  have hs : (inc.find? fun j ↦ j.port == p).isSome := List.find?_isSome.2 ⟨j, hj, by simp [hjp]⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hs
  unfold pickInc
  rw [hk, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some hk, by simpa using List.find?_some hk⟩

theorem extName_inj {a b : ℕ} : extName a = extName b ↔ a = b :=
  extName_injective.eq_iff

/-- **One selected incidence at each port of `X`.** -/
theorem incCnt_portSel {inc : List Inc} (hnd : (inc.map Inc.edge).Nodup) {X : List ℕ}
    (hX : ∀ p ∈ X, ∃ j ∈ inc, j.port = p) (v : ℕ) :
    incCnt inc (portSel inc X) v = if v ∈ X then 1 else 0 := by
  have hinj : ∀ a ∈ inc, ∀ b ∈ inc, a.edge = b.edge → a = b :=
    fun a ha b hb hab ↦ List.inj_on_of_nodup_map hnd ha hb hab
  have key : ∀ j ∈ inc, (j.port == v && portSel inc X (extName j.edge)) =
      (decide (v ∈ X) && j.edge == (pickInc inc v).edge) := by
    intro j hj
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, beq_iff_eq, portSel, List.contains_eq_mem, decide_eq_true_eq,
      List.mem_map, extName_inj]
    constructor
    · rintro ⟨rfl, p, hp, hpj⟩
      have hs := pickInc_spec (hX p hp)
      have := hinj _ hs.1 j hj hpj
      subst this
      rw [hs.2]
      exact ⟨hp, rfl⟩
    · rintro ⟨hv, hje⟩
      have hs := pickInc_spec (hX v hv)
      have := hinj _ hs.1 j hj hje.symm
      subst this
      exact ⟨hs.2, v, hv, rfl⟩
  rw [incCnt, List.countP_congr fun j hj ↦ by rw [key j hj]]
  by_cases hv : v ∈ X
  · simp only [hv, decide_true, Bool.true_and, ↓reduceIte]
    have h1 : inc.countP (fun j ↦ j.edge == (pickInc inc v).edge) =
        (inc.map Inc.edge).count (pickInc inc v).edge := by
      rw [List.count, List.countP_map]
      rfl
    rw [h1]
    exact List.count_eq_one_of_mem hnd (List.mem_map_of_mem (pickInc_spec (hX v hv)).1)
  · simp [hv]

theorem sum_mod_two_congr {s : Finset ℕ} {f g : ℕ → ℕ} (h : ∀ i ∈ s, f i % 2 = g i % 2) :
    (∑ i ∈ s, f i) % 2 = (∑ i ∈ s, g i) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod]

/-! ### Selected steps as a sum over positions -/

variable {D : List (List ℕ × List ℕ)} {t : ℕ}

theorem getD_swNames {i : ℕ} (hi : i < swLen D) : (swNames t 0 D).getD i 0 = freshName t i := by
  rw [swNames_eq, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- The selected steps at `x` as a sum over the step positions. -/
theorem swSel_eq_sum (σ : ℕ → Bool) (x : ℕ) :
    swSel t σ x 0 D = ∑ i ∈ range (swLen D),
      if (((D.flatMap swSteps).getD i (0, 0)).1 == x ||
        ((D.flatMap swSteps).getD i (0, 0)).2 == x) && σ (freshName t i) then 1 else 0 := by
  rw [← filter_zip_swNames σ x 0 D, Nets.length_filter_zip_eq _ _ (0, 0) 0 _
    (by rw [length_flatMap_swSteps, length_swNames]), length_flatMap_swSteps]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [getD_swNames (Finset.mem_range.1 hi)]

theorem ite_mod_two_xor (c a b : Bool) :
    (if c && (a ^^ b) then 1 else 0) % 2 =
      ((if c && a then 1 else 0) + (if c && b then 1 else 0)) % 2 := by
  cases c <;> cases a <;> cases b <;> rfl

/-- **Exclusive or of selections**: the parities of the selected steps add up. -/
theorem swSel_xor {σ σ₁ σ₂ : ℕ → Bool}
    (h : ∀ i < swLen D, σ (freshName t i) = (σ₁ (freshName t i) ^^ σ₂ (freshName t i)))
    (x : ℕ) : swSel t σ x 0 D % 2 = (swSel t σ₁ x 0 D + swSel t σ₂ x 0 D) % 2 := by
  rw [swSel_eq_sum, swSel_eq_sum, swSel_eq_sum, ← Finset.sum_add_distrib]
  exact sum_mod_two_congr fun i hi ↦ by rw [h i (Finset.mem_range.1 hi), ite_mod_two_xor]

/-! ### Joins in the multigraph of the steps -/

/-- The multigraph of the steps of the split walk. -/
def stepGraph (V : List ℕ) (D : List (List ℕ × List ℕ)) : MGraph := ⟨V, D.flatMap swSteps⟩

theorem ite_mod_two_odd (c : Bool) (a : ℕ) :
    (if c = true then a else 0) % 2 = (if c && decide (a % 2 = 1) then 1 else 0) % 2 := by
  cases c
  · rfl
  · rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

/-- **A join of the steps**: every even set of actual vertices is the odd set of a selection of
the steps. -/
theorem exists_stepJoin {Gx : MGraph} {V : List ℕ} (hD : SWOK Gx V D) {X : List ℕ}
    (hX : X ⊆ V) (hXn : X.Nodup) (hXe : Even X.length) :
    ∃ ρ : ℕ → Bool, ∀ v, swSel t ρ v 0 D % 2 = if v ∈ X then 1 else 0 := by
  have hconn : (stepGraph V D).IsConnected := (isBridgeless_swNet (inc := []) (t := 0) hD).1
  obtain ⟨m, -, hm⟩ := Reduce.exists_join' (G := stepGraph V D) (S := fun _ ↦ True) hXe hXn
    fun a ha b hb ↦ hconn a (hX ha) b (hX hb)
  let mi : ℕ → ℕ := fun i ↦ if h : i < (stepGraph V D).edges.length then m ⟨i, h⟩ else 0
  refine ⟨fun s ↦ decide (mi (Nat.unpair (s / 2)).2 % 2 = 1), fun v ↦ ?_⟩
  rw [← hm v, swSel_eq_sum, MGraph.degOf]
  have hdec : ∀ i, (Nat.unpair (freshName t i / 2)).2 = i := fun i ↦ by
    have : freshName t i / 2 = Nat.pair t i := by unfold freshName; omega
    rw [this, Nat.unpair_pair]
  simp only [hdec]
  have hfin : (∑ e : (stepGraph V D).Edge, if (stepGraph V D).Incident e v then m e else 0) =
      ∑ i ∈ range (D.flatMap swSteps).length, if (((D.flatMap swSteps).getD i (0, 0)).1 == v ||
        ((D.flatMap swSteps).getD i (0, 0)).2 == v) = true then mi i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have he : (stepGraph V D).ends e = (D.flatMap swSteps).getD e.val (0, 0) := by
      change (D.flatMap swSteps).get e = _
      rw [List.getD_eq_getElem (D.flatMap swSteps) (0, 0) e.isLt]
      rfl
    have hmi : mi e.val = m e := by
      change (if h : e.val < (stepGraph V D).edges.length then m ⟨e.val, h⟩ else 0) = m e
      simp [e.isLt]
    simp only [MGraph.Incident, he, hmi]
    generalize (D.flatMap swSteps).getD e.val (0, 0) = p
    by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp [h1, h2]
  rw [hfin, ← length_flatMap_swSteps]
  exact sum_mod_two_congr fun i _ ↦ (ite_mod_two_odd _ _).symm

end GraphicTSP.Mass.SmallCfg
