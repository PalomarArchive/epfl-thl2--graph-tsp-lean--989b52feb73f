module

public import GraphicTSP.Six.Prize.ManyPaths

/-!
# Counting along a walk, and runs (for Lemma 10.19)

Generic list counting for the proof of Lemma 10.19 (few paths):

* `countP_eq_sum_map`, `sum_countP`: counts as sums of indicators, so that a sum over labels of
  counts is a sum over the list of the number of labels (swapping the two sums).
* `pairs l = l.zip l.tail`, the consecutive pairs of a list (its steps); `countP_pairs_fst_le`,
  `countP_pairs_snd_le`: a step is counted at most once by each of its ends.
* `countP_mem_eq_sum_count`: the number of entries of `l` in a list `C` without repetition is
  `∑_{v ∈ C} count v l`.

**Runs** (in the linear order of `l`, with no cyclic rotation): for a predicate `q`, `runsOf q l` is
the list of maximal nonempty blocks of consecutive entries of `l` satisfying `q`.

* `mem_runsOf`: a run is nonempty, an infix of `l` (so a walk if `l` is), and satisfies `q`;
* `flatten_runsOf`: the runs together are `l.filter q`;
* `length_runsOf_le`: the number of runs is at most `[q (head l)]` plus the number of steps
  of `l` entering `q` (from an entry outside `q` to one inside).
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

/-! ### Counting -/

section Count

variable {α ι : Type}

/-- A count is a sum of indicators. -/
theorem countP_eq_sum_map (L : List α) (g : α → Bool) :
    L.countP g = (L.map fun e ↦ if g e then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.countP_cons, ih, List.map_cons, List.sum_cons]
    ring

/-- **Swapping sums**: a sum over labels of counts is a sum over the list. -/
theorem sum_countP (L : List α) (T : Finset ι) (f : ι → α → Bool) :
    ∑ a ∈ T, L.countP (f a) = (L.map fun e ↦ ∑ a ∈ T, if f a e then 1 else 0).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.countP_cons, Finset.sum_add_distrib, ih, List.map_cons, List.sum_cons]
    ring

/-- The consecutive pairs (steps) of a list. -/
def pairs (l : List ℕ) : List (ℕ × ℕ) := l.zip l.tail

theorem pairs_cons_cons (x y : ℕ) (t : List ℕ) : pairs (x :: y :: t) = (x, y) :: pairs (y :: t) :=
  rfl

theorem pairs_nil : pairs [] = [] := rfl

theorem pairs_single (x : ℕ) : pairs [x] = [] := rfl

/-- A step is counted at most once by its first end. -/
theorem countP_pairs_fst_le (l : List ℕ) (p : ℕ → Bool) :
    (pairs l).countP (fun xy ↦ p xy.1) ≤ l.countP p := by
  induction l with
  | nil => simp [pairs_nil]
  | cons x t ih =>
    cases t with
    | nil => simp [pairs_single]
    | cons y t =>
      simp only [pairs_cons_cons, List.countP_cons] at ih ⊢
      split_ifs at * <;> omega

/-- A step is counted at most once by its second end. -/
theorem countP_pairs_snd_le (l : List ℕ) (p : ℕ → Bool) :
    (pairs l).countP (fun xy ↦ p xy.2) ≤ l.countP p := by
  have h : (pairs l).map Prod.snd = l.tail := List.map_snd_zip (by simp)
  have : (pairs l).countP (fun xy ↦ p xy.2) = l.tail.countP p := by
    rw [← h, List.countP_map]
    rfl
  rw [this]
  exact (List.tail_sublist l).countP_le

/-- The steps of a chain are related. -/
theorem rel_of_mem_pairs {R : ℕ → ℕ → Prop} {l : List ℕ} (hl : l.IsChain R) {xy : ℕ × ℕ}
    (h : xy ∈ pairs l) : R xy.1 xy.2 := by
  induction l with
  | nil => simp [pairs_nil] at h
  | cons x t ih =>
    cases t with
    | nil => simp [pairs_single] at h
    | cons y t =>
      rw [pairs_cons_cons, List.mem_cons] at h
      rw [List.isChain_cons_cons] at hl
      rcases h with rfl | h
      · exact hl.1
      · exact ih hl.2 h

/-- Entries of `l` in a list `C` without repetition: `∑_{v ∈ C} count v l`. -/
theorem countP_mem_eq_sum_count (l C : List ℕ) :
    l.countP (fun v ↦ decide (v ∈ C)) = ∑ v ∈ C.toFinset, l.count v := by
  simp only [List.count]
  rw [sum_countP, countP_eq_sum_map]
  congr 1
  refine List.map_congr_left fun e _ ↦ ?_
  simp only [beq_iff_eq, decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  simp

end Count

/-! ### Runs -/

section Runs

variable (q : ℕ → Bool)

/-- The block decomposition of `l` at the entries failing `q`: the first block (the prefix before
the first entry failing `q`, possibly empty) and the later blocks. -/
def grp : List ℕ → List ℕ × List (List ℕ)
  | [] => ([], [])
  | x :: t => if q x then (x :: (grp t).1, (grp t).2) else ([], (grp t).1 :: (grp t).2)

/-- All blocks of `l`. -/
def blocks (l : List ℕ) : List (List ℕ) := (grp q l).1 :: (grp q l).2

/-- **The runs of `l` in `q`**: the nonempty blocks. -/
def runsOf (l : List ℕ) : List (List ℕ) := (blocks q l).filter fun r ↦ !r.isEmpty

variable {q}

theorem blocks_cons_pos {x : ℕ} (hx : q x = true) (t : List ℕ) :
    blocks q (x :: t) = (x :: (grp q t).1) :: (grp q t).2 := by
  simp [blocks, grp, hx]

theorem blocks_cons_neg {x : ℕ} (hx : q x = false) (t : List ℕ) :
    blocks q (x :: t) = [] :: blocks q t := by
  simp [blocks, grp, hx]

/-- The blocks together are the entries satisfying `q`. -/
theorem flatten_blocks (l : List ℕ) : (blocks q l).flatten = l.filter q := by
  induction l with
  | nil => simp [blocks, grp]
  | cons x t ih =>
    cases hx : q x
    · rw [blocks_cons_neg hx, List.flatten_cons, List.nil_append, ih, List.filter_cons]
      simp [hx]
    · rw [blocks_cons_pos hx, List.flatten_cons, List.filter_cons, hx, ite_eq_left rfl, ← ih]
      simp [blocks]

/-- The first block is a prefix and every block is an infix. -/
theorem blocks_infix (l : List ℕ) :
    (grp q l).1 <+: l ∧ ∀ r ∈ blocks q l, r <:+: l := by
  induction l with
  | nil => simp [blocks, grp]
  | cons x t ih =>
    obtain ⟨hpre, hinf⟩ := ih
    have hinf' : ∀ r ∈ blocks q t, r <:+: x :: t :=
      fun r hr ↦ (hinf r hr).trans (List.suffix_cons x t).isInfix
    cases hx : q x
    · refine ⟨by simp [grp, hx], ?_⟩
      rw [blocks_cons_neg hx]
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact List.nil_infix
      · exact hinf' r hr
    · refine ⟨by simpa [grp, hx] using hpre, ?_⟩
      rw [blocks_cons_pos hx]
      intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact (List.prefix_cons_inj x |>.2 hpre).isInfix
      · exact hinf' r (List.mem_cons_of_mem _ hr)

/-- Removing empty lists does not change the concatenation. -/
theorem flatten_filter_ne_nil (L : List (List ℕ)) :
    (L.filter fun r ↦ !r.isEmpty).flatten = L.flatten := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    cases r with
    | nil => simp [ih]
    | cons a r => simp [ih]

/-- **The runs together are the entries satisfying `q`.** -/
theorem flatten_runsOf (l : List ℕ) : (runsOf q l).flatten = l.filter q := by
  rw [runsOf, flatten_filter_ne_nil, flatten_blocks]

/-- **A run is a nonempty infix of `l` satisfying `q`.** -/
theorem mem_runsOf {l r : List ℕ} (hr : r ∈ runsOf q l) :
    r ≠ [] ∧ r <:+: l ∧ ∀ x ∈ r, q x = true := by
  obtain ⟨hr, hne⟩ := List.mem_filter.1 hr
  refine ⟨by simpa [List.isEmpty_iff] using hne, (blocks_infix l).2 r hr, fun x hx ↦ ?_⟩
  have : x ∈ (runsOf q l).flatten := List.mem_flatten.2 ⟨r, List.mem_filter.2 ⟨hr, hne⟩, hx⟩
  rw [flatten_runsOf] at this
  exact (List.mem_filter.1 this).2

/-- The steps of `l` entering `q`. -/
def ups (q : ℕ → Bool) (l : List ℕ) : ℕ := (pairs l).countP fun xy ↦ !q xy.1 && q xy.2

/-- The first entry of `l` satisfies `q`. -/
def headIn (q : ℕ → Bool) (l : List ℕ) : ℕ := match l with
  | [] => 0
  | x :: _ => if q x then 1 else 0

theorem grp_fst_ne_nil {y : ℕ} (hy : q y = true) (t : List ℕ) : (grp q (y :: t)).1 ≠ [] := by
  simp [grp, hy]

theorem headIn_cons (x : ℕ) (t : List ℕ) : headIn q (x :: t) = if q x then 1 else 0 := rfl

/-- **The number of runs** is at most `[q (head l)]` plus the number of steps entering `q`. -/
theorem length_runsOf_le (l : List ℕ) : (runsOf q l).length ≤ headIn q l + ups q l := by
  induction l with
  | nil => simp [runsOf, blocks, grp]
  | cons x t ih =>
    have hups : ups q (x :: t) = (if q x then 0 else headIn q t) + ups q t := by
      cases t with
      | nil => simp [ups, pairs_single, pairs_nil, headIn]
      | cons y t =>
        simp only [ups, pairs_cons_cons, List.countP_cons, headIn_cons]
        cases q x <;> cases q y <;> simp [Nat.add_comm]
    have hfirst : headIn q t ≤ (if (grp q t).1.isEmpty then 0 else 1) := by
      cases t with
      | nil => simp [headIn]
      | cons y t =>
        cases hy : q y
        · simp [headIn, hy]
        · simp [headIn, hy, grp_fst_ne_nil hy]
    have hcount : (runsOf q t).length =
        (if (grp q t).1.isEmpty then 0 else 1) +
          ((grp q t).2.filter fun r ↦ !r.isEmpty).length := by
      simp only [runsOf, blocks, List.filter_cons]
      split_ifs <;> simp_all [Nat.add_comm]
    cases hx : q x
    · have : (runsOf q (x :: t)).length = (runsOf q t).length := by
        simp [runsOf, blocks_cons_neg hx]
      rw [this, hups, headIn_cons, hx]
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have : (runsOf q (x :: t)).length = 1 + ((grp q t).2.filter fun r ↦ !r.isEmpty).length := by
        simp [runsOf, blocks_cons_pos hx]
        ring
      rw [this, hups, headIn_cons, hx]
      simp only [ite_true]
      omega

end Runs

end SixPrize

end GraphicTSP
