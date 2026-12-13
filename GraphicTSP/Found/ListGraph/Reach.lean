module

public import GraphicTSP.Found.ListGraph.Defs

/-!
# Simple graphs as edge lists: computable connectivity

Decision procedures for the graphs of `Found/ListGraph/Defs.lean`, all built on one computable
search:

* `reach Γ W F S`: the vertices of `W` that can be reached from a vertex of `S` in `W` by the
  edges of the ambient graph `Γ` inside `W` that are not listed in `F` (`mem_reach`). It is the
  search "add every vertex of `W` adjacent to the current set", run `W.length` times
  (`reachStep`): a fixed number of rounds of a step built from list filters, as cslib-frontier's
  loop rules want. It is a filter of `W`, so it keeps the order of `W` (`reach_eq_filter`).
* `compOf Γ W F x`: the component of `x` in `H − F` (`mem_compOf`).
* `connB Γ W F`: `H − F` is connected on `W` (`connB_eq_true`).
* `bridgeB Γ W x y`: the edge `xy` is a bridge of `H` (`bridgeB_eq_true`, `bridgeB_iff_isBridge`),
  and `bridgesIn Γ W` the listed edges of `H` that are bridges (`mem_bridgesIn`,
  `bridgesIn_eq_nil`).

The proof of `mem_reach`: the rounds `R₀ ⊆ R₁ ⊆ ⋯` are sublists of `W`; a round that adds nothing
is a fixed point, so after `W.length` rounds the set is closed under the edges, and then it
contains everything reachable.
-/

@[expose] public section

namespace GraphicTSP.ListGraph

/-! ### The search -/

/-- One round of the search from the set `R`: the vertices of `W` that are in `R` or adjacent to
a vertex of `R` by an edge not listed in `F`. -/
def reachStep (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (R : List ℕ) : List ℕ :=
  W.filter fun y ↦ R.contains y || R.any fun x ↦ adjB Γ x y && !blockedB F x y

/-- The vertices of `W` reachable from `S` in `W` by edges not listed in `F`: `W.length` rounds of
`reachStep` from the vertices of `S` in `W`. -/
def reach (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (S : List ℕ) : List ℕ :=
  (reachStep Γ W F)^[W.length] (W.filter fun y ↦ S.contains y)

variable {Γ : EdgeList} {W : List ℕ} {F : EdgeList}

/-- An edge of `H − F` in Boolean form. -/
theorem hg_adj_edgeSetOf {x y : ℕ} :
    (hg Γ W (edgeSetOf F)).Adj x y ↔
      x ∈ W ∧ y ∈ W ∧ adjB Γ x y = true ∧ blockedB F x y = false := by
  rw [hg_adj, ← blockedB_eq_true, toGraph_adj_iff_adjB]
  simp

theorem mem_reachStep {R : List ℕ} {y : ℕ} :
    y ∈ reachStep Γ W F R ↔
      y ∈ W ∧ (y ∈ R ∨ ∃ x ∈ R, adjB Γ x y = true ∧ blockedB F x y = false) := by
  simp [reachStep]

/-- `reachStep` depends on the current set only through its members. -/
theorem reachStep_congr {R R' : List ℕ} (h : ∀ y, y ∈ R ↔ y ∈ R') :
    reachStep Γ W F R = reachStep Γ W F R' := by
  unfold reachStep
  refine List.filter_congr fun y _ ↦ Bool.eq_iff_iff.2 ?_
  simp [List.any_eq_true, h]

namespace Reach

variable (Γ W F) (S : List ℕ)

/-- The set after `k` rounds. -/
abbrev R (k : ℕ) : List ℕ := (reachStep Γ W F)^[k] (W.filter fun y ↦ S.contains y)

variable {Γ W F S}

theorem R_succ (k : ℕ) : R Γ W F S (k + 1) = reachStep Γ W F (R Γ W F S k) :=
  Function.iterate_succ_apply' _ _ _

theorem mem_W {k : ℕ} {y : ℕ} (h : y ∈ R Γ W F S k) : y ∈ W := by
  cases k with
  | zero => exact (List.mem_filter.1 h).1
  | succ k => rw [R_succ] at h; exact (mem_reachStep.1 h).1

/-- Every round is the filter of `W` by its own members. -/
theorem R_eq_filter (k : ℕ) :
    R Γ W F S k = W.filter fun y ↦ (R Γ W F S k).contains y := by
  have key : ∀ p : ℕ → Bool, W.filter p = W.filter fun y ↦ (W.filter p).contains y :=
    fun p ↦ List.filter_congr fun y hy ↦ by
      simp only [List.contains_eq_mem, List.mem_filter, hy, true_and]
      simp
  cases k with
  | zero => exact key _
  | succ k => rw [R_succ]; exact key _

theorem R_sublist (k : ℕ) : (R Γ W F S k).Sublist (R Γ W F S (k + 1)) := by
  rw [R_succ]
  conv_lhs => rw [R_eq_filter k]
  unfold reachStep
  exact List.monotone_filter_right W fun y hy ↦ by rw [hy, Bool.true_or]

/-- Once a round adds nothing, nothing changes. -/
theorem R_stable {j : ℕ} (h : R Γ W F S (j + 1) = R Γ W F S j) :
    ∀ m, j ≤ m → R Γ W F S m = R Γ W F S j := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m _ ih => rw [R_succ, ih, ← R_succ, h]

/-- If no round up to `k` is a fixed point, the `k`-th set has at least `k` elements. -/
theorem le_length (k : ℕ) (h : ∀ j < k, R Γ W F S (j + 1) ≠ R Γ W F S j) :
    k ≤ (R Γ W F S k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hne := h k (Nat.lt_succ_self k)
    have hlt : (R Γ W F S k).length < (R Γ W F S (k + 1)).length := by
      refine lt_of_le_of_ne (R_sublist k).length_le fun heq ↦ hne ?_
      exact ((R_sublist k).eq_of_length heq).symm
    omega

/-- After `W.length` rounds the next round adds nothing. -/
theorem R_fixed : R Γ W F S (W.length + 1) = R Γ W F S W.length := by
  by_contra hne
  have hex : ∃ j < W.length + 1, R Γ W F S (j + 1) = R Γ W F S j := by
    by_contra hno
    push Not at hno
    have h1 := le_length (Γ := Γ) (F := F) (S := S) (W.length + 1) hno
    have h2 : (R Γ W F S (W.length + 1)).length ≤ W.length := by
      rw [R_eq_filter]
      exact List.filter_sublist.length_le
    omega
  obtain ⟨j, hj, hfix⟩ := hex
  exact hne ((R_stable hfix _ (by omega)).trans (R_stable hfix _ (by omega)).symm)

/-- The final set is closed under the edges of `H − F`. -/
theorem closed {x y : ℕ} (hx : x ∈ R Γ W F S W.length)
    (hxy : (hg Γ W (edgeSetOf F)).Adj x y) : y ∈ R Γ W F S W.length := by
  rw [← R_fixed, R_succ, mem_reachStep]
  obtain ⟨-, hy, hadj, hbl⟩ := hg_adj_edgeSetOf.1 hxy
  exact ⟨hy, Or.inr ⟨x, hx, hadj, hbl⟩⟩

/-- Every round is contained in the final set. -/
theorem mem_final_of_mem_zero {y : ℕ} (h : y ∈ R Γ W F S 0) : y ∈ R Γ W F S W.length := by
  have : ∀ k, y ∈ R Γ W F S k := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact (R_sublist k).subset ih
  exact this _

/-- Soundness: everything in a round is reachable from `S`. -/
theorem sound (k : ℕ) {y : ℕ} (h : y ∈ R Γ W F S k) :
    y ∈ W ∧ ∃ x ∈ S, x ∈ W ∧ (hg Γ W (edgeSetOf F)).Reachable x y := by
  induction k generalizing y with
  | zero =>
    have h' : y ∈ W.filter fun y ↦ S.contains y := h
    simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at h'
    exact ⟨h'.1, y, h'.2, h'.1, SimpleGraph.Reachable.refl _⟩
  | succ k ih =>
    rw [R_succ, mem_reachStep] at h
    obtain ⟨hy, hR | ⟨x, hx, hadj, hbl⟩⟩ := h
    · exact ih hR
    · obtain ⟨hxW, z, hz, hzW, hr⟩ := ih hx
      exact ⟨hy, z, hz, hzW, hr.trans (hg_adj_edgeSetOf.2 ⟨hxW, hy, hadj, hbl⟩).reachable⟩

end Reach

/-- **Correctness of the search**: `y` is found exactly when it is a vertex of `W` reachable in
`H − F` from a vertex of `S` in `W`. -/
theorem mem_reach {S : List ℕ} {y : ℕ} :
    y ∈ reach Γ W F S ↔ y ∈ W ∧ ∃ x ∈ S, x ∈ W ∧ (hg Γ W (edgeSetOf F)).Reachable x y := by
  constructor
  · exact Reach.sound _
  · rintro ⟨-, x, hxS, hxW, hr⟩
    have hx : x ∈ Reach.R Γ W F S W.length := by
      refine Reach.mem_final_of_mem_zero ?_
      change x ∈ W.filter fun y ↦ S.contains y
      simp [hxS, hxW]
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hx
    | tail _ hst ih => exact Reach.closed ih hst

/-- The result of the search is the filter of `W` by its members (so it lists vertices in the
order of `W`). -/
theorem reach_eq_filter (S : List ℕ) :
    reach Γ W F S = W.filter fun y ↦ (reach Γ W F S).contains y :=
  Reach.R_eq_filter _

theorem reach_sublist (S : List ℕ) : (reach Γ W F S).Sublist W := by
  rw [reach_eq_filter]
  exact List.filter_sublist

theorem Nodup.reach (h : W.Nodup) (S : List ℕ) : (ListGraph.reach Γ W F S).Nodup :=
  h.sublist (reach_sublist S)

theorem mem_of_mem_reach {S : List ℕ} {y : ℕ} (h : y ∈ reach Γ W F S) : y ∈ W :=
  (mem_reach.1 h).1

/-! ### Components, connectivity and bridges -/

/-- The component of `x` in `H − F` (empty if `x ∉ W`), in the order of `W`. -/
def compOf (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (x : ℕ) : List ℕ := reach Γ W F [x]

theorem mem_compOf {x y : ℕ} :
    y ∈ compOf Γ W F x ↔ x ∈ W ∧ y ∈ W ∧ (hg Γ W (edgeSetOf F)).Reachable x y := by
  simp only [compOf, mem_reach, List.mem_singleton, exists_eq_left]
  tauto

/-- `H − F` is connected on `W`: every vertex of `W` is reachable from the first one. -/
def connB (Γ : EdgeList) (W : List ℕ) (F : EdgeList) : Bool :=
  W.all fun y ↦ (reach Γ W F (W.take 1)).contains y

theorem connB_eq_true :
    connB Γ W F = true ↔ ∀ x ∈ W, ∀ y ∈ W, (hg Γ W (edgeSetOf F)).Reachable x y := by
  unfold connB
  rw [List.all_eq_true]
  constructor
  · intro h x hx y hy
    have key : ∀ z ∈ W, ∃ w ∈ W.take 1, (hg Γ W (edgeSetOf F)).Reachable w z := by
      intro z hz
      obtain ⟨-, w, hw, -, hr⟩ := mem_reach.1 (List.contains_iff_mem.1 (h z hz))
      exact ⟨w, hw, hr⟩
    obtain ⟨w, hw, hwx⟩ := key x hx
    obtain ⟨w', hw', hwy⟩ := key y hy
    have : w = w' := by
      cases W with
      | nil => simp at hx
      | cons v t =>
        obtain rfl : w = v := by simpa using hw
        obtain rfl : w' = w := by simpa using hw'
        rfl
    subst this
    exact hwx.symm.trans hwy
  · intro h y hy
    cases W with
    | nil => simp at hy
    | cons v t =>
      refine List.contains_iff_mem.2 (mem_reach.2 ⟨hy, v, by simp, by simp, ?_⟩)
      exact h v (by simp) y hy

/-- The edge `xy` is a bridge of `H`: `y` is not reachable from `x` without it. -/
def bridgeB (Γ : EdgeList) (W : List ℕ) (x y : ℕ) : Bool :=
  !(reach Γ W [(x, y)] [x]).contains y

theorem bridgeB_eq_true {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) :
    bridgeB Γ W x y = true ↔ ¬ (hg Γ W {s(x, y)}).Reachable x y := by
  unfold bridgeB
  rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, mem_reach,
    edgeSetOf_singleton]
  simp [hx, hy]

/-- `bridgeB` is Mathlib's notion of a bridge of `H`. -/
theorem bridgeB_iff_isBridge {x y : ℕ} (hx : x ∈ W) (hy : y ∈ W) :
    bridgeB Γ W x y = true ↔ (hg Γ W ∅).IsBridge s(x, y) := by
  rw [bridgeB_eq_true hx hy, SimpleGraph.isBridge_iff, deleteEdges_restr, Set.empty_union]

/-- The listed edges of `H` that are bridges of `H`, in the order of `Γ`. -/
def bridgesIn (Γ : EdgeList) (W : List ℕ) : EdgeList :=
  Γ.filter fun p ↦ W.contains p.1 && W.contains p.2 && p.1 != p.2 && bridgeB Γ W p.1 p.2

theorem mem_bridgesIn {p : ℕ × ℕ} :
    p ∈ bridgesIn Γ W ↔ p ∈ Γ ∧ p.1 ∈ W ∧ p.2 ∈ W ∧ p.1 ≠ p.2 ∧
      ¬ (hg Γ W {s(p.1, p.2)}).Reachable p.1 p.2 := by
  unfold bridgesIn
  simp only [List.mem_filter, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne]
  constructor
  · rintro ⟨hp, ⟨⟨h1, h2⟩, hne⟩, hb⟩
    exact ⟨hp, h1, h2, hne, (bridgeB_eq_true h1 h2).1 hb⟩
  · rintro ⟨hp, h1, h2, hne, hb⟩
    exact ⟨hp, ⟨⟨h1, h2⟩, hne⟩, (bridgeB_eq_true h1 h2).2 hb⟩

/-- A listed edge of `H` is a bridge of `H`. -/
theorem adj_of_mem_bridgesIn {p : ℕ × ℕ} (h : p ∈ bridgesIn Γ W) : (toGraph Γ).Adj p.1 p.2 := by
  obtain ⟨hp, -, -, hne, -⟩ := mem_bridgesIn.1 h
  exact toGraph_adj_of_mem hp hne

/-- `H` has no bridge exactly when every edge of `H` lies on a cycle: its ends stay reachable
without it. -/
theorem bridgesIn_eq_nil :
    bridgesIn Γ W = [] ↔ ∀ x ∈ W, ∀ y ∈ W, (toGraph Γ).Adj x y →
      (hg Γ W {s(x, y)}).Reachable x y := by
  constructor
  · intro h x hx y hy hxy
    by_contra hno
    obtain ⟨hne, hmem | hmem⟩ := toGraph_adj.1 hxy
    · have : (x, y) ∈ bridgesIn Γ W := mem_bridgesIn.2 ⟨hmem, hx, hy, hne, hno⟩
      simp [h] at this
    · have hno' : ¬ (hg Γ W {s(y, x)}).Reachable y x := by
        rwa [Sym2.eq_swap, SimpleGraph.reachable_comm]
      have : (y, x) ∈ bridgesIn Γ W := mem_bridgesIn.2 ⟨hmem, hy, hx, hne.symm, hno'⟩
      simp [h] at this
  · intro h
    refine List.eq_nil_iff_forall_not_mem.2 fun p hp ↦ ?_
    obtain ⟨hp, h1, h2, hne, hb⟩ := mem_bridgesIn.1 hp
    exact hb (h _ h1 _ h2 (toGraph_adj_of_mem hp hne))

end GraphicTSP.ListGraph
