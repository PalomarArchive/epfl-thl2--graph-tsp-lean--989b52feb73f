module

public import GraphicTSP.Found.Matching.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Cast.Order

/-!
# Dual certificates for minimum-weight perfect matching, and weak duality

Edmonds' linear programming dual of minimum-weight perfect matching, in the form of Schrijver,
*A Course in Combinatorial Optimization* (2017), §5.3, (17)–(18).

* A **dual solution** `π : Cert` is a list of pairs `(S, π_S)` of an odd vertex set `S` (a list)
  and a rational value. Singletons `[v]` carry the vertex potentials (of any sign); larger sets
  carry nonnegative values. A set may occur several times (the values add up).
* `load G π e = ∑_{(S, a) ∈ π, e ∈ δ(S)} a` and `total π = ∑_{(S, a) ∈ π} a`.
* `IsDualFeasible G c π`: every set is odd, sets of at least three vertices have nonnegative
  values, and `load G π e ≤ c_e` for every edge `e` (Schrijver's (17)).
* `IsCertFor G c M π`: `M` is a perfect matching, `π` is dual feasible, and `c(M) = total π`.

Main results.

* **Weak duality** (`total_le_weight`, Schrijver's (18)): `total π ≤ c(N)` for every perfect
  matching `N`; hence a certified perfect matching has minimum weight (`IsCertFor.weight_le`).
* **The fractional bound** (`three_mul_total_le`, `IsCertFor.three_mul_weight_le`): in a cubic
  graph in which the cut of every odd set of at least three vertices has at least three edges,
  `3 · total π ≤ c(E)`; so a certified perfect matching `M` has `3 c(M) ≤ c(E)`. This is weak
  duality against the fractional perfect matching with value `1/3` on every edge
  (Naddef–Pulleyblank), without polyhedral theory.
-/

@[expose] public section

namespace GraphicTSP.Matching

open Finset

variable {G : MGraph}

/-- A **dual solution**: vertex sets (lists) with rational values. Singletons carry the vertex
potentials, larger (odd) sets the odd-set values. -/
abbrev Cert : Type := List (List ℕ × ℚ)

/-- The **dual load** on the edge `e`: the sum of the values of the sets whose cut contains
`e`. -/
def load (G : MGraph) (π : Cert) (e : G.Edge) : ℚ :=
  (π.map fun p ↦ if Crosses G p.1 e then p.2 else 0).sum

/-- The **dual objective**: the sum of all values. -/
def total (π : Cert) : ℚ := (π.map Prod.snd).sum

/-- `π` is **dual feasible** for the costs `c` (aligned with `G.edges`): its sets are odd sets of
`G`, sets of at least three vertices have nonnegative values, and the load on every edge is at
most its cost (Schrijver's (17)). -/
def IsDualFeasible (G : MGraph) (c : List ℕ) (π : Cert) : Prop :=
  (∀ p ∈ π, IsOddSet G p.1 ∧ (3 ≤ p.1.length → 0 ≤ p.2)) ∧
    ∀ e : G.Edge, load G π e ≤ (c.getD e 0 : ℚ)

/-- `π` **certifies** `M`: `M` is a perfect matching, `π` is dual feasible, and the weight of `M`
equals the dual objective. -/
def IsCertFor (G : MGraph) (c : List ℕ) (M : G.Edge → Prop) (π : Cert) : Prop :=
  IsPerfectMatching G M ∧ IsDualFeasible G c π ∧ (G.weight c M : ℚ) = total π

/-! ### Sums of loads -/

/-- A sum of nonnegative-difference terms over a list. -/
theorem list_sum_map_le {ι : Type*} (l : List ι) {f g : ι → ℚ} (h : ∀ i ∈ l, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun i hi ↦ h i (by simp [hi]))

/-- Summing the loads over a set of edges counts each dual value once per crossing edge. -/
theorem sum_load (π : Cert) (s : Finset G.Edge) :
    ∑ e ∈ s, load G π e = (π.map fun p ↦ ((s.filter (Crosses G p.1)).card : ℚ) * p.2).sum := by
  induction π with
  | nil => simp [load]
  | cons p π ih =>
    simp only [load, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib, ih, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]

open Classical in
/-- The weight of an edge set, as a rational sum. -/
theorem weight_cast (c : List ℕ) (M : G.Edge → Prop) :
    (G.weight c M : ℚ) = ∑ e ∈ univ.filter M, (c.getD e 0 : ℚ) := by
  simp only [MGraph.weight, Nat.cast_sum]

/-! ### Weak duality -/

/-- The singleton sets of a dual solution: an odd set with fewer than three vertices is a
singleton. -/
theorem eq_singleton_of_isOddSet {S : List ℕ} (hS : IsOddSet G S) (h : ¬ 3 ≤ S.length) :
    ∃ u, S = [u] := by
  have hodd := hS.2.2
  rw [Nat.odd_iff] at hodd
  exact List.length_eq_one_iff.1 (by omega)

open Classical in
/-- **Weak duality** (Schrijver's (18)): the dual objective of a feasible dual solution is at most
the weight of every perfect matching. -/
theorem total_le_weight (hG : G.WF) {c : List ℕ} {π : Cert} (hπ : IsDualFeasible G c π)
    {N : G.Edge → Prop} (hN : IsPerfectMatching G N) : total π ≤ G.weight c N := by
  rw [weight_cast]
  refine le_trans ?_ (Finset.sum_le_sum fun e _ ↦ hπ.2 e)
  rw [sum_load, total]
  refine list_sum_map_le π fun p hp ↦ ?_
  obtain ⟨hS, hpos⟩ := hπ.1 p hp
  rw [Finset.filter_filter]
  by_cases h3 : 3 ≤ p.1.length
  · have hk := (odd_card_crosses_of_isPerfectMatching hG hN hS).pos
    have hk' : (1 : ℚ) ≤ ((univ.filter fun e ↦ N e ∧ Crosses G p.1 e).card : ℚ) := by
      exact_mod_cast hk
    nlinarith [hpos h3]
  · obtain ⟨u, hu⟩ := eq_singleton_of_isOddSet hS h3
    have hmem : u ∈ G.verts := hS.2.1 u (by simp [hu])
    have hcard : (univ.filter fun e ↦ N e ∧ Crosses G p.1 e).card = 1 := by
      rw [← hN u hmem, degIn, hu]
      exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ by
        rw [crosses_singleton hG.fst_ne_snd])
    rw [hcard]
    simp

/-- A **certified perfect matching has minimum weight** among all perfect matchings. -/
theorem IsCertFor.weight_le (hG : G.WF) {c : List ℕ} {M : G.Edge → Prop} {π : Cert}
    (h : IsCertFor G c M π) {N : G.Edge → Prop} (hN : IsPerfectMatching G N) :
    G.weight c M ≤ G.weight c N := by
  have := total_le_weight hG h.2.1 hN
  rw [← h.2.2] at this
  exact_mod_cast this

/-! ### The fractional bound in cubic graphs -/

/-- **Weak duality against the point `1/3`**: in a cubic graph in which the cut of every odd set of
at least three vertices has at least three edges, three times the dual objective of a feasible
dual solution is at most the total cost. -/
theorem three_mul_total_le (hG : G.WF) (hcub : G.IsCubic)
    (hcut : ∀ S, IsOddSet G S → 3 ≤ S.length → 3 ≤ (univ.filter (Crosses G S)).card)
    {c : List ℕ} {π : Cert} (hπ : IsDualFeasible G c π) :
    3 * total π ≤ ∑ e : G.Edge, (c.getD e 0 : ℚ) := by
  refine le_trans ?_ (Finset.sum_le_sum fun e _ ↦ hπ.2 e)
  rw [sum_load, total, ← List.sum_map_mul_left]
  refine list_sum_map_le π fun p hp ↦ ?_
  obtain ⟨hS, hpos⟩ := hπ.1 p hp
  by_cases h3 : 3 ≤ p.1.length
  · have hk : (3 : ℚ) ≤ ((univ.filter (Crosses G p.1)).card : ℚ) := by
      exact_mod_cast hcut p.1 hS h3
    nlinarith [hpos h3]
  · obtain ⟨u, hu⟩ := eq_singleton_of_isOddSet hS h3
    have hmem : u ∈ G.verts := hS.2.1 u (by simp [hu])
    have hcard : (univ.filter (Crosses G p.1)).card = 3 := by
      rw [← hcub u hmem, MGraph.deg, hu]
      exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ crosses_singleton
        hG.fst_ne_snd u e)
    rw [hcard]
    norm_num

open Classical in
/-- A certified perfect matching `M` of a cubic graph whose odd sets of at least three vertices
have cuts of at least three edges satisfies `3 c(M) ≤ c(E)`. -/
theorem IsCertFor.three_mul_weight_le (hG : G.WF) (hcub : G.IsCubic)
    (hcut : ∀ S, IsOddSet G S → 3 ≤ S.length → 3 ≤ (univ.filter (Crosses G S)).card)
    {c : List ℕ} {M : G.Edge → Prop} {π : Cert} (h : IsCertFor G c M π) :
    3 * G.weight c M ≤ ∑ e : G.Edge, c.getD e 0 := by
  have := three_mul_total_le hG hcub hcut h.2.1
  rw [← h.2.2] at this
  exact_mod_cast this

end GraphicTSP.Matching
