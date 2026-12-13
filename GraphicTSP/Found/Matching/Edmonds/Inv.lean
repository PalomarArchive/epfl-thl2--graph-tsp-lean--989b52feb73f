module

public import GraphicTSP.Found.Matching.Edmonds.Laminar
public import GraphicTSP.Found.Matching.Edmonds.Relabel

/-!
# The invariant of the blossom algorithm

The event files (`Edmonds/Dual.lean`, `Grow.lean`, `Augment.lean`, `Shrink.lean`, `Expand.lean`),
`Final.lean` and `Potential.lean` use the field list of `Inv` (and `ForestAt`, `InvB`). To prove
`Inv I s'` for a new state, build it as `{ toLaminar := …, circ_tight := …, dual_nonneg := …,
feasible := …, obj_nonneg := …, mate_ok := …, forest := …, parity := … }`; `Laminar.congr` gives
`toLaminar` when the nested family is unchanged.

`Inv I s` extends `Laminar I s` (`Edmonds/Laminar.lean`: array lengths, alive vertices, the
parent pointers and the children of the nested family) by

* `circ_tight`: the circuit of an alive blossom (`CycJoins (Joins I s)`) consists of tight edges;
* `dual_nonneg`, `feasible`, `obj_nonneg`: dual feasibility and a nonnegative objective;
* `mate_ok`: the matching of `G/Ω` consists of tight edges;
* `forest`: the alternating forest, with a ghost depth (`ForestAt`);
* `parity`: the potentials of labeled vertices have one parity, constant on every node.

`InvB I i s` collects the bounds after `i` iterations, which make the clamp the identity.

Main results.

* Reading the invariant: `lab_cases`, `lab_eq_one_of_mateE_eq_none`,
  `lab_partner_of_lab_eq_one`, `of_lab_eq_two`, `of_lab_eq_zero`; the matching of `G/Ω` is
  symmetric (`isSurf_partner`, `mateE_partner`, `partner_partner`, `joins_partner`);
  `isDualFeasible_certOf`.
* Counting: `exists_root`, `exposed_pos`, `card_even_eq` (`#even = #roots + #odd`).
* The dual change: `pi_dualUpdate` (by `dualShift`), `laminar_dualUpdate`, `slack_dualUpdate`
  (an edge between distinct surface nodes `X`, `Y` loses `dualShift X + dualShift Y`),
  `sum_pi_dualUpdate`, `total_dualUpdate` (the objective grows by `t · #roots`),
  `candidates_nonneg`, `feasible_dualUpdate`, `isDualFeasible_dualUpdate`.
* **The bound on `α`** (Schrijver, below (21)): by weak duality every common lower bound `t ≥ 0`
  of the candidates is at most `B` (`le_B_of_le_candidates`); hence `candidates_ne_nil`,
  `min_candidates_le`, `alpha_eq` (the clamp `min B` never fires), `alpha_nonneg`, `alpha_le`,
  `alpha_le_B`, `alpha_mem`.
* The base case `inv_init` (no hypothesis), `invB_init`, and `clampS_eq_self` (the clamp is the
  identity under `Laminar` and `InvB I i` with `i ≤ fuel`).
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset State

/-! ### The invariant -/

/-- The forest condition at the surface node `X` for the ghost depth `d`:
* `X` even (label `1`): exposed (a root), or matched to an odd node of smaller depth;
* `X` odd (label `2`): matched to an even node, and its tree edge `t` (tight, with one end in
  `X`) leads to an even node of smaller depth (so `t` is not the mate edge:
  `Inv.tedgeE_ne_mateE`);
* `X` free (label `0`): matched to a free node. -/
def ForestAt (I : Inst) (s : State) (d : ℕ → ℕ) (X : ℕ) : Prop :=
  (s.lab X = 1 ∧ (s.mateE X = none ∨ (s.lab (partner I s X) = 2 ∧ d (partner I s X) < d X))) ∨
  (s.lab X = 2 ∧ s.mateE X ≠ none ∧ s.lab (partner I s X) = 1 ∧
    ∃ t, s.tedgeE X = some t ∧ t < I.m ∧ slack I s t = 0 ∧ endIn I s t X ∈ s.vertsOf I X ∧
      s.lab (other I s t X) = 1 ∧ d (other I s t X) < d X) ∨
  (s.lab X = 0 ∧ s.mateE X ≠ none ∧ s.lab (partner I s X) = 0)

/-- **The invariant** of the blossom algorithm: the shape and the nested family (`Laminar`), the
circuits of the blossoms, the duals, the matching of `G/Ω`, the alternating forest (with a ghost
depth) and the parity of the potentials. -/
structure Inv (I : Inst) (s : State) : Prop extends Laminar I s where
  /-- The circuit of an alive blossom: edge `i` joins the children `i` and `i + 1 mod len`, and
  every circuit edge is a tight edge of the graph. -/
  circ_tight : ∀ U, I.n ≤ U → s.isAlive U = true →
    CycJoins (Joins I s) (s.kidsOf U) (s.circOf U) ∧ ∀ e ∈ s.circOf U, e < I.m ∧ slack I s e = 0
  /-- Alive blossoms have nonnegative duals (Schrijver's (17)(i)). -/
  dual_nonneg : ∀ U, I.n ≤ U → s.isAlive U = true → 0 ≤ s.pi U
  /-- Every slack is nonnegative (Schrijver's (17)(ii)). -/
  feasible : ∀ j < I.m, 0 ≤ slack I s j
  /-- The dual objective is nonnegative (for the bound on `α`). -/
  obj_nonneg : 0 ≤ ((s.omega I).map s.pi).sum
  /-- The matching of `G/Ω`: a mate edge of a surface node is a tight edge leaving it towards a
  surface node with the same mate edge. -/
  mate_ok : ∀ X, s.isSurf I X → ∀ j, s.mateE X = some j →
    j < I.m ∧ slack I s j = 0 ∧ endIn I s j X ∈ s.vertsOf I X ∧ other I s j X ≠ X ∧
      s.isSurf I (other I s j X) ∧ s.mateE (other I s j X) = some j
  /-- The alternating forest, with a ghost depth `d` that decreases towards the roots. -/
  forest : ∃ d : ℕ → ℕ, ∀ X, s.isSurf I X → ForestAt I s d X
  /-- Parity (integrality): the vertices of labeled surface nodes have potentials of one
  parity `P`, and the potential has constant parity on the vertex set of every alive node. -/
  parity : ∃ P : ℤ, (∀ v < I.n, s.lab (s.top v) ≠ 0 → s.pot v % 2 = P) ∧
    ∀ x, s.isAlive x = true → ∀ u ∈ s.vertsOf I x, ∀ v ∈ s.vertsOf I x,
      s.pot u % 2 = s.pot v % 2

/-- The bounds of a state reached after `i` iterations, which make the clamp `clampS` the
identity. -/
structure InvB (I : Inst) (i : ℕ) (s : State) : Prop where
  nb_le : s.nb ≤ i
  dual_le : ∀ x, |s.pi x| ≤ (i : ℤ) * I.B
  parent_le : ∀ a ∈ s.parent, a ≤ I.L + I.m
  mate_le : ∀ a ∈ s.mate, a ≤ I.L + I.m
  label_le : ∀ a ∈ s.label, a ≤ I.L + I.m
  tedge_le : ∀ a ∈ s.tedge, a ≤ I.L + I.m
  kids_le : ∀ l ∈ s.kids, l.length ≤ I.L ∧ ∀ a ∈ l, a ≤ I.L + I.m
  circ_le : ∀ l ∈ s.circ, l.length ≤ I.L ∧ ∀ a ∈ l, a ≤ I.L + I.m

/-! ### Reading the invariant -/

section Read

variable {I : Inst} {s : State}

theorem partner_eq {X j : ℕ} (hm : s.mateE X = some j) : partner I s X = other I s j X := by
  simp [partner, hm]

theorem treeParent_eq {Z t : ℕ} (ht : s.tedgeE Z = some t) :
    treeParent I s Z = other I s t Z := by
  simp [treeParent, ht]

namespace Inv

theorem lab_cases (h : Inv I s) {X : ℕ} (hX : s.isSurf I X) :
    s.lab X = 0 ∨ s.lab X = 1 ∨ s.lab X = 2 := by
  obtain ⟨d, hd⟩ := h.forest
  rcases hd X hX with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨h0, -⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)
  · exact Or.inl h0

/-- Exposed surface nodes are even (roots). -/
theorem lab_eq_one_of_mateE_eq_none (h : Inv I s) {X : ℕ} (hX : s.isSurf I X)
    (hm : s.mateE X = none) : s.lab X = 1 := by
  obtain ⟨d, hd⟩ := h.forest
  rcases hd X hX with ⟨h1, -⟩ | ⟨-, h2, -⟩ | ⟨-, h0, -⟩
  · exact h1
  · exact absurd hm h2
  · exact absurd hm h0

/-- The partner of a matched even node is odd. -/
theorem lab_partner_of_lab_eq_one (h : Inv I s) {X : ℕ} (hX : s.isSurf I X) (h1 : s.lab X = 1)
    (hm : s.mateE X ≠ none) : s.lab (partner I s X) = 2 := by
  obtain ⟨d, hd⟩ := h.forest
  rcases hd X hX with ⟨-, h' | ⟨h', -⟩⟩ | ⟨h2, -⟩ | ⟨h0, -⟩
  · exact absurd h' hm
  · exact h'
  · omega
  · omega

/-- An odd node is matched to an even node and has a tight tree edge to an even node. -/
theorem of_lab_eq_two (h : Inv I s) {X : ℕ} (hX : s.isSurf I X) (h2 : s.lab X = 2) :
    s.mateE X ≠ none ∧ s.lab (partner I s X) = 1 ∧
      ∃ t, s.tedgeE X = some t ∧ t < I.m ∧ slack I s t = 0 ∧
        endIn I s t X ∈ s.vertsOf I X ∧ s.lab (other I s t X) = 1 := by
  obtain ⟨d, hd⟩ := h.forest
  rcases hd X hX with ⟨h1, -⟩ | ⟨-, hm, hp, t, ht, htj, hts, hte, htl, -⟩ | ⟨h0, -⟩
  · omega
  · exact ⟨hm, hp, t, ht, htj, hts, hte, htl⟩
  · omega

/-- A free node is matched to a free node. -/
theorem of_lab_eq_zero (h : Inv I s) {X : ℕ} (hX : s.isSurf I X) (h0 : s.lab X = 0) :
    s.mateE X ≠ none ∧ s.lab (partner I s X) = 0 := by
  obtain ⟨d, hd⟩ := h.forest
  rcases hd X hX with ⟨h1, -⟩ | ⟨h2, -⟩ | ⟨-, hm, hp⟩
  · omega
  · omega
  · exact ⟨hm, hp⟩

theorem isSurf_partner (h : Inv I s) {X j : ℕ} (hX : s.isSurf I X) (hm : s.mateE X = some j) :
    s.isSurf I (partner I s X) := by
  rw [partner_eq hm]
  exact (h.mate_ok X hX j hm).2.2.2.2.1

theorem mateE_partner (h : Inv I s) {X j : ℕ} (hX : s.isSurf I X) (hm : s.mateE X = some j) :
    s.mateE (partner I s X) = some j := by
  rw [partner_eq hm]
  exact (h.mate_ok X hX j hm).2.2.2.2.2

theorem partner_ne (h : Inv I s) {X j : ℕ} (hX : s.isSurf I X) (hm : s.mateE X = some j) :
    partner I s X ≠ X := by
  rw [partner_eq hm]
  exact (h.mate_ok X hX j hm).2.2.2.1

/-- **The matching of `G/Ω` is symmetric.** -/
theorem partner_partner (hE : EdgesIn I) (h : Inv I s) {X j : ℕ} (hX : s.isSurf I X)
    (hm : s.mateE X = some j) : partner I s (partner I s X) = X := by
  obtain ⟨hj, -, hin, hne, -, -⟩ := h.mate_ok X hX j hm
  obtain ⟨hu, hv, -⟩ := hE j hj
  rw [partner_eq (h.mateE_partner hX hm), partner_eq hm]
  exact (other_other h.parLt hX.2.2 hu hv hin hne).2.1

/-- The mate edge joins a node and its partner. -/
theorem joins_partner (hE : EdgesIn I) (h : Inv I s) {X j : ℕ} (hX : s.isSurf I X)
    (hm : s.mateE X = some j) : Joins I s j X (partner I s X) := by
  obtain ⟨hj, -, hin, hne, -, -⟩ := h.mate_ok X hX j hm
  obtain ⟨hu, hv, -⟩ := hE j hj
  rw [partner_eq hm]
  exact joins_of_leaves h.parLt hX.2.2 hu hv hin hne

/-- The tree edge of an odd node is not its mate edge (else its tree parent would be its
partner, of both smaller and larger depth). -/
theorem tedgeE_ne_mateE (hE : EdgesIn I) (h : Inv I s) {X : ℕ} (hX : s.isSurf I X)
    (h2 : s.lab X = 2) : s.tedgeE X ≠ s.mateE X := by
  obtain ⟨d, hd⟩ := h.forest
  rcases hd X hX with ⟨h1, -⟩ | ⟨-, -, hp, t, ht, -, -, -, -, hdt⟩ | ⟨h0, -⟩
  · omega
  · intro heq
    have hm : s.mateE X = some t := heq.symm.trans ht
    have hY := h.isSurf_partner hX hm
    have hpp := h.partner_partner hE hX hm
    rw [← partner_eq hm] at hdt
    rcases hd _ hY with ⟨-, hn | ⟨-, hlt⟩⟩ | ⟨h2', -⟩ | ⟨h0', -⟩
    · rw [h.mateE_partner hX hm] at hn
      cases hn
    · rw [hpp] at hlt
      omega
    · omega
    · omega
  · omega

/-- **The dual solution of a state satisfying the invariant is feasible.** -/
theorem isDualFeasible_certOf (hE : EdgesIn I) (h : Inv I s) :
    IsDualFeasible I.graph I.w (certOf I s) :=
  h.toLaminar.isDualFeasible_certOf hE h.dual_nonneg h.feasible

end Inv

end Read

/-! ### Counting the forest -/

section Count

variable {I : Inst} {s : State}

/-- An unmatched surface node exists when the matching is not perfect. -/
theorem exists_root (hp : isPerfect I s = false) : ∃ X, s.isSurf I X ∧ s.mateE X = none := by
  rw [isPerfect, List.all_eq_false] at hp
  obtain ⟨X, hX, hX'⟩ := hp
  refine ⟨X, mem_surface.1 hX, ?_⟩
  have h0 : s.mate.getD X 0 = 0 := by simpa using hX'
  rw [mateE, h0]
  rfl

theorem exposed_pos (hp : isPerfect I s = false) : 0 < exposed I s := by
  obtain ⟨X, hX, hm⟩ := exists_root hp
  exact List.length_pos_of_mem (List.mem_filter.2 ⟨mem_surface.2 hX, by simpa using hm⟩)

/-- **`#even = #roots + #odd`**: every root is even, and the partner map is a bijection between
the odd nodes and the matched even nodes. -/
theorem Inv.card_even_eq (hE : EdgesIn I) (h : Inv I s) :
    ((s.surface I).filter (s.lab · = 1)).length =
      ((s.surface I).filter (s.mateE · = none)).length +
        ((s.surface I).filter (s.lab · = 2)).length := by
  rw [List.length_eq_length_filter_add (fun X ↦ decide (s.mateE X = none)), List.filter_filter,
    List.filter_filter]
  congr 1
  · congr 1
    refine List.filter_congr fun X hX ↦ ?_
    by_cases hm : s.mateE X = none
    · simp [hm, h.lab_eq_one_of_mateE_eq_none (mem_surface.1 hX) hm]
    · simp [hm]
  · rw [← List.toFinset_card_of_nodup (nodup_surface.filter _),
      ← List.toFinset_card_of_nodup (nodup_surface.filter _)]
    have mA : ∀ X, X ∈ ((s.surface I).filter fun X ↦
        !decide (s.mateE X = none) && decide (s.lab X = 1)).toFinset ↔
        s.isSurf I X ∧ s.mateE X ≠ none ∧ s.lab X = 1 := by
      intro X
      simp [mem_surface]
    have mB : ∀ X, X ∈ ((s.surface I).filter (s.lab · = 2)).toFinset ↔
        s.isSurf I X ∧ s.lab X = 2 := by
      intro X
      simp [mem_surface]
    refine Finset.card_nbij' (partner I s) (partner I s) ?_ ?_ ?_ ?_
    · intro X hX
      rw [Finset.mem_coe, mA] at hX
      rw [Finset.mem_coe, mB]
      obtain ⟨hX, hm, h1⟩ := hX
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hm
      exact ⟨h.isSurf_partner hX hj, h.lab_partner_of_lab_eq_one hX h1 hm⟩
    · intro X hX
      rw [Finset.mem_coe, mB] at hX
      rw [Finset.mem_coe, mA]
      obtain ⟨hX, h2⟩ := hX
      obtain ⟨hm, hp, -⟩ := h.of_lab_eq_two hX h2
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hm
      exact ⟨h.isSurf_partner hX hj, by rw [h.mateE_partner hX hj]; simp, hp⟩
    · intro X hX
      rw [Finset.mem_coe, mA] at hX
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hX.2.1
      exact h.partner_partner hE hX.1 hj
    · intro X hX
      rw [Finset.mem_coe, mB] at hX
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (h.of_lab_eq_two hX.1 hX.2).1
      exact h.partner_partner hE hX.1 hj

end Count

/-! ### The dual change -/

section Dual

variable {I : Inst} {s : State}

/-- The change of the dual of the node `x` in the dual change by `t`: `+t` on even surface
nodes, `-t` on odd ones, `0` elsewhere. -/
def dualShift (I : Inst) (s : State) (t : ℤ) (x : ℕ) : ℤ :=
  if s.isSurf I x then (if s.lab x = 1 then t else if s.lab x = 2 then -t else 0) else 0

theorem pi_dualUpdate (hd : s.dual.length = s.size I) (t : ℤ) (x : ℕ) :
    (dualUpdate I s t).pi x = s.pi x + dualShift I s t x := by
  by_cases hx : x < s.dual.length
  · have hx' : x < (s.dual.mapIdx fun x d ↦ if s.isSurf I x then
        (if s.lab x = 1 then d + t else if s.lab x = 2 then d - t else d) else d).length := by
      simpa using hx
    simp only [State.pi, dualUpdate]
    rw [List.getD_eq_getElem _ _ hx', List.getElem_mapIdx, List.getD_eq_getElem _ _ hx, dualShift]
    split_ifs <;> ring
  · have hns : ¬ s.isSurf I x := fun h' ↦ hx (hd ▸ h'.1)
    simp only [State.pi, dualUpdate]
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hx),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hx)]
    simp [dualShift, hns]

/-- Only the duals change in a dual change. -/
theorem dualUpdate_eq (t : ℤ) : dualUpdate I s t = { s with dual := (dualUpdate I s t).dual } :=
  rfl

theorem laminar_dualUpdate (hl : Laminar I s) (t : ℤ) : Laminar I (dualUpdate I s t) :=
  { hl with len_dual := by simpa [dualUpdate, State.size] using hl.len_dual }

/-- The surface nodes on the part of the chain of `u` outside the chain of `v`: only `top u`. -/
theorem sum_dualShift (hl : Laminar I s) (t : ℤ) (u v : ℕ) :
    ∑ x ∈ (s.anc u).toFinset.filter (· ∉ s.anc v), dualShift I s t x =
      if s.top u = s.top v then 0 else dualShift I s t (s.top u) := by
  have key : ∀ x ∈ (s.anc u).toFinset.filter (· ∉ s.anc v), x ≠ s.top u →
      dualShift I s t x = 0 := by
    intro x hx hne
    simp only [Finset.mem_filter, List.mem_toFinset] at hx
    have hxs : ¬ s.isSurf I x := fun hxs ↦ hne (eq_top_of_mem_anc hl.parLt hx.1 hxs.2.2)
    simp [dualShift, hxs]
  split_ifs with heq
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hne : x = s.top u
    · subst hne
      simp only [Finset.mem_filter, List.mem_toFinset] at hx
      exact absurd (heq ▸ top_mem_anc hl.parLt v) hx.2
    · exact key x hx hne
  · refine Finset.sum_eq_single_of_mem _ ?_ key
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨top_mem_anc hl.parLt u,
      fun h ↦ heq ((mem_anc_iff_top_eq hl.parLt (par_top hl.parLt u)).1 h).symm⟩

/-- **The slack after a dual change by `t`**: an edge between distinct surface nodes `X`, `Y`
loses `dualShift X + dualShift Y`; an edge inside a surface node keeps its slack. -/
theorem slack_dualUpdate (hl : Laminar I s) (t : ℤ) (j : ℕ) :
    slack I (dualUpdate I s t) j = slack I s j -
      (if s.top (I.edge j).1 = s.top (I.edge j).2 then 0 else
        dualShift I s t (s.top (I.edge j).1) + dualShift I s t (s.top (I.edge j).2)) := by
  have hpar : (dualUpdate I s t).parent = s.parent := rfl
  rw [slack_eq_sum (parLt_congr hpar hl.parLt), slack_eq_sum hl.parLt, anc_congr hpar]
  simp only [pi_dualUpdate hl.len_dual, Finset.sum_add_distrib, sum_dualShift hl]
  by_cases heq : s.top (I.edge j).1 = s.top (I.edge j).2
  · simp only [heq, ite_true]
    ring
  · simp only [heq, Ne.symm heq, ite_false]
    ring

/-- Summing the shifts over a list of surface labels. -/
theorem sum_map_labShift (t : ℤ) (l : List ℕ) :
    (l.map fun x ↦ if s.lab x = 1 then t else if s.lab x = 2 then -t else 0).sum =
      t * ((l.filter (s.lab · = 1)).length - (l.filter (s.lab · = 2)).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases h1 : s.lab a = 1
    · simp only [h1, decide_true, ite_true, List.length_cons]
      push_cast
      ring
    · by_cases h2 : s.lab a = 2
      · simp [h2]
        ring
      · simp [h1, h2]

/-- **The dual objective after a dual change by `t`** grows by `t` per exposed node
(`#even - #odd = #roots`, `card_even_eq`). -/
theorem Inv.sum_pi_dualUpdate (hE : EdgesIn I) (h : Inv I s) (t : ℤ) :
    (((dualUpdate I s t).omega I).map (dualUpdate I s t).pi).sum =
      ((s.omega I).map s.pi).sum + t * exposed I s := by
  have homega : (dualUpdate I s t).omega I = s.omega I := rfl
  rw [homega, List.map_congr_left (fun x _ ↦ pi_dualUpdate h.len_dual t x), List.sum_map_add]
  congr 1
  have hfilt : (s.omega I).filter (fun x ↦ s.isSurf I x) = s.surface I := by
    rw [State.omega, State.surface, List.filter_filter]
    refine List.filter_congr fun X _ ↦ ?_
    by_cases hX : s.isSurf I X
    · simp [hX, hX.2.1]
    · simp [hX]
  have hsplit : ∀ l : List ℕ, (l.map (dualShift I s t)).sum = ((l.filter (fun x ↦ s.isSurf I x)).map
      fun x ↦ if s.lab x = 1 then t else if s.lab x = 2 then -t else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      by_cases ha : s.isSurf I a
      · simp [ha, ih, dualShift]
      · simp [ha, ih, dualShift]
  rw [hsplit, hfilt, sum_map_labShift, h.card_even_eq hE, exposed]
  push_cast
  ring

theorem Inv.total_dualUpdate (hE : EdgesIn I) (h : Inv I s) (t : ℤ) :
    total (certOf I (dualUpdate I s t)) = total (certOf I s) + t * exposed I s := by
  rw [total_certOf, total_certOf, h.sum_pi_dualUpdate hE]
  push_cast
  ring

/-- The candidates of the dual step are nonnegative. -/
theorem Inv.candidates_nonneg (h : Inv I s) {a : ℤ} (ha : a ∈ candidates I s) : 0 ≤ a := by
  simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at ha
  rcases ha with (⟨X, ⟨hX, hX'⟩, rfl⟩ | ⟨j, ⟨hj, -⟩, rfl⟩) | ⟨j, ⟨hj, -⟩, rfl⟩
  · simp only [decide_eq_true_eq] at hX'
    exact h.dual_nonneg X hX'.1 (mem_surface.1 hX).2.1
  · exact h.feasible j hj
  · exact Int.ediv_nonneg (h.feasible j hj) (by norm_num)

/-- **Feasibility after a dual change by any `t ∈ [0, min candidates]`** (Schrijver, below
(21)): even–free edges lose `t`, even–even edges `2t`, odd blossoms `t`; nothing else loses. -/
theorem Inv.feasible_dualUpdate (hE : EdgesIn I) (h : Inv I s) {t : ℤ} (ht0 : 0 ≤ t)
    (ht : ∀ a ∈ candidates I s, t ≤ a) :
    (∀ U, I.n ≤ U → (dualUpdate I s t).isAlive U = true → 0 ≤ (dualUpdate I s t).pi U) ∧
      ∀ j < I.m, 0 ≤ slack I (dualUpdate I s t) j := by
  constructor
  · intro U hU hUa
    rw [pi_dualUpdate h.len_dual]
    have h0 := h.dual_nonneg U hU hUa
    by_cases hs : s.isSurf I U
    · rcases h.lab_cases hs with h1 | h1 | h1
      · simp [dualShift, hs, h1, h0]
      · simp only [dualShift, hs, h1, ite_true]
        omega
      · have : t ≤ s.pi U := ht _ (by
          simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
          exact Or.inl (Or.inl ⟨U, ⟨mem_surface.2 hs, by simp [hU, h1]⟩, rfl⟩))
        simp only [dualShift, hs, h1, ite_true]
        omega
    · simp [dualShift, hs, h0]
  · intro j hj
    rw [slack_dualUpdate h.toLaminar]
    have hf := h.feasible j hj
    obtain ⟨hu, hv, -⟩ := hE j hj
    have hX := h.isSurf_top_of_lt hu
    have hY := h.isSurf_top_of_lt hv
    split_ifs with heq
    · omega
    have hfree : evenFree I s j → t ≤ slack I s j := fun hj' ↦ ht _ (by
      simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
      exact Or.inl (Or.inr ⟨j, ⟨hj, by simpa using hj'⟩, rfl⟩))
    have heven : evenEven I s j → 2 * t ≤ slack I s j := fun hj' ↦ by
      have := ht _ (by
        simp only [candidates, List.mem_append, List.mem_map, List.mem_filter, List.mem_range]
        exact Or.inr ⟨j, ⟨hj, by simpa using hj'⟩, rfl⟩)
      have := Int.ediv_mul_le (slack I s j) (b := 2) (by norm_num)
      omega
    simp only [evenFree, evenEven] at hfree heven
    simp only [dualShift, hX, hY, ite_true]
    rcases h.lab_cases hX with h1 | h1 | h1 <;> rcases h.lab_cases hY with h2 | h2 | h2 <;>
      simp [h1, h2, heq] at hfree heven ⊢ <;> omega

theorem Inv.isDualFeasible_dualUpdate (hE : EdgesIn I) (h : Inv I s) {t : ℤ} (ht0 : 0 ≤ t)
    (ht : ∀ a ∈ candidates I s, t ≤ a) :
    IsDualFeasible I.graph I.w (certOf I (dualUpdate I s t)) :=
  (laminar_dualUpdate h.toLaminar t).isDualFeasible_certOf hE
    (h.feasible_dualUpdate hE ht0 ht).1 (h.feasible_dualUpdate hE ht0 ht).2

end Dual

/-! ### The dual step `α` is at most `B` (weak duality) -/

section Alpha

variable {I : Inst} {s : State}

/-- The weight of any edge set is at most `B`. -/
theorem weight_le_B (hI : Hyp I) (M : I.graph.Edge → Prop) : I.graph.weight I.w M ≤ I.B := by
  classical
  refine le_trans ?_ hI.sum_le
  rw [MGraph.weight]
  refine le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ I.w.getD i 0), ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  exact sum_range_getD_le I.w _

/-- **Every common lower bound `t ≥ 0` of the candidates is at most `B`**: after the dual change
by `t` the dual solution is feasible (`feasible_dualUpdate`), so by weak duality its objective,
at least `t`, is at most the weight `≤ B` of a perfect matching. -/
theorem Inv.le_B_of_le_candidates (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false)
    {t : ℤ} (ht0 : 0 ≤ t) (ht : ∀ a ∈ candidates I s, t ≤ a) : t ≤ I.B := by
  obtain ⟨M, hM⟩ := hI.pm
  have hfeas := h.isDualFeasible_dualUpdate hI.edgesIn ht0 ht
  have hle := total_le_weight hI.wf hfeas hM
  rw [h.total_dualUpdate hI.edgesIn, total_certOf] at hle
  have hw : (I.graph.weight I.w M : ℚ) ≤ I.B := by exact_mod_cast weight_le_B hI M
  have hobj : (0 : ℚ) ≤ (((s.omega I).map s.pi).sum : ℤ) := by exact_mod_cast h.obj_nonneg
  have hex : (1 : ℚ) ≤ exposed I s := by exact_mod_cast exposed_pos hp
  have ht0' : (0 : ℚ) ≤ t := by exact_mod_cast ht0
  have : (t : ℚ) ≤ I.B := by nlinarith
  exact_mod_cast this

/-- **The candidate list is nonempty** on a non-perfect state. -/
theorem Inv.candidates_ne_nil (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    candidates I s ≠ [] := by
  intro hnil
  have := h.le_B_of_le_candidates hI hp (t := I.B + 1) (by positivity) (by simp [hnil])
  omega

theorem Inv.min_candidates_nonneg (h : Inv I s) : 0 ≤ (candidates I s).min?.getD I.B := by
  cases hm : (candidates I s).min? with
  | none => simp
  | some a => exact h.candidates_nonneg (List.min?_mem hm)

/-- **The least candidate is at most `B`**: the clamp `min B` in `alpha` never fires. -/
theorem Inv.min_candidates_le (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    (candidates I s).min?.getD I.B ≤ I.B := by
  cases hm : (candidates I s).min? with
  | none => simp
  | some a =>
    have ha := List.min?_eq_some_iff.1 hm
    exact h.le_B_of_le_candidates hI hp (h.candidates_nonneg ha.1) ha.2

theorem Inv.alpha_eq (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    alpha I s = (candidates I s).min?.getD I.B :=
  min_eq_right (h.min_candidates_le hI hp)

theorem Inv.alpha_nonneg (h : Inv I s) : 0 ≤ alpha I s :=
  le_min (by positivity) h.min_candidates_nonneg

theorem alpha_le_B : alpha I s ≤ I.B := min_le_left _ _

/-- `α` is at most every candidate. -/
theorem alpha_le {a : ℤ} (ha : a ∈ candidates I s) : alpha I s ≤ a := by
  cases hm : (candidates I s).min? with
  | none => simp [List.min?_eq_none_iff.1 hm] at ha
  | some b =>
    refine (min_le_right _ _).trans ?_
    rw [hm, Option.getD_some]
    exact (List.min?_eq_some_iff.1 hm).2 a ha

/-- **`α` is a candidate** on a non-perfect state: some candidate becomes `0` after the change. -/
theorem Inv.alpha_mem (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = false) :
    alpha I s ∈ candidates I s := by
  rw [h.alpha_eq hI hp]
  cases hm : (candidates I s).min? with
  | none => exact absurd (List.min?_eq_none_iff.1 hm) (h.candidates_ne_nil hI hp)
  | some a => exact List.min?_mem hm

end Alpha

/-! ### The initial state -/

section Init

variable {I : Inst}

theorem size_init : (init I).size I = I.n := by simp [State.size, init]

theorem par_init (x : ℕ) : (init I).par x = none := by
  simp only [State.par, init]
  by_cases hx : x < I.n
  · rw [List.getD_replicate _ hx]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hx)]
    rfl

theorem pi_init (x : ℕ) : (init I).pi x = 0 := by
  simp only [State.pi, init]
  by_cases hx : x < I.n
  · exact List.getD_replicate _ hx
  · exact List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hx)

theorem isAlive_init {x : ℕ} : (init I).isAlive x = true ↔ x < I.n := by
  simp only [State.isAlive, init]
  by_cases hx : x < I.n
  · simp [hx]
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hx)]
    simp [hx]

theorem mateE_init (x : ℕ) : (init I).mateE x = none := by
  simp only [State.mateE, init]
  by_cases hx : x < I.n
  · rw [List.getD_replicate _ hx]
    rfl
  · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hx)]
    rfl

theorem lab_init {x : ℕ} (hx : x < I.n) : (init I).lab x = 1 := by
  simp only [State.lab, init]
  exact List.getD_replicate _ hx

theorem pi_init_eq : (init I).pi = fun _ ↦ 0 := funext pi_init

theorem pot_init (v : ℕ) : (init I).pot v = 0 := by
  simp [State.pot, pi_init_eq]

/-- **The invariant holds initially** (no hypothesis on the instance is needed): every vertex is
an exposed even root, there are no blossoms, and all duals are `0`. -/
theorem inv_init : Inv I (init I) where
  len_parent := by simp [init, State.size]
  len_kids := by simp [init, State.size]
  len_circ := by simp [init, State.size]
  len_alive := by simp [init, State.size]
  len_dual := by simp [init, State.size]
  len_mate := by simp [init, State.size]
  len_label := by simp [init, State.size]
  len_tedge := by simp [init, State.size]
  vert_alive v hv := isAlive_init.2 hv
  par_gt x p h := by simp [par_init] at h
  kids_par U hU hUa := absurd (isAlive_init.1 hUa) (by omega)
  kids_odd U hU hUa := absurd (isAlive_init.1 hUa) (by omega)
  circ_tight U hU hUa := absurd (isAlive_init.1 hUa) (by omega)
  dual_nonneg U hU hUa := absurd (isAlive_init.1 hUa) (by omega)
  feasible j _ := by simp [slack, pi_init_eq]
  obj_nonneg := by simp [pi_init_eq]
  mate_ok X _ j hj := by simp [mateE_init] at hj
  forest := ⟨fun _ ↦ 0, fun X hX ↦ Or.inl ⟨lab_init (size_init (I := I) ▸ hX.1),
    Or.inl (mateE_init X)⟩⟩
  parity := ⟨0, fun v _ _ ↦ by simp [pot_init], fun x _ u _ v _ ↦ by simp [pot_init]⟩

theorem invB_init : InvB I 0 (init I) where
  nb_le := le_rfl
  dual_le x := by simp [pi_init]
  parent_le a ha := by
    rw [init, List.mem_replicate] at ha
    omega
  mate_le a ha := by
    rw [init, List.mem_replicate] at ha
    omega
  label_le a ha := by
    rw [init, List.mem_replicate] at ha
    have : 1 ≤ I.fuel := Nat.one_le_iff_ne_zero.2 (by simp [Inst.fuel])
    simp only [Inst.L]
    omega
  tedge_le a ha := by
    rw [init, List.mem_replicate] at ha
    omega
  kids_le l hl := by
    rw [init, List.mem_replicate] at hl
    simp [hl.2]
  circ_le l hl := by
    rw [init, List.mem_replicate] at hl
    simp [hl.2]

end Init

/-! ### The clamp is the identity on reachable states -/

section Clamp

variable {I : Inst} {s : State}

theorem clampList_eq_self {L b : ℕ} {l : List ℕ} (hl : l.length ≤ L) (hb : ∀ a ∈ l, a ≤ b) :
    clampList L b l = l := by
  rw [clampList, List.take_of_length_le hl]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun a ha ↦ min_eq_left (hb a ha)

/-- **The clamp never fires** on a state with the shape of `Laminar` and the bounds `InvB I i`
after at most `fuel` iterations. -/
theorem clampS_eq_self (hl : Laminar I s) {i : ℕ} (hb : InvB I i s) (hi : i ≤ I.fuel) :
    clampS I s = s := by
  have hsz : s.size I ≤ I.L := by
    have := hb.nb_le
    simp only [State.size, Inst.L]
    omega
  have hK : ∀ z ∈ s.dual, max (-(I.K : ℤ)) (min (I.K : ℤ) z) = z := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hz
    have h1 := hb.dual_le x
    rw [State.pi, List.getD_eq_getElem _ _ hx] at h1
    have h2 : (i : ℤ) * I.B ≤ I.K := by
      simp only [Inst.K, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
    rw [abs_le] at h1
    rw [min_eq_right (by omega), max_eq_right (by omega)]
  obtain ⟨nb, parent, kids, circ, alive, dual, mate, label, tedge⟩ := s
  simp only [clampS, State.mk.injEq]
  have hnb : nb ≤ I.L := by
    simp only [State.size] at hsz
    omega
  refine ⟨min_eq_left hnb,
    clampList_eq_self (hl.len_parent ▸ hsz) hb.parent_le, ?_, ?_,
    List.take_of_length_le (hl.len_alive ▸ hsz), ?_,
    clampList_eq_self (hl.len_mate ▸ hsz) hb.mate_le,
    clampList_eq_self (hl.len_label ▸ hsz) hb.label_le,
    clampList_eq_self (hl.len_tedge ▸ hsz) hb.tedge_le⟩
  · rw [List.take_of_length_le (hl.len_kids ▸ hsz)]
    conv_rhs => rw [← List.map_id kids]
    exact List.map_congr_left fun l hl' ↦
      clampList_eq_self (hb.kids_le l hl').1 (hb.kids_le l hl').2
  · rw [List.take_of_length_le (hl.len_circ ▸ hsz)]
    conv_rhs => rw [← List.map_id circ]
    exact List.map_congr_left fun l hl' ↦
      clampList_eq_self (hb.circ_le l hl').1 (hb.circ_le l hl').2
  · rw [List.take_of_length_le (hl.len_dual ▸ hsz)]
    conv_rhs => rw [← List.map_id dual]
    exact List.map_congr_left hK

end Clamp

end GraphicTSP.Matching.Edmonds
