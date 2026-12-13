module

public import GraphicTSP.Found.Matching.Edmonds.Defs

/-!
# The nested family of a blossom state

Derived views of a `State` (`Edmonds/Defs.lean`) and their lemmas. Lemmas are stated under the
weakest hypothesis that makes them true, so that the event files can apply them to the new states
they build.

* **`ParLt s`** (parent pointers increase strictly and stay inside the parent array) makes `anc`
  the full ancestor chain: `anc_of_par_eq_none`, `anc_of_par_eq_some` (the fuel `|parent|`
  suffices: `ancAux_eq_anc`); induction towards the top (`ParLt.induction`); membership is the
  reflexive-transitive closure of the parent relation (`mem_anc_iff`, `mem_anc_trans`); ids
  increase along a chain (`le_of_mem_anc`); chains are repetition-free (`nodup_anc`) and totally
  ordered (`mem_anc_total`); a node has at most one child on a chain
  (`eq_of_par_eq_of_mem_anc`); `top` (`par_top`, `top_mem_anc`, `top_eq_of_mem_anc`, and
  `mem_anc_iff_top_eq`: a node without parent lies on the chain of `v` iff it is `top v`).
* **`Laminar I s`**: the shape and the nested family, the first part of the invariant (`Inv`,
  `Edmonds/Inv.lean`, extends it). Consequences: `isSurf_top` (the top of an alive node is a
  surface node); vertex sets (`vertsOf_of_lt`: singletons; `mem_vertsOf_kids`,
  `vertsOf_eq_biUnion`: a blossom is the disjoint union of its children; `disjoint_vertsOf`;
  `odd_card_vertsOf`; `surface_partition`; `card_surface_le`: at most `n` surface nodes;
  `length_filter_top`; `card_omega_le`: `|Ω| ≤ 2n`); `childToward` (`childToward_spec`,
  `childToward_eq`, `childToward_mem`).
* **Edges between surface nodes** (`EdgesIn I`, a consequence of `Hyp`): `endIn` and `other` in
  terms of `top` (`other_eq_ite`, `endIn_eq_ite`); `leaves_iff` (the edge leaves `X` towards `Y`
  iff its ends lie in `X` and `Y`, a symmetric condition); `other_other` (seen from the other
  side, the edge comes back); `Joins I s e a b` (the edge `e` joins the vertex sets of `a` and
  `b`: the relation of circuits and root paths for `CycJoins`, `PathJoins`) and `joins_iff`.
* **Slacks and the dual solution** `certOf`: `slack_eq_sum`, `slack_mod_two` (parity),
  `crosses_vertsOf_iff`, `load_certOf` (`load = w − slack`), `total_certOf`, `isOddSet_certOf`,
  `isDualFeasible_certOf`.
* **Congruence**: `anc`, `top`, `vertsOf`, `endIn`, `other`, `partner`, `slack`, … depend only on
  some of the arrays (`anc_congr`, …, `slack_congr`), and `Laminar.congr` transfers `Laminar` to
  a state with the same nested family (dual change, grow, augment).
* **Changing the parent array** (shrink, expand), in terms of parent pointers only: a new root
  `U` above the nodes `ks` (`anc_newRoot`: chains below `ks` get `U` appended; `top_newRoot`,
  `mem_vertsOf_newRoot`, `mem_vertsOf_newRoot_self`), and deleting the root `U`
  (`anc_delRoot`: `U` is removed from the chains; `top_delRoot`: the new top below `U` is
  `childToward s U x`; `mem_vertsOf_delRoot`).
* **Offset duals** (`natOfDual`, `dualOfNat`): the `ofNat`/`toInt` bridge for an encoding of the
  duals by natural numbers.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset

/-! ### Array accessors -/

namespace State

variable (s : State)

theorem par_eq_none_of_le {x : ℕ} (h : s.parent.length ≤ x) : s.par x = none := by
  rw [par, List.getD_eq_default _ _ h]
  rfl

theorem isAlive_lt {x : ℕ} (h : s.isAlive x = true) : x < s.alive.length := by
  by_contra hx
  rw [isAlive, List.getD_eq_default _ _ (Nat.le_of_not_lt hx)] at h
  exact absurd h (by decide)

/-- Parent pointers increase strictly and stay inside the parent array: the hypothesis under
which `anc` is the full ancestor chain. -/
def ParLt : Prop := ∀ x p, s.par x = some p → x < p ∧ p < s.parent.length

variable {s}

/-! ### The ancestor chain -/

theorem ancAux_succ (hs : s.ParLt) {k x : ℕ} (h : s.parent.length ≤ k + x) :
    s.ancAux (k + 1) x = s.ancAux k x := by
  induction k generalizing x with
  | zero =>
    have : s.par x = none := s.par_eq_none_of_le (by omega)
    simp [ancAux, this]
  | succ k ih =>
    cases hp : s.par x with
    | none => simp [ancAux, hp]
    | some p =>
      have := hs x p hp
      rw [ancAux.eq_2, ancAux.eq_2, hp]
      simp only
      rw [ih (by omega)]

theorem ancAux_add (hs : s.ParLt) {k x : ℕ} (h : s.parent.length ≤ k + x) (i : ℕ) :
    s.ancAux (k + i) x = s.ancAux k x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, ancAux_succ hs (by omega), ih]

/-- Any fuel that covers the parent array gives the full chain. -/
theorem ancAux_eq_anc (hs : s.ParLt) {k x : ℕ} (h : s.parent.length ≤ k + x) :
    s.ancAux k x = s.anc x := by
  have h1 := ancAux_add hs (k := min k s.parent.length) (x := x) (by omega)
    (k - min k s.parent.length)
  have h2 := ancAux_add hs (k := min k s.parent.length) (x := x) (by omega)
    (s.parent.length - min k s.parent.length)
  rw [Nat.add_sub_cancel' (Nat.min_le_left _ _)] at h1
  rw [Nat.add_sub_cancel' (Nat.min_le_right _ _)] at h2
  rw [anc, h1, h2]

theorem anc_eq_cons (x : ℕ) : s.anc x = x :: (s.anc x).tail := by
  rw [anc]
  exact s.ancAux_eq_cons _ _

theorem anc_of_par_eq_none {x : ℕ} (h : s.par x = none) : s.anc x = [x] :=
  s.ancAux_of_par_eq_none h _

theorem anc_of_par_eq_some (hs : s.ParLt) {x p : ℕ} (h : s.par x = some p) :
    s.anc x = x :: s.anc p := by
  have hxp := hs x p h
  have hL : s.parent.length = (s.parent.length - 1) + 1 := by omega
  rw [anc, hL, ancAux.eq_2, h]
  simp only [List.cons.injEq, true_and]
  exact ancAux_eq_anc hs (by omega)

/-- Induction along parent pointers (towards the top). -/
theorem ParLt.induction (hs : s.ParLt) {P : ℕ → Prop} (h0 : ∀ x, s.par x = none → P x)
    (h1 : ∀ x p, s.par x = some p → P p → P x) (x : ℕ) : P x := by
  suffices ∀ k x, s.parent.length - x = k → P x from this _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hk
    cases hp : s.par x with
    | none => exact h0 x hp
    | some p => exact h1 x p hp (ih _ (by have := hs x p hp; omega) p rfl)

theorem mem_anc_self (x : ℕ) : x ∈ s.anc x := by
  rw [anc, ancAux_eq_cons]
  exact List.mem_cons_self

theorem anc_ne_nil (x : ℕ) : s.anc x ≠ [] := List.ne_nil_of_mem (mem_anc_self x)

theorem head?_anc (x : ℕ) : (s.anc x).head? = some x := by
  rw [anc, ancAux_eq_cons]
  rfl

theorem mem_anc_of_par_eq_some (hs : s.ParLt) {x p : ℕ} (h : s.par x = some p) :
    p ∈ s.anc x := by
  rw [anc_of_par_eq_some hs h]
  exact List.mem_cons_of_mem _ (mem_anc_self p)

/-- Membership in `anc` is the reflexive-transitive closure of the parent relation. -/
theorem mem_anc_iff (hs : s.ParLt) {x y : ℕ} :
    y ∈ s.anc x ↔ Relation.ReflTransGen (fun a b ↦ s.par a = some b) x y := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [anc_of_par_eq_none hx, List.mem_singleton]
    constructor
    · rintro rfl
      exact .refl
    · intro h
      rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, _⟩
      · exact h.symm
      · rw [hx] at hc
        exact absurd hc (by simp)
  | h1 x p hp ih =>
    rw [anc_of_par_eq_some hs hp, List.mem_cons, Relation.ReflTransGen.cases_head_iff, ih]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr ⟨p, hp, h⟩
    · rintro (h | ⟨c, hc, h⟩)
      · exact Or.inl h.symm
      · rw [hp, Option.some_inj] at hc
        subst hc
        exact Or.inr h

theorem mem_anc_trans (hs : s.ParLt) {x y z : ℕ} (hy : y ∈ s.anc x) (hz : z ∈ s.anc y) :
    z ∈ s.anc x :=
  (mem_anc_iff hs).2 (((mem_anc_iff hs).1 hy).trans ((mem_anc_iff hs).1 hz))

/-- Ancestors have larger ids. -/
theorem le_of_mem_anc (hs : s.ParLt) {x y : ℕ} (hy : y ∈ s.anc x) : x ≤ y := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [anc_of_par_eq_none hx, List.mem_singleton] at hy
    omega
  | h1 x p hp ih =>
    rw [anc_of_par_eq_some hs hp, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · exact (hs x p hp).1.le.trans (ih hy)

theorem lt_of_mem_anc (hs : s.ParLt) {x y : ℕ} (hy : y ∈ s.anc x) (hne : y ≠ x) : x < y :=
  lt_of_le_of_ne (le_of_mem_anc hs hy) (Ne.symm hne)

theorem nodup_anc (hs : s.ParLt) (x : ℕ) : (s.anc x).Nodup := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [anc_of_par_eq_none hx]
    exact List.nodup_singleton x
  | h1 x p hp ih =>
    rw [anc_of_par_eq_some hs hp]
    refine List.nodup_cons.2 ⟨fun hx ↦ ?_, ih⟩
    have := le_of_mem_anc hs hx
    have := (hs x p hp).1
    omega

/-- The chain of `x` is totally ordered by the ancestor relation. -/
theorem mem_anc_total (hs : s.ParLt) {x y z : ℕ} (hy : y ∈ s.anc x) (hz : z ∈ s.anc x) :
    z ∈ s.anc y ∨ y ∈ s.anc z := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [anc_of_par_eq_none hx, List.mem_singleton] at hy hz
    subst hy hz
    exact Or.inl (mem_anc_self _)
  | h1 x p hp ih =>
    have hx := anc_of_par_eq_some hs hp
    rw [hx, List.mem_cons] at hy hz
    rcases hy with rfl | hy
    · left
      rw [hx]
      exact List.mem_cons.2 hz
    rcases hz with rfl | hz
    · right
      rw [hx]
      exact List.mem_cons.2 (Or.inr hy)
    · exact ih hy hz

/-- A proper ancestor of `x` has a child on the chain of `x`. -/
theorem exists_par_eq_of_mem_anc (hs : s.ParLt) {x y : ℕ} (hy : y ∈ s.anc x) (hne : y ≠ x) :
    ∃ c ∈ s.anc x, s.par c = some y := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [anc_of_par_eq_none hx, List.mem_singleton] at hy
    exact absurd hy hne
  | h1 x p hp ih =>
    have hx := anc_of_par_eq_some hs hp
    rw [hx, List.mem_cons] at hy
    rw [hx]
    rcases hy with rfl | hy
    · exact absurd rfl hne
    by_cases hyp : y = p
    · subst hyp
      exact ⟨x, List.mem_cons_self, hp⟩
    · obtain ⟨c, hc, hcy⟩ := ih hy hyp
      exact ⟨c, List.mem_cons_of_mem _ hc, hcy⟩

/-- A node has at most one child on a chain. -/
theorem eq_of_par_eq_of_mem_anc (hs : s.ParLt) {z c c' U : ℕ} (hc : s.par c = some U)
    (hc' : s.par c' = some U) (h : c ∈ s.anc z) (h' : c' ∈ s.anc z) : c = c' := by
  have key : ∀ a b, s.par a = some U → s.par b = some U → b ∈ s.anc a → a = b := by
    intro a b ha hb hab
    rw [anc_of_par_eq_some hs ha, List.mem_cons] at hab
    rcases hab with rfl | hab
    · rfl
    · have h1 := le_of_mem_anc hs hab
      have h2 := (hs b U hb).1
      omega
  rcases mem_anc_total hs h h' with h'' | h''
  · exact key c c' hc hc' h''
  · exact (key c' c hc' hc h'').symm

/-! ### The surface node `top` -/

theorem top_of_par_eq_none {x : ℕ} (h : s.par x = none) : s.top x = x := by
  rw [top, anc_of_par_eq_none h]
  rfl

theorem top_of_par_eq_some (hs : s.ParLt) {x p : ℕ} (h : s.par x = some p) :
    s.top x = s.top p := by
  rw [top, top, anc_of_par_eq_some hs h, anc_eq_cons]
  simp [List.getLast?_cons]

theorem par_top (hs : s.ParLt) (x : ℕ) : s.par (s.top x) = none := by
  induction x using hs.induction with
  | h0 x hx => rwa [top_of_par_eq_none hx]
  | h1 x p hp ih => rwa [top_of_par_eq_some hs hp]

theorem top_mem_anc (hs : s.ParLt) (x : ℕ) : s.top x ∈ s.anc x := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [top_of_par_eq_none hx]
    exact mem_anc_self x
  | h1 x p hp ih =>
    rw [top_of_par_eq_some hs hp, anc_of_par_eq_some hs hp]
    exact List.mem_cons_of_mem _ ih

theorem top_eq_of_mem_anc (hs : s.ParLt) {x y : ℕ} (hy : y ∈ s.anc x) : s.top y = s.top x := by
  induction x using hs.induction with
  | h0 x hx =>
    rw [anc_of_par_eq_none hx, List.mem_singleton] at hy
    rw [hy]
  | h1 x p hp ih =>
    rw [anc_of_par_eq_some hs hp, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rfl
    · rw [ih hy, top_of_par_eq_some hs hp]

/-- A node without parent on the chain of `x` is `top x`. -/
theorem eq_top_of_mem_anc (hs : s.ParLt) {x y : ℕ} (hy : y ∈ s.anc x) (hp : s.par y = none) :
    y = s.top x := by
  rw [← top_eq_of_mem_anc hs hy, top_of_par_eq_none hp]

/-- **The surface node above a vertex**: a node `X` without parent is on the chain of `v` iff
it is `top v`. -/
theorem mem_anc_iff_top_eq (hs : s.ParLt) {X : ℕ} (hX : s.par X = none) {v : ℕ} :
    X ∈ s.anc v ↔ s.top v = X :=
  ⟨fun h ↦ (eq_top_of_mem_anc hs h hX).symm, fun h ↦ h ▸ top_mem_anc hs v⟩

theorem top_top (hs : s.ParLt) (x : ℕ) : s.top (s.top x) = s.top x :=
  top_of_par_eq_none (par_top hs x)

end State

/-! ### Membership lemmas without hypotheses -/

section Basic

variable {I : Inst} {s : State}

theorem mem_vertsOf {x v : ℕ} : v ∈ s.vertsOf I x ↔ v < I.n ∧ x ∈ s.anc v := by
  simp [State.vertsOf]

theorem mem_omega {x : ℕ} : x ∈ s.omega I ↔ x < s.size I ∧ s.isAlive x = true := by
  simp [State.omega]

theorem nodup_omega : (s.omega I).Nodup := List.nodup_range.filter _

theorem mem_surface {X : ℕ} : X ∈ s.surface I ↔ s.isSurf I X := by
  simp only [State.surface, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

theorem nodup_surface : (s.surface I).Nodup := List.nodup_range.filter _

end Basic

/-! ### The shape and the nested family -/

/-- The shape of a state and its nested family `Ω`: the first part of the invariant
(`Edmonds/Inv.lean`, `Inv` extends this structure). Every array has one entry per node id;
vertices are alive; a parent pointer goes from an alive node `x` to an alive blossom `p > x`
that lists `x` among its children; the children of an alive blossom point to it and form a
repetition-free list of odd length at least `3`. -/
structure Laminar (I : Inst) (s : State) : Prop where
  len_parent : s.parent.length = s.size I
  len_kids : s.kids.length = s.size I
  len_circ : s.circ.length = s.size I
  len_alive : s.alive.length = s.size I
  len_dual : s.dual.length = s.size I
  len_mate : s.mate.length = s.size I
  len_label : s.label.length = s.size I
  len_tedge : s.tedge.length = s.size I
  vert_alive : ∀ v < I.n, s.isAlive v = true
  par_gt : ∀ x p, s.par x = some p →
    x < p ∧ p < s.size I ∧ I.n ≤ p ∧ s.isAlive p = true ∧ s.isAlive x = true ∧ x ∈ s.kidsOf p
  kids_par : ∀ U, I.n ≤ U → s.isAlive U = true → ∀ x ∈ s.kidsOf U, s.par x = some U
  kids_odd : ∀ U, I.n ≤ U → s.isAlive U = true →
    (s.kidsOf U).Nodup ∧ Odd (s.kidsOf U).length ∧ 3 ≤ (s.kidsOf U).length

namespace Laminar

variable {I : Inst} {s : State}

open State

theorem parLt (hl : Laminar I s) : s.ParLt := fun x p h ↦
  ⟨(hl.par_gt x p h).1, hl.len_parent ▸ (hl.par_gt x p h).2.1⟩

theorem alive_lt (hl : Laminar I s) {x : ℕ} (h : s.isAlive x = true) : x < s.size I :=
  hl.len_alive ▸ s.isAlive_lt h

theorem mem_omega_iff (hl : Laminar I s) {x : ℕ} : x ∈ s.omega I ↔ s.isAlive x = true :=
  mem_omega.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hl.alive_lt h, h⟩⟩

theorem par_eq_none_of_not_alive (hl : Laminar I s) {x : ℕ} (h : s.isAlive x = false) :
    s.par x = none := by
  cases hp : s.par x with
  | none => rfl
  | some p =>
    have := (hl.par_gt _ _ hp).2.2.2.2.1
    rw [h] at this
    cases this

theorem lt_size_of_par_eq_some (hl : Laminar I s) {x p : ℕ} (h : s.par x = some p) :
    x < s.size I :=
  (hl.par_gt x p h).1.trans (hl.par_gt x p h).2.1

/-- A blossom (an id `≥ n`) that is a proper ancestor. -/
theorem le_of_mem_anc_of_ne (hl : Laminar I s) {x y : ℕ} (hy : y ∈ s.anc x) (hne : y ≠ x) :
    I.n ≤ y := by
  obtain ⟨c, -, hc⟩ := exists_par_eq_of_mem_anc hl.parLt hy hne
  exact (hl.par_gt c y hc).2.2.1

theorem alive_of_mem_anc (hl : Laminar I s) {x y : ℕ} (hx : s.isAlive x = true)
    (hy : y ∈ s.anc x) : s.isAlive y = true := by
  induction x using hl.parLt.induction with
  | h0 x hx' =>
    rw [anc_of_par_eq_none hx', List.mem_singleton] at hy
    rwa [hy]
  | h1 x p hp ih =>
    rw [anc_of_par_eq_some hl.parLt hp, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hx
    · exact ih (hl.par_gt x p hp).2.2.2.1 hy

theorem mem_omega_of_mem_anc (hl : Laminar I s) {x y : ℕ} (hx : s.isAlive x = true)
    (hy : y ∈ s.anc x) : y ∈ s.omega I :=
  hl.mem_omega_iff.2 (hl.alive_of_mem_anc hx hy)

/-- **`top` of an alive node is a surface node.** -/
theorem isSurf_top (hl : Laminar I s) {x : ℕ} (hx : s.isAlive x = true) :
    s.isSurf I (s.top x) := by
  have ha := hl.alive_of_mem_anc hx (top_mem_anc hl.parLt x)
  exact ⟨hl.alive_lt ha, ha, par_top hl.parLt x⟩

theorem isSurf_top_of_lt (hl : Laminar I s) {v : ℕ} (hv : v < I.n) : s.isSurf I (s.top v) :=
  hl.isSurf_top (hl.vert_alive v hv)

/-- A surface node is its own `top`. -/
theorem top_of_isSurf {X : ℕ} (hX : s.isSurf I X) : s.top X = X := top_of_par_eq_none hX.2.2

theorem anc_of_isSurf {X : ℕ} (hX : s.isSurf I X) : s.anc X = [X] := anc_of_par_eq_none hX.2.2

end Laminar

/-! ### Vertex sets -/

section VertsOf

variable {I : Inst} {s : State}

open State

/-- The vertex set of a vertex is a singleton. -/
theorem Laminar.vertsOf_of_lt (hl : Laminar I s) {x : ℕ} (hx : x < I.n) :
    s.vertsOf I x = {x} := by
  ext v
  rw [mem_vertsOf, Finset.mem_singleton]
  constructor
  · rintro ⟨-, hxv⟩
    by_contra hne
    have := hl.le_of_mem_anc_of_ne hxv (Ne.symm hne)
    omega
  · rintro rfl
    exact ⟨hx, mem_anc_self _⟩

/-- The vertex set of a surface node `X`: the vertices `v` with `top v = X`. -/
theorem mem_vertsOf_of_par_eq_none (hs : s.ParLt) {X : ℕ} (hX : s.par X = none) {v : ℕ} :
    v ∈ s.vertsOf I X ↔ v < I.n ∧ s.top v = X := by
  rw [mem_vertsOf, mem_anc_iff_top_eq hs hX]

theorem Laminar.mem_vertsOf_top (hl : Laminar I s) {v : ℕ} (hv : v < I.n) :
    v ∈ s.vertsOf I (s.top v) :=
  mem_vertsOf.2 ⟨hv, top_mem_anc hl.parLt v⟩

/-- The vertex set of an alive blossom is the union of those of its children. -/
theorem Laminar.mem_vertsOf_kids (hl : Laminar I s) {U : ℕ} (hU : I.n ≤ U)
    (hUa : s.isAlive U = true) {v : ℕ} :
    v ∈ s.vertsOf I U ↔ ∃ c ∈ s.kidsOf U, v ∈ s.vertsOf I c := by
  constructor
  · intro hv
    rw [mem_vertsOf] at hv
    obtain ⟨hvn, hUv⟩ := hv
    obtain ⟨c, hc, hcU⟩ := exists_par_eq_of_mem_anc hl.parLt hUv (by omega)
    exact ⟨c, (hl.par_gt c U hcU).2.2.2.2.2, mem_vertsOf.2 ⟨hvn, hc⟩⟩
  · rintro ⟨c, hc, hv⟩
    rw [mem_vertsOf] at hv ⊢
    exact ⟨hv.1, mem_anc_trans hl.parLt hv.2
      (mem_anc_of_par_eq_some hl.parLt (hl.kids_par U hU hUa c hc))⟩

theorem Laminar.vertsOf_eq_biUnion (hl : Laminar I s) {U : ℕ} (hU : I.n ≤ U)
    (hUa : s.isAlive U = true) :
    s.vertsOf I U = (s.kidsOf U).toFinset.biUnion (s.vertsOf I) := by
  ext v
  simp only [Finset.mem_biUnion, List.mem_toFinset, hl.mem_vertsOf_kids hU hUa]

/-- Nodes neither of which is an ancestor of the other have disjoint vertex sets. -/
theorem disjoint_vertsOf (hs : s.ParLt) {x y : ℕ} (hxy : x ∉ s.anc y) (hyx : y ∉ s.anc x) :
    Disjoint (s.vertsOf I x) (s.vertsOf I y) := by
  rw [Finset.disjoint_left]
  intro v hx hy
  rw [mem_vertsOf] at hx hy
  rcases mem_anc_total hs hx.2 hy.2 with h | h
  · exact hyx h
  · exact hxy h

/-- Distinct surface nodes have disjoint vertex sets. -/
theorem disjoint_vertsOf_of_par_eq_none (hs : s.ParLt) {X Y : ℕ} (hX : s.par X = none)
    (hY : s.par Y = none) (hne : X ≠ Y) : Disjoint (s.vertsOf I X) (s.vertsOf I Y) := by
  refine disjoint_vertsOf hs ?_ ?_
  · rw [anc_of_par_eq_none hY, List.mem_singleton]
    exact hne
  · rw [anc_of_par_eq_none hX, List.mem_singleton]
    exact Ne.symm hne

/-- Distinct children of a node have disjoint vertex sets. -/
theorem disjoint_vertsOf_of_par_eq (hs : s.ParLt) {U c c' : ℕ} (hc : s.par c = some U)
    (hc' : s.par c' = some U) (hne : c ≠ c') : Disjoint (s.vertsOf I c) (s.vertsOf I c') := by
  refine disjoint_vertsOf hs (fun h ↦ hne ?_) (fun h ↦ hne ?_)
  · exact (eq_of_par_eq_of_mem_anc hs hc' hc (mem_anc_self c') h).symm
  · exact eq_of_par_eq_of_mem_anc hs hc hc' (mem_anc_self c) h

/-- **Every alive node has an odd number of vertices** (induction on the id: an odd number of
children with odd, disjoint vertex sets). -/
theorem Laminar.odd_card_vertsOf (hl : Laminar I s) {x : ℕ} (hx : s.isAlive x = true) :
    Odd (s.vertsOf I x).card := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hxn : x < I.n
    · rw [hl.vertsOf_of_lt hxn]
      simp
    · push Not at hxn
      obtain ⟨hnd, hodd, -⟩ := hl.kids_odd x hxn hx
      have hkid : ∀ c ∈ (s.kidsOf x).toFinset, s.par c = some x := fun c hc ↦
        hl.kids_par x hxn hx c (List.mem_toFinset.1 hc)
      rw [hl.vertsOf_eq_biUnion hxn hx, Finset.card_biUnion
        (fun c hc c' hc' hne ↦ disjoint_vertsOf_of_par_eq hl.parLt (hkid c hc) (hkid c' hc') hne),
        Nat.odd_iff, Finset.sum_nat_mod, Finset.sum_congr rfl (g := fun _ ↦ 1),
        ← Finset.card_eq_sum_ones, List.toFinset_card_of_nodup hnd, ← Nat.odd_iff]
      · exact hodd
      · intro c hc
        obtain ⟨hlt, -, -, -, hca, -⟩ := hl.par_gt c x (hkid c hc)
        exact Nat.odd_iff.1 (ih c hlt hca)

theorem Laminar.vertsOf_nonempty (hl : Laminar I s) {x : ℕ} (hx : s.isAlive x = true) :
    (s.vertsOf I x).Nonempty :=
  Finset.card_pos.1 (hl.odd_card_vertsOf hx).pos

/-- **The surface nodes partition the vertices**: every vertex lies in exactly one surface node,
`top v`. -/
theorem Laminar.surface_partition (hl : Laminar I s) {v : ℕ} (hv : v < I.n) :
    ∃! X, s.isSurf I X ∧ v ∈ s.vertsOf I X :=
  ⟨s.top v, ⟨hl.isSurf_top_of_lt hv, hl.mem_vertsOf_top hv⟩, fun _ hX ↦
    ((mem_vertsOf_of_par_eq_none hl.parLt hX.1.2.2).1 hX.2).2.symm⟩

theorem Laminar.eq_top_of_mem_vertsOf (hl : Laminar I s) {X v : ℕ} (hX : s.isSurf I X)
    (hv : v ∈ s.vertsOf I X) : X = s.top v :=
  ((mem_vertsOf_of_par_eq_none hl.parLt hX.2.2).1 hv).2.symm

theorem Laminar.pairwiseDisjoint_surface (hl : Laminar I s) :
    ((s.surface I).toFinset : Set ℕ).PairwiseDisjoint (s.vertsOf I) := by
  intro X hX Y hY hne
  simp only [List.coe_toFinset, Set.mem_ofPred_eq, mem_surface] at hX hY
  exact disjoint_vertsOf_of_par_eq_none hl.parLt hX.2.2 hY.2.2 hne

/-- Counting vertices by a property of their surface node. -/
theorem Laminar.length_filter_top (hl : Laminar I s) (Q : ℕ → Prop) [DecidablePred Q] :
    ((List.range I.n).filter fun v ↦ Q (s.top v)).length =
      ∑ X ∈ ((s.surface I).filter fun X ↦ Q X).toFinset, (s.vertsOf I X).card := by
  have hsub : ((s.surface I).filter fun X ↦ Q X).toFinset ⊆ (s.surface I).toFinset := by
    intro X
    simp only [List.mem_toFinset, List.mem_filter]
    exact fun h ↦ h.1
  rw [← Finset.card_biUnion (hl.pairwiseDisjoint_surface.subset (by exact_mod_cast hsub)),
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext v
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_biUnion, mem_surface]
  constructor
  · rintro ⟨hv, hQ⟩
    exact ⟨s.top v, ⟨hl.isSurf_top_of_lt hv, hQ⟩, hl.mem_vertsOf_top hv⟩
  · rintro ⟨X, ⟨hX, hQ⟩, hv⟩
    rw [hl.eq_top_of_mem_vertsOf hX hv] at hQ
    exact ⟨(mem_vertsOf.1 hv).1, hQ⟩

/-- The vertex sets of the surface nodes have `n` elements in total. -/
theorem Laminar.sum_card_vertsOf_surface (hl : Laminar I s) :
    ∑ X ∈ (s.surface I).toFinset, (s.vertsOf I X).card = I.n := by
  have := hl.length_filter_top (fun _ ↦ True)
  simp only [List.filter_true, List.length_range, decide_true] at this
  rw [this]

/-- **At most `n` surface nodes.** -/
theorem Laminar.card_surface_le (hl : Laminar I s) : (s.surface I).length ≤ I.n := by
  rw [← List.toFinset_card_of_nodup nodup_surface, ← hl.sum_card_vertsOf_surface,
    Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun X hX ↦ ?_
  rw [List.mem_toFinset, mem_surface] at hX
  exact Finset.card_pos.2 (hl.vertsOf_nonempty hX.2.1)

/-- **`|Ω| ≤ 2n`** (Schrijver, proof of Corollary 5.5a): every alive blossom has at least three
children, each alive node has at most one parent, so `3 · #blossoms ≤ |Ω| = n + #blossoms`. -/
theorem Laminar.card_omega_le (hl : Laminar I s) : (s.omega I).length ≤ 2 * I.n := by
  classical
  set Ω := (s.omega I).toFinset
  set Bl := Ω.filter (I.n ≤ ·)
  have hΩ : (s.omega I).length = Ω.card := (List.toFinset_card_of_nodup nodup_omega).symm
  have hV : Ω.filter (fun x ↦ ¬ I.n ≤ x) = Finset.range I.n := by
    ext x
    simp only [Ω, Finset.mem_filter, List.mem_toFinset, hl.mem_omega_iff, Finset.mem_range,
      not_le]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl.vert_alive x h, h⟩⟩
  have hsplit : Bl.card + I.n = Ω.card := by
    rw [← Finset.card_range I.n, ← hV]
    exact Finset.card_filter_add_card_filter_not _
  have hkid : ∀ U ∈ Bl, ∀ x ∈ (s.kidsOf U).toFinset, s.par x = some U := by
    intro U hU x hx
    simp only [Bl, Ω, Finset.mem_filter, List.mem_toFinset, hl.mem_omega_iff] at hU hx
    exact hl.kids_par U hU.2 hU.1 x hx
  have hdisj : (Bl : Set ℕ).PairwiseDisjoint fun U ↦ (s.kidsOf U).toFinset := by
    intro U hU U' hU' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    have := (hkid U hU x hx).symm.trans (hkid U' hU' x hx')
    exact hne (Option.some_inj.1 this)
  have hsub : Bl.biUnion (fun U ↦ (s.kidsOf U).toFinset) ⊆ Ω := by
    intro x hx
    obtain ⟨U, hU, hx⟩ := Finset.mem_biUnion.1 hx
    have := hkid U hU x hx
    simp only [Ω, List.mem_toFinset, hl.mem_omega_iff]
    exact (hl.par_gt x U this).2.2.2.2.1
  have h3 : 3 * Bl.card ≤ ∑ U ∈ Bl, (s.kidsOf U).toFinset.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun U hU ↦ ?_
    simp only [Bl, Ω, Finset.mem_filter, List.mem_toFinset, hl.mem_omega_iff] at hU
    obtain ⟨hnd, -, h3⟩ := hl.kids_odd U hU.2 hU.1
    rwa [List.toFinset_card_of_nodup hnd]
  have := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at this
  omega

end VertsOf

/-! ### The child on the way to a vertex -/

section ChildToward

variable {I : Inst} {s : State}

open State

/-- `childToward s U z` is the child of `U` on the chain of `z`, if `U` is a proper ancestor. -/
theorem childToward_spec (hs : s.ParLt) {U z : ℕ} (hU : U ∈ s.anc z) (hne : U ≠ z) :
    s.par (childToward s U z) = some U ∧ childToward s U z ∈ s.anc z := by
  obtain ⟨c, hc, hcU⟩ := exists_par_eq_of_mem_anc hs hU hne
  unfold childToward
  cases hf : (s.anc z).find? (fun y ↦ s.par y = some U) with
  | none =>
    have := List.find?_eq_none.1 hf c hc
    simp [hcU] at this
  | some y =>
    have h1 := List.find?_some hf
    have h2 := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at h1
    exact ⟨h1, h2⟩

/-- The child of `U` on the chain of `z` is the unique such child. -/
theorem childToward_eq (hs : s.ParLt) {U z c : ℕ} (hc : s.par c = some U) (hcz : c ∈ s.anc z) :
    childToward s U z = c := by
  have hU : U ∈ s.anc z := mem_anc_trans hs hcz (mem_anc_of_par_eq_some hs hc)
  have hne : U ≠ z := by
    have := le_of_mem_anc hs hcz
    have := (hs c U hc).1
    omega
  obtain ⟨h1, h2⟩ := childToward_spec hs hU hne
  exact eq_of_par_eq_of_mem_anc hs h1 hc h2 hcz

/-- For a vertex `v` of the alive blossom `U`, `childToward s U v` is the child of `U` containing
`v`. -/
theorem Laminar.childToward_mem (hl : Laminar I s) {U v : ℕ} (hU : I.n ≤ U)
    (hv : v ∈ s.vertsOf I U) :
    childToward s U v ∈ s.kidsOf U ∧ v ∈ s.vertsOf I (childToward s U v) := by
  rw [mem_vertsOf] at hv
  obtain ⟨h1, h2⟩ := childToward_spec hl.parLt hv.2 (by omega)
  exact ⟨(hl.par_gt _ _ h1).2.2.2.2.2, mem_vertsOf.2 ⟨hv.1, h2⟩⟩

/-- For a child `c` of the alive blossom `U` and a vertex `v` of `c`, `childToward s U v = c`. -/
theorem Laminar.childToward_eq_of_mem (hl : Laminar I s) {U c v : ℕ} (hU : I.n ≤ U)
    (hUa : s.isAlive U = true) (hc : c ∈ s.kidsOf U) (hv : v ∈ s.vertsOf I c) :
    childToward s U v = c :=
  childToward_eq hl.parLt (hl.kids_par U hU hUa c hc) (mem_vertsOf.1 hv).2

end ChildToward

/-! ### Edges between surface nodes -/

section Edges

variable {I : Inst} {s : State}

open State

/-- Every edge joins two distinct vertices (a consequence of `Hyp`). -/
def EdgesIn (I : Inst) : Prop :=
  ∀ j < I.m, (I.edge j).1 < I.n ∧ (I.edge j).2 < I.n ∧ (I.edge j).1 ≠ (I.edge j).2

theorem Inst.edge_mem {j : ℕ} (hj : j < I.m) : I.edge j ∈ I.E := by
  rw [Inst.edge, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem Hyp.edgesIn (hI : Hyp I) : EdgesIn I := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := hI.wf.2 _ (Inst.edge_mem hj)
  exact ⟨List.mem_range.1 h1, List.mem_range.1 h2, h3⟩

/-- The ends of an edge of the internal graph. -/
theorem Inst.ends_eq (e : I.graph.Edge) : I.graph.ends e = I.edge e := by
  have he : (e : ℕ) < I.E.length := e.isLt
  rw [Inst.edge, List.getD_eq_getElem _ _ he]
  rfl

/-- The edge `j` has one end in `A` and the other in `B`. -/
def JoinsSets (I : Inst) (j : ℕ) (A B : Finset ℕ) : Prop :=
  ((I.edge j).1 ∈ A ∧ (I.edge j).2 ∈ B) ∨ ((I.edge j).1 ∈ B ∧ (I.edge j).2 ∈ A)

/-- The edge `e` joins the vertex sets of the nodes `a` and `b`: the relation `R` of `CycJoins`
(circuits of blossoms) and `PathJoins` (root paths) in `Edmonds/ListFacts.lean`. -/
def Joins (I : Inst) (s : State) (e a b : ℕ) : Prop :=
  JoinsSets I e (s.vertsOf I a) (s.vertsOf I b)

theorem JoinsSets.symm {j : ℕ} {A B : Finset ℕ} (h : JoinsSets I j A B) : JoinsSets I j B A :=
  Or.symm h

theorem Joins.symm {e a b : ℕ} (h : Joins I s e a b) : Joins I s e b a := JoinsSets.symm h

theorem joins_comm (e a b : ℕ) : Joins I s e a b → Joins I s e b a := Joins.symm

/-- `other` is `top` of an end of the edge. -/
theorem other_eq_top_or (j X : ℕ) :
    other I s j X = s.top (I.edge j).2 ∨ other I s j X = s.top (I.edge j).1 := by
  unfold other
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem endIn_eq_or (j X : ℕ) : endIn I s j X = (I.edge j).1 ∨ endIn I s j X = (I.edge j).2 := by
  unfold endIn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem par_other (hs : s.ParLt) (j X : ℕ) : s.par (other I s j X) = none := by
  rcases other_eq_top_or (I := I) (s := s) j X with h | h <;> rw [h] <;> exact par_top hs _

theorem Laminar.isSurf_other (hl : Laminar I s) {j : ℕ} (hu : (I.edge j).1 < I.n)
    (hv : (I.edge j).2 < I.n) (X : ℕ) : s.isSurf I (other I s j X) := by
  rcases other_eq_top_or (I := I) (s := s) j X with h | h <;> rw [h]
  · exact hl.isSurf_top_of_lt hv
  · exact hl.isSurf_top_of_lt hu

/-- `other` seen from a surface node, in terms of `top`. -/
theorem other_eq_ite (hs : s.ParLt) {X : ℕ} (hX : s.par X = none) (j : ℕ) :
    other I s j X = if s.top (I.edge j).1 = X then s.top (I.edge j).2 else s.top (I.edge j).1 :=
  by simp only [other, mem_anc_iff_top_eq hs hX]

/-- `endIn` seen from a surface node, in terms of `top`. -/
theorem endIn_eq_ite (hs : s.ParLt) {X : ℕ} (hX : s.par X = none) (j : ℕ) :
    endIn I s j X = if s.top (I.edge j).1 = X then (I.edge j).1 else (I.edge j).2 := by
  simp only [endIn, mem_anc_iff_top_eq hs hX]

theorem endIn_mem_vertsOf_iff (hs : s.ParLt) {X j : ℕ} (hX : s.par X = none)
    (hu : (I.edge j).1 < I.n) (hv : (I.edge j).2 < I.n) :
    endIn I s j X ∈ s.vertsOf I X ↔ s.top (I.edge j).1 = X ∨ s.top (I.edge j).2 = X := by
  rw [endIn_eq_ite hs hX]
  split_ifs with h
  · simp [mem_vertsOf_of_par_eq_none hs hX, hu, h]
  · simp [mem_vertsOf_of_par_eq_none hs hX, hv, h]

/-- **The edge `j` leaves the surface node `X` towards `Y`** (one end in `X`, `other` is `Y`) iff
its ends lie in `X` and `Y`; the condition is symmetric in `X` and `Y`. -/
theorem leaves_iff (hs : s.ParLt) {X Y j : ℕ} (hX : s.par X = none)
    (hu : (I.edge j).1 < I.n) (hv : (I.edge j).2 < I.n) (hXY : X ≠ Y) :
    (endIn I s j X ∈ s.vertsOf I X ∧ other I s j X = Y) ↔
      (s.top (I.edge j).1 = X ∧ s.top (I.edge j).2 = Y) ∨
        (s.top (I.edge j).1 = Y ∧ s.top (I.edge j).2 = X) := by
  rw [endIn_mem_vertsOf_iff hs hX hu hv, other_eq_ite hs hX]
  by_cases h1 : s.top (I.edge j).1 = X
  · simp only [h1, ite_true, true_or, true_and]
    constructor
    · exact Or.inl
    · rintro (h | ⟨rfl, -⟩)
      · exact h
      · exact absurd rfl hXY
  · simp only [h1, ite_false, false_or, false_and]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h', h⟩, fun ⟨h, h'⟩ ↦ ⟨h', h⟩⟩

/-- Between surface nodes, `Joins` is the condition of `leaves_iff`. -/
theorem joins_iff (hs : s.ParLt) {X Y j : ℕ} (hX : s.par X = none) (hY : s.par Y = none)
    (hu : (I.edge j).1 < I.n) (hv : (I.edge j).2 < I.n) :
    Joins I s j X Y ↔ (s.top (I.edge j).1 = X ∧ s.top (I.edge j).2 = Y) ∨
      (s.top (I.edge j).1 = Y ∧ s.top (I.edge j).2 = X) := by
  simp only [Joins, JoinsSets, mem_vertsOf_of_par_eq_none hs hX, mem_vertsOf_of_par_eq_none hs hY,
    hu, hv, true_and]

/-- **Seen from the other side**: if the edge `j` leaves the surface node `X` (one end in `X`,
`other` different from `X`), then it leaves `Y := other I s j X` and comes back to `X`. -/
theorem other_other (hs : s.ParLt) {X j : ℕ} (hX : s.par X = none) (hu : (I.edge j).1 < I.n)
    (hv : (I.edge j).2 < I.n) (hin : endIn I s j X ∈ s.vertsOf I X) (hne : other I s j X ≠ X) :
    endIn I s j (other I s j X) ∈ s.vertsOf I (other I s j X) ∧
      other I s j (other I s j X) = X ∧ Joins I s j X (other I s j X) := by
  have hY := par_other (I := I) hs j X
  have h1 := (leaves_iff hs hX hu hv (Ne.symm hne)).1 ⟨hin, rfl⟩
  have h2 := (leaves_iff hs hY hu hv hne).2 h1.symm
  exact ⟨h2.1, h2.2, (joins_iff hs hX hY hu hv).2 h1⟩

/-- An edge that leaves `X` towards `Y` joins them. -/
theorem joins_of_leaves (hs : s.ParLt) {X j : ℕ} (hX : s.par X = none) (hu : (I.edge j).1 < I.n)
    (hv : (I.edge j).2 < I.n) (hin : endIn I s j X ∈ s.vertsOf I X) (hne : other I s j X ≠ X) :
    Joins I s j X (other I s j X) :=
  (other_other hs hX hu hv hin hne).2.2

/-- Conversely, an edge joining distinct surface nodes `X` and `Y` leaves `X` towards `Y`. -/
theorem leaves_of_joins (hs : s.ParLt) {X Y j : ℕ} (hX : s.par X = none) (hY : s.par Y = none)
    (hu : (I.edge j).1 < I.n) (hv : (I.edge j).2 < I.n) (hXY : X ≠ Y) (h : Joins I s j X Y) :
    endIn I s j X ∈ s.vertsOf I X ∧ other I s j X = Y :=
  (leaves_iff hs hX hu hv hXY).2 ((joins_iff hs hX hY hu hv).1 h)

end Edges

/-! ### Slack, loads and the dual solution of a state -/

section Slack

variable {I : Inst} {s : State}

open State

/-- A sum over the part of one chain outside another, as a `Finset` sum. -/
theorem sum_map_filter_anc (hs : s.ParLt) (f : ℕ → ℤ) (u v : ℕ) :
    (((s.anc u).filter (· ∉ s.anc v)).map f).sum =
      ∑ x ∈ (s.anc u).toFinset.filter (· ∉ s.anc v), f x := by
  rw [← List.sum_toFinset _ ((nodup_anc hs u).filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

/-- The slack as `Finset` sums over the two halves of the symmetric difference of the chains. -/
theorem slack_eq_sum (hs : s.ParLt) (j : ℕ) :
    slack I s j = (I.w.getD j 0 : ℤ) -
      ∑ x ∈ (s.anc (I.edge j).1).toFinset.filter (· ∉ s.anc (I.edge j).2), s.pi x -
      ∑ x ∈ (s.anc (I.edge j).2).toFinset.filter (· ∉ s.anc (I.edge j).1), s.pi x := by
  rw [slack, sum_map_filter_anc hs, sum_map_filter_anc hs]

theorem pot_eq_sum (hs : s.ParLt) (v : ℕ) : s.pot v = ∑ x ∈ (s.anc v).toFinset, s.pi x := by
  rw [State.pot, List.sum_toFinset _ (nodup_anc hs v)]

/-- **Parity of the slack** (with even costs): `slack j ≡ p(u) + p(v) (mod 2)` for the ends
`u`, `v` of `j`, where `p` is the potential `pot`. -/
theorem slack_mod_two (hs : s.ParLt) {j : ℕ} (hw : Even (I.w.getD j 0)) :
    slack I s j % 2 = (s.pot (I.edge j).1 + s.pot (I.edge j).2) % 2 := by
  have hu := (Finset.sum_filter_add_sum_filter_not (s.anc (I.edge j).1).toFinset
    (· ∈ s.anc (I.edge j).2) s.pi).symm
  have hv := (Finset.sum_filter_add_sum_filter_not (s.anc (I.edge j).2).toFinset
    (· ∈ s.anc (I.edge j).1) s.pi).symm
  have hc : (s.anc (I.edge j).1).toFinset.filter (· ∈ s.anc (I.edge j).2) =
      (s.anc (I.edge j).2).toFinset.filter (· ∈ s.anc (I.edge j).1) := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset]
    exact and_comm
  rw [← pot_eq_sum hs, hc] at hu
  rw [← pot_eq_sum hs] at hv
  have h := slack_eq_sum (I := I) hs j
  obtain ⟨k, hk⟩ := hw
  rw [hk] at h
  push_cast at h
  omega

/-- A crossing of the vertex set of a node, in terms of the two chains. -/
theorem crosses_vertsOf_iff {e : I.graph.Edge} (hu : (I.edge e).1 < I.n) (hv : (I.edge e).2 < I.n)
    (x : ℕ) :
    Crosses I.graph (s.vertsOf I x).sort e ↔ (x ∈ s.anc (I.edge e).1 ↔ x ∉ s.anc (I.edge e).2) := by
  simp only [Crosses, Inst.ends_eq, Finset.mem_sort, mem_vertsOf, hu, hv, true_and]

/-- The total dual of the nodes containing exactly one end of the edge `j` is `w_j - slack j`. -/
theorem Laminar.sum_omega_crosses (hl : Laminar I s) {j : ℕ} (hu : (I.edge j).1 < I.n)
    (hv : (I.edge j).2 < I.n) :
    ((s.omega I).map fun x ↦
        if (x ∈ s.anc (I.edge j).1 ↔ x ∉ s.anc (I.edge j).2) then s.pi x else 0).sum =
      (I.w.getD j 0 : ℤ) - slack I s j := by
  set u := (I.edge j).1
  set v := (I.edge j).2
  rw [slack_eq_sum hl.parLt, ← List.sum_toFinset _ nodup_omega, ← Finset.sum_filter]
  have hdisj : Disjoint ((s.anc u).toFinset.filter (· ∉ s.anc v))
      ((s.anc v).toFinset.filter (· ∉ s.anc u)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, List.mem_toFinset] at h1 h2
    exact h1.2 h2.1
  have hset : (s.omega I).toFinset.filter (fun x ↦ (x ∈ s.anc u ↔ x ∉ s.anc v)) =
      (s.anc u).toFinset.filter (· ∉ s.anc v) ∪ (s.anc v).toFinset.filter (· ∉ s.anc u) := by
    ext x
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_union]
    constructor
    · rintro ⟨-, h⟩
      by_cases hx : x ∈ s.anc u
      · exact Or.inl ⟨hx, h.1 hx⟩
      · exact Or.inr ⟨by tauto, hx⟩
    · rintro (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
      · exact ⟨hl.mem_omega_of_mem_anc (hl.vert_alive _ hu) hx, by tauto⟩
      · exact ⟨hl.mem_omega_of_mem_anc (hl.vert_alive _ hv) hx, by tauto⟩
  rw [hset, Finset.sum_union hdisj]
  ring

/-- **The load of the dual solution of a state** on an edge is `w_j - slack j`. -/
theorem Laminar.load_certOf (hl : Laminar I s) (hE : EdgesIn I) (e : I.graph.Edge) :
    load I.graph (certOf I s) e = (I.w.getD e 0 : ℚ) - slack I s e := by
  obtain ⟨hu, hv, -⟩ := hE e e.isLt
  have h := hl.sum_omega_crosses hu hv
  have h' := congrArg (fun z : ℤ ↦ (z : ℚ)) h
  simp only [Int.cast_list_sum, List.map_map, Int.cast_sub, Int.cast_natCast] at h'
  rw [← h', load, certOf, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ ↦ ?_
  simp only [Function.comp_apply, crosses_vertsOf_iff hu hv]
  split_ifs <;> simp

/-- The objective of the dual solution of a state is the sum of the duals of `Ω`. -/
theorem total_certOf : total (certOf I s) = ((((s.omega I).map s.pi).sum : ℤ) : ℚ) := by
  rw [total, certOf, List.map_map, Int.cast_list_sum, List.map_map]
  rfl

/-- The sets of the dual solution of a state are odd sets of the internal graph; those of at
least three vertices belong to blossoms. -/
theorem Laminar.isOddSet_certOf (hl : Laminar I s) {p : List ℕ × ℚ} (hp : p ∈ certOf I s) :
    ∃ x, s.isAlive x = true ∧ p = ((s.vertsOf I x).sort, (s.pi x : ℚ)) ∧
      IsOddSet I.graph p.1 ∧ (3 ≤ p.1.length → I.n ≤ x) := by
  rw [certOf, List.mem_map] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  have hxa := hl.mem_omega_iff.1 hx
  dsimp only
  refine ⟨x, hxa, rfl, ⟨Finset.sort_nodup _ _, fun v hv ↦ ?_, ?_⟩, fun h3 ↦ ?_⟩
  · rw [Finset.mem_sort, mem_vertsOf] at hv
    exact List.mem_range.2 hv.1
  · rw [Finset.length_sort]
    exact hl.odd_card_vertsOf hxa
  · by_contra hxn
    rw [Finset.length_sort, hl.vertsOf_of_lt (Nat.lt_of_not_le hxn)] at h3
    simp at h3

/-- **The dual solution of a state is feasible** when the duals of alive blossoms are
nonnegative and every slack is nonnegative. -/
theorem Laminar.isDualFeasible_certOf (hl : Laminar I s) (hE : EdgesIn I)
    (hnn : ∀ U, I.n ≤ U → s.isAlive U = true → 0 ≤ s.pi U) (hf : ∀ j < I.m, 0 ≤ slack I s j) :
    IsDualFeasible I.graph I.w (certOf I s) := by
  refine ⟨fun p hp ↦ ?_, fun e ↦ ?_⟩
  · obtain ⟨x, hxa, rfl, hodd, h3⟩ := hl.isOddSet_certOf hp
    refine ⟨hodd, fun h ↦ ?_⟩
    have := hnn x (h3 h) hxa
    simpa using this
  · rw [hl.load_certOf hE]
    have := hf e e.isLt
    have : (0 : ℚ) ≤ slack I s e := by exact_mod_cast this
    linarith

end Slack

/-! ### Congruence: views that depend only on some arrays -/

section Congr

variable {I : Inst} {s s' : State}

open State

theorem par_congr (h : s'.parent = s.parent) : s'.par = s.par := by
  funext x
  simp only [par, h]

theorem ancAux_congr (h : s'.parent = s.parent) (k x : ℕ) : s'.ancAux k x = s.ancAux k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [ancAux, par_congr h, ih]

/-- The ancestor chains depend only on the parent array. -/
theorem anc_congr (h : s'.parent = s.parent) : s'.anc = s.anc := by
  funext x
  simp only [anc, h, ancAux_congr h]

theorem top_congr (h : s'.parent = s.parent) : s'.top = s.top := by
  funext x
  simp only [top, anc_congr h]

theorem vertsOf_congr (h : s'.parent = s.parent) : s'.vertsOf I = s.vertsOf I := by
  funext x
  simp only [State.vertsOf, anc_congr h]

theorem parLt_congr (h : s'.parent = s.parent) (hs : s.ParLt) : s'.ParLt := by
  intro x p hp
  rw [par_congr h] at hp
  rw [h]
  exact hs x p hp

theorem endIn_congr (h : s'.parent = s.parent) : endIn I s' = endIn I s := by
  funext j X
  simp only [endIn, anc_congr h]

theorem other_congr (h : s'.parent = s.parent) : other I s' = other I s := by
  funext j X
  simp only [other, anc_congr h, top_congr h]

theorem partner_congr (h : s'.parent = s.parent) (hm : s'.mate = s.mate) :
    partner I s' = partner I s := by
  funext X
  simp only [partner, mateE, hm, other_congr h]

theorem treeParent_congr (h : s'.parent = s.parent) (ht : s'.tedge = s.tedge) :
    treeParent I s' = treeParent I s := by
  funext X
  simp only [treeParent, tedgeE, ht, other_congr h]

theorem pi_congr (h : s'.dual = s.dual) : s'.pi = s.pi := by
  funext x
  simp only [State.pi, h]

/-- The slacks depend only on the parent array and the duals. -/
theorem slack_congr (h : s'.parent = s.parent) (hd : s'.dual = s.dual) :
    slack I s' = slack I s := by
  funext j
  simp only [slack, anc_congr h, pi_congr hd]

theorem pot_congr (h : s'.parent = s.parent) (hd : s'.dual = s.dual) : s'.pot = s.pot := by
  funext v
  simp only [State.pot, anc_congr h, pi_congr hd]

theorem isAlive_congr (h : s'.alive = s.alive) : s'.isAlive = s.isAlive := by
  funext x
  simp only [isAlive, h]

theorem isSurf_congr (hnb : s'.nb = s.nb) (h : s'.parent = s.parent) (ha : s'.alive = s.alive) :
    s'.isSurf I = s.isSurf I := by
  funext X
  simp only [isSurf, State.size, hnb, par_congr h, isAlive_congr ha]

theorem surface_congr (hnb : s'.nb = s.nb) (h : s'.parent = s.parent)
    (ha : s'.alive = s.alive) : s'.surface I = s.surface I := by
  simp only [State.surface, State.size, hnb, isSurf_congr hnb h ha]

theorem omega_congr (hnb : s'.nb = s.nb) (ha : s'.alive = s.alive) : s'.omega I = s.omega I := by
  simp only [State.omega, State.size, hnb, isAlive_congr ha]

/-- **Transfer of `Laminar`** to a state with the same nested family (the same `nb`, `parent`,
`kids`, `alive`) and arrays of the same lengths: the dual change, grow and augment. -/
theorem Laminar.congr (hl : Laminar I s) (hnb : s'.nb = s.nb) (hp : s'.parent = s.parent)
    (hk : s'.kids = s.kids) (hc : s'.circ.length = s.circ.length) (ha : s'.alive = s.alive)
    (hd : s'.dual.length = s.dual.length) (hm : s'.mate.length = s.mate.length)
    (hlab : s'.label.length = s.label.length) (ht : s'.tedge.length = s.tedge.length) :
    Laminar I s' := by
  have hsz : s'.size I = s.size I := by simp only [State.size, hnb]
  have hkids : s'.kidsOf = s.kidsOf := by
    funext U
    simp only [kidsOf, hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, hsz, hl.len_parent]
  · rw [hk, hsz, hl.len_kids]
  · rw [hc, hsz, hl.len_circ]
  · rw [ha, hsz, hl.len_alive]
  · rw [hd, hsz, hl.len_dual]
  · rw [hm, hsz, hl.len_mate]
  · rw [hlab, hsz, hl.len_label]
  · rw [ht, hsz, hl.len_tedge]
  · simpa only [isAlive_congr ha] using hl.vert_alive
  · simpa only [par_congr hp, hsz, isAlive_congr ha, hkids] using hl.par_gt
  · simpa only [par_congr hp, isAlive_congr ha, hkids] using hl.kids_par
  · simpa only [isAlive_congr ha, hkids] using hl.kids_odd

end Congr

/-! ### Changing the parent array: a new root, a deleted root

The two events that change the nested family, in terms of parent pointers only: `shrink` puts a
new root `U` (a fresh id) above some surface nodes `ks`, `expand` deletes the root `U` (its
children lose their parent). The chains, tops and vertex sets of the new state are those of the
old one, extended by `U` or with `U` removed. -/

section Reparent

variable {I : Inst} {s s' : State}

open State

/-- **The chains after a new root `U` above the surface nodes `ks`** (shrink). -/
theorem anc_newRoot (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} {ks : List ℕ}
    (hU : s.parent.length ≤ U) (hpar : ∀ x, x ≠ U → s'.par x = if x ∈ ks then some U else s.par x)
    (hparU : s'.par U = none) (hks : ∀ x ∈ ks, s.par x = none) {x : ℕ} (hx : x ≠ U) :
    s'.anc x = if s.top x ∈ ks then s.anc x ++ [U] else s.anc x := by
  induction x using hs.induction with
  | h0 x hx0 =>
    rw [top_of_par_eq_none hx0, anc_of_par_eq_none hx0]
    by_cases hk : x ∈ ks
    · have h' : s'.par x = some U := by simp [hpar x hx, hk]
      rw [anc_of_par_eq_some hs' h', anc_of_par_eq_none hparU]
      simp [hk]
    · have h' : s'.par x = none := by simp [hpar x hx, hk, hx0]
      rw [anc_of_par_eq_none h']
      simp [hk]
  | h1 x p hp ih =>
    have hk : x ∉ ks := fun hk ↦ by simp [hks x hk] at hp
    have hpU : p ≠ U := by
      have := (hs x p hp).2
      omega
    have h' : s'.par x = some p := by simp [hpar x hx, hk, hp]
    rw [anc_of_par_eq_some hs' h', ih hpU, top_of_par_eq_some hs hp, anc_of_par_eq_some hs hp]
    split_ifs <;> rfl

theorem top_newRoot (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} {ks : List ℕ}
    (hU : s.parent.length ≤ U) (hpar : ∀ x, x ≠ U → s'.par x = if x ∈ ks then some U else s.par x)
    (hparU : s'.par U = none) (hks : ∀ x ∈ ks, s.par x = none) {x : ℕ} (hx : x ≠ U) :
    s'.top x = if s.top x ∈ ks then U else s.top x := by
  rw [top, anc_newRoot hs hs' hU hpar hparU hks hx]
  split_ifs
  · simp
  · rfl

/-- The vertex sets of the old nodes do not change under a new root. -/
theorem mem_vertsOf_newRoot (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} {ks : List ℕ}
    (hU : s.parent.length ≤ U) (hUn : I.n ≤ U)
    (hpar : ∀ x, x ≠ U → s'.par x = if x ∈ ks then some U else s.par x)
    (hparU : s'.par U = none) (hks : ∀ x ∈ ks, s.par x = none) {y v : ℕ} (hy : y ≠ U) :
    v ∈ s'.vertsOf I y ↔ v ∈ s.vertsOf I y := by
  rw [mem_vertsOf, mem_vertsOf]
  refine and_congr_right fun hv ↦ ?_
  rw [anc_newRoot hs hs' hU hpar hparU hks (by omega)]
  split_ifs <;> simp [hy]

/-- The vertex set of the new root: the vertices of the nodes `ks`. -/
theorem mem_vertsOf_newRoot_self (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} {ks : List ℕ}
    (hU : s.parent.length ≤ U) (hUn : I.n ≤ U)
    (hpar : ∀ x, x ≠ U → s'.par x = if x ∈ ks then some U else s.par x)
    (hparU : s'.par U = none) (hks : ∀ x ∈ ks, s.par x = none) {v : ℕ} :
    v ∈ s'.vertsOf I U ↔ v < I.n ∧ s.top v ∈ ks := by
  rw [mem_vertsOf]
  refine and_congr_right fun hv ↦ ?_
  rw [anc_newRoot hs hs' hU hpar hparU hks (by omega)]
  split_ifs with hk
  · simp [hk]
  · simp only [hk, iff_false]
    intro hUv
    obtain ⟨c, -, hc⟩ := exists_par_eq_of_mem_anc hs hUv (by omega)
    have := (hs c U hc).2
    omega

/-- **The chains after deleting the root `U`** (expand): its children lose their parent. -/
theorem anc_delRoot (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} (hUp : s.par U = none)
    (hpar : ∀ x, s'.par x = if s.par x = some U then none else s.par x) {x : ℕ} (hx : x ≠ U) :
    s'.anc x = (s.anc x).filter (· ≠ U) := by
  induction x using hs.induction with
  | h0 x hx0 =>
    have h' : s'.par x = none := by simp [hpar x, hx0]
    rw [anc_of_par_eq_none h', anc_of_par_eq_none hx0]
    simp [hx]
  | h1 x p hp ih =>
    by_cases hpU : p = U
    · subst hpU
      have h' : s'.par x = none := by simp [hpar x, hp]
      rw [anc_of_par_eq_none h', anc_of_par_eq_some hs hp, anc_of_par_eq_none hUp]
      simp [hx]
    · have h' : s'.par x = some p := by simp [hpar x, hp, hpU]
      rw [anc_of_par_eq_some hs' h', ih hpU, anc_of_par_eq_some hs hp]
      simp [hx]

theorem anc_delRoot_self {U : ℕ} (hUp : s.par U = none)
    (hpar : ∀ x, s'.par x = if s.par x = some U then none else s.par x) : s'.anc U = [U] := by
  have : s'.par U = none := by simp [hpar U, hUp]
  exact anc_of_par_eq_none this

/-- The tops after deleting the root `U`: below `U`, the child of `U` on the chain. -/
theorem top_delRoot (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} (hUp : s.par U = none)
    (hpar : ∀ x, s'.par x = if s.par x = some U then none else s.par x) {x : ℕ} (hx : x ≠ U) :
    s'.top x = if s.top x = U then childToward s U x else s.top x := by
  induction x using hs.induction with
  | h0 x hx0 =>
    have h' : s'.par x = none := by simp [hpar x, hx0]
    rw [top_of_par_eq_none h', top_of_par_eq_none hx0]
    simp [hx]
  | h1 x p hp ih =>
    by_cases hpU : p = U
    · subst hpU
      have h' : s'.par x = none := by simp [hpar x, hp]
      rw [top_of_par_eq_none h', top_of_par_eq_some hs hp, top_of_par_eq_none hUp,
        childToward_eq hs hp (mem_anc_self x)]
      simp
    · have h' : s'.par x = some p := by simp [hpar x, hp, hpU]
      rw [top_of_par_eq_some hs' h', ih hpU, top_of_par_eq_some hs hp]
      split_ifs with htop
      · obtain ⟨hcU, hc⟩ := childToward_spec hs (htop ▸ top_mem_anc hs p) (Ne.symm hpU)
        exact (childToward_eq hs hcU (by
          rw [anc_of_par_eq_some hs hp]
          exact List.mem_cons_of_mem _ hc)).symm
      · rfl

/-- The vertex sets of the other nodes do not change when the root `U` is deleted. -/
theorem mem_vertsOf_delRoot (hs : s.ParLt) (hs' : s'.ParLt) {U : ℕ} (hUn : I.n ≤ U)
    (hUp : s.par U = none) (hpar : ∀ x, s'.par x = if s.par x = some U then none else s.par x)
    {y v : ℕ} (hy : y ≠ U) : v ∈ s'.vertsOf I y ↔ v ∈ s.vertsOf I y := by
  rw [mem_vertsOf, mem_vertsOf]
  refine and_congr_right fun hv ↦ ?_
  rw [anc_delRoot hs hs' hUp hpar (by omega)]
  simp [hy]

end Reparent

/-! ### Duals as offset naturals (the `ofNat`/`toInt` bridge)

Not used by the correctness proof (the duals of `State` are integers); for an encoding that stores a
dual `z ∈ [-K, K]` as the natural number `z + K`. -/

section Offset

/-- A dual `z ≥ -K` stored as the natural number `z + K`. -/
def natOfDual (K : ℕ) (z : ℤ) : ℕ := (z + K).toNat

/-- The dual stored as the natural number `a` with offset `K`. -/
def dualOfNat (K a : ℕ) : ℤ := (a : ℤ) - K

theorem dualOfNat_natOfDual {K : ℕ} {z : ℤ} (h : -(K : ℤ) ≤ z) :
    dualOfNat K (natOfDual K z) = z := by
  rw [dualOfNat, natOfDual, Int.toNat_of_nonneg (by omega)]
  ring

theorem natOfDual_dualOfNat (K a : ℕ) : natOfDual K (dualOfNat K a) = a := by
  simp [natOfDual, dualOfNat]

theorem natOfDual_zero (K : ℕ) : natOfDual K 0 = K := by simp [natOfDual]

theorem natOfDual_le {K : ℕ} {z : ℤ} (h : z ≤ K) : natOfDual K z ≤ 2 * K := by
  rw [natOfDual]
  omega

/-- The clamp of the duals in `clampS` is the clamp of the offset naturals to `[0, 2K]`. -/
theorem natOfDual_clamp (K : ℕ) (z : ℤ) :
    natOfDual K (max (-(K : ℤ)) (min (K : ℤ) z)) = min (natOfDual K z) (2 * K) := by
  simp only [natOfDual]
  omega

theorem map_dualOfNat_map_natOfDual {K : ℕ} {l : List ℤ} (h : ∀ z ∈ l, -(K : ℤ) ≤ z) :
    (l.map (natOfDual K)).map (dualOfNat K) = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun z hz ↦ dualOfNat_natOfDual (h z hz)

/-- Reading an offset dual array with default `K` (the offset of the default dual `0`). -/
theorem getD_map_natOfDual (K : ℕ) (l : List ℤ) (x : ℕ) :
    (l.map (natOfDual K)).getD x K = natOfDual K (l.getD x 0) := by
  have := List.getD_map (natOfDual K) (l := l) (n := x) (d := 0)
  rwa [natOfDual_zero] at this

end Offset

end GraphicTSP.Matching.Edmonds
