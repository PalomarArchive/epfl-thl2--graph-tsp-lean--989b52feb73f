module

public import GraphicTSP.Covers.Spec
public import GraphicTSP.Found.Graph.Euler

/-!
# Units: shared tools, bookkeeping, and the cover of the cycle case

Tools for building units (Definition 4.1), the bookkeeping facts about covers used by `Block` and
`Mass` (Lemma 4.2), and the cover of the cycle case (Lemma 4.21), built directly from a
2-matching without Euler walks.

## Tools

* `CoverUnits.adjB G u v`: adjacency in `G` as a Boolean test (`adjB_iff`).
* `CoverUnits.artOf G pos`: the artificial labels of the closed walk `pos`: step `i` is
  artificial exactly when its ends are not adjacent in `G`, as in all the constructions of §4.
  `CoverUnits.mkUnit G pos exc` is the unit with these labels; its real steps are edges of `G` by
  construction (`mkUnit_adj`), and a closed walk along edges of `G` has no artificial step
  (`artOf_eq_false_of_isChain`), an open one at most one (`count_artOf_le_one_of_isChain`).
* `CoverUnits.pad4 l v`: a walk of length below four padded with loops at its first vertex (at
  `v` if it is empty).
* `CoverUnits.connSet_of_isChain`: the vertices of a walk along edges of `G` induce a connected
  subgraph.

## Bookkeeping (Lemma 4.2, for every `CoverOK G C`)

`CoverOK.k_le_four_mul_nv` (`k ≤ 4 n_v`), `CoverOK.four_le_nv_of_exc_eq_false` (nonexceptional
units have at least four actual vertices, so `CoverOK` implies `WalkCaseOK`:
`CoverOK.walkCaseOK`), `CoverOK.d_le_nv_of_exc_eq_false` (`d ≤ n_v` for nonexceptional units),
`CoverOK.sum_nv` (`Σ n_v = n`), `CoverOK.sum_d_add_card` (`Σ d + n = L`), `CoverOK.sum_d`
(`Σ d = L − n`), `CoverOK.pairwise_disjoint` (the vertex sets of distinct units are disjoint),
and direct accessors for U1–U8.

## The cycle case (Lemma 4.21)

`CoverUnits.cycleCover (G, M)`: one nonexceptional unit per cycle of `M` (all steps real), one
exceptional unit per path (padded to length four by loops; a closure step between its ends).
`CoverUnits.cycleCover_spec`: for a valid 2-matching `M` of a well-formed `G`, the cover satisfies
`CycleCaseOK`, has `h` = the number of paths, `L ≤ n + 3h`, and as many pentagons as `M` has
cycles of length five.
-/

@[expose] public section

namespace GraphicTSP

/-! ### Units: actual vertices -/

namespace UnitW

/-- The actual vertices are entries of the walk. -/
theorem mem_V {U : UnitW} {x : ℕ} : x ∈ U.V ↔ x ∈ U.pos := List.mem_dedup

/-- The actual vertices are distinct. -/
theorem nodup_V (U : UnitW) : U.V.Nodup := List.nodup_dedup _

/-- There are at most as many actual vertices as positions. -/
theorem nv_le_k (U : UnitW) : U.nv ≤ U.k := (List.dedup_sublist _).length_le

end UnitW

namespace CoverUnits

/-! ### Adjacency as a Boolean -/

/-- Adjacency in `G` as a Boolean test on the edge list. -/
def adjB (G : MGraph) (u v : ℕ) : Bool :=
  G.edges.any fun p ↦ (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)

/-- `adjB` decides adjacency. -/
theorem adjB_iff {G : MGraph} {u v : ℕ} : adjB G u v = true ↔ G.Adj u v := by
  rw [MGraph.adj_iff_mem]
  simp only [adjB, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, hp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

/-! ### Artificial labels -/

/-- The artificial labels of the closed walk `pos`: step `i`, from `pos[i]` to
`pos[(i + 1) % k]`, is artificial exactly when its ends are not adjacent in `G`. -/
def artOf (G : MGraph) (pos : List ℕ) : List Bool :=
  (pos.zip (pos.rotate 1)).map fun s ↦ !adjB G s.1 s.2

@[simp] theorem length_artOf (G : MGraph) (pos : List ℕ) : (artOf G pos).length = pos.length := by
  simp [artOf]

theorem getElem_artOf (G : MGraph) (pos : List ℕ) (i : ℕ) (hi : i < pos.length) :
    (artOf G pos)[i]'(by simpa using hi) =
      !adjB G pos[i] (pos[(i + 1) % pos.length]'(Nat.mod_lt _ (by omega))) := by
  simp only [artOf, List.getElem_map, List.getElem_zip, List.getElem_rotate]

/-- A step that is not artificial joins adjacent vertices. -/
theorem adj_of_artOf_getD (G : MGraph) (pos : List ℕ) {i : ℕ} (hi : i < pos.length)
    (h : (artOf G pos).getD i false = false) :
    G.Adj (pos.getD i 0) (pos.getD ((i + 1) % pos.length) 0) := by
  have hi' : i < (artOf G pos).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ hi', getElem_artOf G pos i hi] at h
  have hlt : (i + 1) % pos.length < pos.length := Nat.mod_lt _ (by omega)
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hlt]
  exact adjB_iff.1 (by simpa using h)

/-- A closed walk along edges of `G` has no artificial step. -/
theorem artOf_eq_false_of_isChain {G : MGraph} {pos : List ℕ}
    (h : (pos ++ pos.take 1).IsChain G.Adj) : ∀ b ∈ artOf G pos, b = false := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb
  have hi' : i < pos.length := by simpa using hi
  rw [getElem_artOf G pos i hi', Bool.not_eq_false', adjB_iff]
  have hlen : (pos ++ pos.take 1).length = pos.length + 1 := by
    simp only [List.length_append, List.length_take]
    omega
  have hc := h.getElem i (by omega)
  by_cases hlast : i + 1 < pos.length
  · simp only [Nat.mod_eq_of_lt hlast]
    simpa [List.getElem_append_left hi', List.getElem_append_left hlast] using hc
  · have heq : i + 1 = pos.length := by omega
    have h0 : 0 < pos.length := by omega
    simp only [heq, Nat.mod_self]
    have hr : (pos ++ pos.take 1)[i + 1]'(by omega) = pos[0] := by
      rw [List.getElem_append_right (by omega)]
      simp [heq]
    rw [List.getElem_append_left hi', hr] at hc
    exact hc

/-- A list of Booleans whose entries before the last are all `false` has at most one `true`. -/
theorem count_true_le_one {l : List Bool}
    (h : ∀ (i : ℕ) (hi : i + 1 < l.length), l[i] = false) : l.count true ≤ 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp [List.count_singleton]; split <;> omega
    | cons b t =>
      have ha : a = false := h 0 (by simp)
      subst ha
      have hc : (false :: b :: t).count true = (b :: t).count true := by simp
      rw [hc]
      exact ih fun i hi ↦ by simpa using h (i + 1) (by simpa using hi)

/-- An open walk along edges of `G`, read as a closed walk, has at most one artificial step (the
closing one). -/
theorem count_artOf_le_one_of_isChain {G : MGraph} {pos : List ℕ} (h : pos.IsChain G.Adj) :
    (artOf G pos).count true ≤ 1 := by
  refine count_true_le_one fun i hi ↦ ?_
  have hi' : i + 1 < pos.length := by simpa using hi
  rw [getElem_artOf G pos i (by omega)]
  simp only [Nat.mod_eq_of_lt hi', Bool.not_eq_false', adjB_iff]
  exact h.getElem i hi'

/-! ### Units built from a walk -/

/-- The unit with walk `pos` and exceptional label `exc`, with the artificial labels of
`artOf`. -/
def mkUnit (G : MGraph) (pos : List ℕ) (exc : Bool) : UnitW := ⟨pos, artOf G pos, exc⟩

@[simp] theorem pos_mkUnit (G : MGraph) (pos : List ℕ) (exc : Bool) :
    (mkUnit G pos exc).pos = pos := rfl

@[simp] theorem art_mkUnit (G : MGraph) (pos : List ℕ) (exc : Bool) :
    (mkUnit G pos exc).art = artOf G pos := rfl

@[simp] theorem exc_mkUnit (G : MGraph) (pos : List ℕ) (exc : Bool) :
    (mkUnit G pos exc).exc = exc := rfl

@[simp] theorem k_mkUnit (G : MGraph) (pos : List ℕ) (exc : Bool) :
    (mkUnit G pos exc).k = pos.length := rfl

/-- U1 (first half) for `mkUnit`. -/
theorem length_art_mkUnit (G : MGraph) (pos : List ℕ) (exc : Bool) :
    (mkUnit G pos exc).art.length = (mkUnit G pos exc).k := by simp

/-- U2 for `mkUnit`: real steps are edges of `G`. -/
theorem mkUnit_adj (G : MGraph) (pos : List ℕ) (exc : Bool) :
    ∀ i < (mkUnit G pos exc).k, (mkUnit G pos exc).art.getD i false = false →
      G.Adj ((mkUnit G pos exc).pos.getD i 0)
        ((mkUnit G pos exc).pos.getD ((i + 1) % (mkUnit G pos exc).k) 0) := by
  intro i hi h
  exact adj_of_artOf_getD G pos hi h

/-! ### Padding -/

/-- A walk of length below four padded with loops at its first vertex (at `v` if it is empty). -/
def pad4 (l : List ℕ) (v : ℕ) : List ℕ := l ++ List.replicate (4 - l.length) (l.headD v)

theorem length_pad4 (l : List ℕ) (v : ℕ) : (pad4 l v).length = l.length + (4 - l.length) := by
  simp [pad4]

theorem pad4_of_four_le {l : List ℕ} (hl : 4 ≤ l.length) (v : ℕ) : pad4 l v = l := by
  simp [pad4, show 4 - l.length = 0 by omega]

/-- Padding a nonempty walk adds no vertex. -/
theorem mem_pad4 {l : List ℕ} (hl : l ≠ []) (v : ℕ) {x : ℕ} : x ∈ pad4 l v ↔ x ∈ l := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  simp only [pad4, List.mem_append, List.mem_replicate, List.headD_cons]
  constructor
  · rintro (h | ⟨-, rfl⟩)
    · exact h
    · exact List.mem_cons_self
  · exact Or.inl

/-- Padding the empty walk gives four loops at `v`. -/
theorem pad4_nil (v : ℕ) : pad4 [] v = [v, v, v, v] := rfl

/-! ### Connected vertex sets -/

/-- An edge of `G` with both ends in `U` is an edge of `G.induce U`. -/
theorem mem_induce_edges {G : MGraph} {U : List ℕ} {p : ℕ × ℕ} (hp : p ∈ G.edges)
    (h₁ : p.1 ∈ U) (h₂ : p.2 ∈ U) : p ∈ (G.induce U).edges := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hget : G.edges.getD i (0, 0) = G.edges[i] := List.getD_eq_getElem _ _ hi
  simp only [MGraph.induce, MGraph.insideIdx, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  exact ⟨i, ⟨hi, by rw [hget]; exact ⟨h₁, h₂⟩⟩, hget⟩

/-- Adjacent vertices of `U` are adjacent in `G.induce U`. -/
theorem adj_induce {G : MGraph} {U : List ℕ} {x y : ℕ} (h : G.Adj x y) (hx : x ∈ U)
    (hy : y ∈ U) : (G.induce U).Adj x y := by
  rw [MGraph.adj_iff_mem] at h ⊢
  rcases h with h | h
  · exact Or.inl (mem_induce_edges h hx hy)
  · exact Or.inr (mem_induce_edges h hy hx)

/-- Adjacent vertices are linked. -/
theorem linked_of_adj {H : MGraph} {x y : ℕ} (h : H.Adj x y) : H.Linked (fun _ ↦ True) x y := by
  obtain ⟨e, he⟩ := h
  exact he.linked trivial

/-- The vertices of a walk along edges of `G` inside `U` are linked to its first vertex in
`G.induce U`. -/
theorem linked_induce_of_isChain {G : MGraph} {U : List ℕ} :
    ∀ {l : List ℕ}, l.IsChain G.Adj → (∀ x ∈ l, x ∈ U) →
      ∀ x ∈ l, (G.induce U).Linked (fun _ ↦ True) (l.headD 0) x
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | [a], _, _, x, hx => by
    rw [List.mem_singleton.1 hx]
    exact MGraph.Linked.refl _ _
  | a :: b :: t, hc, hU, x, hx => by
    rw [List.isChain_cons_cons] at hc
    have hab : (G.induce U).Linked (fun _ ↦ True) a b :=
      linked_of_adj (adj_induce hc.1 (hU a List.mem_cons_self)
        (hU b (List.mem_cons_of_mem _ List.mem_cons_self)))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact MGraph.Linked.refl _ _
    · exact hab.trans (linked_induce_of_isChain hc.2 (fun y hy ↦ hU y (List.mem_cons_of_mem _ hy))
        x hx)

/-- `G.induce U` only depends on the members of `U`. -/
theorem induce_congr {G : MGraph} {U U' : List ℕ} (h : ∀ x, x ∈ U ↔ x ∈ U') :
    G.induce U = G.induce U' := by
  simp only [MGraph.induce, MGraph.insideIdx, h]

/-- `ConnSet` only depends on the members. -/
theorem connSet_congr {G : MGraph} {U U' : List ℕ} (h : ∀ x, x ∈ U ↔ x ∈ U') :
    G.ConnSet U ↔ G.ConnSet U' := by
  have hne : U ≠ [] ↔ U' ≠ [] := by
    simp only [ne_eq, List.eq_nil_iff_forall_not_mem, h]
  unfold MGraph.ConnSet
  rw [induce_congr h, hne]

/-- The vertices of a nonempty walk along edges of `G` induce a connected subgraph. -/
theorem connSet_of_isChain {G : MGraph} {l : List ℕ} (hne : l ≠ []) (h : l.IsChain G.Adj) :
    G.ConnSet l := by
  refine ⟨hne, fun u hu v hv ↦ ?_⟩
  have hu' : u ∈ l := by simpa [MGraph.induce] using (List.mem_filter.1 hu).2
  have hv' : v ∈ l := by simpa [MGraph.induce] using (List.mem_filter.1 hv).2
  have hl := linked_induce_of_isChain (U := l) h (fun _ hx ↦ hx)
  exact (hl u hu').symm.trans (hl v hv')

end CoverUnits

/-! ### Bookkeeping -/

namespace CoverOK

variable {G : MGraph} {C : Cover}

/-- U1: every unit has length at least four. -/
theorem four_le_k (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) : 4 ≤ U.k := (h.1 U hU).2

/-- U1: the artificial labels are aligned with the steps. -/
theorem length_art (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) : U.art.length = U.k :=
  (h.1 U hU).1

/-- U2: real steps are edges of `G`. -/
theorem adj_of_real (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) {i : ℕ} (hi : i < U.k)
    (hr : U.art.getD i false = false) :
    G.Adj (U.pos.getD i 0) (U.pos.getD ((i + 1) % U.k) 0) :=
  h.2.1 U hU i hi hr

/-- U3: the vertex sets of the units partition the vertices. -/
theorem perm_verts (h : CoverOK G C) : (C.units.flatMap UnitW.V).Perm G.verts := h.2.2.1

/-- U4: every unit induces a connected subgraph of `G`. -/
theorem connSet (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) : G.ConnSet U.V :=
  h.2.2.2.1 U hU

/-- U5: nonexceptional units have no artificial step. -/
theorem art_eq_false (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) (he : U.exc = false) :
    ∀ b ∈ U.art, b = false :=
  h.2.2.2.2.1 U hU he

/-- U6: units with at most three actual vertices are exceptional, of length four. -/
theorem exc_of_nv_le_three (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) (hnv : U.nv ≤ 3) :
    U.exc = true ∧ U.k = 4 :=
  h.2.2.2.2.2.1 U hU hnv

/-- U7: units with at least four actual vertices have length at most twice that. -/
theorem k_le_two_mul_nv (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) (hnv : 4 ≤ U.nv) :
    U.k ≤ 2 * U.nv :=
  h.2.2.2.2.2.2.1 U hU hnv

/-- U8: at most `h` exceptional units. -/
theorem card_exc_le (h : CoverOK G C) : (C.units.filter (·.exc)).length ≤ C.h :=
  h.2.2.2.2.2.2.2.1

/-- U8: at most `4h` artificial steps. -/
theorem sum_art_le (h : CoverOK G C) : (C.units.map fun U ↦ U.art.count true).sum ≤ 4 * C.h :=
  h.2.2.2.2.2.2.2.2

/-- Every unit has an actual vertex. -/
theorem one_le_nv (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) : 1 ≤ U.nv := by
  have hk := h.four_le_k hU
  unfold UnitW.k at hk
  obtain ⟨x, hx⟩ : ∃ x, x ∈ U.pos := List.exists_mem_of_length_pos (by omega)
  exact List.length_pos_of_mem (UnitW.mem_V.2 hx)

/-- Nonexceptional units have at least four actual vertices. -/
theorem four_le_nv_of_exc_eq_false (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units)
    (he : U.exc = false) : 4 ≤ U.nv := by
  by_contra hlt
  have := (h.exc_of_nv_le_three hU (by omega)).1
  rw [he] at this
  exact Bool.false_ne_true this

/-- `CoverOK` implies the walk case. -/
theorem walkCaseOK (h : CoverOK G C) : WalkCaseOK G C :=
  ⟨h, fun _ hU he ↦ h.four_le_nv_of_exc_eq_false hU he⟩

/-- `k ≤ 4 n_v` for every unit. -/
theorem k_le_four_mul_nv (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) : U.k ≤ 4 * U.nv := by
  by_cases hnv : U.nv ≤ 3
  · have h4 := (h.exc_of_nv_le_three hU hnv).2
    have h1 := h.one_le_nv hU
    omega
  · have := h.k_le_two_mul_nv hU (by omega)
    omega

/-- Nonexceptional units have length at most twice their number of actual vertices. -/
theorem k_le_two_mul_nv_of_exc_eq_false (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units)
    (he : U.exc = false) : U.k ≤ 2 * U.nv :=
  h.k_le_two_mul_nv hU (h.four_le_nv_of_exc_eq_false hU he)

/-- `d ≤ n_v` for nonexceptional units. -/
theorem d_le_nv_of_exc_eq_false (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units)
    (he : U.exc = false) : U.d ≤ U.nv := by
  have := h.k_le_two_mul_nv_of_exc_eq_false hU he
  unfold UnitW.d
  omega

/-- `Σ n_v = n`. -/
theorem sum_nv (h : CoverOK G C) : (C.units.map UnitW.nv).sum = G.card := by
  have := h.perm_verts.length_eq
  rw [List.length_flatMap] at this
  exact this

/-- `Σ d + n = L`. -/
theorem sum_d_add_card (h : CoverOK G C) : (C.units.map UnitW.d).sum + G.card = C.L := by
  rw [← h.sum_nv, ← List.sum_map_add]
  unfold Cover.L
  congr 1
  refine List.map_congr_left fun U _ ↦ ?_
  have := U.nv_le_k
  unfold UnitW.d
  omega

/-- `Σ d = L − n`. -/
theorem sum_d (h : CoverOK G C) : (C.units.map UnitW.d).sum = C.L - G.card := by
  have := h.sum_d_add_card
  omega

/-- `n ≤ L`. -/
theorem card_le_L (h : CoverOK G C) : G.card ≤ C.L := by
  have := h.sum_d_add_card
  omega

/-- The vertex sets of the units are distinct, for distinct vertices of `G`. -/
theorem nodup_flatMap_V (h : CoverOK G C) (hG : G.verts.Nodup) :
    (C.units.flatMap UnitW.V).Nodup :=
  h.perm_verts.nodup_iff.2 hG

/-- The vertex sets of distinct units (in the list) are disjoint. -/
theorem pairwise_disjoint (h : CoverOK G C) (hG : G.verts.Nodup) :
    C.units.Pairwise fun U U' ↦ U.V.Disjoint U'.V :=
  (List.nodup_flatMap.1 (h.nodup_flatMap_V hG)).2

/-- The actual vertices of a unit are vertices of `G`. -/
theorem mem_verts (h : CoverOK G C) {U : UnitW} (hU : U ∈ C.units) {x : ℕ} (hx : x ∈ U.V) :
    x ∈ G.verts :=
  h.perm_verts.subset (List.mem_flatMap.2 ⟨U, hU, hx⟩)

/-- Every vertex of `G` is an actual vertex of some unit. -/
theorem exists_unit (h : CoverOK G C) {x : ℕ} (hx : x ∈ G.verts) : ∃ U ∈ C.units, x ∈ U.V :=
  List.mem_flatMap.1 (h.perm_verts.symm.subset hx)

end CoverOK

namespace CoverUnits

/-! ### The cover of the cycle case -/

/-- The unit of a cycle of a 2-matching: the cycle itself, not exceptional. -/
def cycUnit (G : MGraph) (c : List ℕ) : UnitW := mkUnit G c false

/-- The unit of a path of a 2-matching: the path, closed by a step between its ends and padded
to length four by loops; exceptional. -/
def pathUnit (G : MGraph) (p : List ℕ) : UnitW := mkUnit G (pad4 p 0) true

/-- **The cover of the cycle case** (Lemma 4.21): one unit per cycle and one per path of the
2-matching, with `h` the number of paths. -/
def cycleCover (x : MGraph × TwoMatching) : Cover :=
  ⟨x.2.cycles.map (cycUnit x.1) ++ x.2.paths.map (pathUnit x.1), x.2.paths.length⟩

section CycleCase

variable {G : MGraph} {M : TwoMatching}

theorem units_cycleCover :
    (cycleCover (G, M)).units = M.cycles.map (cycUnit G) ++ M.paths.map (pathUnit G) := rfl

@[simp] theorem h_cycleCover : (cycleCover (G, M)).h = M.paths.length := rfl

/-- The pieces of a valid 2-matching are distinct lists of distinct vertices. -/
theorem nodup_flatten_of_valid (hG : G.verts.Nodup) (hM : M.Valid G) :
    (M.cycles ++ M.paths).flatten.Nodup :=
  hM.1.nodup_iff.2 hG

theorem nodup_of_mem_cycles (hG : G.verts.Nodup) (hM : M.Valid G) {c : List ℕ}
    (hc : c ∈ M.cycles) : c.Nodup :=
  (List.nodup_flatten.1 (nodup_flatten_of_valid hG hM)).1 c (List.mem_append_left _ hc)

theorem nodup_of_mem_paths (hG : G.verts.Nodup) (hM : M.Valid G) {p : List ℕ}
    (hp : p ∈ M.paths) : p.Nodup :=
  (List.nodup_flatten.1 (nodup_flatten_of_valid hG hM)).1 p (List.mem_append_right _ hp)

/-- The vertex set of a cycle unit. -/
theorem V_cycUnit {c : List ℕ} (hc : c.Nodup) : (cycUnit G c).V = c := hc.dedup

/-- The vertex set of a path unit is the path, up to order. -/
theorem V_pathUnit_perm {p : List ℕ} (hp : p.Nodup) (hne : p ≠ []) : (pathUnit G p).V.Perm p :=
  (List.perm_ext_iff_of_nodup (List.nodup_dedup _) hp).2 fun _ ↦ by
    simp only [List.mem_dedup, pathUnit, pos_mkUnit]
    exact mem_pad4 hne 0

theorem nv_cycUnit {c : List ℕ} (hc : c.Nodup) : (cycUnit G c).nv = c.length := by
  unfold UnitW.nv
  rw [V_cycUnit hc]

theorem nv_pathUnit {p : List ℕ} (hp : p.Nodup) (hne : p ≠ []) :
    (pathUnit G p).nv = p.length :=
  (V_pathUnit_perm hp hne).length_eq

theorem k_pathUnit (p : List ℕ) : (pathUnit G p).k = p.length + (4 - p.length) :=
  length_pad4 p 0

/-- U8 for path units: at most four artificial steps. -/
theorem count_art_pathUnit_le {p : List ℕ} (hp : p.IsChain G.Adj) :
    (pathUnit G p).art.count true ≤ 4 := by
  by_cases h4 : 4 ≤ p.length
  · simp only [pathUnit, art_mkUnit, pad4_of_four_le h4]
    have := count_artOf_le_one_of_isChain hp
    omega
  · refine List.count_le_length.trans ?_
    simp only [pathUnit, art_mkUnit, length_artOf, length_pad4]
    omega

/-- **The cycle cover** (Lemma 4.21): for a valid 2-matching `M` of a well-formed graph,
`cycleCover (G, M)` satisfies `CycleCaseOK`, its `h` is the number of paths, `L ≤ n + 3h`, and
its pentagons are the cycles of length five. -/
theorem cycleCover_spec (hG : G.WF) (hM : M.Valid G) :
    CycleCaseOK G (cycleCover (G, M)) ∧ (cycleCover (G, M)).h = M.paths.length ∧
      (cycleCover (G, M)).L ≤ G.card + 3 * M.paths.length ∧
      (cycleCover (G, M)).pent = (M.cycles.filter (·.length = 5)).length := by
  have hnd := hG.nodup
  obtain ⟨hperm, hcyc, hpath⟩ := hM
  have hM : M.Valid G := ⟨hperm, hcyc, hpath⟩
  -- the units, one by one
  have hU : ∀ U ∈ (cycleCover (G, M)).units,
      (∃ c ∈ M.cycles, U = cycUnit G c) ∨ (∃ p ∈ M.paths, U = pathUnit G p) := by
    intro U hU
    rw [units_cycleCover, List.mem_append, List.mem_map, List.mem_map] at hU
    rcases hU with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl ⟨c, hc, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  have hok : CoverOK G (cycleCover (G, M)) := by
    refine ⟨fun U hU' ↦ ?_, fun U hU' ↦ ?_, ?_, fun U hU' ↦ ?_,
      fun U hU' he ↦ ?_, fun U hU' hnv ↦ ?_, fun U hU' hnv ↦ ?_, ?_, ?_⟩
    · -- U1
      rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
      · have := (hcyc c hc).1
        exact ⟨length_art_mkUnit G c false, by simp only [cycUnit, k_mkUnit]; omega⟩
      · exact ⟨length_art_mkUnit G _ true, by rw [k_pathUnit]; omega⟩
    · -- U2
      rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩ <;> exact mkUnit_adj _ _ _
    · -- U3
      refine List.Perm.trans ?_ hperm
      rw [units_cycleCover, List.flatMap_append, List.flatMap_map, List.flatMap_map,
        List.flatten_append, ← List.flatMap_id (L := M.cycles),
        ← List.flatMap_id (L := M.paths)]
      refine List.Perm.append (List.Perm.of_eq (List.flatMap_congr fun c hc ↦ ?_))
        (List.Perm.flatMap_left _ fun p hp ↦ ?_)
      · exact V_cycUnit (nodup_of_mem_cycles hnd hM hc)
      · exact V_pathUnit_perm (nodup_of_mem_paths hnd hM hp) (hpath p hp).1
    · -- U4
      rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [V_cycUnit (nodup_of_mem_cycles hnd hM hc)]
        have hch := (hcyc c hc).2
        rw [List.isChain_append] at hch
        exact connSet_of_isChain (List.ne_nil_of_length_pos (by have := (hcyc c hc).1; omega))
          hch.1
      · rw [connSet_congr fun x ↦ (V_pathUnit_perm (G := G) (nodup_of_mem_paths hnd hM hp)
          (hpath p hp).1).mem_iff]
        exact connSet_of_isChain (hpath p hp).1 (hpath p hp).2
    · -- U5
      rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
      · exact artOf_eq_false_of_isChain (hcyc c hc).2
      · exact absurd he (by simp [pathUnit])
    · -- U6
      rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [nv_cycUnit (nodup_of_mem_cycles hnd hM hc)] at hnv
        have := (hcyc c hc).1
        omega
      · rw [nv_pathUnit (nodup_of_mem_paths hnd hM hp) (hpath p hp).1] at hnv
        refine ⟨rfl, ?_⟩
        rw [k_pathUnit]
        omega
    · -- U7
      rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [nv_cycUnit (nodup_of_mem_cycles hnd hM hc)]
        simp only [cycUnit, k_mkUnit]
        omega
      · rw [nv_pathUnit (nodup_of_mem_paths hnd hM hp) (hpath p hp).1] at hnv ⊢
        rw [k_pathUnit]
        omega
    · -- U8, exceptional units
      simp [cycleCover, List.filter_append, List.filter_map, Function.comp_def, cycUnit, pathUnit]
    · -- U8, artificial steps
      rw [units_cycleCover, List.map_append, List.sum_append, List.map_map, List.map_map]
      have h0 : (M.cycles.map ((fun U : UnitW ↦ U.art.count true) ∘ cycUnit G)).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        simp only [Function.comp_apply, cycUnit, art_mkUnit, List.count_eq_zero]
        intro hmem
        exact Bool.false_ne_true (artOf_eq_false_of_isChain (hcyc c hc).2 true hmem).symm
      rw [h0, Nat.zero_add, h_cycleCover]
      calc (M.paths.map ((fun U : UnitW ↦ U.art.count true) ∘ pathUnit G)).sum
          ≤ (M.paths.map fun _ ↦ 4).sum :=
            List.sum_le_sum fun p hp ↦ count_art_pathUnit_le (hpath p hp).2
        _ = 4 * M.paths.length := by simp [Nat.mul_comm]
  refine ⟨⟨hok, fun U hU' he ↦ ?_⟩, rfl, ?_, ?_⟩
  · rcases hU U hU' with ⟨c, hc, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨nodup_of_mem_cycles hnd hM hc, by
        simp only [cycUnit, k_mkUnit]; exact (hcyc c hc).1⟩
    · exact absurd he (by simp [pathUnit])
  · -- the length
    have hlen := hperm.length_eq
    rw [List.length_flatten, List.map_append, List.sum_append] at hlen
    unfold Cover.L
    rw [units_cycleCover, List.map_append, List.sum_append, List.map_map, List.map_map]
    have hc : (M.cycles.map (UnitW.k ∘ cycUnit G)).sum = (M.cycles.map List.length).sum := by
      congr 1
    have hp : (M.paths.map (UnitW.k ∘ pathUnit G)).sum ≤
        (M.paths.map List.length).sum + 3 * M.paths.length := by
      calc (M.paths.map (UnitW.k ∘ pathUnit G)).sum
          ≤ (M.paths.map fun p ↦ p.length + 3).sum := List.sum_le_sum fun p hp ↦ by
            have := List.length_pos_iff.2 (hpath p hp).1
            simp only [Function.comp_apply, k_pathUnit]
            omega
        _ = (M.paths.map List.length).sum + 3 * M.paths.length := by
            rw [List.sum_map_add]
            simp [Nat.mul_comm]
    unfold MGraph.card
    omega
  · -- the pentagons
    simp only [Cover.pent, cycleCover, List.filter_append, List.filter_map, Function.comp_def,
      cycUnit, pathUnit, exc_mkUnit, k_mkUnit, Bool.not_false, Bool.true_and, Bool.not_true,
      Bool.false_and, List.filter_false, List.map_nil, List.append_nil, List.length_map]
    congr 1

end CycleCase

end CoverUnits

end GraphicTSP
