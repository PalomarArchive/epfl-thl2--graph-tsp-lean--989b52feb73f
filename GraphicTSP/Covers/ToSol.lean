module

public import GraphicTSP.Covers.CycleCover
public import GraphicTSP.Found.Sol.Price
public import GraphicTSP.Found.Graph.Walk
public import GraphicTSP.Found.Graph.Bfs
public import GraphicTSP.Covers.SquareFree.Defs

/-!
# 2-matchings: extraction and their solutions (Proposition 4.20, Lemma 4.22)

Two facts on the 2-matchings of Proposition 4.20, their extraction and their use as solutions
(Lemma 4.22), and the component machinery they need (also used by the walk-case units).

## Degrees in lists of pairs

`CoverUnits.ldeg es v`, the number of pairs of `es` with an end at `v`, and the identity
`CoverUnits.ldeg_zip_tail`: along a list without two equal consecutive entries, the steps at `v`
plus one for each end of the list at `v` are twice the visits of `v`. The handshake
`CoverUnits.sum_ldeg`.

## The solution of a 2-matching (Lemma 4.22)

* `TwoMatching.symPairs`: the consecutive pairs as unordered pairs; for a valid 2-matching they
  are distinct (`Valid.nodup_symPairs`) and adjacent in `G` (`Valid.adj_of_mem_pairs`).
* `mult_toSol_eq`: on a simple graph `M.toSol` uses each edge of `M` once and no other edge;
  hence `size_toSol` (`|pairs|`), `length_pairs_add` (`|pairs| + h = n`), `degOf_toSol` (the
  degree of `v` is the number of pairs at `v`).
* `numComponents_toSol`: the components of the support are the cycles and paths of `M`.
* **`TwoMatching.toSol_spec`** (the fifth conjunct of `CoversSpec`): for `G` simple and connected
  and `M` valid, `price + h + 2 = n + 2 (c + h)` (with `c` cycles and `h` paths) and at most `2h`
  odd vertices (the ends of the paths).

## Components and Euler walks

* `CoverUnits.comps H`: the components of `H`, from the component labels of breadth-first search
  (`compLabel`); they partition the vertices (`perm_flatten_comps`), are closed under linkage,
  induce connected subgraphs (`isConnected_induce_comps`), and `sum_countP_comps` counts by
  components.
* `closed_chain_iff`, `closed_chain_rotate`: closed walks read cyclically.
* `eulerWalk_ones`: the Euler walk using every edge once has one step per edge and visits exactly
  the vertices.

## Extraction (Proposition 4.20)

`CoverUnits.extract (G, xs)`: for a square-free 2-matching given by the list of pairs `xs`, one
cycle per component without vertices of degree less than two (its Euler walk, `cycOf`) and one
path per other component (`pathOf`: close the component by the pair of its ends, walk around,
and drop the closing step). **`CoverUnits.extract_spec`**: if `G` is well formed, `xs` lists
distinct unordered pairs and they form a `Feas4` set, then `extract (G, xs)` is a valid
2-matching with `paths + |xs| = n`.
-/

@[expose] public section

namespace GraphicTSP

namespace CoverUnits

/-! ### Degrees in lists of pairs -/

/-- The number of pairs of `es` with an end at `v` (a loop at `v` counts once). -/
def ldeg (es : List (ℕ × ℕ)) (v : ℕ) : ℕ := es.countP fun q ↦ q.1 == v || q.2 == v

@[simp] theorem ldeg_nil (v : ℕ) : ldeg [] v = 0 := rfl

theorem ldeg_cons (q : ℕ × ℕ) (es : List (ℕ × ℕ)) (v : ℕ) :
    ldeg (q :: es) v = ldeg es v + if q.1 = v ∨ q.2 = v then 1 else 0 := by
  simp [ldeg, List.countP_cons]

theorem ldeg_append (es fs : List (ℕ × ℕ)) (v : ℕ) :
    ldeg (es ++ fs) v = ldeg es v + ldeg fs v :=
  List.countP_append

theorem ldeg_flatMap {α : Type*} (L : List α) (f : α → List (ℕ × ℕ)) (v : ℕ) :
    ldeg (L.flatMap f) v = (L.map fun a ↦ ldeg (f a) v).sum := by
  unfold ldeg
  rw [List.countP_flatMap]
  rfl

/-- Pairs without an end at `v` do not count. -/
theorem ldeg_eq_zero {es : List (ℕ × ℕ)} {v : ℕ} (h : ∀ q ∈ es, q.1 ≠ v ∧ q.2 ≠ v) :
    ldeg es v = 0 := by
  unfold ldeg
  rw [List.countP_eq_zero]
  intro q hq
  simp [(h q hq).1, (h q hq).2]

/-- **Degrees along a walk**: in a list without two equal consecutive entries, the steps at `v`,
plus one for each end of the list at `v`, are twice the number of visits of `v`. -/
theorem ldeg_zip_tail : ∀ {l : List ℕ}, l.IsChain (· ≠ ·) → ∀ v : ℕ,
    ldeg (l.zip l.tail) v + (if l.head? = some v then 1 else 0) +
      (if l.getLast? = some v then 1 else 0) = 2 * l.count v
  | [], _, v => by simp
  | [a], _, v => by
    by_cases h : a = v
    · subst h; simp
    · simp [h]
  | a :: b :: t, h, v => by
    rw [List.isChain_cons_cons] at h
    have ih := ldeg_zip_tail h.2 v
    have hzip : (a :: b :: t).zip (a :: b :: t).tail = (a, b) :: (b :: t).zip (b :: t).tail := rfl
    rw [hzip, ldeg_cons, List.getLast?_cons_cons, List.count_cons]
    simp only [List.head?_cons, Option.some.injEq, beq_iff_eq] at ih ⊢
    have hab := h.1
    by_cases ha : a = v <;> by_cases hb : b = v
    · exact absurd (ha.trans hb.symm) hab
    · simp only [ha, hb, true_or, ↓reduceIte] at ih ⊢
      rw [List.count_cons] at ih ⊢
      simp only [hb, beq_iff_eq, ↓reduceIte] at ih ⊢
      omega
    · simp only [ha, hb, or_true, ↓reduceIte] at ih ⊢
      rw [List.count_cons] at ih ⊢
      simp only [beq_iff_eq, ↓reduceIte] at ih ⊢
      omega
    · simp only [ha, hb, or_self, ↓reduceIte] at ih ⊢
      rw [List.count_cons] at ih ⊢
      simp only [beq_iff_eq, hb, ↓reduceIte] at ih ⊢
      omega

/-! ### Lists read cyclically -/

/-- `zip (l ++ r) l' = zip l l'` when `l'` is not longer than `l`. -/
theorem zip_append_of_length_le : ∀ {l r l' : List ℕ}, l'.length ≤ l.length →
    (l ++ r).zip l' = l.zip l'
  | _, _, [], _ => by simp
  | [], _, _ :: _, h => by simp at h
  | a :: l, r, b :: l', h => by
    simp only [List.cons_append, List.zip_cons_cons, List.cons.injEq, true_and]
    exact zip_append_of_length_le (by simpa using h)

/-- The cyclic steps of a nonempty list are the steps of the list closed by its first entry. -/
theorem zip_rotate_eq {c : List ℕ} (hc : c ≠ []) :
    c.zip (c.rotate 1) = (c ++ c.take 1).zip (c ++ c.take 1).tail := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hc
  simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.tail_cons]
  rw [show (a :: t).rotate 1 = t ++ [a] by simp]
  rw [← List.cons_append, zip_append_of_length_le (by simp)]

/-- A list without repetition has no two equal consecutive entries. -/
theorem isChain_ne_of_nodup {l : List ℕ} (h : l.Nodup) : l.IsChain (· ≠ ·) :=
  (List.nodup_iff_pairwise_ne.1 h).isChain

/-- A list without repetition, of length at least two, closed by its first entry, has no two equal
consecutive entries. -/
theorem isChain_ne_closed {c : List ℕ} (h : c.Nodup) (h2 : 2 ≤ c.length) :
    (c ++ c.take 1).IsChain (· ≠ ·) := by
  obtain ⟨a, b, t, rfl⟩ : ∃ a b t, c = a :: b :: t := by
    match c, h2 with
    | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
  have e : (a :: b :: t) ++ (a :: b :: t).take 1 = (a :: b :: t) ++ [a] := rfl
  rw [e, List.isChain_append]
  refine ⟨isChain_ne_of_nodup h, by simp, fun x hx y hy ↦ ?_⟩
  rw [Option.mem_def, List.getLast?_cons_cons] at hx
  rw [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
  subst hy
  rintro rfl
  exact (List.nodup_cons.1 h).1 (List.mem_of_getLast? hx)

/-- The degree of a vertex in the cyclic steps of a list without repetition. -/
theorem ldeg_zip_rotate {c : List ℕ} (h : c.Nodup) (h2 : 2 ≤ c.length) (v : ℕ) :
    ldeg (c.zip (c.rotate 1)) v = 2 * c.count v := by
  have hne : c ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hid := ldeg_zip_tail (isChain_ne_closed h h2) v
  rw [← zip_rotate_eq hne] at hid
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  have e : (a :: t) ++ (a :: t).take 1 = (a :: t) ++ [a] := rfl
  rw [e, List.getLast?_concat, List.count_append, List.count_singleton] at hid
  simp only [List.cons_append, List.head?_cons, Option.some.injEq, beq_iff_eq] at hid
  split_ifs at hid <;> omega

/-- Consecutive entries of a chain. -/
theorem rel_of_mem_zip_tail {R : ℕ → ℕ → Prop} {l : List ℕ} (h : l.IsChain R) {p : ℕ × ℕ}
    (hp : p ∈ l.zip l.tail) : R p.1 p.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  simp only [List.length_zip, List.length_tail] at hi
  simp only [List.getElem_zip, List.getElem_tail]
  exact h.getElem i (by omega)

/-- Cyclically consecutive entries of a closed chain. -/
theorem rel_of_mem_zip_rotate {R : ℕ → ℕ → Prop} {l : List ℕ} (h : (l ++ l.take 1).IsChain R)
    {p : ℕ × ℕ} (hp : p ∈ l.zip (l.rotate 1)) : R p.1 p.2 := by
  have hne : l ≠ [] := by rintro rfl; simp at hp
  rw [zip_rotate_eq hne] at hp
  exact rel_of_mem_zip_tail h hp

/-- Consecutive entries form a step. -/
theorem mem_zip_tail_of_lt {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length) :
    (l[i], l[i + 1]) ∈ l.zip l.tail := by
  have hlt : i < (l.zip l.tail).length := by simp; omega
  have := List.getElem_mem hlt
  simpa [List.getElem_zip, List.getElem_tail] using this

/-- Consecutive entries form a cyclic step. -/
theorem mem_zip_rotate_of_lt {l : List ℕ} {i : ℕ} (hi : i + 1 < l.length) :
    (l[i], l[i + 1]) ∈ l.zip (l.rotate 1) := by
  have hlt : i < (l.zip (l.rotate 1)).length := by simp; omega
  have := List.getElem_mem hlt
  simp only [List.getElem_zip, List.getElem_rotate, Nat.mod_eq_of_lt hi] at this
  exact this

/-- The ends of the steps of a list are entries of the list. -/
theorem mem_of_mem_zip_tail {l : List ℕ} {p : ℕ × ℕ} (hp : p ∈ l.zip l.tail) :
    p.1 ∈ l ∧ p.2 ∈ l :=
  ⟨(List.of_mem_zip hp).1, List.mem_of_mem_tail (List.of_mem_zip hp).2⟩

/-- The ends of the cyclic steps of a list are entries of the list. -/
theorem mem_of_mem_zip_rotate {l : List ℕ} {p : ℕ × ℕ} (hp : p ∈ l.zip (l.rotate 1)) :
    p.1 ∈ l ∧ p.2 ∈ l :=
  ⟨(List.of_mem_zip hp).1, List.mem_rotate.1 (List.of_mem_zip hp).2⟩

/-- The steps of a list without repetition are distinct unordered pairs. -/
theorem nodup_sym_zip_tail {l : List ℕ} (h : l.Nodup) :
    ((l.zip l.tail).map fun p ↦ s(p.1, p.2)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.length_map, List.length_zip, List.length_tail] at hi hj
  simp only [List.getElem_map, List.getElem_zip, List.getElem_tail, Sym2.eq_iff] at heq
  rcases heq with ⟨h1, -⟩ | ⟨h1, -⟩
  · have := (h.getElem_inj_iff).1 h1
    omega
  · have := (h.getElem_inj_iff).1 h1
    omega

/-- The cyclic steps of a list without repetition, of length at least three, are distinct
unordered pairs. -/
theorem nodup_sym_zip_rotate {l : List ℕ} (h : l.Nodup) (h3 : 3 ≤ l.length) :
    ((l.zip (l.rotate 1)).map fun p ↦ s(p.1, p.2)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.length_map, List.length_zip, List.length_rotate, Nat.min_self] at hi hj
  simp only [List.getElem_map, List.getElem_zip, List.getElem_rotate, Sym2.eq_iff] at heq
  have hmod : ∀ k, k < l.length → (k + 1) % l.length = if k + 1 = l.length then 0 else k + 1 := by
    intro k hk
    split_ifs with hk'
    · rw [hk', Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rcases heq with ⟨h1, -⟩ | ⟨h1, h2⟩
  · have := (h.getElem_inj_iff).1 h1
    omega
  · have e1 := (h.getElem_inj_iff).1 h1
    have e2 := (h.getElem_inj_iff).1 h2
    rw [hmod j hj] at e1
    rw [hmod i hi] at e2
    split_ifs at e1 e2 <;> omega

end CoverUnits

/-! ### The solution of a 2-matching -/

namespace TwoMatching

open CoverUnits MGraph

variable {G : MGraph} {M : TwoMatching}

/-- The consecutive pairs of `M` as unordered pairs. -/
def symPairs (M : TwoMatching) : List (Sym2 ℕ) := M.pairs.map fun p ↦ s(p.1, p.2)

theorem mem_pairs {p : ℕ × ℕ} :
    p ∈ M.pairs ↔ (∃ c ∈ M.cycles, p ∈ c.zip (c.rotate 1)) ∨ ∃ q ∈ M.paths, p ∈ q.zip q.tail := by
  simp [pairs, List.mem_flatMap]

section Valid

variable (hnd : G.verts.Nodup) (hM : M.Valid G)
include hnd hM

theorem Valid.nodup_flatten : (M.cycles ++ M.paths).flatten.Nodup :=
  hM.1.nodup_iff.2 hnd

theorem Valid.pairwise_disjoint : (M.cycles ++ M.paths).Pairwise List.Disjoint :=
  (List.nodup_flatten.1 (Valid.nodup_flatten hnd hM)).2

theorem Valid.nodup_of_mem {q : List ℕ} (hq : q ∈ M.cycles ++ M.paths) : q.Nodup :=
  (List.nodup_flatten.1 (Valid.nodup_flatten hnd hM)).1 q hq

/-- Vertices of the same entry of the pieces in two positions: the positions are equal. -/
theorem Valid.eq_of_mem_getElem {i j : ℕ} (hi : i < (M.cycles ++ M.paths).length)
    (hj : j < (M.cycles ++ M.paths).length) {x : ℕ} (hxi : x ∈ (M.cycles ++ M.paths)[i])
    (hxj : x ∈ (M.cycles ++ M.paths)[j]) : i = j := by
  have hpw := List.pairwise_iff_getElem.1 (Valid.pairwise_disjoint hnd hM)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hpw i j hi hj h hxi hxj
  · exact hpw j i hj hi h hxj hxi

end Valid

/-- The pieces of a valid 2-matching are nonempty. -/
theorem Valid.ne_nil_of_mem (hM : M.Valid G) {q : List ℕ} (hq : q ∈ M.cycles ++ M.paths) :
    q ≠ [] := by
  rcases List.mem_append.1 hq with hq | hq
  · exact List.ne_nil_of_length_pos (by have := (hM.2.1 q hq).1; omega)
  · exact (hM.2.2 q hq).1

/-- The entries of the pieces are vertices. -/
theorem Valid.mem_verts (hM : M.Valid G) {q : List ℕ} (hq : q ∈ M.cycles ++ M.paths) {x : ℕ}
    (hx : x ∈ q) : x ∈ G.verts :=
  hM.1.subset (List.mem_flatten.2 ⟨q, hq, hx⟩)

/-- Every vertex is in some piece. -/
theorem Valid.exists_mem (hM : M.Valid G) {x : ℕ} (hx : x ∈ G.verts) :
    ∃ q ∈ M.cycles ++ M.paths, x ∈ q :=
  List.mem_flatten.1 (hM.1.symm.subset hx)

/-- The consecutive pairs are adjacent. -/
theorem Valid.adj_of_mem_pairs (hM : M.Valid G) {p : ℕ × ℕ} (hp : p ∈ M.pairs) :
    G.Adj p.1 p.2 := by
  rcases mem_pairs.1 hp with ⟨c, hc, hpc⟩ | ⟨q, hq, hpq⟩
  · exact rel_of_mem_zip_rotate (hM.2.1 c hc).2 hpc
  · exact rel_of_mem_zip_tail (hM.2.2 q hq).2 hpq

/-- Both ends of a consecutive pair lie in one piece. -/
theorem exists_piece_of_mem_pairs {p : ℕ × ℕ} (hp : p ∈ M.pairs) :
    ∃ q ∈ M.cycles ++ M.paths, p.1 ∈ q ∧ p.2 ∈ q := by
  rcases mem_pairs.1 hp with ⟨c, hc, hpc⟩ | ⟨q, hq, hpq⟩
  · exact ⟨c, List.mem_append_left _ hc, mem_of_mem_zip_rotate hpc⟩
  · exact ⟨q, List.mem_append_right _ hq, mem_of_mem_zip_tail hpq⟩

/-- **The consecutive pairs of a valid 2-matching are distinct unordered pairs.** -/
theorem Valid.nodup_symPairs (hnd : G.verts.Nodup) (hM : M.Valid G) : M.symPairs.Nodup := by
  have hdis := Valid.pairwise_disjoint hnd hM
  have hnodup := fun q hq ↦ Valid.nodup_of_mem hnd hM (q := q) hq
  -- unordered pairs of a piece have their members in the piece
  have hsub : ∀ (f : List ℕ → List (ℕ × ℕ)), (∀ q p, p ∈ f q → p.1 ∈ q ∧ p.2 ∈ q) →
      ∀ q q', q.Disjoint q' → ((f q).map fun p ↦ s(p.1, p.2)).Disjoint
        ((f q').map fun p ↦ s(p.1, p.2)) := by
    intro f hf q q' hqq' z hz hz'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    obtain ⟨p', hp', hpp'⟩ := List.mem_map.1 hz'
    have h1 := (hf q p hp).1
    have : p.1 ∈ s(p'.1, p'.2) := by rw [hpp']; exact Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.1 this with h | h
    · exact hqq' h1 (h ▸ (hf q' p' hp').1)
    · exact hqq' h1 (h ▸ (hf q' p' hp').2)
  have hfc : ∀ (q : List ℕ) (p : ℕ × ℕ), p ∈ q.zip (q.rotate 1) → p.1 ∈ q ∧ p.2 ∈ q :=
    fun _ _ ↦ mem_of_mem_zip_rotate
  have hfp : ∀ (q : List ℕ) (p : ℕ × ℕ), p ∈ q.zip q.tail → p.1 ∈ q ∧ p.2 ∈ q :=
    fun _ _ ↦ mem_of_mem_zip_tail
  rw [List.pairwise_append] at hdis
  unfold symPairs pairs
  rw [List.map_append, List.map_flatMap, List.map_flatMap, List.nodup_append]
  refine ⟨List.nodup_flatMap.2 ⟨fun c hc ↦ ?_, hdis.1.imp fun h ↦ hsub _ hfc _ _ h⟩,
    List.nodup_flatMap.2 ⟨fun q hq ↦ ?_, hdis.2.1.imp fun h ↦ hsub _ hfp _ _ h⟩, ?_⟩
  · exact nodup_sym_zip_rotate (hnodup c (List.mem_append_left _ hc))
      (by have := (hM.2.1 c hc).1; omega)
  · exact nodup_sym_zip_tail (hnodup q (List.mem_append_right _ hq))
  · intro z hz z' hz' hzz'
    subst hzz'
    obtain ⟨c, hc, hzc⟩ := List.mem_flatMap.1 hz
    obtain ⟨q, hq, hzq⟩ := List.mem_flatMap.1 hz'
    exact hsub _ (fun q p hp ↦ hfc q p hp) c q (hdis.2.2 c hc q hq) hzc
      (by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hzq
        obtain ⟨p', hp', hpp'⟩ := List.mem_map.1 hzc
        have h1 := (hfp q p hp).1
        have : p.1 ∈ s(p'.1, p'.2) := by rw [hpp']; exact Sym2.mem_mk_left _ _
        exfalso
        rcases Sym2.mem_iff.1 this with h | h
        · exact hdis.2.2 c hc q hq (h ▸ (hfc c p' hp').1) h1
        · exact hdis.2.2 c hc q hq (h ▸ (hfc c p' hp').2) h1)

/-! ### The multiplicities -/

/-- The unordered pair of the ends of an edge. -/
abbrev symE (G : MGraph) (e : G.Edge) : Sym2 ℕ := s((G.ends e).1, (G.ends e).2)

/-- An ordered pair equals `E` or its swap iff the unordered pairs agree. -/
theorem beq_or_swap (E p : ℕ × ℕ) :
    (p == E || p == E.swap) = (s(p.1, p.2) == s(E.1, E.2)) := by
  obtain ⟨a, b⟩ := E
  obtain ⟨x, y⟩ := p
  apply Bool.eq_iff_iff.2
  simp only [Bool.or_eq_true, beq_iff_eq, Prod.swap_prod_mk, Prod.mk.injEq, Sym2.eq_iff]

/-- `toSol` counts the consecutive pairs on each edge. -/
theorem mult_toSol (e : G.Edge) : G.mult (M.toSol G) e = M.symPairs.count (symE G e) := by
  simp only [MGraph.mult, toSol]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rw [symPairs, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  exact congrArg List.length (List.filter_congr fun p _ ↦ beq_or_swap _ p)

/-- On a valid 2-matching, `toSol` uses each edge of `M` once and no other edge. -/
theorem mult_toSol_eq (hnd : G.verts.Nodup) (hM : M.Valid G) (e : G.Edge) :
    G.mult (M.toSol G) e = if symE G e ∈ M.symPairs then 1 else 0 := by
  rw [mult_toSol, (Valid.nodup_symPairs hnd hM).count]

/-- The ends of distinct edges of a simple graph are distinct unordered pairs. -/
theorem symE_injective (hS : G.IsSimple) : Function.Injective (symE G) := by
  intro e e' h
  have hnd := hS.2
  have h' : (G.edges.map fun p ↦ s(p.1, p.2))[e.val]'(by simp) =
      (G.edges.map fun p ↦ s(p.1, p.2))[e'.val]'(by simp) := by
    simpa [symE, MGraph.ends] using h
  exact Fin.ext ((hnd.getElem_inj_iff).1 h')

/-- Every consecutive pair of a valid 2-matching is an edge. -/
theorem exists_symE_eq (hM : M.Valid G) {z : Sym2 ℕ} (hz : z ∈ M.symPairs) :
    ∃ e : G.Edge, symE G e = z := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
  obtain ⟨e, he⟩ := hM.adj_of_mem_pairs hp
  refine ⟨e, ?_⟩
  rcases he with he | he <;> simp [symE, he, Sym2.eq_swap]

/-- Counting the edges used by a valid 2-matching through its unordered pairs. -/
theorem sum_ite_symPairs (hS : G.IsSimple) (hM : M.Valid G) (Q : Sym2 ℕ → Prop)
    [DecidablePred Q] :
    ∑ e : G.Edge, (if Q (symE G e) ∧ symE G e ∈ M.symPairs then 1 else 0) =
      (M.symPairs.filter fun z ↦ decide (Q z)).length := by
  classical
  have hnd := Valid.nodup_symPairs hS.1.1 hM
  rw [← Finset.sum_image (f := fun z ↦ if Q z ∧ z ∈ M.symPairs then 1 else 0)
    (fun x _ y _ h ↦ symE_injective hS h)]
  rw [Finset.sum_boole, Nat.cast_id]
  rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e, rfl⟩, hQ, hz⟩
    exact ⟨hz, hQ⟩
  · rintro ⟨hz, hQ⟩
    exact ⟨exists_symE_eq hM hz, hQ, hz⟩

/-- Nonempty lists have one more entry than steps. -/
theorem sum_length_sub_one : ∀ L : List (List ℕ), (∀ q ∈ L, q ≠ []) →
    (L.map fun q ↦ q.length - 1).sum + L.length = (L.map List.length).sum
  | [], _ => rfl
  | q :: L, h => by
    have ih := sum_length_sub_one L fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')
    have hq := List.length_pos_iff.2 (h q List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The number of consecutive pairs: `|pairs| + h = n`. -/
theorem length_pairs_add (hM : M.Valid G) : M.pairs.length + M.paths.length = G.card := by
  have hlen := hM.1.length_eq
  rw [List.length_flatten, List.map_append, List.sum_append] at hlen
  unfold pairs MGraph.card
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  have hc : (M.cycles.map fun c ↦ (c.zip (c.rotate 1)).length) = M.cycles.map List.length := by
    refine List.map_congr_left fun c _ ↦ ?_
    simp
  have hp : (M.paths.map fun q ↦ (q.zip q.tail).length) = M.paths.map fun q ↦ q.length - 1 := by
    refine List.map_congr_left fun q _ ↦ ?_
    simp
  rw [hc, hp]
  have hsum := sum_length_sub_one M.paths fun q hq ↦ (hM.2.2 q hq).1
  omega

/-- The size of `toSol` is the number of consecutive pairs. -/
theorem size_toSol (hS : G.IsSimple) (hM : M.Valid G) :
    G.size (G.mult (M.toSol G)) = M.pairs.length := by
  unfold MGraph.size
  simp_rw [mult_toSol_eq hS.1.1 hM]
  have := sum_ite_symPairs hS hM (fun _ ↦ True)
  simp only [true_and, decide_true, List.filter_true] at this
  rw [this, symPairs, List.length_map]

/-- The degree of `v` in `toSol` is the number of consecutive pairs at `v`. -/
theorem degOf_toSol (hS : G.IsSimple) (hM : M.Valid G) (v : ℕ) :
    G.degOf (G.mult (M.toSol G)) v = ldeg M.pairs v := by
  unfold MGraph.degOf
  have hinc : ∀ e : G.Edge, G.Incident e v ↔ v ∈ symE G e := fun e ↦ by
    rw [incident_iff, Sym2.mem_iff]
    tauto
  have : ∀ e : G.Edge, (if G.Incident e v then G.mult (M.toSol G) e else 0) =
      if v ∈ symE G e ∧ symE G e ∈ M.symPairs then 1 else 0 := fun e ↦ by
    rw [mult_toSol_eq hS.1.1 hM]
    by_cases h1 : G.Incident e v <;> by_cases h2 : symE G e ∈ M.symPairs <;>
      simp_all
  simp_rw [this]
  rw [sum_ite_symPairs hS hM (fun z ↦ v ∈ z), ← List.countP_eq_length_filter, symPairs,
    List.countP_map]
  unfold ldeg
  congr 1
  funext p
  apply Bool.eq_iff_iff.2
  simp only [Function.comp_apply, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Sym2.mem_iff]
  exact or_congr eq_comm eq_comm

/-- The degree of `v` in the consecutive pairs, piece by piece. -/
theorem ldeg_pairs (v : ℕ) :
    ldeg M.pairs v = (M.cycles.map fun c ↦ ldeg (c.zip (c.rotate 1)) v).sum +
      (M.paths.map fun q ↦ ldeg (q.zip q.tail) v).sum := by
  unfold pairs
  rw [ldeg_append, ldeg_flatMap, ldeg_flatMap]

/-- **Odd vertices**: a vertex of odd degree in `toSol` is an end of a path. -/
theorem mem_ends_of_odd (hS : G.IsSimple) (hM : M.Valid G) {v : ℕ}
    (hv : G.degOf (G.mult (M.toSol G)) v % 2 = 1) :
    v ∈ M.paths.flatMap fun q ↦ [q.headD 0, q.getLastD 0] := by
  have hnd := hS.1.1
  rw [degOf_toSol hS hM, ldeg_pairs] at hv
  -- the cycles contribute even numbers
  have hc : (M.cycles.map fun c ↦ ldeg (c.zip (c.rotate 1)) v) =
      M.cycles.map fun c ↦ 2 * c.count v := by
    refine List.map_congr_left fun c hc ↦ ?_
    exact ldeg_zip_rotate (Valid.nodup_of_mem hnd hM (List.mem_append_left _ hc))
      (by have := (hM.2.1 c hc).1; omega) v
  by_contra hnot
  have hp : (M.paths.map fun q ↦ ldeg (q.zip q.tail) v) =
      M.paths.map fun q ↦ 2 * q.count v := by
    refine List.map_congr_left fun q hq ↦ ?_
    have hid := ldeg_zip_tail (isChain_ne_of_nodup
      (Valid.nodup_of_mem hnd hM (List.mem_append_right _ hq))) v
    have h1 : q.head? ≠ some v := by
      intro h
      apply hnot
      refine List.mem_flatMap.2 ⟨q, hq, ?_⟩
      have : q.headD 0 = v := by rw [List.headD_eq_head?_getD, h]; rfl
      rw [← this]
      simp
    have h2 : q.getLast? ≠ some v := by
      intro h
      apply hnot
      refine List.mem_flatMap.2 ⟨q, hq, ?_⟩
      have : q.getLastD 0 = v := by rw [List.getLastD_eq_getLast?, h]; rfl
      rw [← this]
      simp
    simp only [h1, h2, ↓reduceIte, add_zero] at hid
    exact hid
  rw [hc, hp, List.sum_map_mul_left, List.sum_map_mul_left] at hv
  omega

/-! ### Components -/

/-- The members of a chain of steps satisfying `P` are linked to its first entry. -/
theorem linked_head_of_chain {P : G.Edge → Prop} : ∀ {a : ℕ} {q : List ℕ},
    (a :: q).IsChain (G.AdjBy P) → ∀ x ∈ a :: q, G.Linked P a x
  | a, [], _, x, hx => by rw [List.mem_singleton.1 hx]; exact Linked.refl _ _
  | a, b :: t, h, x, hx => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Linked.refl _ _
    · exact h.1.linked.trans (linked_head_of_chain h.2 x hx)

/-- Two members of a chain of steps satisfying `P` are linked. -/
theorem linked_of_mem_chain {P : G.Edge → Prop} {q : List ℕ} (h : q.IsChain (G.AdjBy P))
    {x y : ℕ} (hx : x ∈ q) (hy : y ∈ q) : G.Linked P x y := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hx)
  exact (linked_head_of_chain h x hx).symm.trans (linked_head_of_chain h y hy)

/-- The ends of an edge whose unordered pair is a consecutive pair of `M`. -/
theorem exists_pair_of_mem_symPairs {e : G.Edge} (he : symE G e ∈ M.symPairs) :
    ∃ p ∈ M.pairs, (p.1 = (G.ends e).1 ∧ p.2 = (G.ends e).2) ∨
      (p.1 = (G.ends e).2 ∧ p.2 = (G.ends e).1) := by
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 he
  exact ⟨p, hp, Sym2.eq_iff.1 hpe⟩

/-- A consecutive pair of a valid 2-matching is joined by an edge used by `toSol`. -/
theorem adjBy_of_mem_pairs (hnd : G.verts.Nodup) (hM : M.Valid G) {p : ℕ × ℕ}
    (hp : p ∈ M.pairs) : G.AdjBy (fun e ↦ 0 < G.mult (M.toSol G) e) p.1 p.2 := by
  obtain ⟨e, he⟩ := hM.adj_of_mem_pairs hp
  refine ⟨e, ?_, he⟩
  change 0 < G.mult (M.toSol G) e
  rw [mult_toSol_eq hnd hM]
  have : symE G e = s(p.1, p.2) := by
    rcases he with he | he <;> simp [symE, he, Sym2.eq_swap]
  have hmem : s(p.1, p.2) ∈ M.symPairs := List.mem_map_of_mem hp
  simp [this, hmem]

/-- The pieces of a valid 2-matching are chains of edges used by `toSol`. -/
theorem isChain_of_mem (hnd : G.verts.Nodup) (hM : M.Valid G) {q : List ℕ}
    (hq : q ∈ M.cycles ++ M.paths) : q.IsChain (G.AdjBy fun e ↦ 0 < G.mult (M.toSol G) e) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hp : (q[i], q[i + 1]) ∈ M.pairs := by
    rw [mem_pairs]
    rcases List.mem_append.1 hq with hq | hq
    · exact Or.inl ⟨q, hq, mem_zip_rotate_of_lt hi⟩
    · exact Or.inr ⟨q, hq, mem_zip_tail_of_lt hi⟩
  exact adjBy_of_mem_pairs hnd hM hp

/-- The index of the piece (cycle or path) of `M` containing `v`. -/
def pidx (M : TwoMatching) (v : ℕ) : ℕ := (M.cycles ++ M.paths).findIdx fun q ↦ v ∈ q

/-- The piece of a vertex is found at its index. -/
theorem pidx_eq (hnd : G.verts.Nodup) (hM : M.Valid G) {j : ℕ}
    (hj : j < (M.cycles ++ M.paths).length) {x : ℕ} (hx : x ∈ (M.cycles ++ M.paths)[j]) :
    M.pidx x = j := by
  have h1 : M.pidx x < (M.cycles ++ M.paths).length :=
    List.findIdx_lt_length_of_exists ⟨_, List.getElem_mem hj, by simpa using hx⟩
  have h2 : x ∈ (M.cycles ++ M.paths)[M.pidx x] := by
    exact of_decide_eq_true (List.findIdx_getElem (w := h1))
  exact Valid.eq_of_mem_getElem hnd hM h1 hj h2 hx

/-- Every vertex lies in the piece at its index. -/
theorem pidx_spec (hM : M.Valid G) {x : ℕ} (hx : x ∈ G.verts) :
    ∃ h : M.pidx x < (M.cycles ++ M.paths).length, x ∈ (M.cycles ++ M.paths)[M.pidx x] := by
  obtain ⟨q, hq, hxq⟩ := hM.exists_mem hx
  have h1 : M.pidx x < (M.cycles ++ M.paths).length :=
    List.findIdx_lt_length_of_exists ⟨q, hq, by simpa using hxq⟩
  refine ⟨h1, ?_⟩
  exact of_decide_eq_true (List.findIdx_getElem (w := h1))

/-- Two vertices of one piece have the same index. -/
theorem pidx_eq_pidx (hnd : G.verts.Nodup) (hM : M.Valid G) {q : List ℕ}
    (hq : q ∈ M.cycles ++ M.paths) {x y : ℕ} (hx : x ∈ q) (hy : y ∈ q) : M.pidx x = M.pidx y := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hq
  rw [pidx_eq hnd hM hj hx, pidx_eq hnd hM hj hy]

/-- **Components**: two vertices are linked by the edges of `toSol` iff they lie in the same
piece of `M`. -/
theorem linked_toSol_iff (hnd : G.verts.Nodup) (hM : M.Valid G) {u v : ℕ} (hu : u ∈ G.verts)
    (hv : v ∈ G.verts) :
    G.Linked (fun e ↦ 0 < G.mult (M.toSol G) e) u v ↔ M.pidx u = M.pidx v := by
  constructor
  · intro h
    have := h.iff_of_forall (P := fun x ↦ M.pidx x = M.pidx u) fun e he ↦ by
      rw [mult_toSol_eq hnd hM] at he
      have he' : symE G e ∈ M.symPairs := by
        by_contra hn
        simp [hn] at he
      obtain ⟨p, hp, hpe⟩ := exists_pair_of_mem_symPairs he'
      obtain ⟨q, hq, h1, h2⟩ := exists_piece_of_mem_pairs hp
      have := pidx_eq_pidx hnd hM hq h1 h2
      rcases hpe with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2, this]
      · rw [← e1, ← e2, this]
    exact (this.1 rfl).symm
  · intro h
    obtain ⟨hlu, hxu⟩ := pidx_spec hM hu
    obtain ⟨hlv, hxv⟩ := pidx_spec hM hv
    have hxv' : v ∈ (M.cycles ++ M.paths)[M.pidx u] := by simpa [h] using hxv
    exact linked_of_mem_chain (isChain_of_mem hnd hM (List.getElem_mem hlu)) hxu hxv'

/-- **The components of `toSol` are the cycles and paths of `M`.** -/
theorem numComponents_toSol (hnd : G.verts.Nodup) (hM : M.Valid G) :
    G.numComponents (fun e ↦ 0 < G.mult (M.toSol G) e) = M.cycles.length + M.paths.length := by
  classical
  unfold numComponents
  rw [card_image_eq_of_iff (g := M.pidx) fun x hx y hy ↦ by
    rw [filter_linked_eq_iff (List.mem_toFinset.1 hy)]
    exact linked_toSol_iff hnd hM (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hy)]
  have : G.verts.toFinset.image M.pidx = Finset.range (M.cycles ++ M.paths).length := by
    ext j
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (pidx_spec hM hx).1
    · intro hj
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _
        (Valid.ne_nil_of_mem hM (List.getElem_mem hj))
      exact ⟨x, hM.mem_verts (List.getElem_mem hj) hx, pidx_eq hnd hM hj hx⟩
  rw [this, Finset.card_range, List.length_append]

/-! ### The price -/

/-- **The price and the odd vertices of a 2-matching** (Lemma 4.22, the fifth conjunct of
`CoversSpec`): `price + h + 2 = n + 2 (c + h)`, and at most `2h` odd vertices. -/
theorem toSol_spec (hG : G.IsSimpleConn) (hM : M.Valid G) :
    G.price (G.mult (M.toSol G)) + M.paths.length + 2 =
        G.card + 2 * (M.cycles.length + M.paths.length) ∧
      G.oddCount (G.mult (M.toSol G)) ≤ 2 * M.paths.length := by
  have hS := hG.1
  have hnd := hS.1.1
  refine ⟨?_, ?_⟩
  · rw [price_def, size_toSol hS hM, numComponents_toSol hnd hM]
    have hl := length_pairs_add hM
    have hpos : 0 < M.cycles.length + M.paths.length := by
      have hc := hG.2.2
      obtain ⟨x, hx⟩ : ∃ x, x ∈ G.verts := List.exists_mem_of_ne_nil _
        (List.ne_nil_of_length_pos (by unfold MGraph.card at hc; omega))
      obtain ⟨q, hq, -⟩ := hM.exists_mem hx
      have := List.length_pos_of_mem hq
      rw [List.length_append] at this
      exact this
    omega
  · have hsub : G.oddSet (G.mult (M.toSol G)) ⊆
        M.paths.flatMap fun q ↦ [q.headD 0, q.getLastD 0] := fun v hv ↦
      mem_ends_of_odd hS hM (mem_oddSet.1 hv).2
    have := ((nodup_oddSet hnd _).subperm hsub).length_le
    unfold oddCount
    simp only [List.length_flatMap, List.length_cons, List.length_nil, zero_add,
      Nat.reduceAdd, List.map_const', List.sum_replicate, smul_eq_mul] at this
    omega

end TwoMatching

namespace CoverUnits

open MGraph

/-! ### Closed chains -/

/-- A list closed by its first entry is a chain iff every entry is related to the next one,
cyclically. -/
theorem closed_chain_iff {R : ℕ → ℕ → Prop} {l : List ℕ} :
    (l ++ l.take 1).IsChain R ↔ ∀ i (hi : i < l.length),
      R l[i] (l[(i + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))) := by
  rcases l with _ | ⟨a, t⟩
  · simp
  have e : (a :: t) ++ (a :: t).take 1 = (a :: t) ++ [a] := rfl
  rw [e, List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have h' := h i (by simp at hi ⊢; omega)
    rw [List.getElem_append_left hi] at h'
    by_cases hlt : i + 1 < (a :: t).length
    · rw [List.getElem_append_left hlt] at h'
      simpa only [Nat.mod_eq_of_lt hlt] using h'
    · have hi1 : i + 1 = (a :: t).length := by omega
      rw [List.getElem_append_right (by omega)] at h'
      simpa only [hi1, Nat.mod_self, List.getElem_cons_zero, List.length_cons,
        Nat.sub_self, List.getElem_singleton] using h'
  · intro h i hi
    have hi' : i < (a :: t).length := by simp at hi ⊢; omega
    have h' := h i hi'
    rw [List.getElem_append_left hi']
    by_cases hlt : i + 1 < (a :: t).length
    · rw [List.getElem_append_left hlt]
      simpa only [Nat.mod_eq_of_lt hlt] using h'
    · have hi1 : i + 1 = (a :: t).length := by omega
      rw [List.getElem_append_right (by omega)]
      simpa only [hi1, Nat.mod_self, List.getElem_cons_zero, List.length_cons,
        Nat.sub_self, List.getElem_singleton] using h'

/-- Rotations of closed chains are closed chains. -/
theorem closed_chain_rotate {R : ℕ → ℕ → Prop} {l : List ℕ} (h : (l ++ l.take 1).IsChain R)
    (r : ℕ) : (l.rotate r ++ (l.rotate r).take 1).IsChain R := by
  rw [closed_chain_iff] at h ⊢
  intro i hi
  have hk : 0 < l.length := by simp at hi; omega
  have hi' : i < l.length := by simpa using hi
  have h' := h ((i + r) % l.length) (Nat.mod_lt _ hk)
  have e : ((i + 1) % (l.rotate r).length + r) % l.length =
      ((i + r) % l.length + 1) % l.length := by
    rw [List.length_rotate, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  simp only [List.getElem_rotate, e]
  exact h'

/-- A closed chain is a chain. -/
theorem IsChain.of_closed {R : ℕ → ℕ → Prop} {l : List ℕ} (h : (l ++ l.take 1).IsChain R) :
    l.IsChain R :=
  (List.isChain_append.1 h).1

/-- The entries of a closed chain of adjacencies of a well-formed graph are vertices. -/
theorem mem_verts_of_closed_chain {K : MGraph} (hK : K.WF) {l : List ℕ}
    (h : (l ++ l.take 1).IsChain K.Adj) {x : ℕ} (hx : x ∈ l) : x ∈ K.verts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨e, he⟩ := closed_chain_iff.1 h i hi
  refine hK.mem_of_incident (e := e) ?_
  rcases he with he | he <;> simp [Incident, he]

/-! ### Counting -/

theorem sum_map_ite_one {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun a ↦ if P a then 1 else 0).sum = l.countP fun a ↦ decide (P a) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
    by_cases h : P a <;> simp [h, Nat.add_comm]

/-- **Handshake** for lists of pairs: on a list of vertices without repetition containing both
(distinct) ends of every pair, the degrees add up to twice the number of pairs. -/
theorem sum_ldeg {V : List ℕ} (hV : V.Nodup) : ∀ {es : List (ℕ × ℕ)},
    (∀ p ∈ es, p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2) → (V.map (ldeg es)).sum = 2 * es.length
  | [], _ => by
    have : ldeg [] = fun _ ↦ 0 := rfl
    simp [this]
  | q :: es, h => by
    have ih := sum_ldeg hV (es := es) fun p hp ↦ h p (List.mem_cons_of_mem _ hp)
    obtain ⟨h1, h2, h3⟩ := h q List.mem_cons_self
    have hq : (V.map fun v ↦ if q.1 = v ∨ q.2 = v then 1 else 0).sum = 2 := by
      rw [sum_map_ite_one, List.countP_eq_length_filter]
      have hp : (V.filter fun v ↦ decide (q.1 = v ∨ q.2 = v)).Perm [q.1, q.2] := by
        rw [List.perm_ext_iff_of_nodup (hV.filter _) (by simp [h3])]
        intro v
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨-, h | h⟩
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        · rintro (rfl | rfl)
          · exact ⟨h1, Or.inl rfl⟩
          · exact ⟨h2, Or.inr rfl⟩
      rw [hp.length_eq]
      rfl
    have hsplit : (V.map (ldeg (q :: es))).sum = (V.map (ldeg es)).sum +
        (V.map fun v ↦ if q.1 = v ∨ q.2 = v then 1 else 0).sum := by
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun v _ ↦ ldeg_cons q es v)
    rw [hsplit, ih, hq, List.length_cons]
    ring

/-- The number of pairs at `v` counts the unordered pairs containing `v`. -/
theorem ldeg_eq_length_filter (es : List (ℕ × ℕ)) (v : ℕ) :
    ldeg es v = ((es.map fun p ↦ s(p.1, p.2)).filter fun z ↦ decide (v ∈ z)).length := by
  rw [← List.countP_eq_length_filter, List.countP_map]
  unfold ldeg
  congr 1
  funext p
  apply Bool.eq_iff_iff.2
  simp only [Function.comp_apply, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Sym2.mem_iff]
  exact or_congr eq_comm eq_comm

/-- Two distinct unordered pairs at `a`: the degree of `a` is at least two. -/
theorem two_le_ldeg {es : List (ℕ × ℕ)} {a x y : ℕ}
    (hx : s(a, x) ∈ es.map fun p ↦ s(p.1, p.2)) (hy : s(a, y) ∈ es.map fun p ↦ s(p.1, p.2))
    (hxy : x ≠ y) : 2 ≤ ldeg es a := by
  rw [ldeg_eq_length_filter]
  have hsub : [s(a, x), s(a, y)].Subperm
      ((es.map fun p ↦ s(p.1, p.2)).filter fun z ↦ decide (a ∈ z)) := by
    refine List.Nodup.subperm ?_ fun z hz ↦ ?_
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, Sym2.eq_iff]
      rintro (⟨-, h⟩ | ⟨h1, h2⟩)
      · exact hxy h
      · exact hxy (h2.trans h1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact List.mem_filter.2 ⟨hx, by simp⟩
      · exact List.mem_filter.2 ⟨hy, by simp⟩
  simpa using hsub.length_le

/-! ### Components of a graph -/

/-- The label of `v` in `H`: the first vertex of its component (`compLabel`, by breadth-first
search). -/
abbrev lab (H : MGraph) (v : ℕ) : ℕ := H.compLabel H.allSel v

/-- The **components** of `H`: for each vertex `r` that is its own label, the vertices with label
`r`, in the order of `H.verts`. -/
def comps (H : MGraph) : List (List ℕ) :=
  (H.verts.filter fun r ↦ lab H r == r).map fun r ↦ H.verts.filter fun v ↦ lab H v == r

section Comps

variable {H : MGraph} (hH : H.WF)
include hH

theorem linked_lab {v : ℕ} (hv : v ∈ H.verts) : H.Linked (fun _ ↦ True) v (lab H v) :=
  linked_allSel.1 (linked_compLabel hH hv)

theorem lab_eq_iff {u v : ℕ} (hu : u ∈ H.verts) (hv : v ∈ H.verts) :
    lab H u = lab H v ↔ H.Linked (fun _ ↦ True) u v :=
  (compLabel_eq_iff hH hu hv).trans linked_allSel

theorem lab_mem {v : ℕ} (hv : v ∈ H.verts) : lab H v ∈ H.verts := by
  by_cases h : v = lab H v
  · rw [← h]; exact hv
  · exact ((linked_lab hH hv).mem_verts hH h).2

theorem lab_lab {v : ℕ} (hv : v ∈ H.verts) : lab H (lab H v) = lab H v :=
  (lab_eq_iff hH (lab_mem hH hv) hv).2 (linked_lab hH hv).symm

omit hH in
/-- A component is the set of vertices with a given label. -/
theorem exists_of_mem_comps {C : List ℕ} (hC : C ∈ comps H) :
    ∃ r ∈ H.verts, lab H r = r ∧ ∀ x, x ∈ C ↔ x ∈ H.verts ∧ lab H x = r := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hC
  obtain ⟨hr, hl⟩ := List.mem_filter.1 hr
  exact ⟨r, hr, by simpa using hl, fun x ↦ by simp⟩

theorem nodup_of_mem_comps {C : List ℕ} (hC : C ∈ comps H) : C.Nodup := by
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hC
  exact hH.nodup.filter _

omit hH in
theorem mem_verts_of_mem_comps {C : List ℕ} (hC : C ∈ comps H) {x : ℕ} (hx : x ∈ C) :
    x ∈ H.verts :=
  (((exists_of_mem_comps hC).choose_spec.2.2 x).1 hx).1

omit hH in
theorem ne_nil_of_mem_comps {C : List ℕ} (hC : C ∈ comps H) : C ≠ [] := by
  obtain ⟨r, hr, hl, hmem⟩ := exists_of_mem_comps hC
  exact List.ne_nil_of_mem ((hmem r).2 ⟨hr, hl⟩)

/-- Two vertices of one component are linked. -/
theorem linked_of_mem_comps {C : List ℕ} (hC : C ∈ comps H) {x y : ℕ} (hx : x ∈ C)
    (hy : y ∈ C) : H.Linked (fun _ ↦ True) x y := by
  obtain ⟨r, -, -, hmem⟩ := exists_of_mem_comps hC
  obtain ⟨hx, hlx⟩ := (hmem x).1 hx
  obtain ⟨hy, hly⟩ := (hmem y).1 hy
  exact (lab_eq_iff hH hx hy).1 (hlx.trans hly.symm)

/-- Components are closed under linkage. -/
theorem mem_comps_of_linked {C : List ℕ} (hC : C ∈ comps H) {x y : ℕ} (hx : x ∈ C)
    (hy : y ∈ H.verts) (h : H.Linked (fun _ ↦ True) x y) : y ∈ C := by
  obtain ⟨r, -, -, hmem⟩ := exists_of_mem_comps hC
  obtain ⟨hx, hlx⟩ := (hmem x).1 hx
  exact (hmem y).2 ⟨hy, ((lab_eq_iff hH hx hy).2 h).symm.trans hlx⟩

/-- Every vertex is in a component. -/
theorem exists_mem_comps {v : ℕ} (hv : v ∈ H.verts) : ∃ C ∈ comps H, v ∈ C := by
  refine ⟨H.verts.filter fun x ↦ lab H x == lab H v, List.mem_map.2 ⟨lab H v, ?_, rfl⟩, ?_⟩
  · exact List.mem_filter.2 ⟨lab_mem hH hv, by simp [lab_lab hH hv]⟩
  · exact List.mem_filter.2 ⟨hv, by simp⟩

theorem pairwise_disjoint_comps : (comps H).Pairwise List.Disjoint := by
  unfold comps
  rw [List.pairwise_map]
  refine ((hH.nodup.filter _).imp ?_ : _)
  intro r r' hne x hx hx'
  simp only [List.mem_filter, beq_iff_eq] at hx hx'
  exact hne (hx.2.symm.trans hx'.2)

theorem nodup_flatten_comps : (comps H).flatten.Nodup :=
  List.nodup_flatten.2 ⟨fun _ hC ↦ nodup_of_mem_comps hH hC, pairwise_disjoint_comps hH⟩

/-- The components partition the vertices. -/
theorem perm_flatten_comps : (comps H).flatten.Perm H.verts := by
  rw [List.perm_ext_iff_of_nodup (nodup_flatten_comps hH) hH.nodup]
  intro v
  rw [List.mem_flatten]
  constructor
  · rintro ⟨C, hC, hv⟩
    exact mem_verts_of_mem_comps hC hv
  · exact exists_mem_comps hH

/-- Each vertex is in exactly one component. -/
theorem sum_count_comps {x : ℕ} (hx : x ∈ H.verts) :
    ((comps H).map fun C ↦ C.count x).sum = 1 := by
  have := (perm_flatten_comps hH).count_eq x
  rw [List.count_flatten, hH.nodup.count] at this
  simpa [hx] using this

/-- **Counting by components**: a list whose entries are attached to vertices has as many
entries as the sum over the components of the entries attached to it. -/
theorem sum_countP_comps {α : Type*} (f : α → ℕ) :
    ∀ (es : List α), (∀ a ∈ es, f a ∈ H.verts) →
      ((comps H).map fun C ↦ es.countP fun a ↦ decide (f a ∈ C)).sum = es.length
  | [], _ => by simp
  | a :: es, hf => by
    have ih := sum_countP_comps f es fun b hb ↦ hf b (List.mem_cons_of_mem _ hb)
    have h1 := sum_count_comps hH (hf a List.mem_cons_self)
    have hsplit : ((comps H).map fun C ↦ (a :: es).countP fun a ↦ decide (f a ∈ C)) =
        (comps H).map fun C ↦ es.countP (fun a ↦ decide (f a ∈ C)) + C.count (f a) := by
      refine List.map_congr_left fun C hC ↦ ?_
      rw [List.countP_cons, (nodup_of_mem_comps hH hC).count]
      simp
    rw [hsplit, List.sum_map_add, ih, h1, List.length_cons]

end Comps

/-! ### Subgraphs -/

/-- The edges of `H.induce U`, as a filter of the edges of `H`. -/
theorem induce_edges_eq (H : MGraph) (U : List ℕ) :
    (H.induce U).edges = H.edges.filter fun p ↦ decide (p.1 ∈ U ∧ p.2 ∈ U) := by
  rw [induce_edges, insideIdx]
  have : H.edges = (List.range H.edges.length).map fun i ↦ H.edges.getD i (0, 0) := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h1]
  conv_rhs => rw [this]
  rw [List.filter_map]
  rfl

/-- With every edge once, the degree of `v` is the number of pairs at `v`. -/
theorem degOf_ones (K : MGraph) (v : ℕ) :
    K.degOf (K.mult (List.replicate K.edges.length 1)) v = ldeg K.edges v := by
  unfold degOf ldeg
  have : ∀ e : K.Edge, (if K.Incident e v then K.mult (List.replicate K.edges.length 1) e else 0)
      = (fun p : ℕ × ℕ ↦ if (p.1 == v || p.2 == v) = true then 1 else 0) K.edges[e.val] := by
    intro e
    have hm : K.mult (List.replicate K.edges.length 1) e = 1 := by
      simp [MGraph.mult, List.getD_eq_getElem?_getD, e.isLt]
    simp only [hm, Incident, ends, List.get_eq_getElem, Bool.or_eq_true, beq_iff_eq]
  rw [Finset.sum_congr rfl fun e _ ↦ this e]
  refine (Fin.sum_univ_fun_getElem K.edges
    (fun p : ℕ × ℕ ↦ if (p.1 == v || p.2 == v) = true then 1 else 0)).trans ?_
  rw [sum_map_ite_one]
  simp only [Bool.decide_eq_true]

/-- With every edge once, the size is the number of edges. -/
theorem size_ones (K : MGraph) :
    K.size (K.mult (List.replicate K.edges.length 1)) = K.edges.length := by
  unfold MGraph.size
  have hm : ∀ e : K.Edge, K.mult (List.replicate K.edges.length 1) e = 1 := fun e ↦ by
    simp [MGraph.mult, List.getD_eq_getElem?_getD, e.isLt]
  simp [hm]

/-- **Euler walks using every edge once**: on a connected well-formed graph with at least two
vertices and even degrees, the Euler walk has one step per edge, visits exactly the vertices,
and is a closed chain of adjacencies. -/
theorem eulerWalk_ones {K : MGraph} (hK : K.WF) (hc : K.IsConnected) (h2 : 2 ≤ K.card)
    (hdeg : ∀ v ∈ K.verts, ldeg K.edges v % 2 = 0) :
    (K.eulerWalk (List.replicate K.edges.length 1)).length = K.edges.length ∧
      (∀ v, v ∈ K.eulerWalk (List.replicate K.edges.length 1) ↔ v ∈ K.verts) ∧
      (K.eulerWalk (List.replicate K.edges.length 1) ++
        (K.eulerWalk (List.replicate K.edges.length 1)).take 1).IsChain K.Adj := by
  have hT : K.IsTour (K.mult (List.replicate K.edges.length 1)) := by
    refine ⟨fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
    · rw [degOf_ones, Nat.even_iff]
      exact hdeg v hv
    · refine (hc u hu v hv).mono fun e _ ↦ ?_
      simp [MGraph.mult, List.getD_eq_getElem?_getD, e.isLt]
  have hw := isTourWalk_eulerWalk hK h2 hT
  refine ⟨by rw [length_eulerWalk hK h2 hT, size_ones], fun v ↦ ⟨fun hv ↦ ?_, hw.2.1 v⟩, hw.2.2⟩
  exact mem_verts_of_closed_chain hK hw.2.2 hv

/-! ### Linkage inside a closed set -/

theorem linked_transfer_aux {K : MGraph} {S T : K.Edge → Prop} {P : ℕ → Prop}
    (hP : ∀ e, S e → (P (K.ends e).1 ↔ P (K.ends e).2))
    (hST : ∀ e, S e → P (K.ends e).1 → T e) {u v : ℕ} (h : K.Linked S u v) :
    (P u ↔ P v) ∧ (P u → K.Linked T u v) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    have h1 := hP e he
    rw [hends] at h1
    refine ⟨h1, fun hx ↦ Relation.EqvGen.rel _ _ ⟨e, hST e he ?_, hends⟩⟩
    rw [hends]
    exact hx
  | refl x => exact ⟨Iff.rfl, fun _ ↦ Linked.refl _ _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy ↦ (ih.2 (ih.1.2 hy)).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, fun hx ↦ (ih₁.2 hx).trans (ih₂.2 (ih₁.1.1 hx))⟩

/-- **Transfer of linkage**: if no `S`-edge leaves the set `P`, and the `S`-edges at `P` are
`T`-edges, then `S`-linkage from a point of `P` is `T`-linkage. -/
theorem linked_transfer {K : MGraph} {S T : K.Edge → Prop} {P : ℕ → Prop}
    (hP : ∀ e, S e → (P (K.ends e).1 ↔ P (K.ends e).2))
    (hST : ∀ e, S e → P (K.ends e).1 → T e) {u v : ℕ} (h : K.Linked S u v) (hu : P u) :
    K.Linked T u v :=
  (linked_transfer_aux hP hST h).2 hu

/-- The ends of the edges of a well-formed graph. -/
theorem wf_ends_mem {K : MGraph} (hK : K.WF) (e : K.Edge) :
    (K.ends e).1 ∈ K.verts ∧ (K.ends e).2 ∈ K.verts ∧ (K.ends e).1 ≠ (K.ends e).2 :=
  hK.2 _ (List.get_mem _ _)

/-- A pair of the edge list is the pair of ends of an edge. -/
theorem exists_ends_eq {K : MGraph} {p : ℕ × ℕ} (hp : p ∈ K.edges) :
    ∃ e : K.Edge, K.ends e = p := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  exact ⟨⟨i, hi⟩, rfl⟩

section CompsGraph

variable {H : MGraph} (hH : H.WF) {C : List ℕ} (hC : C ∈ comps H)
include hH hC

/-- The two ends of a pair are in the same components. -/
theorem mem_comps_iff_of_mem_edges {p : ℕ × ℕ} (hp : p ∈ H.edges) : p.1 ∈ C ↔ p.2 ∈ C := by
  obtain ⟨e, rfl⟩ := exists_ends_eq hp
  obtain ⟨h1, h2, -⟩ := wf_ends_mem hH e
  have hl : H.Linked (fun _ ↦ True) (H.ends e).1 (H.ends e).2 :=
    Relation.EqvGen.rel _ _ ⟨e, trivial, rfl⟩
  exact ⟨fun h ↦ mem_comps_of_linked hH hC h h2 hl, fun h ↦ mem_comps_of_linked hH hC h h1 hl.symm⟩

/-- A component induces a connected subgraph. -/
theorem isConnected_induce_comps : (H.induce C).IsConnected := by
  rw [isConnected_induce_iff]
  intro u _ huC v _ hvC
  refine linked_transfer (P := fun x ↦ x ∈ C) (fun e _ ↦ ?_) (fun e _ h1 ↦ ?_)
    (linked_of_mem_comps hH hC huC hvC) huC
  · exact mem_comps_iff_of_mem_edges hH hC (List.get_mem _ _)
  · exact ⟨h1, (mem_comps_iff_of_mem_edges hH hC (List.get_mem _ _)).1 h1⟩

omit hH in
theorem mem_induce_comps_verts {v : ℕ} : v ∈ (H.induce C).verts ↔ v ∈ C := by
  rw [mem_induce_verts]
  exact ⟨And.right, fun h ↦ ⟨mem_verts_of_mem_comps hC h, h⟩⟩

theorem card_induce_comps : (H.induce C).card = C.length :=
  card_induce hH.nodup (fun _ h ↦ mem_verts_of_mem_comps hC h) (nodup_of_mem_comps hH hC)

theorem induce_comps_edges : (H.induce C).edges = H.edges.filter fun p ↦ decide (p.1 ∈ C) := by
  rw [induce_edges_eq]
  refine List.filter_congr fun p hp ↦ ?_
  have := mem_comps_iff_of_mem_edges hH hC hp
  by_cases h : p.1 ∈ C <;> simp [h, this.1]

/-- The pairs inside a component: distinct ends in the component. -/
theorem mem_induce_comps_edges {p : ℕ × ℕ} (hp : p ∈ (H.induce C).edges) :
    p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 ∧ p ∈ H.edges := by
  rw [induce_comps_edges hH hC, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨-, -, hne⟩ := hH.2 p hp.1
  exact ⟨hp.2, (mem_comps_iff_of_mem_edges hH hC hp.1).1 hp.2, hne, hp.1⟩

/-- Degrees in a component are degrees in the graph. -/
theorem ldeg_induce_comps {v : ℕ} (hv : v ∈ C) : ldeg (H.induce C).edges v = ldeg H.edges v := by
  rw [induce_comps_edges hH hC]
  unfold ldeg
  rw [List.countP_filter]
  refine List.countP_congr fun p hp ↦ ?_
  have := mem_comps_iff_of_mem_edges hH hC hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    rcases h with rfl | rfl
    · exact hv
    · exact this.2 hv

/-- The handshake in a component. -/
theorem sum_ldeg_comps :
    (C.map (ldeg H.edges)).sum = 2 * (H.induce C).edges.length := by
  rw [← sum_ldeg (nodup_of_mem_comps hH hC) fun p hp ↦
    let h := mem_induce_comps_edges hH hC hp; ⟨h.1, h.2.1, h.2.2.1⟩]
  exact congrArg List.sum (List.map_congr_left fun v hv ↦ (ldeg_induce_comps hH hC hv).symm)

/-- A connected component has at most one vertex more than it has edges. -/
theorem length_le_comps : C.length ≤ (H.induce C).edges.length + 1 := by
  have hc := isConnected_induce_comps hH hC
  have hne : (H.induce C).verts ≠ [] := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (ne_nil_of_mem_comps hC)
    exact List.ne_nil_of_mem ((mem_induce_comps_verts hC).2 hx)
  have h1 := card_le_numComponents_add (hH.induce C).nodup (fun _ : (H.induce C).Edge ↦ True)
  rw [(numComponents_eq_one_iff hne).2 hc, card_induce_comps hH hC] at h1
  simpa [Nat.add_comm] using h1

end CompsGraph

/-- A sum over a list equals the sum over the entries satisfying `p` when the others vanish. -/
theorem sum_map_eq_sum_filter (f : ℕ → ℕ) (p : ℕ → Bool) : ∀ (C : List ℕ),
    (∀ v ∈ C, p v = false → f v = 0) → (C.map f).sum = ((C.filter p).map f).sum
  | [], _ => rfl
  | v :: C, h => by
    have ih := sum_map_eq_sum_filter f p C fun w hw ↦ h w (List.mem_cons_of_mem _ hw)
    by_cases hv : p v = true
    · simp [hv, ih]
    · have : f v = 0 := h v List.mem_cons_self (by simpa using hv)
      simp [hv, ih, this]

/-! ### Extraction of a square-free 2-matching (Proposition 4.20) -/

/-- The graph of the pairs `xs` on the vertices of `G`. -/
def pairGraph (G : MGraph) (xs : List (ℕ × ℕ)) : MGraph := ⟨G.verts, xs⟩

@[simp] theorem pairGraph_verts (G : MGraph) (xs : List (ℕ × ℕ)) :
    (pairGraph G xs).verts = G.verts := rfl

@[simp] theorem pairGraph_edges (G : MGraph) (xs : List (ℕ × ℕ)) :
    (pairGraph G xs).edges = xs := rfl

/-- The vertices of `C` with fewer than two pairs of `es`: the ends of a path component. -/
def endsOf (es : List (ℕ × ℕ)) (C : List ℕ) : List ℕ := C.filter fun v ↦ ldeg es v < 2

/-- The cycle of a component without ends: its Euler walk, each edge once. -/
def cycOf (H : MGraph) (C : List ℕ) : List ℕ :=
  (H.induce C).eulerWalk (List.replicate (H.induce C).edges.length 1)

/-- The path of a component with ends `a` and `b`: close it by the pair `(a, b)`, walk around
from `a`, and drop the closing step. A component with one end is a single vertex. -/
def pathOf (H : MGraph) (C : List ℕ) : List ℕ :=
  match endsOf H.edges C with
  | [a, b] =>
    let K := (H.induce C).addEdges [(a, b)]
    let w := K.eulerWalk (List.replicate K.edges.length 1)
    let w' := w.rotate (w.idxOf a)
    if w'.getLast? = some b then w' else w'.rotate 1
  | _ => C

/-- **Extraction** (Proposition 4.20): the cycles and the paths of a square-free 2-matching `xs` of
`G`, one per component of the graph of `xs`. -/
def extract (x : MGraph × List (ℕ × ℕ)) : TwoMatching :=
  ⟨((comps (pairGraph x.1 x.2)).filter fun C ↦ (endsOf x.2 C).isEmpty).map
      (cycOf (pairGraph x.1 x.2)),
    ((comps (pairGraph x.1 x.2)).filter fun C ↦ !(endsOf x.2 C).isEmpty).map
      (pathOf (pairGraph x.1 x.2))⟩

/-! #### Pair lists of square-free 2-matchings -/

/-- The unordered pairs of `xs`. -/
abbrev symSet (xs : List (ℕ × ℕ)) : Finset (Sym2 ℕ) := (xs.map fun p ↦ s(p.1, p.2)).toFinset

section Extract

variable {G : MGraph} {xs : List (ℕ × ℕ)}

theorem mem_symSet_of_mem {p : ℕ × ℕ} (hp : p ∈ xs) : s(p.1, p.2) ∈ symSet xs :=
  List.mem_toFinset.2 (List.mem_map_of_mem hp)

theorem pair_props (hG : G.WF) (hX : Feas4 G (symSet xs)) {p : ℕ × ℕ} (hp : p ∈ xs) :
    p.1 ∈ G.verts ∧ p.2 ∈ G.verts ∧ p.1 ≠ p.2 :=
  ⟨hX.mem_verts hG (mem_symSet_of_mem hp) (Sym2.mem_mk_left _ _),
    hX.mem_verts hG (mem_symSet_of_mem hp) (Sym2.mem_mk_right _ _),
    hX.ne hG (mem_symSet_of_mem hp)⟩

theorem wf_pairGraph (hG : G.WF) (hX : Feas4 G (symSet xs)) : (pairGraph G xs).WF :=
  ⟨hG.1, fun _ hp ↦ pair_props hG hX hp⟩

theorem sym_mem_list_of_mem_or {x y : ℕ} (h : (x, y) ∈ xs ∨ (y, x) ∈ xs) :
    s(x, y) ∈ xs.map fun p ↦ s(p.1, p.2) := by
  rcases h with h | h
  · exact List.mem_map_of_mem (f := fun p : ℕ × ℕ ↦ s(p.1, p.2)) h
  · rw [Sym2.eq_swap]; exact List.mem_map_of_mem (f := fun p : ℕ × ℕ ↦ s(p.1, p.2)) h

theorem sym_mem_of_mem_or {x y : ℕ} (h : (x, y) ∈ xs ∨ (y, x) ∈ xs) : s(x, y) ∈ symSet xs :=
  List.mem_toFinset.2 (sym_mem_list_of_mem_or h)

theorem ldeg_le_two (hnd : (xs.map fun p ↦ s(p.1, p.2)).Nodup) (hX : Feas4 G (symSet xs))
    (v : ℕ) : ldeg xs v ≤ 2 := by
  have := hX.deg_le v
  unfold SquareFree.edeg at this
  rw [ldeg_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
  simpa using this

/-- An unordered pair with distinct ends among `x` and `y` is `s(x, y)`. -/
theorem sym_eq_of_mem_pair {x y : ℕ} {p : ℕ × ℕ} (h1 : p.1 = x ∨ p.1 = y) (h2 : p.2 = x ∨ p.2 = y)
    (hne : p.1 ≠ p.2) : s(p.1, p.2) = s(x, y) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]
  · rw [h1, h2, Sym2.eq_swap]
  · exact absurd (h1.trans h2.symm) hne

/-- No closed chain of three or four distinct vertices in a square-free 2-matching. -/
theorem five_le_of_closed_chain (hX : Feas4 G (symSet xs)) :
    ∀ {w : List ℕ}, w.Nodup → (w ++ w.take 1).IsChain (fun x y ↦ s(x, y) ∈ symSet xs) →
      3 ≤ w.length → 5 ≤ w.length
  | [], _, _, h | [_], _, _, h | [_, _], _, _, h => by simp at h
  | [x, y, z], _, hch, _ => by
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    exact absurd hch.2.2 (hX.noTri x y z hch.1 hch.2.1)
  | [a, b, c, d], hw, hch, _ => by
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    exact absurd hch.2.2.2 (hX.noSq a b c d hw.1.2.1 hw.2.1.2 hch.1 hch.2.1 hch.2.2.1)
  | _ :: _ :: _ :: _ :: _ :: _, _, _, _ => by simp

/-- **Upgrading a chain**: a chain without repetition whose steps are `Q`-steps or the step
between its two ends is a `Q`-chain, if the ends are `Q`-related when they are consecutive. -/
theorem isChain_upgrade {R Q : ℕ → ℕ → Prop} {l : List ℕ} (h : l.IsChain R)
    {a b : ℕ} (hR : ∀ x y, R x y → Q x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hends : ∀ i (hi : i < l.length), (l[i] = a ∨ l[i] = b) → i = 0 ∨ i + 1 = l.length)
    (h2 : l.length = 2 → Q a b ∧ Q b a) : l.IsChain Q := by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  rcases hR _ _ (h i hi) with hq | hab | hab
  · exact hq
  · have e1 := hends i (by omega) (Or.inl hab.1)
    have e2 := hends (i + 1) hi (Or.inr hab.2)
    have hk : l.length = 2 := by omega
    rw [hab.1, hab.2]
    exact (h2 hk).1
  · have e1 := hends i (by omega) (Or.inr hab.1)
    have e2 := hends (i + 1) hi (Or.inl hab.2)
    have hk : l.length = 2 := by omega
    rw [hab.1, hab.2]
    exact (h2 hk).2

/-- The entries equal to `a` or `b` in a list without repetition that starts and ends with them
are its first and last entries. -/
theorem ends_of_nodup {l : List ℕ} (hl : l.Nodup) {a b : ℕ} (hk : 0 < l.length)
    (h0 : l[0] = a ∧ l[l.length - 1] = b ∨ l[0] = b ∧ l[l.length - 1] = a) :
    ∀ i (hi : i < l.length), (l[i] = a ∨ l[i] = b) → i = 0 ∨ i + 1 = l.length := by
  intro i hi hab
  have inj := fun j (hj : j < l.length) (hij : l[i] = l[j]) ↦ (hl.getElem_inj_iff).1 hij
  rcases h0 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hab with hab | hab
  · exact Or.inl (inj 0 hk (hab.trans h0.symm))
  · have := inj (l.length - 1) (by omega) (hab.trans h1.symm); omega
  · have := inj (l.length - 1) (by omega) (hab.trans h1.symm); omega
  · exact Or.inl (inj 0 hk (hab.trans h0.symm))

variable (hG : G.WF) (hnd : (xs.map fun p ↦ s(p.1, p.2)).Nodup) (hX : Feas4 G (symSet xs))
include hG hX

/-- Adjacency in a component, read in `xs`. -/
theorem mem_or_of_adj_induce {C : List ℕ} (hC : C ∈ comps (pairGraph G xs)) {x y : ℕ}
    (h : ((pairGraph G xs).induce C).Adj x y) : (x, y) ∈ xs ∨ (y, x) ∈ xs := by
  have hH := wf_pairGraph hG hX
  rcases adj_iff_mem.1 h with h | h
  · exact Or.inl (mem_induce_comps_edges hH hC h).2.2.2
  · exact Or.inr (mem_induce_comps_edges hH hC h).2.2.2

/-- **Cycles**: a component without ends is a cycle of length at least five. -/
theorem cycOf_spec (hnd : (xs.map fun p ↦ s(p.1, p.2)).Nodup) {C : List ℕ}
    (hC : C ∈ comps (pairGraph G xs)) (hE : endsOf xs C = []) :
    (cycOf (pairGraph G xs) C).Perm C ∧ 5 ≤ (cycOf (pairGraph G xs) C).length ∧
      (cycOf (pairGraph G xs) C ++ (cycOf (pairGraph G xs) C).take 1).IsChain G.Adj ∧
      ((pairGraph G xs).induce C).edges.length = C.length := by
  have hH := wf_pairGraph hG hX
  set H := pairGraph G xs with hHdef
  set K := H.induce C with hKdef
  have hK : K.WF := hH.induce C
  have hCnd := nodup_of_mem_comps hH hC
  have hdeg2 : ∀ v ∈ C, ldeg xs v = 2 := by
    intro v hv
    have h1 := ldeg_le_two hnd hX v
    by_contra h2
    have : v ∈ endsOf xs C := List.mem_filter.2 ⟨hv, by simp only [decide_eq_true_eq]; omega⟩
    rw [hE] at this
    simp at this
  have hsum : (C.map (ldeg H.edges)).sum = 2 * K.edges.length := sum_ldeg_comps hH hC
  have hmap : C.map (ldeg H.edges) = C.map fun _ ↦ 2 := List.map_congr_left hdeg2
  rw [hmap, List.map_const', List.sum_replicate, smul_eq_mul] at hsum
  have hm : K.edges.length = C.length := by omega
  have h2 : 2 ≤ C.length := by
    by_contra hlt
    obtain ⟨c, hc⟩ : ∃ c, C = [c] := by
      match C, ne_nil_of_mem_comps hC, hlt with
      | [c], _, _ => exact ⟨c, rfl⟩
      | _ :: _ :: _, _, h => simp at h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil K.edges (by
      intro h; rw [h, hc] at hm; simp at hm)
    obtain ⟨h1, h2, hne, -⟩ := mem_induce_comps_edges hH hC hp
    rw [hc, List.mem_singleton] at h1 h2
    exact hne (h1.trans h2.symm)
  have hcard : 2 ≤ K.card := by rw [card_induce_comps hH hC]; exact h2
  have hKdeg : ∀ v ∈ K.verts, ldeg K.edges v % 2 = 0 := by
    intro v hv
    rw [mem_induce_comps_verts hC] at hv
    rw [ldeg_induce_comps hH hC hv]
    simp [hHdef, hdeg2 v hv]
  obtain ⟨hlen, hmem, hchain⟩ := eulerWalk_ones hK (isConnected_induce_comps hH hC) hcard hKdeg
  have hw : cycOf H C = K.eulerWalk (List.replicate K.edges.length 1) := rfl
  rw [hw]
  set w := K.eulerWalk (List.replicate K.edges.length 1) with hwdef
  have hmemC : ∀ v, v ∈ w ↔ v ∈ C := fun v ↦ (hmem v).trans (mem_induce_comps_verts hC)
  have hperm : w.Perm C :=
    ((hCnd.subperm fun v hv ↦ (hmemC v).2 hv).perm_of_length_le (by rw [hlen, hm])).symm
  have hwnd : w.Nodup := hperm.nodup_iff.2 hCnd
  have hsym : (w ++ w.take 1).IsChain fun x y ↦ s(x, y) ∈ symSet xs :=
    hchain.imp fun _ _ h ↦ sym_mem_of_mem_or (mem_or_of_adj_induce hG hX hC h)
  refine ⟨hperm, ?_, hsym.imp fun _ _ h ↦ hX.adj h, hm⟩
  rcases Nat.lt_or_ge w.length 3 with h3 | h3
  · -- two vertices: the two pairs of the component would be equal
    exfalso
    have hw2 : w.length = 2 := by rw [hlen, hm] at h3 ⊢; omega
    obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 hw2
    have hK2 : K.edges.length = 2 := by rw [← hlen, hw2]
    obtain ⟨p, q, hpq⟩ := List.length_eq_two.1 hK2
    have hin : ∀ r ∈ K.edges, s(r.1, r.2) = s(x, y) := by
      intro r hr
      obtain ⟨h1, h2, hne, -⟩ := mem_induce_comps_edges hH hC hr
      rw [← hmemC, hxy] at h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      exact sym_eq_of_mem_pair h1 h2 hne
    have hKnd : (K.edges.map fun p ↦ s(p.1, p.2)).Nodup := by
      refine hnd.sublist (List.Sublist.map _ ?_)
      rw [induce_comps_edges hH hC]
      exact List.filter_sublist
    rw [hpq] at hKnd hin
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hKnd
    exact hKnd ((hin p (by simp)).trans (hin q (by simp)).symm)
  · exact five_le_of_closed_chain hX hwnd hsym h3

/-- **Paths**: a component with ends is a path, with one vertex more than pairs. -/
theorem pathOf_spec (hnd : (xs.map fun p ↦ s(p.1, p.2)).Nodup) {C : List ℕ}
    (hC : C ∈ comps (pairGraph G xs)) (hE : endsOf xs C ≠ []) :
    (pathOf (pairGraph G xs) C).Perm C ∧ pathOf (pairGraph G xs) C ≠ [] ∧
      (pathOf (pairGraph G xs) C).IsChain G.Adj ∧
      ((pairGraph G xs).induce C).edges.length + 1 = C.length := by
  have hH := wf_pairGraph hG hX
  set H := pairGraph G xs with hHdef
  set K := H.induce C with hKdef
  have hK : K.WF := hH.induce C
  have hCnd := nodup_of_mem_comps hH hC
  have hle2 := ldeg_le_two hnd hX
  -- the deficit of the degrees
  have hsum : (C.map (ldeg H.edges)).sum = 2 * K.edges.length := sum_ldeg_comps hH hC
  have hD : (C.map (ldeg xs)).sum + ((endsOf xs C).map fun v ↦ 2 - ldeg xs v).sum =
      2 * C.length := by
    rw [endsOf, ← sum_map_eq_sum_filter _ _ C fun v _ hv ↦ by
      simp only [decide_eq_false_iff_not, not_lt] at hv; omega]
    rw [← List.sum_map_add]
    have : C.map (fun v ↦ ldeg xs v + (2 - ldeg xs v)) = C.map fun _ ↦ 2 :=
      List.map_congr_left fun v _ ↦ by have := hle2 v; omega
    rw [this, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]
  have hone : ∀ v ∈ endsOf xs C, 1 ≤ 2 - ldeg xs v := fun v hv ↦ by
    have := (List.mem_filter.1 hv).2
    simp only [decide_eq_true_eq] at this
    omega
  have hlenE : (endsOf xs C).length ≤ ((endsOf xs C).map fun v ↦ 2 - ldeg xs v).sum := by
    have := List.length_le_sum_of_one_le ((endsOf xs C).map fun v ↦ 2 - ldeg xs v) (by
      intro i hi
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hi
      exact hone v hv)
    simpa using this
  have hlc : C.length ≤ K.edges.length + 1 := length_le_comps hH hC
  have hEpos : 0 < (endsOf xs C).length := List.length_pos_iff.2 hE
  have hH' : C.map (ldeg H.edges) = C.map (ldeg xs) := rfl
  rw [hH'] at hsum
  have hDeq : ((endsOf xs C).map fun v ↦ 2 - ldeg xs v).sum = 2 := by omega
  have hm : K.edges.length + 1 = C.length := by omega
  suffices hP : (pathOf H C).Perm C ∧ pathOf H C ≠ [] ∧ (pathOf H C).IsChain G.Adj from
    ⟨hP.1, hP.2.1, hP.2.2, hm⟩
  have hEsub : (endsOf xs C).Sublist C := List.filter_sublist
  have hEnd : (endsOf xs C).Nodup := hCnd.sublist hEsub
  match hEq : endsOf xs C, hEsub, hEnd, hDeq, hlenE with
  | [], _, _, _, _ => exact absurd hEq hE
  | [a], hsub, _, hD2, _ =>
    -- a single vertex without pairs
    have ha : a ∈ C := hsub.subset (List.mem_singleton_self a)
    have hla : ldeg xs a = 0 := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hD2
      omega
    have hall : ∀ v ∈ C, v = a := by
      intro v hv
      by_contra hva
      obtain ⟨e, -, hinc⟩ :=
        (linked_of_mem_comps hH hC ha hv).exists_incident_of_ne (Ne.symm hva)
      have : 0 < ldeg xs a := by
        unfold ldeg
        refine List.countP_pos_iff.2 ⟨H.ends e, List.get_mem _ _, ?_⟩
        rcases hinc with h | h <;> simp [h]
      omega
    have hCa : C = [a] := by
      have hrep := List.eq_replicate_iff.2 ⟨rfl, hall⟩
      have h1 : C.length ≤ 1 := List.nodup_replicate.1 (hrep ▸ hCnd)
      have h0 : 0 < C.length := List.length_pos_of_mem ha
      rw [hrep, show C.length = 1 by omega]
      rfl
    have hp : pathOf H C = C := by
      unfold pathOf
      rw [hHdef, pairGraph_edges, hEq]
    rw [hp, hCa]
    exact ⟨List.Perm.refl _, List.cons_ne_nil _ _, List.isChain_singleton _⟩
  | [a, b], hsub, hnd2, hD2, _ =>
    have ha : a ∈ C := hsub.subset (by simp)
    have hb : b ∈ C := hsub.subset (by simp)
    have hab : a ≠ b := by simpa using hnd2
    have h1a := hone a (by rw [hEq]; simp)
    have h1b := hone b (by rw [hEq]; simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hD2
    have hla : ldeg xs a = 1 := by have := hle2 a; omega
    have hlb : ldeg xs b = 1 := by have := hle2 b; omega
    have hmemK : ∀ v, v ∈ K.verts ↔ v ∈ C := fun v ↦ mem_induce_comps_verts hC
    set K' := K.addEdges [(a, b)] with hK'def
    have hK' : K'.WF := hK.addEdges fun p hp ↦ by
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨(hmemK a).2 ha, (hmemK b).2 hb, hab⟩
    have hc' : K'.IsConnected := (isConnected_induce_comps hH hC).addEdges
    have hC2 : 2 ≤ C.length := by have := hsub.length_le; simpa using this
    have hcard' : 2 ≤ K'.card := by rw [card_addEdges, card_induce_comps hH hC]; exact hC2
    have hdeg' : ∀ v ∈ K'.verts, ldeg K'.edges v % 2 = 0 := by
      intro v hv
      rw [addEdges_verts, hmemK] at hv
      rw [addEdges_edges, ldeg_append, ldeg_induce_comps hH hC hv, ldeg_cons, ldeg_nil,
        hHdef, pairGraph_edges]
      by_cases hva : v = a
      · subst hva; simp [hla]
      by_cases hvb : v = b
      · subst hvb; simp [hlb]
      have hv2 : ldeg xs v = 2 := by
        have := hle2 v
        by_contra h
        have hvE : v ∈ endsOf xs C :=
          List.mem_filter.2 ⟨hv, by simp only [decide_eq_true_eq]; omega⟩
        rw [hEq] at hvE
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hvE
        tauto
      simp [hv2, Ne.symm hva, Ne.symm hvb]
    obtain ⟨w', hk, hw'0, hperm', hw'nd, hchain', hp⟩ : ∃ w' : List ℕ,
        ∃ hk : w'.length = C.length, w'[0]'(by omega) = a ∧ w'.Perm C ∧ w'.Nodup ∧
          (w' ++ w'.take 1).IsChain K'.Adj ∧
          pathOf H C = if w'.getLast? = some b then w' else w'.rotate 1 := by
      obtain ⟨hlen, hmem, hchain⟩ := eulerWalk_ones hK' hc' hcard' hdeg'
      set w := K'.eulerWalk (List.replicate K'.edges.length 1) with hwdef
      have hlen' : w.length = C.length := by
        rw [hlen, addEdges_edges, List.length_append, List.length_singleton]
        omega
      have hmemC : ∀ v, v ∈ w ↔ v ∈ C := fun v ↦ (hmem v).trans (hmemK v)
      have hperm : w.Perm C :=
        ((hCnd.subperm fun v hv ↦ (hmemC v).2 hv).perm_of_length_le hlen'.le).symm
      have hwnd : w.Nodup := hperm.nodup_iff.2 hCnd
      have hr : w.idxOf a < w.length := List.idxOf_lt_length_iff.2 ((hmemC a).2 ha)
      refine ⟨w.rotate (w.idxOf a), by rw [List.length_rotate, hlen'], ?_,
        (List.rotate_perm w _).trans hperm, List.nodup_rotate.2 hwnd,
        closed_chain_rotate hchain _, ?_⟩
      · simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hr]
        exact List.getElem_idxOf hr
      · unfold pathOf
        rw [hHdef, pairGraph_edges, hEq]
    have hadj : ∀ x y, K'.Adj x y →
        ((x, y) ∈ xs ∨ (y, x) ∈ xs) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      intro x y h
      rcases adj_iff_mem.1 h with h | h <;>
        rw [addEdges_edges, List.mem_append, List.mem_singleton] at h
      · rcases h with h | h
        · exact Or.inl (Or.inl (mem_induce_comps_edges hH hC h).2.2.2)
        · simp only [Prod.mk.injEq] at h; exact Or.inr (Or.inl h)
      · rcases h with h | h
        · exact Or.inl (Or.inr (mem_induce_comps_edges hH hC h).2.2.2)
        · simp only [Prod.mk.injEq] at h; exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    have hlast : ∀ h : 0 < w'.length, w'.getLast? = some (w'[w'.length - 1]'(by omega)) :=
      fun h ↦ by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem]
    -- `b` follows or precedes `a`
    have hb' : w'.getLast? = some b ∨ ∃ h1 : 1 < w'.length, w'[1] = b := by
      by_cases hl : w'.getLast? = some b
      · exact Or.inl hl
      right
      have hk3 : 3 ≤ w'.length := by
        by_contra hk3
        have hk2 : w'.length = 2 := by omega
        obtain ⟨x, y, hxy⟩ := List.length_eq_two.1 hk2
        have hx : x = a := by simpa [hxy] using hw'0
        have hbw : b ∈ w' := hperm'.symm.subset hb
        rw [hxy] at hbw hl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbw
        rcases hbw with h | h
        · exact hab (h.trans hx).symm
        · exact hl (by simp [h])
      refine ⟨by omega, ?_⟩
      by_contra hx
      have hy : w'[w'.length - 1]'(by omega) ≠ b := fun hy ↦ hl (by rw [hlast (by omega), hy])
      have h0 := closed_chain_iff.1 hchain' 0 (by omega)
      have h1 := closed_chain_iff.1 hchain' (w'.length - 1) (by omega)
      simp only [Nat.zero_add, Nat.mod_eq_of_lt (show 1 < w'.length by omega),
        Nat.sub_add_cancel (show 1 ≤ w'.length by omega), Nat.mod_self, hw'0] at h0 h1
      have hs0 : s(a, w'[1]'(by omega)) ∈ xs.map fun p ↦ s(p.1, p.2) := by
        rcases hadj _ _ h0 with h | h | h
        · exact sym_mem_list_of_mem_or h
        · exact absurd h.2 hx
        · exact absurd h.1 hab
      have hs1 : s(a, w'[w'.length - 1]'(by omega)) ∈ xs.map fun p ↦ s(p.1, p.2) := by
        rcases hadj _ _ h1 with h | h | h
        · rw [Sym2.eq_swap]; exact sym_mem_list_of_mem_or h
        · exact absurd h.2 hab
        · exact absurd h.1 hy
      have hne : w'[1]'(by omega) ≠ w'[w'.length - 1]'(by omega) := by
        intro h
        have := (hw'nd.getElem_inj_iff).1 h
        omega
      have := two_le_ldeg hs0 hs1 hne
      omega
    have hR : ∀ x y, K'.Adj x y → G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      intro x y h
      rcases hadj x y h with h | h
      · exact Or.inl (hX.adj (sym_mem_of_mem_or h))
      · exact Or.inr h
    have hGab : w'.length = 2 → G.Adj a b ∧ G.Adj b a := by
      intro hk2
      have hK1 : K.edges.length = 1 := by omega
      obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 hK1
      obtain ⟨h1, h2, hne, hqx⟩ :=
        mem_induce_comps_edges hH hC (by rw [hq]; exact List.mem_singleton_self q)
      have hCab : ∀ v ∈ C, v = a ∨ v = b := by
        intro v hv
        have hsp : [a, b].Perm C := hsub.subperm.perm_of_length_le (by simp; omega)
        simpa using hsp.symm.subset hv
      have hsq := sym_eq_of_mem_pair (hCab _ h1) (hCab _ h2) hne
      have hq' : G.Adj q.1 q.2 := hX.adj (mem_symSet_of_mem hqx)
      rcases Sym2.eq_iff.1 hsq with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2] at hq'; exact ⟨hq', hq'.symm⟩
      · rw [e1, e2] at hq'; exact ⟨hq'.symm, hq'⟩
    rw [hp]
    split_ifs with hl
    · refine ⟨hperm', List.ne_nil_of_length_pos (by omega), ?_⟩
      refine isChain_upgrade (IsChain.of_closed hchain') hR
        (ends_of_nodup hw'nd (by omega) (Or.inl ⟨hw'0, ?_⟩)) hGab
      rw [hlast (by omega)] at hl
      exact Option.some.inj hl
    · obtain ⟨h1, hw1⟩ := hb'.resolve_left hl
      refine ⟨(List.rotate_perm _ 1).trans hperm', ?_, ?_⟩
      · intro h
        have := congrArg List.length h
        simp only [List.length_rotate, List.length_nil] at this
        omega
      · refine isChain_upgrade (IsChain.of_closed (closed_chain_rotate hchain' 1)) hR
          (ends_of_nodup (List.nodup_rotate.2 hw'nd) (by simp; omega) (Or.inr ⟨?_, ?_⟩))
          (fun h2 ↦ hGab (by simpa using h2))
        · simp only [List.getElem_rotate, zero_add, Nat.mod_eq_of_lt h1]
          exact hw1
        · simp only [List.getElem_rotate, List.length_rotate,
            Nat.sub_add_cancel (show 1 ≤ w'.length by omega), Nat.mod_self]
          exact hw'0
  | _ :: _ :: _ :: _, _, _, hD2, hl =>
    rw [hD2] at hl
    simp at hl

omit hG hX in
theorem perm_flatten_map {L : List (List ℕ)} {f : List ℕ → List ℕ}
    (h : ∀ C ∈ L, (f C).Perm C) : (L.map f).flatten.Perm L.flatten := by
  induction L with
  | nil => simp
  | cons C L ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact (h C List.mem_cons_self).append (ih fun C' hC' ↦ h C' (List.mem_cons_of_mem _ hC'))

/-- **Extraction** (Proposition 4.20): the cycles and the paths of a square-free 2-matching `xs` of
`G` (each pair listed once) form a valid 2-matching with `n − |xs|` paths. -/
theorem extract_spec (hnd : (xs.map fun p ↦ s(p.1, p.2)).Nodup) :
    (extract (G, xs)).Valid G ∧ (extract (G, xs)).paths.length + xs.length = G.card := by
  have hH := wf_pairGraph hG hX
  set H := pairGraph G xs with hHdef
  set P : List ℕ → Bool := fun C ↦ (endsOf xs C).isEmpty with hPdef
  have hex : extract (G, xs) =
      ⟨((comps H).filter P).map (cycOf H), ((comps H).filter fun C ↦ !P C).map (pathOf H)⟩ :=
    rfl
  have hcyc : ∀ C ∈ comps H, P C = true → endsOf xs C = [] := fun C _ h ↦ by
    simpa [hPdef] using h
  have hpth : ∀ C ∈ comps H, P C = false → endsOf xs C ≠ [] := fun C _ h ↦ by
    simpa [hPdef] using h
  rw [hex]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [List.flatten_append]
    have h1 := perm_flatten_map (L := (comps H).filter P) (f := cycOf H) fun C hC ↦
      let h := List.mem_filter.1 hC; (cycOf_spec hG hX hnd h.1 (hcyc C h.1 h.2)).1
    have h2 := perm_flatten_map (L := (comps H).filter fun C ↦ !P C) (f := pathOf H) fun C hC ↦
      let h := List.mem_filter.1 hC
      (pathOf_spec hG hX hnd h.1 (hpth C h.1 (by simpa using h.2))).1
    refine (h1.append h2).trans ?_
    rw [← List.flatten_append]
    exact ((List.filter_append_perm P (comps H)).flatten).trans (perm_flatten_comps hH)
  · intro c hc
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hc
    obtain ⟨hC, hPC⟩ := List.mem_filter.1 hC
    have := cycOf_spec hG hX hnd hC (hcyc C hC hPC)
    exact ⟨this.2.1, this.2.2.1⟩
  · intro q hq
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hq
    obtain ⟨hC, hPC⟩ := List.mem_filter.1 hC
    have := pathOf_spec hG hX hnd hC (hpth C hC (by simpa using hPC))
    exact ⟨this.2.1, this.2.2.1⟩
  · have hedges : ∀ C ∈ comps H,
        (H.induce C).edges.length + (if P C = true then 0 else 1) = C.length := by
      intro C hC
      cases hPC : P C
      · simpa using (pathOf_spec hG hX hnd hC (hpth C hC hPC)).2.2.2
      · simpa using (cycOf_spec hG hX hnd hC (hcyc C hC hPC)).2.2.2
    have hxs : ((comps H).map fun C ↦ (H.induce C).edges.length).sum = xs.length := by
      rw [← sum_countP_comps hH Prod.fst xs fun p hp ↦ (pair_props hG hX hp).1]
      refine congrArg List.sum (List.map_congr_left fun C hC ↦ ?_)
      rw [induce_comps_edges hH hC, List.countP_eq_length_filter]
      rfl
    have hlen : ((comps H).map List.length).sum = G.card := by
      rw [← List.length_flatten, (perm_flatten_comps hH).length_eq]
      rfl
    have hB : ((comps H).filter fun C ↦ !P C).length =
        ((comps H).map fun C ↦ if P C = true then 0 else 1).sum := by
      rw [← List.countP_eq_length_filter]
      have := sum_map_ite_one (comps H) (fun C ↦ (!P C) = true)
      simp only [Bool.decide_eq_true] at this
      rw [← this]
      refine congrArg List.sum (List.map_congr_left fun C _ ↦ ?_)
      cases P C <;> rfl
    have hsum : ((comps H).map fun C ↦ (H.induce C).edges.length).sum +
        ((comps H).map fun C ↦ if P C = true then 0 else 1).sum =
          ((comps H).map List.length).sum := by
      rw [← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left hedges)
    rw [List.length_map]
    omega

end Extract

end CoverUnits

end GraphicTSP
