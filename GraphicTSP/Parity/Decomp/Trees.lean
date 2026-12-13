module

public import GraphicTSP.Parity.Decomp.Code
public import GraphicTSP.Found.Graph.EulerWalk
public import GraphicTSP.Found.ListGraph.Conn
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Distances, tree paths, `span`, segments and runs (§9.1)

The proof layer of the decomposition code (`Code.lean`) for distances, trees, `span` and runs.
Graphs of edge lists are `ListGraph.toGraph E : SimpleGraph ℕ`; the searches run over a vertex list
`W`, so they see the graph `gr E W` (the edges inside `W`), which is `toGraph E` when all edges lie
inside `W` (`gr_eq`).

* **Distances.** `mem_ball`: the ball of radius `k` around `S` holds the vertices of `W` with a
  walk of length at most `k` to `S`. `ldist` is the distance capped at `|W|` (`ldist_le_iff`,
  `ldist_lt_length_iff`), a capped metric: `ldist_comm`, `ldist_triangle`, `ldist_self`,
  `ldist_le_one_of_adj`, `ldist_le_of_mem` (from a set), `exists_ldist_eq`, and
  `ldist_eq_dist` (Mathlib's `dist` when reachable). `spath_spec`: `spath` is a shortest path.
* **Trees.** `IsTr G T`: `T` is a tree of `G` (duplicate-free vertices of `G`, edges of `G`
  inside `T.V`, acyclic, connected). Paths in acyclic graphs are unique (`chain_unique`); the tree
  path `tpath` (`IsTr.tpath_spec`); the tree distance is at least the distance in `G`
  (`gdist_le_tdist`).
* **`span`** (`span_spec`): a tree containing `Z`, with edges among the given ones and every
  leaf in `Z`.
* Edge sets: `eset E` (as a `Finset (Sym2 ℕ)`), `ecount_eq` (the code's count is its
  cardinality), and `card_eset_add_one_le` (a forest on `V` has at most `|V| - 1` edges).
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### The graph seen by a search -/

/-- The graph of the edges of `Γ` inside `W`. -/
abbrev gr (Γ : EdgeList) (W : List ℕ) : SimpleGraph ℕ := hg Γ W (edgeSetOf [])

/-- All edges of `Γ` lie inside `W`. -/
def EIn (Γ : EdgeList) (W : List ℕ) : Prop := ∀ p ∈ Γ, p.1 ∈ W ∧ p.2 ∈ W

theorem gr_adj {Γ : EdgeList} {W : List ℕ} {x y : ℕ} :
    (gr Γ W).Adj x y ↔ x ∈ W ∧ y ∈ W ∧ (toGraph Γ).Adj x y := by
  simp

/-- With all edges inside `W`, the search sees the whole graph of `Γ`. -/
theorem gr_eq {Γ : EdgeList} {W : List ℕ} (h : EIn Γ W) : gr Γ W = toGraph Γ := by
  ext x y
  rw [gr_adj]
  constructor
  · exact fun h ↦ h.2.2
  · intro hxy
    obtain ⟨-, hm | hm⟩ := toGraph_adj.1 hxy
    · exact ⟨(h _ hm).1, (h _ hm).2, hxy⟩
    · exact ⟨(h _ hm).2, (h _ hm).1, hxy⟩

theorem mem_of_gr_adj_left {Γ : EdgeList} {W : List ℕ} {x y : ℕ} (h : (gr Γ W).Adj x y) :
    x ∈ W := (gr_adj.1 h).1

theorem mem_of_gr_adj_right {Γ : EdgeList} {W : List ℕ} {x y : ℕ} (h : (gr Γ W).Adj x y) :
    y ∈ W := (gr_adj.1 h).2.1

/-- The vertices of a walk of `gr Γ W` other than a trivial one lie in `W`. -/
theorem mem_of_walk {Γ : EdgeList} {W : List ℕ} {x y : ℕ} (p : (gr Γ W).Walk x y)
    (hx : x ∈ W) : ∀ v ∈ p.support, v ∈ W := by
  induction p with
  | nil =>
    intro v hv
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ hx
  | cons h p ih =>
    intro v hv
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hx
    · exact ih (mem_of_gr_adj_right h) v hv

/-! ### Balls -/

theorem ball_zero (Γ : EdgeList) (W S : List ℕ) :
    ball Γ W S 0 = W.filter fun y ↦ S.contains y := rfl

theorem ball_succ (Γ : EdgeList) (W S : List ℕ) (k : ℕ) :
    ball Γ W S (k + 1) = reachStep Γ W [] (ball Γ W S k) :=
  Function.iterate_succ_apply' _ _ _

/-- **The balls**: `y` is within `k` steps of `S` exactly when some walk of length at most `k`
joins it to a vertex of `S` in `W`. -/
theorem mem_ball {Γ : EdgeList} {W S : List ℕ} {k y : ℕ} :
    y ∈ ball Γ W S k ↔
      y ∈ W ∧ ∃ x ∈ S, x ∈ W ∧ ∃ p : (gr Γ W).Walk y x, p.length ≤ k := by
  induction k generalizing y with
  | zero =>
    rw [ball_zero]
    simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨hy, hS⟩
      exact ⟨hy, y, hS, hy, SimpleGraph.Walk.nil, le_rfl⟩
    · rintro ⟨hy, x, hS, -, p, hp⟩
      cases p with
      | nil => exact ⟨hy, hS⟩
      | cons _ _ => simp at hp
  | succ k ih =>
    rw [ball_succ, mem_reachStep]
    constructor
    · rintro ⟨hy, hk | ⟨x, hx, hadj, hbl⟩⟩
      · obtain ⟨-, s, hs, hsW, p, hp⟩ := ih.1 hk
        exact ⟨hy, s, hs, hsW, p, by omega⟩
      · obtain ⟨hxW, s, hs, hsW, p, hp⟩ := ih.1 hx
        have h : (gr Γ W).Adj y x := by
          rw [gr_adj, toGraph_adj_iff_adjB, adjB_comm]
          exact ⟨hy, hxW, hadj⟩
        exact ⟨hy, s, hs, hsW, SimpleGraph.Walk.cons h p, by simp; omega⟩
    · rintro ⟨hy, s, hs, hsW, p, hp⟩
      cases p with
      | nil => exact ⟨hy, Or.inl (ih.2 ⟨hy, _, hs, hsW, SimpleGraph.Walk.nil, by simp⟩)⟩
      | cons h p =>
        rename_i w
        have hw : w ∈ W := mem_of_gr_adj_right h
        refine ⟨hy, Or.inr ⟨w, ih.2 ⟨hw, s, hs, hsW, p, by simp at hp; omega⟩, ?_, ?_⟩⟩
        · rw [adjB_comm, ← toGraph_adj_iff_adjB]
          exact (gr_adj.1 h).2.2
        · simp [blockedB]

theorem ball_mono {Γ : EdgeList} {W S : List ℕ} {k k' y : ℕ} (hk : k ≤ k')
    (h : y ∈ ball Γ W S k) : y ∈ ball Γ W S k' := by
  obtain ⟨hy, x, hx, hxW, p, hp⟩ := mem_ball.1 h
  exact mem_ball.2 ⟨hy, x, hx, hxW, p, hp.trans hk⟩

/-! ### The capped distance -/

theorem ldist_le_length (Γ : EdgeList) (W S : List ℕ) (y : ℕ) : ldist Γ W S y ≤ W.length := by
  unfold ldist
  exact (List.filter_sublist.length_le).trans (by simp)

/-- **The capped distance**: below `|W|`, `ldist ≤ k` means being in the ball of radius `k`. -/
theorem ldist_le_iff {Γ : EdgeList} {W S : List ℕ} {y k : ℕ} (hk : k < W.length) :
    ldist Γ W S y ≤ k ↔ y ∈ ball Γ W S k := by
  unfold ldist
  constructor
  · intro h
    by_contra hy
    have hsub : List.range (k + 1) ⊆
        (List.range W.length).filter fun t ↦ !(ball Γ W S t).contains y := by
      intro t ht
      rw [List.mem_range] at ht
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨by omega, fun ht' ↦ hy (ball_mono (by omega) ht')⟩
    have := (List.nodup_range).subperm hsub |>.length_le
    rw [List.length_range] at this
    omega
  · intro h
    have hsub : ((List.range W.length).filter fun t ↦ !(ball Γ W S t).contains y) ⊆
        List.range k := by
      intro t ht
      simp only [List.mem_filter, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true,
        List.contains_eq_mem, decide_eq_false_iff_not] at ht
      rw [List.mem_range]
      by_contra hkt
      exact ht.2 (ball_mono (by omega) h)
    exact ((List.nodup_range.filter _).subperm hsub).length_le.trans (by simp)

/-- Below `|W|`, `ldist ≤ k` means a walk of length at most `k` to `S`. -/
theorem ldist_le_iff_walk {Γ : EdgeList} {W S : List ℕ} {y k : ℕ} (hk : k < W.length) :
    ldist Γ W S y ≤ k ↔
      y ∈ W ∧ ∃ x ∈ S, x ∈ W ∧ ∃ p : (gr Γ W).Walk y x, p.length ≤ k :=
  (ldist_le_iff hk).trans mem_ball

/-- A walk of length `k` gives `ldist ≤ k`. -/
theorem ldist_le_of_walk {Γ : EdgeList} {W S : List ℕ} {x y : ℕ} (hy : y ∈ W) (hx : x ∈ S)
    (p : (gr Γ W).Walk y x) : ldist Γ W S y ≤ p.length := by
  by_cases hk : p.length < W.length
  · have hxW : x ∈ W := mem_of_walk p hy x p.end_mem_support
    exact (ldist_le_iff_walk hk).2 ⟨hy, x, hx, hxW, p, le_rfl⟩
  · exact (ldist_le_length _ _ _ _).trans (by omega)

/-- A path of `gr Γ W` from a vertex of `W` has fewer than `|W|` edges. -/
theorem length_lt_of_isPath {Γ : EdgeList} {W : List ℕ} {x y : ℕ} {p : (gr Γ W).Walk y x}
    (hp : p.IsPath) (hy : y ∈ W) : p.length < W.length := by
  have hsub : p.support ⊆ W := fun v hv ↦ mem_of_walk p hy v hv
  have h1 := (hp.support_nodup.subperm hsub).length_le
  have h2 := p.length_support
  have h3 : W.dedup.length ≤ W.length := List.dedup_sublist W |>.length_le
  have h4 := (hp.support_nodup.subperm (fun v hv ↦ List.mem_dedup.2 (hsub hv))).length_le
  omega

/-- `ldist < |W|` exactly when `y ∈ W` is reachable from a vertex of `S` in `W`. -/
theorem ldist_lt_length_iff {Γ : EdgeList} {W S : List ℕ} {y : ℕ} :
    ldist Γ W S y < W.length ↔ y ∈ W ∧ ∃ x ∈ S, x ∈ W ∧ (gr Γ W).Reachable y x := by
  constructor
  · intro h
    obtain ⟨hy, x, hx, hxW, p, -⟩ := (ldist_le_iff_walk h).1 le_rfl
    exact ⟨hy, x, hx, hxW, p.reachable⟩
  · rintro ⟨hy, x, hx, -, hr⟩
    classical
    obtain ⟨p⟩ := hr
    have hp := p.bypass_isPath
    exact (ldist_le_of_walk (Γ := Γ) (S := S) hy hx p.bypass).trans_lt
      (length_lt_of_isPath hp hy)

theorem ldist_eq_length_of_not_mem {Γ : EdgeList} {W S : List ℕ} {y : ℕ} (hy : y ∉ W) :
    ldist Γ W S y = W.length := by
  refine le_antisymm (ldist_le_length _ _ _ _) ?_
  by_contra h
  exact hy ((ldist_lt_length_iff (Γ := Γ) (S := S)).1 (by omega)).1

theorem ldist_self {Γ : EdgeList} {W : List ℕ} {x : ℕ} (hx : x ∈ W) : ldist Γ W [x] x = 0 :=
  Nat.le_zero.1 ((ldist_le_of_walk hx (List.mem_singleton_self x) SimpleGraph.Walk.nil).trans
    (by simp))

/-- From a set, the distance is at most that from any of its vertices. -/
theorem ldist_le_of_mem {Γ : EdgeList} {W S : List ℕ} {x y : ℕ} (hx : x ∈ S) :
    ldist Γ W S y ≤ ldist Γ W [x] y := by
  by_cases h : ldist Γ W [x] y < W.length
  · obtain ⟨hy, x', hx', hxW, p, hp⟩ := (ldist_le_iff_walk h).1 le_rfl
    rw [List.mem_singleton] at hx'
    subst hx'
    exact (ldist_le_of_walk hy hx p).trans hp
  · exact (ldist_le_length _ _ _ _).trans (by omega)

/-- Some vertex of `S` realizes the distance from `S`. -/
theorem exists_ldist_eq {Γ : EdgeList} {W S : List ℕ} {y : ℕ} (h : ldist Γ W S y < W.length) :
    ∃ x ∈ S, x ∈ W ∧ ldist Γ W [x] y = ldist Γ W S y := by
  obtain ⟨hy, x, hx, hxW, p, hp⟩ := (ldist_le_iff_walk h).1 le_rfl
  refine ⟨x, hx, hxW, le_antisymm ?_ (ldist_le_of_mem hx)⟩
  exact (ldist_le_of_walk hy (List.mem_singleton_self x) p).trans hp

/-- Two numbers with the same upper bounds are equal. -/
theorem eq_of_forall_le_iff' {a b : ℕ} (h : ∀ k, a ≤ k ↔ b ≤ k) : a = b :=
  le_antisymm ((h b).2 le_rfl) ((h a).1 le_rfl)

/-- The capped distance is symmetric. -/
theorem ldist_comm (Γ : EdgeList) (W : List ℕ) (x y : ℕ) :
    ldist Γ W [x] y = ldist Γ W [y] x := by
  refine eq_of_forall_le_iff' fun k ↦ ?_
  by_cases hk : k < W.length
  · rw [ldist_le_iff_walk hk, ldist_le_iff_walk hk]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hy, hx, p, hp⟩
      exact ⟨hx, hy, p.reverse, by simpa using hp⟩
    · rintro ⟨hx, hy, p, hp⟩
      exact ⟨hy, hx, p.reverse, by simpa using hp⟩
  · constructor <;> intro _ <;> exact (ldist_le_length _ _ _ _).trans (by omega)

/-- **The triangle inequality** for the capped distance. -/
theorem ldist_triangle (Γ : EdgeList) (W S : List ℕ) (y z : ℕ) :
    ldist Γ W S z ≤ ldist Γ W S y + ldist Γ W [y] z := by
  by_cases h : ldist Γ W S y + ldist Γ W [y] z < W.length
  · obtain ⟨hy, x, hx, hxW, p, hp⟩ := (ldist_le_iff_walk (k := ldist Γ W S y)
      (by omega)).1 le_rfl
    obtain ⟨hz, y', hy', -, p', hp'⟩ := (ldist_le_iff_walk (k := ldist Γ W [y] z)
      (by omega)).1 le_rfl
    rw [List.mem_singleton] at hy'
    subst hy'
    exact (ldist_le_of_walk hz hx (p'.append p)).trans (by simp; omega)
  · exact (ldist_le_length _ _ _ _).trans (by omega)

/-- Adjacent vertices are at distance at most one. -/
theorem ldist_le_one_of_adj {Γ : EdgeList} {W : List ℕ} {x y : ℕ} (h : (gr Γ W).Adj y x) :
    ldist Γ W [x] y ≤ 1 :=
  (ldist_le_of_walk (mem_of_gr_adj_left h) (List.mem_singleton_self x)
    (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)).trans (by simp)

/-- **Distances are Mathlib's** for reachable vertices of `W`. -/
theorem ldist_eq_dist {Γ : EdgeList} {W : List ℕ} {x y : ℕ} (hy : y ∈ W)
    (hr : (gr Γ W).Reachable y x) : ldist Γ W [x] y = (gr Γ W).dist y x := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  refine le_antisymm (hp ▸ ldist_le_of_walk hy (List.mem_singleton_self x) p) ?_
  have hlt : ldist Γ W [x] y < W.length :=
    ldist_lt_length_iff.2 ⟨hy, x, List.mem_singleton_self x, ?_, hr⟩
  · obtain ⟨-, x', hx', -, q, hq⟩ := (ldist_le_iff_walk hlt).1 le_rfl
    rw [List.mem_singleton] at hx'
    subst hx'
    exact (SimpleGraph.dist_le q).trans hq
  · obtain ⟨q⟩ := hr
    exact mem_of_walk q hy x q.end_mem_support

/-! ### Shortest paths -/

/-- The step `nextOn` goes one closer to `y` when `c` is not `y` but reachable. -/
theorem nextOn_spec {Γ : EdgeList} {W : List ℕ} {y c k : ℕ} (hc : ldist Γ W [y] c = k + 1)
    (hlt : k + 1 < W.length) :
    (gr Γ W).Adj c (nextOn Γ W y c) ∧ ldist Γ W [y] (nextOn Γ W y c) = k := by
  -- a neighbor at distance `k` exists
  obtain ⟨hcW, y', hy', hyW, p, hp⟩ := (ldist_le_iff_walk hlt).1 hc.le
  rw [List.mem_singleton] at hy'
  subst hy'
  cases p with
  | nil =>
    have := ldist_self (Γ := Γ) hcW
    omega
  | cons h p =>
    rename_i w
    have hw : ldist Γ W [y'] w ≤ k := by
      have := ldist_le_of_walk (mem_of_gr_adj_right h) (List.mem_singleton_self y') p
      simp at hp
      omega
    have key : ∀ u, (gr Γ W).Adj c u → k ≤ ldist Γ W [y'] u := by
      intro u hu
      have h1 := ldist_triangle Γ W [y'] u c
      have h2 := ldist_le_one_of_adj hu
      omega
    have hex : ∃ u ∈ nbrsIn Γ W c, (ldist Γ W [y'] u + 1 == ldist Γ W [y'] c) = true := by
      refine ⟨w, mem_nbrsIn.2 ⟨mem_of_gr_adj_right h, (gr_adj.1 h).2.2⟩, ?_⟩
      have := key w h
      simp only [beq_iff_eq]
      omega
    obtain ⟨u, hu⟩ : ∃ u, (nbrsIn Γ W c).find?
        (fun w ↦ ldist Γ W [y'] w + 1 == ldist Γ W [y'] c) = some u := by
      cases hf : (nbrsIn Γ W c).find? (fun w ↦ ldist Γ W [y'] w + 1 == ldist Γ W [y'] c) with
      | none =>
        rw [List.find?_eq_none] at hf
        obtain ⟨u, hu, hu'⟩ := hex
        exact absurd hu' (hf u hu)
      | some u => exact ⟨u, rfl⟩
    have hmem := List.mem_of_find?_eq_some hu
    have hval := List.find?_some hu
    unfold nextOn
    rw [hu, Option.getD_some]
    rw [mem_nbrsIn] at hmem
    refine ⟨gr_adj.2 ⟨hcW, hmem.1, hmem.2⟩, ?_⟩
    simp only [beq_iff_eq] at hval
    omega

/-- The descent from `c` at distance `k` from `y`. -/
theorem descend_spec {Γ : EdgeList} {W : List ℕ} {y : ℕ} (hy : y ∈ W) :
    ∀ (k c : ℕ), ldist Γ W [y] c = k → k < W.length →
      (descend Γ W y k c).head? = some c ∧ (descend Γ W y k c).getLast? = some y ∧
      (descend Γ W y k c).IsChain (gr Γ W).Adj ∧ (descend Γ W y k c).length = k + 1 ∧
      (∀ v ∈ descend Γ W y k c, ldist Γ W [y] v ≤ k ∧ v ∈ W) ∧ (descend Γ W y k c).Nodup
  | 0, c, hc, hlt => by
    have hc' : c ∈ ball Γ W [y] 0 := (ldist_le_iff hlt).1 hc.le
    rw [ball_zero] at hc'
    simp only [List.mem_filter, List.contains_eq_mem, List.mem_singleton,
      decide_eq_true_eq] at hc'
    obtain ⟨hcW, rfl⟩ := hc'
    simp [descend, hc, hcW]
  | k + 1, c, hc, hlt => by
    obtain ⟨hadj, hnext⟩ := nextOn_spec hc hlt
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := descend_spec hy k (nextOn Γ W y c) hnext (by omega)
    have hcW : c ∈ W := mem_of_gr_adj_left hadj
    refine ⟨by simp [descend], ?_, ?_, ?_, ?_, ?_⟩
    · simp only [descend]
      rw [List.getLast?_cons, h2]
      rfl
    · simp only [descend]
      cases hd : descend Γ W y k (nextOn Γ W y c) with
      | nil => simp [hd] at h4
      | cons a l =>
        rw [hd] at h1
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        rw [hd] at h3
        exact List.IsChain.cons_cons hadj h3
    · simp [descend, h4]
    · intro v hv
      simp only [descend, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨hc.le, hcW⟩
      · have := h5 v hv
        exact ⟨by omega, this.2⟩
    · simp only [descend]
      refine List.nodup_cons.2 ⟨fun hmem ↦ ?_, h6⟩
      have := (h5 c hmem).1
      omega

/-- **Shortest paths**: from `x` to a vertex `y` of `W` reachable from it, `spath` is a
duplicate-free chain from `x` to `y` with `ldist + 1` vertices, all in `W`. -/
theorem spath_spec {Γ : EdgeList} {W : List ℕ} {x y : ℕ} (hy : y ∈ W)
    (hr : ldist Γ W [y] x < W.length) :
    (spath Γ W x y).head? = some x ∧ (spath Γ W x y).getLast? = some y ∧
      (spath Γ W x y).IsChain (gr Γ W).Adj ∧
      (spath Γ W x y).length = ldist Γ W [y] x + 1 ∧
      (∀ v ∈ spath Γ W x y, v ∈ W) ∧ (spath Γ W x y).Nodup := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := descend_spec hy _ x rfl hr
  exact ⟨h1, h2, h3, h4, fun v hv ↦ (h5 v hv).2, h6⟩

/-! ### Path edges -/

@[simp] theorem pathEdges_nil : pathEdges [] = [] := rfl

@[simp] theorem pathEdges_singleton (a : ℕ) : pathEdges [a] = [] := rfl

@[simp] theorem pathEdges_cons_cons (a b : ℕ) (l : List ℕ) :
    pathEdges (a :: b :: l) = (a, b) :: pathEdges (b :: l) := rfl

/-- A list is a chain exactly when its consecutive pairs are related. -/
theorem isChain_iff_pathEdges {R : ℕ → ℕ → Prop} :
    ∀ {l : List ℕ}, l.IsChain R ↔ ∀ p ∈ pathEdges l, R p.1 p.2
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.isChain_cons_cons, pathEdges_cons_cons, isChain_iff_pathEdges]
    simp

theorem mem_of_mem_pathEdges {l : List ℕ} {p : ℕ × ℕ} (h : p ∈ pathEdges l) :
    p.1 ∈ l ∧ p.2 ∈ l := by
  unfold pathEdges at h
  exact ⟨List.of_mem_zip h |>.1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

theorem length_pathEdges (l : List ℕ) : (pathEdges l).length = l.length - 1 := by
  simp [pathEdges]

/-- `sameE` is equality of the unordered pairs. -/
theorem sameE_iff {e f : ℕ × ℕ} : sameE e f = true ↔ s(e.1, e.2) = s(f.1, f.2) := by
  rw [Sym2.eq_iff]
  simp [sameE]

theorem onPath_iff {p : List ℕ} {e : ℕ × ℕ} :
    onPath p e = true ↔ ∃ f ∈ pathEdges p, s(e.1, e.2) = s(f.1, f.2) := by
  simp [onPath, sameE_iff]

/-! ### Edge sets -/

/-- The edges of an edge list, as a finite set of unordered pairs (loops ignored). -/
def eset (E : EdgeList) : Finset (Sym2 ℕ) :=
  ((E.filter fun p ↦ p.1 ≠ p.2).map fun p ↦ s(p.1, p.2)).toFinset

theorem mk_mem_eset {E : EdgeList} {a b : ℕ} : s(a, b) ∈ eset E ↔ (toGraph E).Adj a b := by
  rw [toGraph_adj]
  simp only [eset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.exists]
  constructor
  · rintro ⟨c, d, ⟨hm, hne⟩, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hne, Or.inl hm⟩
    · exact ⟨hne.symm, Or.inr hm⟩
  · rintro ⟨hne, hm | hm⟩
    · exact ⟨a, b, ⟨hm, hne⟩, rfl⟩
    · exact ⟨b, a, ⟨hm, hne.symm⟩, Sym2.eq_swap⟩

theorem coe_eset (E : EdgeList) : (eset E : Set (Sym2 ℕ)) = (toGraph E).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | _ a b => simp [mk_mem_eset]

theorem eset_mono {E E' : EdgeList} (h : ∀ p ∈ E, p ∈ E') : eset E ⊆ eset E' := by
  intro e he
  simp only [eset, List.mem_toFinset, List.mem_map, List.mem_filter] at he ⊢
  obtain ⟨p, ⟨hp, hne⟩, rfl⟩ := he
  exact ⟨p, ⟨h p hp, hne⟩, rfl⟩

theorem toGraph_mono {E E' : EdgeList} (h : ∀ p ∈ E, p ∈ E') : toGraph E ≤ toGraph E' := by
  intro a b hab
  rw [← mk_mem_eset] at hab ⊢
  exact eset_mono h hab

theorem eset_append (E E' : EdgeList) : eset (E ++ E') = eset E ∪ eset E' := by
  ext e
  simp [eset, List.filter_append]

/-- The code's edge count is the number of distinct edges. -/
theorem ecount_eq (E : EdgeList) : ecount E = (eset E).card := by
  unfold ecount eset
  have hL : (E.filter fun p ↦ decide (p.1 ≠ p.2)) = E.filter fun p ↦ p.1 != p.2 :=
    List.filter_congr fun p _ ↦ by rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne]
  rw [hL, ← List.card_toFinset]
  set L := E.filter fun p ↦ p.1 != p.2
  have himg : (L.map fun p ↦ s(p.1, p.2)).toFinset =
      (L.map nrm).toFinset.image fun p ↦ s(p.1, p.2) := by
    ext e
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    have : s((nrm p).1, (nrm p).2) = s(p.1, p.2) := by
      simp only [nrm]
      rcases le_total p.1 p.2 with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]
    rw [this]
  rw [himg, Finset.card_image_of_injOn]
  intro p hp p' hp' h
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp hp'
  obtain ⟨a, -, rfl⟩ := hp
  obtain ⟨b, -, rfl⟩ := hp'
  simp only [nrm] at h ⊢
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · have := min_le_max (a := a.1) (b := a.2)
    have := min_le_max (a := b.1) (b := b.2)
    ext <;> simp only <;> omega

/-- **A forest on `V` has at most `|V| - 1` edges.** -/
theorem card_eset_add_one_le {E : EdgeList} {V : List ℕ} (hE : EIn E V)
    (hac : (toGraph E).IsAcyclic) (hV : V ≠ []) : (eset E).card + 1 ≤ V.toFinset.card := by
  set s : Set ℕ := (V.toFinset : Set ℕ)
  have hne : Nonempty s := by
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil V hV
    exact ⟨⟨v, by simp [s, hv]⟩⟩
  have h1 := (hac.induce s).ncard_edgeSet_add_one_le_card
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at h1
  rw [SimpleGraph.edgeSet_induce] at h1
  have hinj : Function.Injective (Sym2.map (Subtype.val : s → ℕ)) :=
    Sym2.map.injective Subtype.val_injective
  have hrange : (toGraph E).edgeSet ⊆ Set.range (Sym2.map (Subtype.val : s → ℕ)) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, toGraph_adj] at he
      obtain ⟨-, hm | hm⟩ := he
      · exact ⟨s(⟨a, by simp [s, (hE _ hm).1]⟩, ⟨b, by simp [s, (hE _ hm).2]⟩), rfl⟩
      · exact ⟨s(⟨a, by simp [s, (hE _ hm).2]⟩, ⟨b, by simp [s, (hE _ hm).1]⟩), rfl⟩
  have h2 : (Sym2.map (Subtype.val : s → ℕ) ⁻¹' (toGraph E).edgeSet).ncard =
      (toGraph E).edgeSet.ncard := by
    rw [← Set.ncard_image_of_injective _ hinj, Set.image_preimage_eq_of_subset hrange]
  rw [h2, ← coe_eset, Set.ncard_coe_finset] at h1
  exact h1

/-! ### Trees -/

/-- Two vertices of a chain are linked. -/
theorem chain_reachable {H : SimpleGraph ℕ} :
    ∀ {l : List ℕ}, l.IsChain H.Adj → ∀ a ∈ l, ∀ b ∈ l, H.Reachable a b
  | [], _, a, ha, _, _ => by simp at ha
  | [c], _, a, ha, b, hb => by
    simp only [List.mem_singleton] at ha hb
    subst ha hb
    rfl
  | c :: d :: l, h, a, ha, b, hb => by
    rw [List.isChain_cons_cons] at h
    have ih := chain_reachable h.2
    have key : ∀ a ∈ c :: d :: l, H.Reachable c a := by
      intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · rfl
      · exact h.1.reachable.trans (ih d (by simp) a ha)
    exact (key a ha).symm.trans (key b hb)

/-- **`T` is a tree of `G`**: duplicate-free vertices of `G`, edges of `G` with both ends in
`T.V`, acyclic, and connected on `T.V`. -/
structure IsTr (G : MGraph) (T : Tr) : Prop where
  nodup : T.V.Nodup
  sub : ∀ v ∈ T.V, v ∈ G.verts
  ne : T.V ≠ []
  ein : EIn T.E T.V
  gadj : ∀ p ∈ T.E, (toGraph G.edges).Adj p.1 p.2
  acyc : (toGraph T.E).IsAcyclic
  conn : ∀ x ∈ T.V, ∀ y ∈ T.V, (toGraph T.E).Reachable x y

/-- The vertices reachable along the edges `E` from a vertex of `V`, when the edges lie inside
`V`, are in `V`. -/
theorem mem_of_reachable {E : EdgeList} {V : List ℕ} (hE : EIn E V) {x y : ℕ} (hx : x ∈ V)
    (h : (toGraph E).Reachable x y) : y ∈ V := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons h p ih =>
    obtain ⟨-, hm | hm⟩ := toGraph_adj.1 h
    · exact ih (hE _ hm).2
    · exact ih (hE _ hm).1

/-- Edges inside a list lie inside any larger list. -/
theorem EIn.mono {E : EdgeList} {V V' : List ℕ} (h : EIn E V) (hV : ∀ v ∈ V, v ∈ V') :
    EIn E V' := fun p hp ↦ ⟨hV _ (h p hp).1, hV _ (h p hp).2⟩

namespace IsTr

variable {G : MGraph} {T : Tr}

theorem ein_verts (hT : IsTr G T) : EIn T.E G.verts := hT.ein.mono hT.sub

theorem gr_eq (hT : IsTr G T) : gr T.E G.verts = toGraph T.E := Decomp.gr_eq hT.ein_verts

theorem mem_of_reachable' (hT : IsTr G T) {x y : ℕ} (hx : x ∈ T.V)
    (h : (toGraph T.E).Reachable x y) : y ∈ T.V := mem_of_reachable hT.ein hx h

/-- The tree distance between two vertices of a tree is below `|V(G)|`. -/
theorem tdist_lt (hT : IsTr G T) {x y : ℕ} (hx : x ∈ T.V) (hy : y ∈ T.V) :
    tdist G T.E x y < G.verts.length := by
  unfold tdist
  refine ldist_lt_length_iff.2 ⟨hT.sub y hy, x, List.mem_singleton_self x, hT.sub x hx, ?_⟩
  rw [hT.gr_eq]
  exact hT.conn y hy x hx

/-- **The tree path**: a duplicate-free chain of the tree from `x` to `y` with `tdist x y + 1`
vertices, all in `T.V`. -/
theorem tpath_spec (hT : IsTr G T) {x y : ℕ} (hx : x ∈ T.V) (hy : y ∈ T.V) :
    (tpath G T.E x y).head? = some x ∧ (tpath G T.E x y).getLast? = some y ∧
      (tpath G T.E x y).IsChain (toGraph T.E).Adj ∧
      (tpath G T.E x y).length = tdist G T.E x y + 1 ∧
      (∀ v ∈ tpath G T.E x y, v ∈ T.V) ∧ (tpath G T.E x y).Nodup := by
  have hlt := hT.tdist_lt hy hx
  unfold tdist at hlt
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := spath_spec (Γ := T.E) (W := G.verts) (x := x)
    (hT.sub y hy) hlt
  rw [hT.gr_eq] at h3
  refine ⟨h1, h2, h3, ?_, ?_, h6⟩
  · rw [tpath, h4, tdist, ldist_comm]
  · intro v hv
    have hx' : x ∈ tpath G T.E x y := List.mem_of_mem_head? h1
    have : (toGraph T.E).Reachable x v := chain_reachable h3 x hx' v hv
    exact hT.mem_of_reachable' hx this

end IsTr

/-- **Paths in an acyclic graph are unique**: two duplicate-free chains with the same ends are
equal. -/
theorem chain_unique {H : SimpleGraph ℕ} (hH : H.IsAcyclic) {l₁ l₂ : List ℕ}
    (h₁ : l₁.IsChain H.Adj) (h₂ : l₂.IsChain H.Adj) (n₁ : l₁.Nodup) (n₂ : l₂.Nodup)
    (hh : l₁.head? = l₂.head?) (hl : l₁.getLast? = l₂.getLast?) : l₁ = l₂ := by
  by_cases e₁ : l₁ = []
  · subst e₁
    exact (List.head?_eq_none_iff.1 hh.symm).symm
  have e₂ : l₂ ≠ [] := fun h ↦ e₁ (List.head?_eq_none_iff.1 (by rw [hh, h]; rfl))
  have hhd : l₁.head e₁ = l₂.head e₂ := by
    rw [List.head?_eq_some_head e₁, List.head?_eq_some_head e₂] at hh
    exact Option.some.inj hh
  have hlt : l₁.getLast e₁ = l₂.getLast e₂ := by
    rw [List.getLast?_eq_some_getLast e₁, List.getLast?_eq_some_getLast e₂] at hl
    exact Option.some.inj hl
  let w₁ := SimpleGraph.Walk.ofSupport l₁ e₁ h₁
  let w₂ := (SimpleGraph.Walk.ofSupport l₂ e₂ h₂).copy hhd.symm hlt.symm
  have p₁ : w₁.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa [w₁] using n₁)
  have p₂ : w₂.IsPath := SimpleGraph.Walk.IsPath.mk' (by simpa [w₂] using n₂)
  have := (hH.subsingleton_path _ _).elim ⟨w₁, p₁⟩ ⟨w₂, p₂⟩
  have := congrArg (fun p ↦ p.val.support) this
  simpa [w₁, w₂] using this

/-- The search distance can only drop in a larger graph. -/
theorem ldist_anti {Γ Γ' : EdgeList} {W S : List ℕ} {y : ℕ} (h : gr Γ W ≤ gr Γ' W) :
    ldist Γ' W S y ≤ ldist Γ W S y := by
  by_cases hk : ldist Γ W S y < W.length
  · obtain ⟨hy, x, hx, -, p, hp⟩ := (ldist_le_iff_walk hk).1 le_rfl
    exact (ldist_le_of_walk hy hx (p.mapLe h)).trans (by simpa using hp)
  · exact (ldist_le_length _ _ _ _).trans (by omega)

/-- A graph of an edge list whose pairs are edges of `E'` lies inside the graph of `E'`. -/
theorem toGraph_le_of {E E' : EdgeList} (h : ∀ p ∈ E, (toGraph E').Adj p.1 p.2) :
    toGraph E ≤ toGraph E' := by
  intro a b hab
  obtain ⟨-, hm | hm⟩ := toGraph_adj.1 hab
  · exact h _ hm
  · exact (h _ hm).symm

theorem gr_mono {E E' : EdgeList} {W : List ℕ} (h : toGraph E ≤ toGraph E') :
    gr E W ≤ gr E' W := by
  intro a b hab
  rw [gr_adj] at hab ⊢
  exact ⟨hab.1, hab.2.1, h hab.2.2⟩

/-- **The tree distance is at least the distance in `G`.** -/
theorem IsTr.gdist_le_tdist {G : MGraph} {T : Tr} (hT : IsTr G T) (x y : ℕ) :
    gdist G x y ≤ tdist G T.E x y :=
  ldist_anti (gr_mono (toGraph_le_of hT.gadj))

/-! ### The graph `G` -/

section MGraphBridge

variable {G : MGraph}

theorem ein_of_wf (hG : G.WF) : EIn G.edges G.verts :=
  fun p hp ↦ ⟨(hG.2 p hp).1, (hG.2 p hp).2.1⟩

theorem gr_eq_of_wf (hG : G.WF) : gr G.edges G.verts = toGraph G.edges := gr_eq (ein_of_wf hG)

/-- In a well-formed graph, adjacency of `toGraph` is that of `MGraph`. -/
theorem toGraph_adj_iff (hG : G.WF) {u v : ℕ} : (toGraph G.edges).Adj u v ↔ G.Adj u v := by
  rw [toGraph_adj]
  constructor
  · rintro ⟨-, hm | hm⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 hm
      exact ⟨i, Or.inr hi⟩
  · rintro ⟨e, he | he⟩
    · have hm : (u, v) ∈ G.edges := he ▸ List.get_mem _ _
      exact ⟨(hG.2 _ hm).2.2, Or.inl hm⟩
    · have hm : (v, u) ∈ G.edges := he ▸ List.get_mem _ _
      exact ⟨fun h ↦ (hG.2 _ hm).2.2 h.symm, Or.inr hm⟩

/-- In a connected well-formed graph, all vertices are reachable along the edges. -/
theorem reachable_of_connected (hG : G.WF) (hc : G.IsConnected) {u v : ℕ} (hu : u ∈ G.verts)
    (hv : v ∈ G.verts) : (toGraph G.edges).Reachable u v := by
  have h := hc u hu v hv
  clear hu hv
  induction h with
  | rel a b hab =>
    obtain ⟨e, -, he⟩ := hab
    have hm : (a, b) ∈ G.edges := he ▸ List.get_mem _ _
    exact (toGraph_adj.2 ⟨(hG.2 _ hm).2.2, Or.inl hm⟩).reachable
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In a connected well-formed graph, distances are below `|V(G)|`. -/
theorem gdist_lt (hG : G.WF) (hc : G.IsConnected) {x y : ℕ} (hx : x ∈ G.verts)
    (hy : y ∈ G.verts) : gdist G x y < G.verts.length := by
  unfold gdist
  refine ldist_lt_length_iff.2 ⟨hy, x, List.mem_singleton_self x, hx, ?_⟩
  rw [gr_eq_of_wf hG]
  exact reachable_of_connected hG hc hy hx

/-- **Shortest paths of `G`**. -/
theorem gpath_spec (hG : G.WF) (hc : G.IsConnected) {x y : ℕ} (hx : x ∈ G.verts)
    (hy : y ∈ G.verts) :
    (gpath G x y).head? = some x ∧ (gpath G x y).getLast? = some y ∧
      (gpath G x y).IsChain (toGraph G.edges).Adj ∧
      (gpath G x y).length = gdist G x y + 1 ∧
      (∀ v ∈ gpath G x y, v ∈ G.verts) ∧ (gpath G x y).Nodup := by
  have hlt := gdist_lt hG hc hy hx
  unfold gdist at hlt
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spath_spec (Γ := G.edges) (x := x) hy hlt
  rw [gr_eq_of_wf hG] at h3
  exact ⟨h1, h2, h3, by rw [gpath, h4, gdist, ldist_comm], h5, h6⟩

end MGraphBridge

/-! ### Interior vertices of chains -/

/-- A consecutive pair of a list is a path edge. -/
theorem mem_pathEdges_append (l₁ l₂ : List ℕ) (a b : ℕ) :
    (a, b) ∈ pathEdges (l₁ ++ a :: b :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons c l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons d l₁ => simpa using Or.inr ih

/-- An entry of a list other than its first and last entries sits between two distinct entries
(in a duplicate-free list), both consecutive to it. -/
theorem exists_nbrs_of_interior {l : List ℕ} {v : ℕ} (hv : v ∈ l) (hn : l.Nodup)
    (hh : l.head? ≠ some v) (hl : l.getLast? ≠ some v) :
    ∃ a b, a ≠ b ∧ (a, v) ∈ pathEdges l ∧ (v, b) ∈ pathEdges l := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hv
  have e₁ : l₁ ≠ [] := by rintro rfl; simp at hh
  obtain ⟨b, l₂, rfl⟩ : ∃ b l₂', l₂ = b :: l₂' := by
    cases l₂ with
    | nil => simp at hl
    | cons b l₂ => exact ⟨b, l₂, rfl⟩
  have hsplit : l₁ = l₁.dropLast ++ [l₁.getLast e₁] := (List.dropLast_append_getLast e₁).symm
  set a := l₁.getLast e₁
  rw [hsplit] at hn ⊢
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro hab
    rw [List.append_assoc, List.singleton_append, List.nodup_append] at hn
    have := hn.2.1
    rw [List.nodup_cons] at this
    exact this.1 (by simp [hab])
  · have := mem_pathEdges_append l₁.dropLast (b :: l₂) a v
    simpa using this
  · have := mem_pathEdges_append (l₁.dropLast ++ [a]) l₂ v b
    simpa using this

/-- Consecutive entries of a chain are related. -/
theorem chain_rel {R : ℕ → ℕ → Prop} {l : List ℕ} (h : l.IsChain R)
    {p : ℕ × ℕ} (hp : p ∈ pathEdges l) : R p.1 p.2 :=
  isChain_iff_pathEdges.1 h p hp

/-! ### `span` -/

section Span

variable {G : MGraph} {E : EdgeList} {Z : List ℕ}

theorem mem_span_V {v : ℕ} :
    v ∈ (span G E Z).V ↔ v ∈ G.verts ∧ ∃ z ∈ Z, v ∈ tpath G E (Z.headD 0) z := by
  simp [span, spanPaths]

theorem mem_span_E {e : ℕ × ℕ} :
    e ∈ (span G E Z).E ↔ e ∈ E ∧ ∃ z ∈ Z, onPath (tpath G E (Z.headD 0) z) e = true := by
  simp [span, spanPaths]

theorem span_E_sublist : (span G E Z).E.Sublist E := List.filter_sublist

/-- **`span`** (§9.1): from an acyclic edge list of `G` in which all of `Z` is reachable from its
first vertex, `span` is a tree containing `Z`, with edges among the given ones, and whose vertices
outside `Z` have degree at least two (its leaves are in `Z`). -/
theorem span_spec (hGn : G.verts.Nodup) (hE : EIn E G.verts)
    (hg : ∀ p ∈ E, (toGraph G.edges).Adj p.1 p.2) (hac : (toGraph E).IsAcyclic) (hZ : Z ≠ [])
    (hZV : ∀ z ∈ Z, z ∈ G.verts) (hr : ∀ z ∈ Z, (toGraph E).Reachable (Z.headD 0) z) :
    IsTr G (span G E Z) ∧ (∀ z ∈ Z, z ∈ (span G E Z).V) ∧
      ∀ v ∈ (span G E Z).V, v ∉ Z → 2 ≤ deg G (span G E Z).E v := by
  set z0 := Z.headD 0 with hz0def
  have hz0 : z0 ∈ Z := by
    cases Z with
    | nil => exact absurd rfl hZ
    | cons a l => simp [z0]
  -- the paths
  have hpath : ∀ z ∈ Z, (tpath G E z0 z).head? = some z0 ∧
      (tpath G E z0 z).getLast? = some z ∧ (tpath G E z0 z).IsChain (toGraph E).Adj ∧
      (∀ v ∈ tpath G E z0 z, v ∈ G.verts) ∧ (tpath G E z0 z).Nodup := by
    intro z hz
    have hlt : ldist E G.verts [z] z0 < G.verts.length := by
      refine ldist_lt_length_iff.2 ⟨hZV z0 hz0, z, List.mem_singleton_self z, hZV z hz, ?_⟩
      rw [gr_eq hE]
      exact hr z hz
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := spath_spec (Γ := E) (x := z0) (hZV z hz) hlt
    rw [gr_eq hE] at h3
    exact ⟨h1, h2, h3, h5, h6⟩
  -- the paths are chains of the span
  have hchain : ∀ z ∈ Z, (tpath G E z0 z).IsChain (toGraph (span G E Z).E).Adj := by
    intro z hz
    refine isChain_iff_pathEdges.2 fun f hf ↦ ?_
    have hadj := chain_rel (hpath z hz).2.2.1 hf
    obtain ⟨hne, hm | hm⟩ := toGraph_adj.1 hadj
    · refine toGraph_adj.2 ⟨hne, Or.inl (mem_span_E.2 ⟨hm, z, hz, onPath_iff.2 ⟨f, hf, rfl⟩⟩)⟩
    · refine toGraph_adj.2 ⟨hne, Or.inr (mem_span_E.2 ⟨hm, z, hz, onPath_iff.2 ⟨f, hf, ?_⟩⟩)⟩
      exact Sym2.eq_swap
  have hVmem : ∀ v ∈ (span G E Z).V, (toGraph (span G E Z).E).Reachable z0 v := by
    intro v hv
    obtain ⟨-, z, hz, hvz⟩ := mem_span_V.1 hv
    exact chain_reachable (hchain z hz) z0 (List.mem_of_mem_head? (hpath z hz).1) v hvz
  have hZsub : ∀ z ∈ Z, z ∈ (span G E Z).V :=
    fun z hz ↦ mem_span_V.2 ⟨hZV z hz, z, hz, List.mem_of_mem_getLast? (hpath z hz).2.1⟩
  refine ⟨⟨hGn.filter _, fun v hv ↦ (mem_span_V.1 hv).1, ?_, ?_, ?_, ?_, ?_⟩, hZsub, ?_⟩
  · exact List.ne_nil_of_mem (hZsub z0 hz0)
  · intro e he
    obtain ⟨-, z, hz, hon⟩ := mem_span_E.1 he
    obtain ⟨f, hf, hef⟩ := onPath_iff.1 hon
    have hf' := mem_of_mem_pathEdges hf
    have hin : ∀ w ∈ tpath G E z0 z, w ∈ (span G E Z).V :=
      fun w hw ↦ mem_span_V.2 ⟨(hpath z hz).2.2.2.1 w hw, z, hz, hw⟩
    rcases Sym2.eq_iff.1 hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1 ▸ hin _ hf'.1, h2 ▸ hin _ hf'.2⟩
    · exact ⟨h1 ▸ hin _ hf'.2, h2 ▸ hin _ hf'.1⟩
  · exact fun p hp ↦ hg p (mem_span_E.1 hp).1
  · exact hac.anti (toGraph_mono fun p hp ↦ (mem_span_E.1 hp).1)
  · exact fun x hx y hy ↦ (hVmem x hx).symm.trans (hVmem y hy)
  · intro v hv hvZ
    obtain ⟨hvV, z, hz, hvz⟩ := mem_span_V.1 hv
    obtain ⟨h1, h2, -, h5, h6⟩ := hpath z hz
    have hne1 : (tpath G E z0 z).head? ≠ some v := by
      rw [h1]
      intro h
      exact hvZ (Option.some.inj h ▸ hz0)
    have hne2 : (tpath G E z0 z).getLast? ≠ some v := by
      rw [h2]
      intro h
      exact hvZ (Option.some.inj h ▸ hz)
    obtain ⟨a, b, hab, ha, hb⟩ := exists_nbrs_of_interior hvz h6 hne1 hne2
    have hc := hchain z hz
    exact two_le_degIn (h5 a (mem_of_mem_pathEdges ha).1) (h5 b (mem_of_mem_pathEdges hb).2)
      (chain_rel hc ha).symm (chain_rel hc hb) hab

end Span

/-! ### Positions in lists -/

theorem mem_pathEdges_iff {l : List ℕ} {a b : ℕ} :
    (a, b) ∈ pathEdges l ↔ ∃ t, l[t]? = some a ∧ l[t + 1]? = some b := by
  unfold pathEdges
  rw [List.mem_iff_getElem?]
  simp only [List.getElem?_zip_eq_some, List.getElem?_tail]

theorem seg_getElem? (l : List ℕ) (i j t : ℕ) (ht : t ≤ j - i) :
    (seg l i j)[t]? = l[i + t]? := by
  unfold seg
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]

theorem length_seg_le (l : List ℕ) (i j : ℕ) : (seg l i j).length ≤ j - i + 1 := by
  unfold seg
  simp

theorem length_seg {l : List ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    (seg l i j).length = j - i + 1 := by
  unfold seg
  simp
  omega

theorem seg_isChain {R : ℕ → ℕ → Prop} {l : List ℕ} (h : l.IsChain R) (i j : ℕ) :
    (seg l i j).IsChain R := (h.drop i).take _

theorem seg_nodup {l : List ℕ} (h : l.Nodup) (i j : ℕ) : (seg l i j).Nodup :=
  (h.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)

theorem seg_head? {l : List ℕ} (i j : ℕ) : (seg l i j).head? = l[i]? := by
  rw [List.head?_eq_getElem?, seg_getElem? l i j 0 (Nat.zero_le _)]
  rfl

theorem seg_getLast? {l : List ℕ} {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    (seg l i j).getLast? = l[j]? := by
  rw [List.getLast?_eq_getElem?, length_seg hij hj, seg_getElem? l i j _ (by omega)]
  congr 1
  omega

/-- The edges of a list, by positions. -/
theorem mem_eset_pathEdges {l : List ℕ} {e : Sym2 ℕ} :
    e ∈ eset (pathEdges l) ↔
      ∃ t a b, l[t]? = some a ∧ l[t + 1]? = some b ∧ a ≠ b ∧ e = s(a, b) := by
  simp only [eset, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, hne⟩, rfl⟩
    obtain ⟨t, ha, hb⟩ := mem_pathEdges_iff.1 hab
    exact ⟨t, a, b, ha, hb, hne, rfl⟩
  · rintro ⟨t, a, b, ha, hb, hne, rfl⟩
    exact ⟨a, b, ⟨mem_pathEdges_iff.2 ⟨t, ha, hb⟩, hne⟩, rfl⟩

theorem card_eset_pathEdges_le (l : List ℕ) : (eset (pathEdges l)).card ≤ l.length - 1 := by
  unfold eset
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map, ← length_pathEdges]
  exact List.filter_sublist.length_le

theorem card_eset_seg_le (l : List ℕ) (i j : ℕ) : (eset (pathEdges (seg l i j))).card ≤ j - i :=
  (card_eset_pathEdges_le _).trans (by have := length_seg_le l i j; omega)

/-- In a duplicate-free list, equal entries sit at equal positions. -/
theorem eq_of_getElem?_eq {l : List ℕ} (hl : l.Nodup) {s t v : ℕ} (hs : l[s]? = some v)
    (ht : l[t]? = some v) : s = t := by
  rw [List.getElem?_eq_some_iff] at hs ht
  obtain ⟨hs, rfl⟩ := hs
  obtain ⟨ht, h⟩ := ht
  exact (hl.getElem_inj_iff).1 h.symm

/-! ### Runs -/

/-- An entry of `P` other than its ends. -/
def IsInner (P : List ℕ) (v : ℕ) : Prop := v ∈ P ∧ P.head? ≠ some v ∧ P.getLast? ≠ some v

/-- An entry at a position strictly inside a duplicate-free list is inner. -/
theorem isInner_of_getElem? {P : List ℕ} (hP : P.Nodup) {γ v : ℕ} (h : P[γ]? = some v)
    (h0 : 0 < γ) (h1 : γ + 1 < P.length) : IsInner P v := by
  refine ⟨List.mem_of_getElem? h, fun h' ↦ ?_, fun h' ↦ ?_⟩
  · rw [List.head?_eq_getElem?] at h'
    have := eq_of_getElem?_eq hP h h'
    omega
  · rw [List.getLast?_eq_getElem?] at h'
    have := eq_of_getElem?_eq hP h h'
    omega

/-- **Runs** (for Lemma 9.7): in an acyclic graph, the edges that a path `P` shares with a path `p`
lie on one stretch `p[i..j]` of `p` whose inner entries are inner entries of `P`. -/
theorem runs_sub {H : SimpleGraph ℕ} (hH : H.IsAcyclic) {P p : List ℕ}
    (hP : P.IsChain H.Adj) (hPn : P.Nodup) (hp : p.IsChain H.Adj) (hpn : p.Nodup) :
    ∃ i j, i ≤ j ∧ (∀ t v, i < t → t < j → p[t]? = some v → IsInner P v) ∧
      (i < j → j < p.length) ∧
      eset (pathEdges P) ∩ eset (pathEdges p) ⊆ eset (pathEdges (seg p i j)) := by
  classical
  set C := (Finset.range p.length).filter fun t ↦
    ∃ a b, p[t]? = some a ∧ p[t + 1]? = some b ∧ s(a, b) ∈ eset (pathEdges P) with hC
  have hmemC : ∀ e ∈ eset (pathEdges P) ∩ eset (pathEdges p), ∃ t ∈ C, ∃ a b,
      p[t]? = some a ∧ p[t + 1]? = some b ∧ a ≠ b ∧ e = s(a, b) := by
    intro e he
    rw [Finset.mem_inter] at he
    obtain ⟨t, a, b, ha, hb, hne, rfl⟩ := mem_eset_pathEdges.1 he.2
    refine ⟨t, ?_, a, b, ha, hb, hne, rfl⟩
    rw [hC, Finset.mem_filter, Finset.mem_range]
    exact ⟨(List.getElem?_eq_some_iff.1 ha).1, a, b, ha, hb, he.1⟩
  by_cases hne : C.Nonempty
  swap
  · refine ⟨0, 0, le_rfl, fun t v h1 h2 _ ↦ by omega, fun h ↦ by omega, fun e he ↦ ?_⟩
    obtain ⟨t, ht, -⟩ := hmemC e he
    exact absurd ⟨t, ht⟩ hne
  set i := C.min' hne
  set jm := C.max' hne
  have hi : i ∈ C := C.min'_mem hne
  have hjm : jm ∈ C := C.max'_mem hne
  have hij : i ≤ jm := C.min'_le _ hjm
  rw [hC, Finset.mem_filter] at hi hjm
  obtain ⟨-, u, u', hu, hu', hiP⟩ := hi
  obtain ⟨-, w', w, hw', hw, hjP⟩ := hjm
  have hjlt : jm + 1 < p.length := (List.getElem?_eq_some_iff.1 hw).1
  -- `u` and `w` are on `P`
  have huP : u ∈ P := by
    obtain ⟨t, a, b, ha, hb, -, he⟩ := mem_eset_pathEdges.1 hiP
    rcases Sym2.eq_iff.1 he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact List.mem_of_getElem? ha
    · exact List.mem_of_getElem? hb
  have hwP : w ∈ P := by
    obtain ⟨t, a, b, ha, hb, -, he⟩ := mem_eset_pathEdges.1 hjP
    rcases Sym2.eq_iff.1 he with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact List.mem_of_getElem? hb
    · exact List.mem_of_getElem? ha
  have huw : u ≠ w := by
    intro h
    subst h
    have := eq_of_getElem?_eq hpn hu hw
    omega
  set sp := seg p i (jm + 1)
  have hsp_len : sp.length = jm + 1 - i + 1 := length_seg (by omega) hjlt
  have hsp_head : sp.head? = some u := by rw [seg_head?]; exact hu
  have hsp_last : sp.getLast? = some w := by rw [seg_getLast? (by omega) hjlt]; exact hw
  -- the stretch of `P` between `u` and `w`
  obtain ⟨α, hα⟩ := List.mem_iff_getElem?.1 huP
  obtain ⟨β, hβ⟩ := List.mem_iff_getElem?.1 hwP
  have hαβ : α ≠ β := by
    intro h
    subst h
    exact huw (Option.some.inj (hα.symm.trans hβ))
  have hβlt : β < P.length := (List.getElem?_eq_some_iff.1 hβ).1
  have hαlt : α < P.length := (List.getElem?_eq_some_iff.1 hα).1
  have hinner : ∀ k v, 0 < k → k < jm + 1 - i → sp[k]? = some v → IsInner P v := by
    rcases Nat.lt_or_gt_of_ne hαβ with hlt | hlt
    · -- `P[α..β]` goes from `u` to `w`
      have heq : sp = seg P α β := by
        refine chain_unique hH (seg_isChain hp _ _) (seg_isChain hP _ _) (seg_nodup hpn _ _)
          (seg_nodup hPn _ _) ?_ ?_
        · rw [hsp_head, seg_head?, hα]
        · rw [hsp_last, seg_getLast? hlt.le hβlt, hβ]
      have hlen : jm + 1 - i = β - α := by
        have := congrArg List.length heq
        rw [hsp_len, length_seg hlt.le hβlt] at this
        omega
      intro k v hk0 hk1 hk
      rw [heq, seg_getElem? P α β k (by omega)] at hk
      exact isInner_of_getElem? hPn hk (by omega) (by omega)
    · -- `P[β..α]` reversed goes from `u` to `w`
      have hrev_chain : (seg P β α).reverse.IsChain H.Adj :=
        List.isChain_reverse.2 ((seg_isChain hP β α).imp fun a b h ↦ h.symm)
      have hrlen : (seg P β α).reverse.length = α - β + 1 := by
        rw [List.length_reverse, length_seg hlt.le hαlt]
      have hrget : ∀ k, k ≤ α - β → (seg P β α).reverse[k]? = P[α - k]? := by
        intro k hk
        rw [List.getElem?_reverse (by rw [length_seg hlt.le hαlt]; omega),
          length_seg hlt.le hαlt, seg_getElem? P β α _ (by omega)]
        congr 1
        omega
      have heq : sp = (seg P β α).reverse := by
        refine chain_unique hH (seg_isChain hp _ _) hrev_chain (seg_nodup hpn _ _)
          (List.nodup_reverse.2 (seg_nodup hPn _ _)) ?_ ?_
        · rw [hsp_head, List.head?_eq_getElem?, hrget 0 (Nat.zero_le _), Nat.sub_zero, hα]
        · rw [hsp_last, List.getLast?_eq_getElem?, hrlen, hrget _ (by omega)]
          rw [show α - (α - β + 1 - 1) = β by omega, hβ]
      have hlen : jm + 1 - i = α - β := by
        have := congrArg List.length heq
        rw [hsp_len, hrlen] at this
        omega
      intro k v hk0 hk1 hk
      rw [heq, hrget k (by omega)] at hk
      exact isInner_of_getElem? hPn hk (by omega) (by omega)
  refine ⟨i, jm + 1, by omega, ?_, fun _ ↦ hjlt, ?_⟩
  · intro t v h1 h2 hv
    refine hinner (t - i) v (by omega) (by omega) ?_
    rw [seg_getElem? p i (jm + 1) _ (by omega), show i + (t - i) = t by omega, hv]
  · intro e he
    obtain ⟨t, ht, a, b, ha, hb, hab, rfl⟩ := hmemC e he
    have hit : i ≤ t := C.min'_le _ ht
    have htj : t ≤ jm := C.le_max' _ ht
    refine mem_eset_pathEdges.2 ⟨t - i, a, b, ?_, ?_, hab, rfl⟩
    · rw [seg_getElem? p i (jm + 1) _ (by omega), show i + (t - i) = t by omega, ha]
    · rw [seg_getElem? p i (jm + 1) _ (by omega), show i + (t - i + 1) = t + 1 by omega, hb]

/-- **No violation**: on every tree path, a run with unmarked interior has at most
`2 d(x, y)` edges (the conclusion of the shortening, Lemma 9.6). -/
def RunFree (G : MGraph) (Z : List ℕ) (S : Tr) : Prop :=
  ∀ x ∈ S.V, ∀ y ∈ S.V, ∀ i j, i < j → j < (tpath G S.E x y).length →
    (∀ t, i < t → t < j → mkd G Z S.E ((tpath G S.E x y).getD t 0) = false) →
      j - i ≤ 2 * gdist G x y

/-- **The segment inequality** (Lemma 9.7): for a path `P` of the tree whose inner entries are
unmarked (a segment, or a stretch of one), and two vertices `x, y` of the tree, the tree path from
`x` to `y` shares at most `2 d(x, y)` edges with `P`. -/
theorem segment_bound {G : MGraph} {Z : List ℕ} {S : Tr} (hS : IsTr G S) (hrun : RunFree G Z S)
    {P : List ℕ} (hP : P.IsChain (toGraph S.E).Adj) (hPn : P.Nodup)
    (hPi : ∀ v, IsInner P v → mkd G Z S.E v = false) {x y : ℕ} (hx : x ∈ S.V) (hy : y ∈ S.V) :
    (eset (pathEdges P) ∩ eset (pathEdges (tpath G S.E x y))).card ≤ 2 * gdist G x y := by
  obtain ⟨-, -, hc, -, -, hn⟩ := hS.tpath_spec hx hy
  obtain ⟨i, j, hij, hin, hlt, hsub⟩ := runs_sub hS.acyc hP hPn hc hn
  refine (Finset.card_le_card hsub).trans ((card_eset_seg_le _ i j).trans ?_)
  rcases Nat.eq_or_lt_of_le hij with rfl | hij
  · simp
  · refine hrun x hx y hy i j hij (hlt hij) fun t h1 h2 ↦ ?_
    have ht : t < (tpath G S.E x y).length := by have := hlt hij; omega
    have hv : (tpath G S.E x y)[t]? = some ((tpath G S.E x y).getD t 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      rfl
    exact hPi _ (hin t _ h1 h2 hv)

end GraphicTSP.Decomp
