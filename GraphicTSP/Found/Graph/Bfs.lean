module

public import GraphicTSP.Found.Graph.Walk
public import GraphicTSP.Found.PolyTime.Basic
public import GraphicTSP.Found.ListGraph.PolyTime

/-!
# Breadth-first search, distances, shortest paths and components on `MGraph`

Breadth-first search (Lemma 2.20), for an edge selection `l : List Bool`
(aligned with `G.edges`, read by `G.edgeSet l`) and a list of sources `S`.

* **Selected adjacency** `G.adjSel l x y` (computed; `adjSel_iff`), and `G.allSel`, the selection
  of every edge.
* **Bounded reachability** `G.WithinBy P k x y`: a walk of at most `k` steps by edges satisfying
  `P` goes from `x` to `y` (`withinBy_zero`, `withinBy_succ_iff`, `WithinBy.trans`,
  `withinBy_iff_exists_isPathBy`, `withinBy_of_linked`).
* **Balls** `G.ball l k S`: `k` rounds of `ballStep` from the sources in `G.verts`; on a
  well-formed graph, the vertices within `k` selected steps of a source (`mem_ball`). Every ball is
  a filter of `G.verts` (`ball_eq_filter`), and balls grow with `k` (`ball_mono`).
* **Components**: `G.reachSel l S` (`G.card` rounds) is the set of vertices linked to a source
  (`mem_reachSel`); `compLabels` labels each vertex by the first vertex of its component in the
  order of `G.verts`: **`isCompLabelAlg_compLabels : IsCompLabelAlg compLabels`**. Linkage and
  connectivity by the selected edges are decided by `linkedSelB` and `connectedSelB`
  (`linkedSelB_iff`, `connectedSelB_iff : … ↔ G.ConnectedBy (G.edgeSet l)`).
* **Distances**: `G.distUpTo l M S v` counts the rounds `k < M` after which `v` is not yet reached:
  the distance from `S` capped at `M` (`distUpTo_le_iff`, `distUpTo_le_iff_withinBy`,
  `distUpTo_le_iff_exists_isPathBy`). The **truncated distance** `G.tdist M u v` (all edges, one
  source) is `min (G.dist u v) M` (`tdist_eq_min`, `tdist_eq_dist`) and `M` for unlinked vertices
  (`tdist_eq_of_not_linked`), where `G.dist u v` is the least number of steps of a path from `u`
  to `v` (`exists_pathFrom_length_dist`, `dist_add_one_le`, `dist_le_iff`, `dist_comm`,
  `dist_triangle`, `dist_le_dist_add_one`, `dist_lt_card`). The truncated distance is a metric on
  `G.verts` (`tdist_self`, `tdist_comm`, `tdist_triangle`) that changes by at most one along an
  edge (`tdist_le_tdist_add_one`); below `M` it is described by paths (`tdist_le_iff`).
* **Shortest paths**: `G.pathBack` walks back through the layers; `G.bfsPathSel l S v` is a
  shortest path from `S` to `v` by selected edges (`bfsPathSel_some`, `bfsPathSel_eq_none_iff`),
  and `bfsPath (G, u, v)` one from `u` to `v` by all edges:
  **`isShortestPathAlg_bfsPath : IsShortestPathAlg bfsPath`**, of length `G.dist u v + 1`
  (`bfsPath_length`).
* **Polynomial time** (namespace `PolyTime.Bfs`): composable `@[fun_prop]` certificates
  `adjSel'`, `ballStep'`, `ball'`, `reachSel'`, `distUpTo'`, `allSel'`, `tdist'`, `backN'`,
  `pathBack'`, `bfsPathSel'`, `bfsPath'`, `compLabel'`, `compLabels'`, `linkedSelB'`,
  `connectedSelB'`, and `shortcut'` (shortcutting a walk to a path, `Chain.shortcut` of
  `Found/Graph/Walk.lean`); the loops are certified with `iterate_bounded` (balls: sublists of
  `G.verts`) and `foldl_bounded` (the path, built from its end; the shortcut, whose states have no
  repetition).
-/

@[expose] public section

namespace GraphicTSP

namespace Bfs

/-- In a list of rounds, the rounds where a property that stops once it fails still holds are an
initial segment: there are at most `k` of them below `M` exactly when it fails at `k < M`. -/
theorem length_filter_range_le_iff {P : ℕ → Bool}
    (hP : ∀ i j, i ≤ j → P j = true → P i = true) {k M : ℕ} (hk : k < M) :
    ((List.range M).filter P).length ≤ k ↔ P k = false := by
  constructor
  · intro h
    by_contra hPk
    have hPk : P k = true := by simpa using hPk
    have hsub : List.range (k + 1) ⊆ (List.range M).filter P := by
      intro i hi
      rw [List.mem_range] at hi
      exact List.mem_filter.2 ⟨List.mem_range.2 (by omega), hP i k (by omega) hPk⟩
    have := List.nodup_range.length_le_of_subset hsub
    simp only [List.length_range] at this
    omega
  · intro hPk
    have hsub : (List.range M).filter P ⊆ List.range k := by
      intro j hj
      rw [List.mem_filter] at hj
      rw [List.mem_range]
      by_contra hkj
      have := hP k j (by omega) hj.2
      rw [hPk] at this
      exact Bool.false_ne_true this
    have := (List.nodup_range.filter P).length_le_of_subset hsub
    simpa using this

/-- A number that is at most `M` and agrees with `d` on all comparisons below `M` is
`min d M`. -/
theorem eq_min_of_forall_le_iff {t d M : ℕ} (ht : t ≤ M) (h : ∀ k < M, t ≤ k ↔ d ≤ k) :
    t = min d M := by
  rcases Nat.lt_or_ge t M with htM | htM
  · have h1 := (h t htM).1 le_rfl
    rcases Nat.lt_or_ge d M with hdM | hdM
    · have h2 := (h d hdM).2 le_rfl
      omega
    · omega
  · rcases Nat.lt_or_ge d M with hdM | hdM
    · have h2 := (h d hdM).2 le_rfl
      omega
    · omega

end Bfs

namespace MGraph

variable (G : MGraph)

/-! ### Selected edges -/

/-- The edge with index `i` is selected by `l` and joins `x` and `y`. -/
def selJoinsN (l : List Bool) (i x y : ℕ) : Bool :=
  l.getD i false && ((G.endsN i).1 == x && (G.endsN i).2 == y ||
    (G.endsN i).1 == y && (G.endsN i).2 == x)

/-- Some edge selected by `l` joins `x` and `y` (computed). -/
def adjSel (l : List Bool) (x y : ℕ) : Bool :=
  (List.range G.edges.length).any fun i ↦ G.selJoinsN l i x y

/-- The selection of every edge. -/
def allSel : List Bool := List.replicate G.edges.length true

variable {G}

/-- `adjSel` decides adjacency by the selected edges. -/
theorem adjSel_iff {l : List Bool} {x y : ℕ} :
    G.adjSel l x y = true ↔ G.AdjBy (G.edgeSet l) x y := by
  unfold adjSel selJoinsN AdjBy edgeSet Joins
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, hl, h⟩
    refine ⟨⟨i, hi⟩, hl, ?_⟩
    rw [← endsN_eq hi]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro ⟨⟨i, hi⟩, hl, h⟩
    refine ⟨i, hi, hl, ?_⟩
    rw [endsN_eq hi]
    rcases h with h | h <;> simp [h]

/-- Every edge is selected by `allSel`. -/
theorem edgeSet_allSel (e : G.Edge) : G.edgeSet G.allSel e := by
  simp [edgeSet, allSel, List.getD_eq_getElem?_getD, e.isLt]

theorem adjBy_allSel {x y : ℕ} : G.AdjBy (G.edgeSet G.allSel) x y ↔ G.Adj x y :=
  ⟨AdjBy.adj, fun h ↦ (adjBy_true.2 h).mono fun e _ ↦ edgeSet_allSel e⟩

theorem linked_allSel {u v : ℕ} :
    G.Linked (G.edgeSet G.allSel) u v ↔ G.Linked (fun _ ↦ True) u v :=
  ⟨fun h ↦ h.mono fun _ _ ↦ trivial, fun h ↦ h.mono fun e _ ↦ edgeSet_allSel e⟩

/-! ### Bounded reachability -/

variable (G) in
/-- A walk of at most `k` steps, by edges satisfying `P`, goes from `x` to `y`. -/
def WithinBy (P : G.Edge → Prop) (k x y : ℕ) : Prop :=
  ∃ w : List ℕ, w.IsChain (G.AdjBy P) ∧ w.head? = some x ∧ w.getLast? = some y ∧
    w.length ≤ k + 1

variable {P Q : G.Edge → Prop}

theorem WithinBy.refl (P : G.Edge → Prop) (k x : ℕ) : G.WithinBy P k x x :=
  ⟨[x], List.isChain_singleton x, rfl, rfl, by simp⟩

theorem withinBy_zero {x y : ℕ} : G.WithinBy P 0 x y ↔ x = y := by
  constructor
  · rintro ⟨w, -, hx, hy, hl⟩
    rcases w with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp at hx
    · simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hx hy
      rw [← hx, hy]
    · simp at hl
  · rintro rfl
    exact WithinBy.refl P 0 x

theorem WithinBy.mono {k k' x y : ℕ} (hk : k ≤ k') (h : G.WithinBy P k x y) :
    G.WithinBy P k' x y :=
  let ⟨w, hw, hx, hy, hl⟩ := h
  ⟨w, hw, hx, hy, by omega⟩

theorem WithinBy.mono_edges (hPQ : ∀ e, P e → Q e) {k x y : ℕ} (h : G.WithinBy P k x y) :
    G.WithinBy Q k x y :=
  let ⟨w, hw, hx, hy, hl⟩ := h
  ⟨w, hw.imp fun _ _ h ↦ h.mono hPQ, hx, hy, hl⟩

/-- One more step at the end. -/
theorem WithinBy.snoc {k x y z : ℕ} (h : G.WithinBy P k x y) (hyz : G.AdjBy P y z) :
    G.WithinBy P (k + 1) x z := by
  obtain ⟨w, hw, hx, hy, hl⟩ := h
  have hne : w ≠ [] := by rintro rfl; simp at hx
  refine ⟨w ++ [z], hw.append (List.isChain_singleton z) ?_, ?_, List.getLast?_concat, ?_⟩
  · intro a ha b hb
    simp only [hy, Option.mem_def, Option.some.injEq] at ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    subst ha hb
    exact hyz
  · rw [List.head?_append_of_ne_nil _ hne, hx]
  · simp only [List.length_append, List.length_singleton]
    omega

/-- A walk of at most `k + 1` steps has at most `k` steps or is a walk of at most `k` steps
followed by one step. -/
theorem withinBy_succ_iff {k x z : ℕ} :
    G.WithinBy P (k + 1) x z ↔ G.WithinBy P k x z ∨ ∃ y, G.WithinBy P k x y ∧ G.AdjBy P y z := by
  constructor
  · rintro ⟨w, hw, hx, hz, hl⟩
    by_cases hlk : w.length ≤ k + 1
    · exact Or.inl ⟨w, hw, hx, hz, hlk⟩
    · right
      rcases List.eq_nil_or_concat w with rfl | ⟨w', b, rfl⟩
      · simp at hx
      rw [List.concat_eq_append] at hw hx hz hl hlk
      have hb : b = z := by simpa using hz
      subst hb
      have hne : w' ≠ [] := by rintro rfl; simp at hlk
      obtain ⟨hw', -, hrel⟩ := List.isChain_append.1 hw
      refine ⟨w'.getLast hne, ⟨w', hw', ?_, List.getLast?_eq_some_getLast hne, ?_⟩, ?_⟩
      · rwa [List.head?_append_of_ne_nil _ hne] at hx
      · simp only [List.length_append, List.length_singleton] at hl
        omega
      · exact hrel _ (by simp [List.getLast?_eq_some_getLast hne]) _ (by simp)
  · rintro (h | ⟨y, h, hyz⟩)
    · exact h.mono (Nat.le_succ k)
    · exact h.snoc hyz

/-- Bounded walks compose. -/
theorem WithinBy.trans {k₁ k₂ x y z : ℕ} (h₁ : G.WithinBy P k₁ x y) (h₂ : G.WithinBy P k₂ y z) :
    G.WithinBy P (k₁ + k₂) x z := by
  induction k₂ generalizing z with
  | zero =>
    rw [withinBy_zero] at h₂
    subst h₂
    exact h₁
  | succ k ih =>
    rcases withinBy_succ_iff.1 h₂ with h | ⟨w, h, hwz⟩
    · exact (ih h).mono (by omega)
    · exact (ih h).snoc hwz

/-- The ends of a bounded walk are linked. -/
theorem WithinBy.linked {k x y : ℕ} (h : G.WithinBy P k x y) : G.Linked P x y :=
  let ⟨_, hw, hx, hy, _⟩ := h
  linked_of_chain hw hx hy

/-- Bounded walks shortcut to bounded paths. -/
theorem withinBy_iff_exists_isPathBy {k x y : ℕ} :
    G.WithinBy P k x y ↔
      ∃ p, G.IsPathBy P p ∧ p.head? = some x ∧ p.getLast? = some y ∧ p.length ≤ k + 1 := by
  constructor
  · rintro ⟨w, hw, hx, hy, hl⟩
    have hne : w ≠ [] := by rintro rfl; simp at hx
    obtain ⟨p, hp, hsub, hpx, hpy⟩ := exists_isPathBy_of_chain hw hne
    exact ⟨p, hp, hpx.trans hx, hpy.trans hy, hsub.length_le.trans hl⟩
  · rintro ⟨p, hp, hx, hy, hl⟩
    exact ⟨p, hp.2.2, hx, hy, hl⟩

/-- In a well-formed graph, a vertex linked to a vertex `x` of `G` is within `card - 1` steps. -/
theorem withinBy_of_linked (hG : G.WF) {x y : ℕ} (hx : x ∈ G.verts) (h : G.Linked P x y) :
    G.WithinBy P (G.card - 1) x y := by
  obtain ⟨p, hp, hpx, hpy⟩ := linked_iff_exists_isPathBy.1 h
  have hlen := hp.isPath.length_le_card hG fun a ha ↦ by
    rw [hpx, Option.mem_def, Option.some.injEq] at ha
    exact ha ▸ hx
  have hcard : 0 < G.card := List.length_pos_of_mem hx
  exact withinBy_iff_exists_isPathBy.2 ⟨p, hp, hpx, hpy, by omega⟩

/-- Bounded walks by all edges are bounded paths from `x` to `y`. -/
theorem withinBy_true_iff {k x y : ℕ} :
    G.WithinBy (fun _ ↦ True) k x y ↔ ∃ p, G.PathFrom [x] [y] p ∧ p.length ≤ k + 1 := by
  rw [withinBy_iff_exists_isPathBy]
  constructor
  · rintro ⟨p, hp, hx, hy, hl⟩
    exact ⟨p, hp.pathFrom hx hy, hl⟩
  · rintro ⟨p, hp, hl⟩
    exact ⟨p, hp.1.isPathBy, hp.head?_eq, hp.getLast?_eq, hl⟩

theorem withinBy_allSel_iff {k x y : ℕ} :
    G.WithinBy (G.edgeSet G.allSel) k x y ↔ G.WithinBy (fun _ ↦ True) k x y :=
  ⟨WithinBy.mono_edges fun _ _ ↦ trivial, WithinBy.mono_edges fun e _ ↦ edgeSet_allSel e⟩

/-! ### Balls -/

variable (G) in
/-- One round of the search: the vertices of `G` in `R` or joined to a vertex of `R` by a selected
edge. -/
def ballStep (l : List Bool) (R : List ℕ) : List ℕ :=
  G.verts.filter fun y ↦ R.contains y || R.any fun x ↦ G.adjSel l x y

variable (G) in
/-- The **ball** of radius `k` around the sources `S`: `k` rounds of `ballStep` from the vertices
of `G` in `S`. -/
def ball (l : List Bool) (k : ℕ) (S : List ℕ) : List ℕ :=
  (G.ballStep l)^[k] (G.verts.filter fun y ↦ S.contains y)

variable {l : List Bool} {S R : List ℕ}

theorem ball_zero : G.ball l 0 S = G.verts.filter fun y ↦ S.contains y := rfl

theorem ball_succ (k : ℕ) : G.ball l (k + 1) S = G.ballStep l (G.ball l k S) :=
  Function.iterate_succ_apply' _ _ _

theorem mem_ballStep {y : ℕ} :
    y ∈ G.ballStep l R ↔ y ∈ G.verts ∧ (y ∈ R ∨ ∃ x ∈ R, G.AdjBy (G.edgeSet l) x y) := by
  simp [ballStep, adjSel_iff]

theorem mem_ball_zero {y : ℕ} : y ∈ G.ball l 0 S ↔ y ∈ G.verts ∧ y ∈ S := by
  simp [ball_zero]

theorem mem_verts_of_mem_ball {k y : ℕ} (h : y ∈ G.ball l k S) : y ∈ G.verts := by
  cases k with
  | zero => exact (mem_ball_zero.1 h).1
  | succ k => rw [ball_succ] at h; exact (mem_ballStep.1 h).1

theorem ball_subset_succ (k : ℕ) : G.ball l k S ⊆ G.ball l (k + 1) S := fun _ hy ↦ by
  rw [ball_succ, mem_ballStep]
  exact ⟨mem_verts_of_mem_ball hy, Or.inl hy⟩

/-- Balls grow with the radius. -/
theorem ball_mono {k k' : ℕ} (h : k ≤ k') : G.ball l k S ⊆ G.ball l k' S := by
  induction k', h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ k' _ ih => exact fun y hy ↦ ball_subset_succ k' (ih hy)

/-- **The ball is the set of vertices within `k` selected steps of a source** (in a well-formed
graph). -/
theorem mem_ball (hG : G.WF) {k y : ℕ} :
    y ∈ G.ball l k S ↔ ∃ x ∈ S, x ∈ G.verts ∧ G.WithinBy (G.edgeSet l) k x y := by
  induction k generalizing y with
  | zero =>
    rw [mem_ball_zero]
    simp only [withinBy_zero]
    constructor
    · rintro ⟨hy, hS⟩
      exact ⟨y, hS, hy, rfl⟩
    · rintro ⟨x, hx, hxv, rfl⟩
      exact ⟨hxv, hx⟩
  | succ k ih =>
    rw [ball_succ, mem_ballStep]
    simp only [withinBy_succ_iff]
    constructor
    · rintro ⟨hy, hR | ⟨x, hx, hxy⟩⟩
      · obtain ⟨s, hs, hsv, hw⟩ := ih.1 hR
        exact ⟨s, hs, hsv, Or.inl hw⟩
      · obtain ⟨s, hs, hsv, hw⟩ := ih.1 hx
        exact ⟨s, hs, hsv, Or.inr ⟨x, hw, hxy⟩⟩
    · rintro ⟨s, hs, hsv, hw | ⟨x, hw, hxy⟩⟩
      · have hR := ih.2 ⟨s, hs, hsv, hw⟩
        exact ⟨mem_verts_of_mem_ball hR, Or.inl hR⟩
      · exact ⟨hxy.mem_right hG, Or.inr ⟨x, ih.2 ⟨s, hs, hsv, hw⟩, hxy⟩⟩

/-- A filter of `G.verts` is the filter of `G.verts` by its own members. -/
theorem filter_verts_eq (p : ℕ → Bool) :
    G.verts.filter p = G.verts.filter fun y ↦ (G.verts.filter p).contains y :=
  List.filter_congr fun y hy ↦ by simp [hy]

/-- Every ball is the filter of `G.verts` by its own members (so it lists vertices in the order
of `G.verts`). -/
theorem ball_eq_filter (k : ℕ) :
    G.ball l k S = G.verts.filter fun y ↦ (G.ball l k S).contains y := by
  cases k with
  | zero => exact filter_verts_eq _
  | succ k => rw [ball_succ]; exact filter_verts_eq _

theorem ball_sublist (k : ℕ) : (G.ball l k S).Sublist G.verts := by
  rw [ball_eq_filter]
  exact List.filter_sublist

/-! ### Components -/

variable (G) in
/-- The vertices linked to a source by the selected edges: `G.card` rounds of the search. -/
def reachSel (l : List Bool) (S : List ℕ) : List ℕ := G.ball l G.card S

/-- **Correctness of the search**: in a well-formed graph, `reachSel l S` is the set of vertices
linked to a source in `G` by the selected edges. -/
theorem mem_reachSel (hG : G.WF) {y : ℕ} :
    y ∈ G.reachSel l S ↔ ∃ x ∈ S, x ∈ G.verts ∧ G.Linked (G.edgeSet l) x y := by
  rw [reachSel, mem_ball hG]
  constructor
  · rintro ⟨x, hx, hxv, hw⟩
    exact ⟨x, hx, hxv, hw.linked⟩
  · rintro ⟨x, hx, hxv, hl⟩
    exact ⟨x, hx, hxv, (withinBy_of_linked hG hxv hl).mono (Nat.sub_le _ _)⟩

theorem reachSel_eq_filter :
    G.reachSel l S = G.verts.filter fun y ↦ (G.reachSel l S).contains y :=
  ball_eq_filter _

/-- Linked vertices have the same component. -/
theorem reachSel_eq_of_linked (hG : G.WF) {u v : ℕ} (hu : u ∈ G.verts) (hv : v ∈ G.verts)
    (h : G.Linked (G.edgeSet l) u v) : G.reachSel l [u] = G.reachSel l [v] := by
  have key : ∀ y, y ∈ G.reachSel l [u] ↔ y ∈ G.reachSel l [v] := by
    intro y
    simp only [mem_reachSel hG, List.mem_singleton, exists_eq_left, hu, hv, true_and]
    exact ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩
  rw [reachSel_eq_filter (S := [u]), reachSel_eq_filter (S := [v])]
  exact List.filter_congr fun y _ ↦ by simp [key y]

variable (G) in
/-- The label of `v`: the first vertex of its component, in the order of `G.verts`. -/
def compLabel (l : List Bool) (v : ℕ) : ℕ := (G.reachSel l [v]).headD 0

/-- A vertex is linked to its label. -/
theorem linked_compLabel (hG : G.WF) {v : ℕ} (hv : v ∈ G.verts) :
    G.Linked (G.edgeSet l) v (G.compLabel l v) := by
  have hmem : v ∈ G.reachSel l [v] :=
    (mem_reachSel hG).2 ⟨v, List.mem_singleton_self v, hv, Linked.refl _ _⟩
  have hl : G.compLabel l v ∈ G.reachSel l [v] := by
    unfold compLabel
    cases h : G.reachSel l [v] with
    | nil => rw [h] at hmem; simp at hmem
    | cons a t => simp
  obtain ⟨x, hx, -, hlink⟩ := (mem_reachSel hG).1 hl
  rw [List.mem_singleton] at hx
  exact hx ▸ hlink

/-- **Two vertices have the same label exactly when they are linked.** -/
theorem compLabel_eq_iff (hG : G.WF) {u v : ℕ} (hu : u ∈ G.verts) (hv : v ∈ G.verts) :
    G.compLabel l u = G.compLabel l v ↔ G.Linked (G.edgeSet l) u v := by
  constructor
  · intro h
    have h₁ := linked_compLabel (l := l) hG hu
    have h₂ := linked_compLabel (l := l) hG hv
    rw [h] at h₁
    exact h₁.trans h₂.symm
  · intro h
    unfold compLabel
    rw [reachSel_eq_of_linked hG hu hv h]

variable (G) in
/-- `u` and `v` are linked by the selected edges (computed). -/
def linkedSelB (l : List Bool) (u v : ℕ) : Bool := (G.reachSel l [u]).contains v

theorem linkedSelB_iff (hG : G.WF) {u v : ℕ} (hu : u ∈ G.verts) :
    G.linkedSelB l u v = true ↔ G.Linked (G.edgeSet l) u v := by
  unfold linkedSelB
  rw [List.contains_iff_mem, mem_reachSel hG]
  simp only [List.mem_singleton, exists_eq_left, hu, true_and]

variable (G) in
/-- The selected edges connect all vertices of `G` (computed). -/
def connectedSelB (l : List Bool) : Bool :=
  G.verts.all fun v ↦ (G.reachSel l (G.verts.take 1)).contains v

theorem connectedSelB_iff (hG : G.WF) :
    G.connectedSelB l = true ↔ G.ConnectedBy (G.edgeSet l) := by
  unfold connectedSelB
  rw [List.all_eq_true]
  have base : ∀ v ∈ G.verts, ∃ r, G.verts.take 1 = [r] ∧ r ∈ G.verts := by
    intro v hv
    obtain ⟨r, t, hrt⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hv)
    exact ⟨r, by rw [hrt]; rfl, by rw [hrt]; exact List.mem_cons_self⟩
  constructor
  · intro h u hu v hv
    obtain ⟨r, htake, -⟩ := base u hu
    have key : ∀ y, y ∈ G.verts → G.Linked (G.edgeSet l) r y := by
      intro y hy
      have hy' := h y hy
      rw [htake, List.contains_iff_mem, mem_reachSel hG] at hy'
      obtain ⟨x, hx, -, hl⟩ := hy'
      rw [List.mem_singleton] at hx
      exact hx ▸ hl
    exact (key u hu).symm.trans (key v hv)
  · intro h v hv
    obtain ⟨r, htake, hr⟩ := base v hv
    rw [htake, List.contains_iff_mem, mem_reachSel hG]
    exact ⟨r, List.mem_singleton_self r, hr, h r hr v hv⟩

end MGraph

/-- **Components** (Lemma 2.20): the label of each vertex of `G`, in the order of `G.verts`, for
the edge selection `l`. -/
def compLabels (x : MGraph × List Bool) : List ℕ := x.1.verts.map (x.1.compLabel x.2)

theorem compLabels_spec (G : MGraph) (l : List Bool) (hG : G.WF) :
    (compLabels (G, l)).length = G.verts.length ∧
      ∀ i j : ℕ, i < G.verts.length → j < G.verts.length →
        ((compLabels (G, l)).getD i 0 = (compLabels (G, l)).getD j 0 ↔
          G.Linked (G.edgeSet l) (G.verts.getD i 0) (G.verts.getD j 0)) := by
  refine ⟨by simp [compLabels], fun i j hi hj ↦ ?_⟩
  have hget : ∀ k, k < G.verts.length →
      (compLabels (G, l)).getD k 0 = G.compLabel l (G.verts.getD k 0) := by
    intro k hk
    simp [compLabels, List.getD_eq_getElem?_getD, hk]
  rw [hget i hi, hget j hj]
  refine MGraph.compLabel_eq_iff hG ?_ ?_ <;>
    simp [List.getD_eq_getElem?_getD, hi, hj, List.getElem_mem]

namespace MGraph

variable {G : MGraph} {l : List Bool} {S : List ℕ}

/-! ### Distances -/

variable (G) in
/-- The number of rounds `k < M` after which `v` is not in the ball around `S`: the distance from
`S` to `v` by the selected edges, capped at `M`. -/
def distUpTo (l : List Bool) (M : ℕ) (S : List ℕ) (v : ℕ) : ℕ :=
  ((List.range M).filter fun k ↦ !(G.ball l k S).contains v).length

theorem distUpTo_le {M : ℕ} {v : ℕ} : G.distUpTo l M S v ≤ M := by
  unfold distUpTo
  exact (List.length_filter_le _ _).trans (List.length_range ..).le

/-- **The capped distance**: below `M`, it is at most `k` exactly when `v` is in the ball of
radius `k`. -/
theorem distUpTo_le_iff {M k v : ℕ} (hk : k < M) :
    G.distUpTo l M S v ≤ k ↔ v ∈ G.ball l k S := by
  unfold distUpTo
  rw [Bfs.length_filter_range_le_iff _ hk]
  · simp
  · intro i j hij hj
    have hj' : v ∉ G.ball l j S := by simpa using hj
    have : v ∉ G.ball l i S := fun hi ↦ hj' (ball_mono hij hi)
    simpa using this

theorem mem_ball_distUpTo {M v : ℕ} (h : G.distUpTo l M S v < M) :
    v ∈ G.ball l (G.distUpTo l M S v) S :=
  (distUpTo_le_iff h).1 le_rfl

theorem not_mem_ball_of_lt_distUpTo {M k v : ℕ} (hk : k < G.distUpTo l M S v) :
    v ∉ G.ball l k S := fun h ↦ by
  have := (distUpTo_le_iff (hk.trans_le distUpTo_le)).2 h
  omega

variable (G) in
/-- The **distance** from `u` to `v`: the least number of steps of a path from `u` to `v` (`0` if
they are not linked). -/
noncomputable def dist (u v : ℕ) : ℕ := sInf {k | ∃ p, G.PathFrom [u] [v] p ∧ p.length = k + 1}

/-- Every path from `u` to `v` has at least `dist u v + 1` vertices. -/
theorem dist_add_one_le {u v : ℕ} {p : List ℕ} (hp : G.PathFrom [u] [v] p) :
    G.dist u v + 1 ≤ p.length := by
  have hne := hp.1.1
  have : G.dist u v ≤ p.length - 1 :=
    Nat.sInf_le ⟨p, hp, by have := List.length_pos_iff.2 hne; omega⟩
  have := List.length_pos_iff.2 hne
  omega

/-- Linked vertices are joined by a path with `dist u v + 1` vertices. -/
theorem exists_pathFrom_length_dist {u v : ℕ} (h : G.Linked (fun _ ↦ True) u v) :
    ∃ p, G.PathFrom [u] [v] p ∧ p.length = G.dist u v + 1 := by
  obtain ⟨p, hp⟩ := linked_true_iff_exists_pathFrom.1 h
  have hne : {k | ∃ p, G.PathFrom [u] [v] p ∧ p.length = k + 1}.Nonempty :=
    ⟨p.length - 1, p, hp, by have := List.length_pos_iff.2 hp.1.1; omega⟩
  exact Nat.sInf_mem hne

/-- Unlinked vertices have distance `0`. -/
theorem dist_eq_zero_of_not_linked {u v : ℕ} (h : ¬ G.Linked (fun _ ↦ True) u v) :
    G.dist u v = 0 := by
  have : {k | ∃ p, G.PathFrom [u] [v] p ∧ p.length = k + 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun _ ⟨_, hp, _⟩ ↦ h hp.linked
  unfold dist
  rw [this, Nat.sInf_empty]

/-- For linked vertices, the distance is at most `k` exactly when a walk of at most `k` steps joins
them. -/
theorem dist_le_iff {u v k : ℕ} (h : G.Linked (fun _ ↦ True) u v) :
    G.dist u v ≤ k ↔ G.WithinBy (fun _ ↦ True) k u v := by
  rw [withinBy_true_iff]
  constructor
  · intro hk
    obtain ⟨p, hp, hl⟩ := exists_pathFrom_length_dist h
    exact ⟨p, hp, by omega⟩
  · rintro ⟨p, hp, hl⟩
    have := dist_add_one_le hp
    omega

/-- A walk from `u` to `v` has at least `dist u v + 1` vertices. -/
theorem dist_add_one_le_of_chain {u v : ℕ} {w : List ℕ} (hw : w.IsChain G.Adj)
    (hu : w.head? = some u) (hv : w.getLast? = some v) : G.dist u v + 1 ≤ w.length := by
  obtain ⟨p, hp, hsub⟩ := exists_pathFrom_of_chain hw hu hv
  exact (dist_add_one_le hp).trans hsub.length_le

@[simp] theorem dist_self (u : ℕ) : G.dist u u = 0 := by
  have h : G.dist u u + 1 ≤ [u].length :=
    dist_add_one_le (pathFrom_singleton_iff.2 ⟨isPath_singleton u, rfl, rfl⟩)
  rw [List.length_singleton] at h
  omega

theorem dist_comm (u v : ℕ) : G.dist u v = G.dist v u := by
  have key : ∀ a b, G.Linked (fun _ ↦ True) a b → G.dist b a ≤ G.dist a b := by
    intro a b h
    obtain ⟨p, hp, hl⟩ := exists_pathFrom_length_dist h
    have := dist_add_one_le hp.reverse
    simp only [List.length_reverse] at this
    omega
  by_cases h : G.Linked (fun _ ↦ True) u v
  · exact le_antisymm (key v u h.symm) (key u v h)
  · rw [dist_eq_zero_of_not_linked h, dist_eq_zero_of_not_linked fun h' ↦ h h'.symm]

/-- The **triangle inequality** for linked vertices. -/
theorem dist_triangle {u v w : ℕ} (h₁ : G.Linked (fun _ ↦ True) u v)
    (h₂ : G.Linked (fun _ ↦ True) v w) : G.dist u w ≤ G.dist u v + G.dist v w :=
  (dist_le_iff (h₁.trans h₂)).2 (((dist_le_iff h₁).1 le_rfl).trans ((dist_le_iff h₂).1 le_rfl))

/-- Adjacent vertices are at distance at most one. -/
theorem Adj.dist_le_one {u v : ℕ} (h : G.Adj u v) : G.dist u v ≤ 1 := by
  have hw : G.WithinBy (fun _ ↦ True) 1 u v :=
    ⟨[u, v], List.isChain_pair.2 (adjBy_true.2 h), rfl, rfl, le_rfl⟩
  exact (dist_le_iff hw.linked).2 hw

theorem dist_eq_zero_iff {u v : ℕ} (h : G.Linked (fun _ ↦ True) u v) :
    G.dist u v = 0 ↔ u = v := by
  constructor
  · intro h0
    exact withinBy_zero.1 ((dist_le_iff h).1 h0.le)
  · rintro rfl
    exact dist_self u

/-- In a well-formed graph, the distance from a vertex of `G` to a linked vertex is less than the
number of vertices. -/
theorem dist_lt_card (hG : G.WF) {u v : ℕ} (hu : u ∈ G.verts) (h : G.Linked (fun _ ↦ True) u v) :
    G.dist u v < G.card := by
  have := (dist_le_iff h).2 (withinBy_of_linked hG hu h)
  have hcard : 0 < G.card := List.length_pos_of_mem hu
  omega

/-- The balls around one vertex of `G`, by all edges, are the balls of the distance. -/
theorem mem_ball_allSel_iff (hG : G.WF) {u v k : ℕ} (hu : u ∈ G.verts) :
    v ∈ G.ball G.allSel k [u] ↔ G.Linked (fun _ ↦ True) u v ∧ G.dist u v ≤ k := by
  rw [mem_ball hG]
  simp only [List.mem_singleton, exists_eq_left, hu, true_and, withinBy_allSel_iff]
  exact ⟨fun h ↦ ⟨h.linked, (dist_le_iff h.linked).2 h⟩, fun ⟨hl, hk⟩ ↦ (dist_le_iff hl).1 hk⟩

variable (G) in
/-- The **truncated distance** `min (dist u v) M` (`M` for unlinked vertices), computed by `M`
rounds of the search. -/
def tdist (M u v : ℕ) : ℕ := G.distUpTo G.allSel M [u] v

theorem tdist_le {M u v : ℕ} : G.tdist M u v ≤ M := distUpTo_le

/-- Below `M`, the truncated distance is at most `k` exactly when a path with at most `k` steps
joins `u` to `v`. -/
theorem tdist_le_iff (hG : G.WF) {M u v k : ℕ} (hu : u ∈ G.verts) (hk : k < M) :
    G.tdist M u v ≤ k ↔ ∃ p, G.PathFrom [u] [v] p ∧ p.length ≤ k + 1 := by
  unfold tdist
  rw [distUpTo_le_iff hk, mem_ball hG]
  simp only [List.mem_singleton, exists_eq_left, hu, true_and, withinBy_allSel_iff,
    withinBy_true_iff]

/-- **The truncated distance** of linked vertices is `min (dist u v) M`. -/
theorem tdist_eq_min (hG : G.WF) {M u v : ℕ} (hu : u ∈ G.verts)
    (h : G.Linked (fun _ ↦ True) u v) : G.tdist M u v = min (G.dist u v) M := by
  refine Bfs.eq_min_of_forall_le_iff tdist_le fun k hk ↦ ?_
  unfold tdist
  rw [distUpTo_le_iff hk, mem_ball_allSel_iff hG hu]
  exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨h, h'⟩⟩

/-- The truncated distance of unlinked vertices is `M`. -/
theorem tdist_eq_of_not_linked (hG : G.WF) {M u v : ℕ} (h : ¬ G.Linked (fun _ ↦ True) u v) :
    G.tdist M u v = M := by
  refine le_antisymm tdist_le (not_lt.1 fun hlt ↦ h ?_)
  have hmem := mem_ball_distUpTo hlt
  obtain ⟨x, hx, -, hw⟩ := (mem_ball hG).1 hmem
  rw [List.mem_singleton] at hx
  exact linked_allSel.1 (hx ▸ hw.linked)

/-- Below the cap, the truncated distance is the distance. -/
theorem tdist_eq_dist (hG : G.WF) {M u v : ℕ} (hu : u ∈ G.verts)
    (h : G.Linked (fun _ ↦ True) u v) (hM : G.dist u v ≤ M) : G.tdist M u v = G.dist u v := by
  rw [tdist_eq_min hG hu h]
  omega

/-- With a cap of at least the number of vertices, the truncated distance of linked vertices is
the distance. -/
theorem tdist_eq_dist_of_card_le (hG : G.WF) {M u v : ℕ} (hu : u ∈ G.verts)
    (h : G.Linked (fun _ ↦ True) u v) (hM : G.card ≤ M) : G.tdist M u v = G.dist u v :=
  tdist_eq_dist hG hu h ((dist_lt_card hG hu h).le.trans hM)

@[simp] theorem tdist_self {M u : ℕ} (hu : u ∈ G.verts) : G.tdist M u u = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Nat.le_zero.1 tdist_le
  · exact Nat.le_zero.1 ((distUpTo_le_iff hM).2 (mem_ball_zero.2 ⟨hu, List.mem_singleton_self u⟩))

theorem tdist_comm (hG : G.WF) {M u v : ℕ} (hu : u ∈ G.verts) (hv : v ∈ G.verts) :
    G.tdist M u v = G.tdist M v u := by
  by_cases h : G.Linked (fun _ ↦ True) u v
  · rw [tdist_eq_min hG hu h, tdist_eq_min hG hv h.symm, dist_comm]
  · rw [tdist_eq_of_not_linked hG h, tdist_eq_of_not_linked hG fun h' ↦ h h'.symm]

/-- The **triangle inequality** for the truncated distance. -/
theorem tdist_triangle (hG : G.WF) {M u v w : ℕ} (hu : u ∈ G.verts) (hv : v ∈ G.verts) :
    G.tdist M u w ≤ G.tdist M u v + G.tdist M v w := by
  have hle : G.tdist M u w ≤ M := tdist_le
  by_cases h₁ : G.Linked (fun _ ↦ True) u v
  · by_cases h₂ : G.Linked (fun _ ↦ True) v w
    · rw [tdist_eq_min hG hu (h₁.trans h₂), tdist_eq_min hG hu h₁, tdist_eq_min hG hv h₂]
      have := dist_triangle h₁ h₂
      omega
    · rw [tdist_eq_of_not_linked hG h₂]
      omega
  · rw [tdist_eq_of_not_linked hG h₁]
    omega

/-- The distance from `u` grows by at most one along an edge. -/
theorem dist_le_dist_add_one {u v w : ℕ} (h : G.Linked (fun _ ↦ True) u v) (hvw : G.Adj v w) :
    G.dist u w ≤ G.dist u v + 1 :=
  (dist_triangle h (adjBy_true.2 hvw).linked).trans (Nat.add_le_add_left hvw.dist_le_one _)

/-- The truncated distance from `u` grows by at most one along an edge. -/
theorem tdist_le_tdist_add_one (hG : G.WF) {M u v w : ℕ} (hu : u ∈ G.verts) (hvw : G.Adj v w) :
    G.tdist M u w ≤ G.tdist M u v + 1 := by
  have hv : v ∈ G.verts := hvw.mem_left hG
  have h1 : G.tdist M v w ≤ 1 := by
    rw [tdist_eq_min hG hv (adjBy_true.2 hvw).linked]
    have := hvw.dist_le_one
    omega
  have := tdist_triangle (M := M) (w := w) hG hu hv
  omega

/-- The capped distance from several sources, by walks of selected edges. -/
theorem distUpTo_le_iff_withinBy (hG : G.WF) {M k v : ℕ} (hk : k < M) :
    G.distUpTo l M S v ≤ k ↔ ∃ x ∈ S, x ∈ G.verts ∧ G.WithinBy (G.edgeSet l) k x v := by
  rw [distUpTo_le_iff hk, mem_ball hG]

/-- The capped distance from several sources, by paths of selected edges. -/
theorem distUpTo_le_iff_exists_isPathBy (hG : G.WF) {M k v : ℕ} (hk : k < M) :
    G.distUpTo l M S v ≤ k ↔ ∃ p, G.IsPathBy (G.edgeSet l) p ∧
      (∃ x, p.head? = some x ∧ x ∈ S ∧ x ∈ G.verts) ∧ p.getLast? = some v ∧
        p.length ≤ k + 1 := by
  rw [distUpTo_le_iff_withinBy hG hk]
  constructor
  · rintro ⟨x, hx, hxv, hw⟩
    obtain ⟨p, hp, hpx, hpv, hl⟩ := withinBy_iff_exists_isPathBy.1 hw
    exact ⟨p, hp, ⟨x, hpx, hx, hxv⟩, hpv, hl⟩
  · rintro ⟨p, hp, ⟨x, hpx, hx, hxv⟩, hpv, hl⟩
    exact ⟨x, hx, hxv, withinBy_iff_exists_isPathBy.2 ⟨p, hp, hpx, hpv, hl⟩⟩

/-! ### Shortest paths -/

variable (G) in
/-- A vertex of the ball of radius `k` joined to `x` by a selected edge (the first one in the order
of `G.verts`; `x` itself if there is none). -/
def backN (l : List Bool) (S : List ℕ) (k x : ℕ) : ℕ :=
  ((G.ball l k S).filter fun y ↦ G.adjSel l y x).headD x

variable (G) in
/-- The path from `S` to `v` back through the layers: `pathBack d v` ends with `v`, and its
previous vertex is taken in the ball of radius `d - 1`. -/
def pathBack (l : List Bool) (S : List ℕ) : ℕ → ℕ → List ℕ
  | 0, v => [v]
  | d + 1, v => pathBack l S d (G.backN l S d v) ++ [v]

/-- A vertex in the layer `k + 1` has a neighbor by a selected edge in the ball of radius `k`,
found by `backN`. -/
theorem backN_spec {k v : ℕ} (hv : v ∈ G.ball l (k + 1) S) (hk : v ∉ G.ball l k S) :
    G.backN l S k v ∈ G.ball l k S ∧ G.AdjBy (G.edgeSet l) (G.backN l S k v) v := by
  rw [ball_succ, mem_ballStep] at hv
  obtain ⟨-, hR | ⟨x, hx, hxv⟩⟩ := hv
  · exact absurd hR hk
  have hmem : x ∈ (G.ball l k S).filter fun y ↦ G.adjSel l y v :=
    List.mem_filter.2 ⟨hx, adjSel_iff.2 hxv⟩
  unfold backN
  cases h : (G.ball l k S).filter fun y ↦ G.adjSel l y v with
  | nil => rw [h] at hmem; simp at hmem
  | cons b t =>
    have hb : b ∈ (G.ball l k S).filter fun y ↦ G.adjSel l y v := by
      rw [h]
      exact List.mem_cons_self
    rw [List.headD_cons]
    have := List.mem_filter.1 hb
    exact ⟨this.1, adjSel_iff.1 this.2⟩

/-- **The path back through the layers.** For `v` in the layer `d` (in the ball of radius `d` and
in no smaller one), `pathBack d v` is a path by selected edges with `d + 1` vertices from a
source to `v`, inside the ball of radius `d`. -/
theorem pathBack_spec {d v : ℕ} (hv : v ∈ G.ball l d S) (hex : ∀ j < d, v ∉ G.ball l j S) :
    (G.pathBack l S d v).IsChain (G.AdjBy (G.edgeSet l)) ∧ (G.pathBack l S d v).Nodup ∧
      (G.pathBack l S d v).length = d + 1 ∧ (G.pathBack l S d v).getLast? = some v ∧
      (∃ a, (G.pathBack l S d v).head? = some a ∧ a ∈ S) ∧
      ∀ x ∈ G.pathBack l S d v, x ∈ G.ball l d S := by
  induction d generalizing v with
  | zero =>
    simp only [pathBack, List.isChain_singleton, List.nodup_singleton, List.length_singleton,
      List.getLast?_singleton, List.head?_cons, Option.some.injEq, exists_eq_left',
      List.mem_singleton, forall_eq, true_and]
    exact ⟨(mem_ball_zero.1 hv).2, hv⟩
  | succ d ih =>
    have hvd := hex d (Nat.lt_succ_self d)
    obtain ⟨hb, hbv⟩ := backN_spec hv hvd
    have hbex : ∀ j < d, G.backN l S d v ∉ G.ball l j S := by
      intro j hj hbj
      refine hex (j + 1) (by omega) ?_
      rw [ball_succ, mem_ballStep]
      exact ⟨mem_verts_of_mem_ball hv, Or.inr ⟨_, hbj, hbv⟩⟩
    obtain ⟨hc, hnd, hlen, hlast, ⟨a, ha, haS⟩, hin⟩ := ih hb hbex
    have hne : G.pathBack l S d (G.backN l S d v) ≠ [] := by
      rintro h
      rw [h] at hlen
      simp at hlen
    simp only [pathBack]
    refine ⟨hc.append (List.isChain_singleton v) ?_, ?_, ?_, List.getLast?_concat, ⟨a, ?_, haS⟩,
      ?_⟩
    · intro x hx y hy
      simp only [hlast, Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      exact hbv
    · refine hnd.append (List.nodup_singleton v) ?_
      intro x hx hxv
      rw [List.mem_singleton] at hxv
      exact hvd (hxv ▸ hin x hx)
    · simp [hlen]
    · rw [List.head?_append_of_ne_nil _ hne, ha]
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact ball_subset_succ d (hin x hx)
      · rw [List.mem_singleton] at hx
        exact hx ▸ hv

/-- `backN` returns a vertex of the ball or its fallback. -/
theorem backN_mem_or_eq (k x : ℕ) : G.backN l S k x ∈ G.ball l k S ∨ G.backN l S k x = x := by
  unfold backN
  cases h : (G.ball l k S).filter fun y ↦ G.adjSel l y x with
  | nil => exact Or.inr rfl
  | cons b t =>
    have hb : b ∈ (G.ball l k S).filter fun y ↦ G.adjSel l y x := by
      rw [h]
      exact List.mem_cons_self
    exact Or.inl (List.mem_filter.1 hb).1

variable (G) in
/-- One step of `pathBack` as a loop building the path from its end: prepend the vertex found by
`backN` from the current first vertex. -/
def pathBackStep (l : List Bool) (S : List ℕ) (v : ℕ) (p : List ℕ) (k : ℕ) : List ℕ :=
  G.backN l S k (p.headD v) :: p

theorem foldl_pathBackStep (v d x : ℕ) (q : List ℕ) :
    (List.range d).reverse.foldl (G.pathBackStep l S v) (x :: q) = G.pathBack l S d x ++ q := by
  induction d generalizing x q with
  | zero => simp [pathBack]
  | succ d ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    simp only [pathBackStep, List.headD_cons]
    rw [ih]
    simp [pathBack]

/-- `pathBack` as a left fold over the radii `d - 1, …, 0`. -/
theorem pathBack_eq_foldl (d v : ℕ) :
    G.pathBack l S d v = (List.range d).reverse.foldl (G.pathBackStep l S v) [v] := by
  rw [foldl_pathBackStep]
  simp

variable (G) in
/-- **Breadth-first search** from the sources `S` to `v` by the selected edges: a shortest path,
or `none` if `v` is not linked to a source. -/
def bfsPathSel (l : List Bool) (S : List ℕ) (v : ℕ) : Option (List ℕ) :=
  if (G.ball l G.card S).contains v then
    some (G.pathBack l S (G.distUpTo l (G.card + 1) S v) v)
  else none

/-- The search answers `none` exactly when no source of `G` is linked to `v`. -/
theorem bfsPathSel_eq_none_iff (hG : G.WF) {v : ℕ} :
    G.bfsPathSel l S v = none ↔ ¬ ∃ x ∈ S, x ∈ G.verts ∧ G.Linked (G.edgeSet l) x v := by
  rw [← mem_reachSel hG, reachSel]
  unfold bfsPathSel
  split_ifs with h
  · simp only [false_iff, not_not]
    simpa using h
  · simpa using h

/-- **Correctness of breadth-first search**: a path by selected edges from a source to `v`, with
the least number of vertices among all such paths. -/
theorem bfsPathSel_some (hG : G.WF) {v : ℕ} {p : List ℕ} (h : G.bfsPathSel l S v = some p) :
    G.IsPathBy (G.edgeSet l) p ∧ (∃ a, p.head? = some a ∧ a ∈ S) ∧ p.getLast? = some v ∧
      ∀ q, G.IsPathBy (G.edgeSet l) q → (∀ a ∈ q.head?, a ∈ S) → q.getLast? = some v →
        p.length ≤ q.length := by
  unfold bfsPathSel at h
  split_ifs at h with hv
  rw [Option.some.injEq] at h
  subst h
  have hv : v ∈ G.ball l G.card S := by simpa using hv
  set d := G.distUpTo l (G.card + 1) S v with hd
  have hdc : d ≤ G.card := (distUpTo_le_iff (Nat.lt_succ_self _)).2 hv
  have hvd : v ∈ G.ball l d S := mem_ball_distUpTo (by omega)
  have hex : ∀ j < d, v ∉ G.ball l j S := fun j hj ↦ not_mem_ball_of_lt_distUpTo hj
  obtain ⟨hc, hnd, hlen, hlast, hhead, -⟩ := pathBack_spec hvd hex
  refine ⟨⟨fun h ↦ by simp [h] at hlen, hnd, hc⟩, hhead, hlast, fun q hq hqS hqv ↦ ?_⟩
  rw [hlen]
  have hvG : v ∈ G.verts := mem_verts_of_mem_ball hv
  obtain ⟨s, hs, hsS⟩ : ∃ s, q.head? = some s ∧ s ∈ S := by
    cases h : q.head? with
    | none => exact absurd (List.head?_eq_none_iff.1 h) hq.1
    | some s => exact ⟨s, rfl, hqS s h⟩
  have hsG : s ∈ G.verts := by
    rcases Nat.lt_or_ge q.length 2 with h2 | h2
    · obtain ⟨y, rfl⟩ : ∃ y, q = [y] := by
        match q, hq.1, h2 with
        | [y], _, _ => exact ⟨y, rfl⟩
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hs hqv
      rw [← hs, hqv]
      exact hvG
    · exact chain_mem_verts_of_two_le hG hq.isPath.2.2 h2 s (List.mem_of_mem_head? hs)
  have hw : G.WithinBy (G.edgeSet l) (q.length - 1) s v :=
    ⟨q, hq.2.2, hs, hqv, by omega⟩
  have hmem : v ∈ G.ball l (q.length - 1) S := (mem_ball hG).2 ⟨s, hsS, hsG, hw⟩
  have hdq : d ≤ q.length - 1 := by
    rcases Nat.lt_or_ge (q.length - 1) (G.card + 1) with hlt | hge
    · exact (distUpTo_le_iff hlt).2 hmem
    · omega
  have := List.length_pos_iff.2 hq.1
  omega

end MGraph

/-- **Shortest paths** (Lemma 2.20): breadth-first search from `u` to `v` by all edges. -/
def bfsPath (x : MGraph × ℕ × ℕ) : Option (List ℕ) := x.1.bfsPathSel x.1.allSel [x.2.1] x.2.2

namespace MGraph

variable {G : MGraph}

/-- A path found by `bfsPath` is a shortest path from `u` to `v`. -/
theorem bfsPath_some (hG : G.WF) {u v : ℕ} {p : List ℕ} (h : bfsPath (G, u, v) = some p) :
    G.PathFrom [u] [v] p ∧ ∀ q, G.PathFrom [u] [v] q → p.length ≤ q.length := by
  have h' : G.bfsPathSel G.allSel [u] v = some p := h
  obtain ⟨hp, ⟨a, ha, haS⟩, hlast, hmin⟩ := bfsPathSel_some hG h'
  rw [List.mem_singleton] at haS
  subst haS
  refine ⟨⟨hp.isPath, fun b hb ↦ ?_, fun b hb ↦ ?_⟩, fun q hq ↦ ?_⟩
  · rw [ha, Option.mem_def, Option.some.injEq] at hb
    simp [hb]
  · rw [hlast, Option.mem_def, Option.some.injEq] at hb
    simp [hb]
  · refine hmin q ((isPathBy_true.2 hq.1).mono fun e _ ↦ edgeSet_allSel e) hq.2.1 ?_
    exact hq.getLast?_eq

/-- `bfsPath` answers `none` exactly when `u` and `v` are not linked (for a vertex `u` of a
well-formed graph). -/
theorem bfsPath_eq_none_iff (hG : G.WF) {u v : ℕ} (hu : u ∈ G.verts) :
    bfsPath (G, u, v) = none ↔ ¬ G.Linked (fun _ ↦ True) u v := by
  unfold bfsPath
  rw [bfsPathSel_eq_none_iff hG]
  simp only [List.mem_singleton, exists_eq_left, hu, true_and, linked_allSel]

/-- A path found by `bfsPath` has `dist u v + 1` vertices. -/
theorem bfsPath_length (hG : G.WF) {u v : ℕ} {p : List ℕ} (h : bfsPath (G, u, v) = some p) :
    p.length = G.dist u v + 1 := by
  obtain ⟨hp, hmin⟩ := bfsPath_some hG h
  obtain ⟨q, hq, hql⟩ := exists_pathFrom_length_dist hp.linked
  have := hmin q hq
  have := dist_add_one_le hp
  omega

end MGraph

/-! ### Polynomial time -/

namespace PolyTime.Bfs

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- A multigraph with an edge selection. -/
abbrev encGraphSel : MGraph × List Bool ↪ List Bool := encPair encMGraph (encList encBool)

theorem selJoinsN_polytime : ComputableInPolyTime
    (fun p : (MGraph × List Bool) × ℕ × ℕ × ℕ ↦ p.1.1.selJoinsN p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encGraphSel (encPair encUnary (encPair encUnary encUnary))) encBool := by
  unfold MGraph.selJoinsN
  simp only [getD_eq_getDB]
  polytime

@[fun_prop] theorem selJoinsN' {f : α → MGraph} {g : α → List Bool} {i x y : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hi : ComputableInPolyTime i input encUnary) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).selJoinsN (g a) (i a) (x a) (y a)) input encBool :=
  selJoinsN_polytime.comp (g := fun a ↦ ((f a, g a), i a, x a, y a))
    ((hf.prod hg).prod (hi.prod (hx.prod hy)))

theorem adjSel_polytime : ComputableInPolyTime
    (fun p : (MGraph × List Bool) × ℕ × ℕ ↦ p.1.1.adjSel p.1.2 p.2.1 p.2.2)
    (encPair encGraphSel (encPair encUnary encUnary)) encBool := by
  unfold MGraph.adjSel
  polytime

@[fun_prop] theorem adjSel' {f : α → MGraph} {g : α → List Bool} {x y : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).adjSel (g a) (x a) (y a)) input encBool :=
  adjSel_polytime.comp (g := fun a ↦ ((f a, g a), x a, y a)) ((hf.prod hg).prod (hx.prod hy))

theorem ballStep_polytime : ComputableInPolyTime
    (fun p : (MGraph × List Bool) × List ℕ ↦ p.1.1.ballStep p.1.2 p.2)
    (encPair encGraphSel (encList encUnary)) (encList encUnary) := by
  unfold MGraph.ballStep
  polytime

@[fun_prop] theorem ballStep' {f : α → MGraph} {g : α → List Bool} {R : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hR : ComputableInPolyTime R input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).ballStep (g a) (R a)) input (encList encUnary) :=
  ballStep_polytime.comp (g := fun a ↦ ((f a, g a), R a)) ((hf.prod hg).prod hR)

/-- The vertex list of a multigraph is encoded within the multigraph. -/
theorem length_encList_verts_le (H : MGraph) :
    (encList encUnary H.verts).length ≤ (encMGraph H).length := by
  rw [encMGraph_apply]
  exact length_le_encPair_left _ _ (H.verts, H.edges)

/-- The input of a search: a multigraph with a selection, a number of rounds, the sources. -/
abbrev encBallIn : (MGraph × List Bool) × ℕ × List ℕ ↪ List Bool :=
  encPair encGraphSel (encPair encUnary (encList encUnary))

/-- **The search** is polynomial: `k` rounds whose states are sublists of the vertex list. -/
theorem ball_polytime : ComputableInPolyTime
    (fun p : (MGraph × List Bool) × ℕ × List ℕ ↦ p.1.1.ball p.1.2 p.2.1 p.2.2) encBallIn
    (encList encUnary) := by
  unfold MGraph.ball
  have hpar : ComputableInPolyTime (fun p : (MGraph × List Bool) × ℕ × List ℕ ↦ p.1) encBallIn
      encGraphSel := fst _ _
  have hcount : ComputableInPolyTime (fun p : (MGraph × List Bool) × ℕ × List ℕ ↦ p.2.1)
      encBallIn encUnary := by polytime
  have hinit : ComputableInPolyTime (fun p : (MGraph × List Bool) × ℕ × List ℕ ↦
      p.1.1.verts.filter fun y ↦ p.2.2.contains y) encBallIn (encList encUnary) := by polytime
  refine iterate_bounded (step := fun q R ↦ q.1.ballStep q.2 R) hpar hcount hinit ballStep_polytime
    (fun p _ R ↦ R.Sublist p.1.1.verts) (fun _ ↦ List.filter_sublist)
    (fun _ _ _ _ _ ↦ List.filter_sublist) 1 1 ?_
  intro p _ R _ hR
  have h1 := ListGraph.length_encVs_le_of_sublist hR
  have h2 := length_encList_verts_le p.1.1
  have h3 : (encMGraph p.1.1).length ≤ (encGraphSel p.1).length := length_le_encPair_left _ _ _
  have h4 : (encGraphSel p.1).length ≤ (encBallIn p).length := length_le_encPair_left _ _ _
  simp only [ListGraph.encVs] at h1
  simp only [pow_one, one_mul]
  omega

@[fun_prop] theorem ball' {f : α → MGraph} {g : α → List Bool} {k : α → ℕ} {S : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hk : ComputableInPolyTime k input encUnary)
    (hS : ComputableInPolyTime S input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).ball (g a) (k a) (S a)) input (encList encUnary) :=
  ball_polytime.comp (g := fun a ↦ ((f a, g a), k a, S a)) ((hf.prod hg).prod (hk.prod hS))

@[fun_prop] theorem reachSel' {f : α → MGraph} {g : α → List Bool} {S : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hS : ComputableInPolyTime S input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).reachSel (g a) (S a)) input (encList encUnary) := by
  unfold MGraph.reachSel MGraph.card
  polytime

@[fun_prop] theorem distUpTo' {f : α → MGraph} {g : α → List Bool} {M : α → ℕ}
    {S : α → List ℕ} {v : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hM : ComputableInPolyTime M input encUnary)
    (hS : ComputableInPolyTime S input (encList encUnary))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).distUpTo (g a) (M a) (S a) (v a)) input encUnary := by
  unfold MGraph.distUpTo
  polytime

@[fun_prop] theorem allSel' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ (f a).allSel) input (encList encBool) := by
  unfold MGraph.allSel
  polytime

@[fun_prop] theorem tdist' {f : α → MGraph} {M u v : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hM : ComputableInPolyTime M input encUnary)
    (hu : ComputableInPolyTime u input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).tdist (M a) (u a) (v a)) input encUnary := by
  unfold MGraph.tdist
  polytime

@[fun_prop] theorem backN' {f : α → MGraph} {g : α → List Bool} {S : α → List ℕ} {k x : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hS : ComputableInPolyTime S input (encList encUnary))
    (hk : ComputableInPolyTime k input encUnary)
    (hx : ComputableInPolyTime x input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).backN (g a) (S a) (k a) (x a)) input encUnary := by
  unfold MGraph.backN
  polytime

/-- The input of `pathBack`: a multigraph with a selection, the sources, the length, the end. -/
abbrev encBackIn : (MGraph × List Bool) × List ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encGraphSel (encPair (encList encUnary) (encPair encUnary encUnary))

theorem pathBackStep_polytime : ComputableInPolyTime
    (fun q : (((MGraph × List Bool) × List ℕ × ℕ × ℕ) × List ℕ) × ℕ ↦
      q.1.1.1.1.pathBackStep q.1.1.1.2 q.1.1.2.1 q.1.1.2.2.2 q.1.2 q.2)
    (encPair (encPair encBackIn (encList encUnary)) encUnary) (encList encUnary) := by
  unfold MGraph.pathBackStep
  polytime

/-- **The path back through the layers** is polynomial: a fold over `d` radii whose states have
at most `d + 1` entries, each a vertex of `G` or the end `v`. -/
theorem pathBack_polytime : ComputableInPolyTime
    (fun p : (MGraph × List Bool) × List ℕ × ℕ × ℕ ↦ p.1.1.pathBack p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    encBackIn (encList encUnary) := by
  have e : (fun p : (MGraph × List Bool) × List ℕ × ℕ × ℕ ↦
      p.1.1.pathBack p.1.2 p.2.1 p.2.2.1 p.2.2.2) = fun p ↦ (List.range p.2.2.1).reverse.foldl
        (fun s k ↦ p.1.1.pathBackStep p.1.2 p.2.1 p.2.2.2 s k) [p.2.2.2] := by
    funext p
    exact MGraph.pathBack_eq_foldl _ _
  rw [e]
  have hlist : ComputableInPolyTime (fun p : (MGraph × List Bool) × List ℕ × ℕ × ℕ ↦
      (List.range p.2.2.1).reverse) encBackIn (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun p : (MGraph × List Bool) × List ℕ × ℕ × ℕ ↦
      [p.2.2.2]) encBackIn (encList encUnary) := by polytime
  refine foldl_bounded (par := fun p ↦ p) (step := fun p s k ↦
      p.1.1.pathBackStep p.1.2 p.2.1 p.2.2.2 s k) id' hlist hinit pathBackStep_polytime
    (fun p l s ↦ s.length = l.length + 1 ∧ ∀ y ∈ s, y ≤ (encBackIn p).length) ?_ ?_ 2 2 ?_
  · -- the bounds on the inputs
    intro p
    refine ⟨rfl, fun y hy ↦ ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    have h1 : (encUnary p.2.2.2).length ≤ (encPair encUnary encUnary p.2.2).length :=
      length_le_encPair_right _ _ _
    have h2 : (encPair encUnary encUnary p.2.2).length ≤
        (encPair (encList encUnary) (encPair encUnary encUnary) p.2).length :=
      length_le_encPair_right _ _ _
    have h3 : (encPair (encList encUnary) (encPair encUnary encUnary) p.2).length ≤
        (encBackIn p).length := length_le_encPair_right _ _ _
    simp only [length_encUnary] at h1
    omega
  · intro p l s k _ ⟨hlen, hle⟩
    refine ⟨by simp [MGraph.pathBackStep, hlen], fun y hy ↦ ?_⟩
    simp only [MGraph.pathBackStep, List.mem_cons] at hy
    rcases hy with rfl | hy
    · rcases MGraph.backN_mem_or_eq (G := p.1.1) (l := p.1.2) (S := p.2.1) k
          (s.headD p.2.2.2) with h | h
      · have h1 := le_length_of_mem_verts (MGraph.mem_verts_of_mem_ball h)
        have h2 : (encMGraph p.1.1).length ≤ (encGraphSel p.1).length :=
          length_le_encPair_left _ _ _
        have h3 : (encGraphSel p.1).length ≤ (encBackIn p).length := length_le_encPair_left _ _ _
        omega
      · rw [h]
        cases s with
        | nil => simp at hlen
        | cons a t => exact hle a List.mem_cons_self
    · exact hle y hy
  · intro p l s hl ⟨hlen, hle⟩
    have hd : l.length ≤ p.2.2.1 := by
      have := hl.length_le
      simpa using this
    have h1 : (encUnary p.2.2.1).length ≤ (encPair encUnary encUnary p.2.2).length :=
      length_le_encPair_left _ _ _
    have h2 : (encPair encUnary encUnary p.2.2).length ≤
        (encPair (encList encUnary) (encPair encUnary encUnary) p.2).length :=
      length_le_encPair_right _ _ _
    have h3 : (encPair (encList encUnary) (encPair encUnary encUnary) p.2).length ≤
        (encBackIn p).length := length_le_encPair_right _ _ _
    simp only [length_encUnary] at h1
    set N := (encBackIn p).length
    have hb := length_encList_unary_le s hle (L := N + 1) (by omega)
    have : (N + 1) * (2 * N + 1) ≤ 2 * (N + 1) ^ 2 := by nlinarith
    omega

@[fun_prop] theorem pathBack' {f : α → MGraph} {g : α → List Bool} {S : α → List ℕ}
    {d v : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hS : ComputableInPolyTime S input (encList encUnary))
    (hd : ComputableInPolyTime d input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).pathBack (g a) (S a) (d a) (v a)) input
      (encList encUnary) :=
  pathBack_polytime.comp (g := fun a ↦ ((f a, g a), S a, d a, v a))
    ((hf.prod hg).prod (hS.prod (hd.prod hv)))

@[fun_prop] theorem bfsPathSel' {f : α → MGraph} {g : α → List Bool} {S : α → List ℕ}
    {v : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hS : ComputableInPolyTime S input (encList encUnary))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).bfsPathSel (g a) (S a) (v a)) input
      (encOption (encList encUnary)) := by
  unfold MGraph.bfsPathSel MGraph.card
  polytime

theorem bfsPath_polytime : ComputableInPolyTime bfsPath
    (encPair encMGraph (encPair encUnary encUnary)) (encOption encUnaryList) := by
  rw [encUnaryList_eq]
  unfold bfsPath
  polytime

@[fun_prop] theorem compLabel' {f : α → MGraph} {g : α → List Bool} {v : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).compLabel (g a) (v a)) input encUnary := by
  unfold MGraph.compLabel
  polytime

theorem compLabels_polytime : ComputableInPolyTime compLabels (encPair encMGraph encBoolList)
    encUnaryList := by
  rw [encUnaryList_eq, encBoolList_eq]
  change ComputableInPolyTime
    (fun x : MGraph × List Bool ↦ x.1.verts.map fun v ↦ x.1.compLabel x.2 v) _ _
  polytime

@[fun_prop] theorem bfsPath' {f : α → MGraph} {u v : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hu : ComputableInPolyTime u input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ bfsPath (f a, u a, v a)) input
      (encOption (encList encUnary)) :=
  bfsPath_polytime.comp (g := fun a ↦ (f a, u a, v a)) (hf.prod (hu.prod hv))

@[fun_prop] theorem compLabels' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ compLabels (f a, g a)) input (encList encUnary) :=
  compLabels_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

@[fun_prop] theorem linkedSelB' {f : α → MGraph} {g : α → List Bool} {u v : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool))
    (hu : ComputableInPolyTime u input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ (f a).linkedSelB (g a) (u a) (v a)) input encBool := by
  unfold MGraph.linkedSelB
  polytime

@[fun_prop] theorem connectedSelB' {f : α → MGraph} {g : α → List Bool}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ (f a).connectedSelB (g a)) input encBool := by
  unfold MGraph.connectedSelB
  polytime

/-! #### Shortcutting walks -/

/-- One step of `Chain.shortcut`, as a loop over the reversed list. -/
def shortcutStep (p : List ℕ) (a : ℕ) : List ℕ :=
  if p.contains a then p.drop (p.idxOf a) else a :: p

theorem shortcut_eq_foldl (l : List ℕ) : Chain.shortcut l = l.reverse.foldl shortcutStep [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [Chain.shortcut_cons, List.foldr_cons, ← ih]
    unfold shortcutStep
    by_cases h : a ∈ Chain.shortcut t
    · rw [ite_eq_left h, ite_eq_left (List.contains_iff_mem.2 h)]
    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (List.contains_iff_mem.1 h'))]

theorem shortcutStep_polytime : ComputableInPolyTime (fun q : List ℕ × ℕ ↦ shortcutStep q.1 q.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold shortcutStep
  polytime

/-- **Shortcutting a walk** to a path (`Chain.shortcut`) is polynomial: the states have no
repetition and only entries of the walk. -/
theorem shortcut_polytime : ComputableInPolyTime (fun l : List ℕ ↦ Chain.shortcut l)
    (encList encUnary) (encList encUnary) := by
  have e : (fun l : List ℕ ↦ Chain.shortcut l) =
      fun l ↦ l.reverse.foldl (fun s a ↦ shortcutStep s a) [] := funext shortcut_eq_foldl
  rw [e]
  have hstep : ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ ↦ shortcutStep q.1.2 q.2)
      (encPair (encPair (encList encUnary) (encList encUnary)) encUnary) (encList encUnary) :=
    shortcutStep_polytime.comp (g := fun q : (List ℕ × List ℕ) × ℕ ↦ (q.1.2, q.2))
      (((snd _ _).comp (fst _ _)).prod (snd _ _))
  refine foldl_bounded (par := fun l ↦ l) (step := fun _ s a ↦ shortcutStep s a) id'
    (by polytime) (by polytime) hstep (fun l _ s ↦ s.Nodup ∧ ∀ y ∈ s, y ∈ l)
    (fun _ ↦ ⟨List.nodup_nil, by simp⟩) ?_ 2 2 ?_
  · intro l pre s a hpre ⟨hnd, hsub⟩
    have ha : a ∈ l := List.mem_reverse.1 (hpre.subset (by simp))
    unfold shortcutStep
    split_ifs with h
    · exact ⟨hnd.sublist (List.drop_sublist _ _),
        fun y hy ↦ hsub y ((List.drop_sublist _ _).subset hy)⟩
    · refine ⟨List.nodup_cons.2 ⟨fun h' ↦ h (List.contains_iff_mem.2 h'), hnd⟩, fun y hy ↦ ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · exact hsub y hy
  · intro l _ s _ ⟨hnd, hsub⟩
    set N := (encList encUnary l).length
    have hlen : s.length ≤ N :=
      (hnd.length_le_of_subset hsub).trans (length_le_length_encList encUnary l)
    have hb := length_encList_unary_le s (M := N) (L := N + 1)
      (fun y hy ↦ le_length_of_mem_encList (hsub y hy)) (by omega)
    have : (N + 1) * (2 * N + 1) ≤ 2 * (N + 1) ^ 2 := by nlinarith
    omega

@[fun_prop] theorem shortcut' {f : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ Chain.shortcut (f a)) input (encList encUnary) :=
  shortcut_polytime.comp hf

end PolyTime.Bfs

/-! ### The contracts -/

/-- **Shortest paths** (Lemma 2.20): `bfsPath` meets `IsShortestPathAlg`. -/
theorem isShortestPathAlg_bfsPath : IsShortestPathAlg bfsPath := by
  refine ⟨PolyTime.Bfs.bfsPath_polytime, fun G u v hG hu _ ↦ ?_⟩
  cases h : bfsPath (G, u, v) with
  | none => exact (MGraph.bfsPath_eq_none_iff hG hu).1 h
  | some p => exact MGraph.bfsPath_some hG h

/-- **Components** (Lemma 2.20): `compLabels` meets `IsCompLabelAlg`. -/
theorem isCompLabelAlg_compLabels : IsCompLabelAlg compLabels :=
  ⟨PolyTime.Bfs.compLabels_polytime, fun G l hG ↦ compLabels_spec G l hG⟩

end GraphicTSP
