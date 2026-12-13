module

public import GraphicTSP.Found.Graph.EvenCoverScan
public import GraphicTSP.Found.Graph.EulerWalk
public import GraphicTSP.Found.Graph.Reduce

/-!
# Even covers and the least size of a tour

An **even cover** of a multigraph `G` is a set `F` of edges in which every vertex has degree `0`
or `2`: a disjoint union of cycles (two parallel edges may form a cycle of length two) and
isolated vertices. Its **excess** is `exc F = 2 * cycles F + isolated F`. For a connected
well-formed `G` with at least one vertex, every even cover gives a tour with
`tsp G + 2 ≤ card G + exc F` (the upper bound of Dvořák–Král'–Mohar), and more generally every
edge set `F` gives a tour made of `F` and a doubled spanning tree of the quotient by its
components (`tourOfCover`).

## Definitions

Edge sets are Boolean functions `F : G.Edge → Bool`; algorithms use lists of Booleans aligned
with `G.edges`, read back by `G.bits`.

* `G.ind F`: the multiset of edges with each edge of `F` once; `G.degOf (G.ind F) v` is the
  degree of `v` in `F`, and `G.size (G.ind F)` the number of edges of `F`.
* `G.IsEvenCover F`: every vertex has degree `0` or `2` in `F`.
* `G.classOf F v`: the vertices linked to `v` by edges of `F`; the components of `F` are the
  classes of `G.Linked (F ·)` on `G.verts`. `numClasses F` counts all of them, `isolated F` the
  vertices of degree `0` (singleton classes), and `cycles F` the classes meeting a vertex of
  positive degree, in a well-formed graph those containing an edge of `F` (the cycles of an
  even cover).
  `numClasses_eq_cycles_add_isolated`: `numClasses = cycles + isolated`.
* `G.oddPart m`: the edges of odd multiplicity in a multiset `m`, for a tour with multiplicities
  at most `2` its singly used edges; `G.doubled m`: the edges used twice.

## The upper bound (constructive)

`G.tourOfCover F` (multiplicities aligned with `G.edges`) takes the edges of `F` once and adds,
doubled, the edges of a spanning tree of the quotient of `G` by the components of `F`: a first
scan of the edges of `F` labels the components (`coverLabels`, a union–find by relabeling from
`Found/Graph/EvenCoverScan.lean`), and a second scan of all edges doubles each edge joining two
different classes, merging them (`joinFlags`). Everything is a fold or a structural recursion on
lists. For a connected well-formed `G` and an even cover `F`:

* `isTour_tourOfCover`: it is a tour; `tourOfCover_le_two`: with multiplicities at most `2`;
* `size_tourOfCover`: `size + 2 = card + exc F` (the edges of `F`, `card − isolated F` of them,
  and `numClasses F − 1` doubled edges; `size_tourOfCover_add_two` without the even cover);
* `tsp_add_two_le`: so `tsp + 2 ≤ card + exc F` for every even cover `F`.

## More on tours

* `isTour_two`: in a connected graph, every edge twice is a tour.
* `tsp_le_card_sub_two_add_exc`: `tsp ≤ card − 2 + exc F` with at least two vertices.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable (G : MGraph)

/-! ### Edge sets and even covers -/

/-- The multiset of edges of the edge set `F`: each edge of `F` once. -/
def ind (F : G.Edge → Bool) : G.Edge → ℕ := fun e ↦ if F e then 1 else 0

/-- A list of Booleans aligned with `G.edges`, read as an edge set (missing entries are
`false`). -/
def bits (F : List Bool) : G.Edge → Bool := fun e ↦ F.getD e.val false

/-- The edges of odd multiplicity in the multiset `m`: for a tour with multiplicities at most
`2`, its singly used edges. -/
def oddPart (m : G.Edge → ℕ) : G.Edge → Bool := fun e ↦ decide (m e % 2 = 1)

/-- The edges of multiplicity `2` in the multiset `m`. -/
def doubled (m : G.Edge → ℕ) : Finset G.Edge := Finset.univ.filter fun e ↦ m e = 2

/-- An **even cover** of `G`: an edge set in which every vertex has degree `0` or `2` (a disjoint
union of cycles, possibly of length two, and isolated vertices). -/
def IsEvenCover (F : G.Edge → Bool) : Prop :=
  ∀ v ∈ G.verts, G.degOf (G.ind F) v = 0 ∨ G.degOf (G.ind F) v = 2

instance (F : G.Edge → Bool) : Decidable (G.IsEvenCover F) := by
  unfold IsEvenCover; infer_instance

open Classical in
/-- The class of `v` in the edge set `F`: the vertices linked to `v` by edges of `F`. -/
noncomputable def classOf (F : G.Edge → Bool) (v : ℕ) : Finset ℕ :=
  G.verts.toFinset.filter (G.Linked (fun e ↦ F e = true) v)

/-- The number of components of the edge set `F`: of classes of `G.Linked (F ·)` on the
vertices. -/
noncomputable def numClasses (F : G.Edge → Bool) : ℕ :=
  (G.verts.toFinset.image (G.classOf F)).card

/-- The number of vertices of degree `0` in the edge set `F`. -/
def isolated (F : G.Edge → Bool) : ℕ :=
  (G.verts.toFinset.filter fun v ↦ G.degOf (G.ind F) v = 0).card

/-- The number of components of the edge set `F` containing a vertex of positive degree (in a
well-formed graph, equivalently an edge of `F`): for an even cover, its number of cycles. -/
noncomputable def cycles (F : G.Edge → Bool) : ℕ :=
  ((G.verts.toFinset.filter fun v ↦ 0 < G.degOf (G.ind F) v).image (G.classOf F)).card

/-- The **excess** of an edge set: twice the number of cycles plus the number of isolated
vertices. -/
noncomputable def exc (F : G.Edge → Bool) : ℕ := 2 * G.cycles F + G.isolated F

/-! ### The tour of an even cover -/

/-- The identity labeling of the vertices: every vertex is its own class. -/
def initLabels : List (ℕ × ℕ) := G.verts.map fun v ↦ (v, v)

/-- The labeling of the vertices by the components of the edge set `F` (a list aligned with
`G.edges`): merge along the edges of `F`. -/
def coverLabels (F : List Bool) : List (ℕ × ℕ) :=
  (mergeScan G.initLabels (selectEdges G.edges F)).1

/-- The edges (flags aligned with `G.edges`) joining two different classes when scanning all
edges in order from the labeling `coverLabels F`: the edges of a spanning tree of the quotient
of `G` by the components of `F`. -/
def joinFlags (F : List Bool) : List Bool :=
  (mergeScan (G.coverLabels F) G.edges).2

/-- **The tour of an even cover** `F` (a list aligned with `G.edges`), as multiplicities aligned
with `G.edges`: the edges of `F` once, and, doubled, the edges joining the components of `F`
(`joinFlags`). For a connected well-formed `G` and an even cover `F` it is a tour
(`isTour_tourOfCover`) with multiplicities at most `2` (`tourOfCover_le_two`) and
`size + 2 = card + exc F` (`size_tourOfCover`). -/
def tourOfCover (F : List Bool) : List ℕ :=
  (List.range G.edges.length).map fun i ↦
    (if F.getD i false then 1 else 0) + if (G.joinFlags F).getD i false then 2 else 0

variable {G}

/-! ### Basic facts -/

theorem ind_apply (F : G.Edge → Bool) (e : G.Edge) : G.ind F e = if F e then 1 else 0 := rfl

theorem ind_le_one (F : G.Edge → Bool) (e : G.Edge) : G.ind F e ≤ 1 := by
  unfold ind; split_ifs <;> omega

/-- An edge set, written as a list and read back. -/
@[simp] theorem bits_ofFn (F : G.Edge → Bool) : G.bits (List.ofFn F) = F := by
  funext e
  simp [bits, List.getD_eq_getElem?_getD]

/-- The degree in an edge set is at most the degree. -/
theorem degOf_ind_le (F : G.Edge → Bool) (v : ℕ) : G.degOf (G.ind F) v ≤ G.deg v := by
  simpa using degOf_le_deg_mul (fun e ↦ ind_le_one F e) v

/-- An edge of `F` contributes to the degree of its ends. -/
theorem one_le_degOf_ind {F : G.Edge → Bool} {e : G.Edge} (he : F e = true) {v : ℕ}
    (hv : G.Incident e v) : 1 ≤ G.degOf (G.ind F) v := by
  have := le_degOf (G.ind F) hv
  simpa [ind, he] using this

/-- The multiplicity of `oddPart m`. -/
theorem ind_oddPart (m : G.Edge → ℕ) (e : G.Edge) : G.ind (G.oddPart m) e = m e % 2 := by
  simp only [ind, oddPart, decide_eq_true_eq]
  split_ifs <;> omega

/-- For multiplicities at most `2`, the edges of odd multiplicity are the singly used ones. -/
theorem oddPart_eq_true_iff {m : G.Edge → ℕ} {e : G.Edge} (h : m e ≤ 2) :
    G.oddPart m e = true ↔ m e = 1 := by
  simp only [oddPart, decide_eq_true_eq]
  omega

/-- Reducing multiplicities (`Found/Graph/Reduce.lean`) keeps the edges of odd multiplicity. -/
@[simp] theorem oddPart_reduce (m : G.Edge → ℕ) : G.oddPart (reduce m) = G.oddPart m := by
  funext e
  have h : reduce m e % 2 = m e % 2 := by
    unfold reduce
    split_ifs <;> omega
  simp only [oddPart, h]

/-- `m` is its odd part plus twice the multiset of halved multiplicities. -/
theorem ind_oddPart_add_two_smul (m : G.Edge → ℕ) :
    G.ind (G.oddPart m) + 2 • (fun e ↦ m e / 2) = m := by
  funext e
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind_oddPart]
  omega

/-- **Decomposition of a multiset with multiplicities at most `2`**: its size is the number of
singly used edges plus twice the number of doubled ones. -/
theorem size_eq_size_oddPart_add {m : G.Edge → ℕ} (h : ∀ e, m e ≤ 2) :
    G.size m = G.size (G.ind (G.oddPart m)) + 2 * (G.doubled m).card := by
  have hpt : ∀ e, m e = G.ind (G.oddPart m) e + 2 * (if m e = 2 then 1 else 0) := by
    intro e
    have := h e
    rw [ind_oddPart]
    split_ifs <;> omega
  unfold size doubled
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ hpt e

/-! ### Even covers -/

/-- The degrees in an even cover are even. -/
theorem IsEvenCover.even {F : G.Edge → Bool} (hF : G.IsEvenCover F) {v : ℕ} (hv : v ∈ G.verts) :
    Even (G.degOf (G.ind F) v) := by
  rcases hF v hv with h | h <;> rw [h] <;> decide

/-- The degrees in an even cover are at most `2`. -/
theorem IsEvenCover.degOf_le_two {F : G.Edge → Bool} (hF : G.IsEvenCover F) {v : ℕ}
    (hv : v ∈ G.verts) : G.degOf (G.ind F) v ≤ 2 := by
  rcases hF v hv with h | h <;> omega

/-- The empty edge set is an even cover. -/
theorem isEvenCover_false : G.IsEvenCover fun _ ↦ false := by
  intro v _
  left
  simp [ind, degOf]

/-! ### Components -/

theorem mem_classOf {F : G.Edge → Bool} {v w : ℕ} :
    w ∈ G.classOf F v ↔ w ∈ G.verts ∧ G.Linked (fun e ↦ F e = true) v w := by
  simp [classOf]

/-- Two vertices have the same class exactly when they are linked. -/
theorem classOf_eq_classOf_iff {F : G.Edge → Bool} {u v : ℕ} (hv : v ∈ G.verts) :
    G.classOf F u = G.classOf F v ↔ G.Linked (fun e ↦ F e = true) u v := by
  constructor
  · intro h
    have : v ∈ G.classOf F v := mem_classOf.2 ⟨hv, Linked.refl _ v⟩
    rw [← h] at this
    exact (mem_classOf.1 this).2
  · intro h
    ext w
    simp only [mem_classOf]
    exact and_congr_right fun _ ↦ ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩

/-- A vertex of degree `0` in `F` is linked by `F` only to itself. -/
theorem eq_of_linked_of_degOf_eq_zero {F : G.Edge → Bool} {u v : ℕ}
    (hu : G.degOf (G.ind F) u = 0) (h : G.Linked (fun e ↦ F e = true) u v) : u = v := by
  by_contra hne
  obtain ⟨e, he, hinc⟩ := h.exists_incident_of_ne hne
  have := one_le_degOf_ind he hinc
  omega

/-- **All classes are cycles or isolated vertices**: `numClasses = cycles + isolated`. -/
theorem numClasses_eq_cycles_add_isolated (F : G.Edge → Bool) :
    G.numClasses F = G.cycles F + G.isolated F := by
  classical
  set A := G.verts.toFinset.filter fun v ↦ 0 < G.degOf (G.ind F) v
  set B := G.verts.toFinset.filter fun v ↦ G.degOf (G.ind F) v = 0
  have hunion : G.verts.toFinset = A ∪ B := by
    ext v
    by_cases h : G.degOf (G.ind F) v = 0 <;> simp [A, B, h, Nat.pos_iff_ne_zero]
  have hdisj : Disjoint (A.image (G.classOf F)) (B.image (G.classOf F)) := by
    refine Finset.disjoint_left.2 fun x hxA hxB ↦ ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hxA
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.1 hxB
    simp only [A, B, Finset.mem_filter, List.mem_toFinset] at ha hb
    have hlink := (classOf_eq_classOf_iff ha.1).1 hba
    have := eq_of_linked_of_degOf_eq_zero hb.2 hlink
    subst this
    omega
  have hinj : Set.InjOn (G.classOf F) B := by
    intro b hb b' hb' h
    simp only [B, Finset.coe_filter, Set.mem_ofPred_eq, List.mem_toFinset] at hb hb'
    exact eq_of_linked_of_degOf_eq_zero hb.2 ((classOf_eq_classOf_iff hb'.1).1 h)
  have h₁ : G.numClasses F = ((A ∪ B).image (G.classOf F)).card := by
    rw [← hunion]
    rfl
  have h₂ : G.cycles F = (A.image (G.classOf F)).card := rfl
  have h₃ : G.isolated F = B.card := rfl
  rw [h₁, h₂, h₃, Finset.image_union, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj]

/-- Vertices of positive degree and isolated vertices together are all the vertices. -/
theorem card_filter_pos_add_isolated (F : G.Edge → Bool) :
    (G.verts.toFinset.filter fun v ↦ 0 < G.degOf (G.ind F) v).card + G.isolated F =
      G.verts.toFinset.card := by
  unfold isolated
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    by_cases h : G.degOf (G.ind F) v = 0 <;> simp [h, Nat.pos_iff_ne_zero]
  · exact Finset.disjoint_filter.2 fun v _ h₁ h₂ ↦ by omega

/-- **Counting edges of an even cover**: in a well-formed graph an even cover has
`card − isolated` edges. -/
theorem size_ind_add_isolated (hG : G.WF) {F : G.Edge → Bool} (hF : G.IsEvenCover F) :
    G.size (G.ind F) + G.isolated F = G.card := by
  have hsum := sum_degOf hG (G.ind F)
  have hpt : ∀ v ∈ G.verts.toFinset, G.degOf (G.ind F) v =
      2 * if 0 < G.degOf (G.ind F) v then 1 else 0 := by
    intro v hv
    rcases hF v (List.mem_toFinset.1 hv) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, ← Finset.card_filter] at hsum
  have hcard := card_filter_pos_add_isolated (G := G) F
  rw [List.toFinset_card_of_nodup hG.nodup] at hcard
  unfold card
  omega

/-- There are at most as many isolated vertices as vertices. -/
theorem isolated_le_card (hG : G.WF) (F : G.Edge → Bool) : G.isolated F ≤ G.card := by
  have := card_filter_pos_add_isolated (G := G) F
  rw [List.toFinset_card_of_nodup hG.nodup] at this
  unfold card
  omega

/-- A graph with a vertex has a class. -/
theorem one_le_numClasses (hcard : 1 ≤ G.card) (F : G.Edge → Bool) : 1 ≤ G.numClasses F := by
  obtain ⟨v, hv⟩ := List.length_pos_iff_exists_mem.1 hcard
  exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.2 hv)⟩

/-- **The excess of an even cover**: `card + exc F = |F| + 2 * numClasses F`. -/
theorem card_add_exc (hG : G.WF) {F : G.Edge → Bool} (hF : G.IsEvenCover F) :
    G.card + G.exc F = G.size (G.ind F) + 2 * G.numClasses F := by
  have h₁ := size_ind_add_isolated hG hF
  have h₂ := numClasses_eq_cycles_add_isolated (G := G) F
  unfold exc
  omega

/-! ### Counting classes through labels -/

/-- Two functions with the same kernel on `s` have images of the same size. -/
private theorem card_image_eq_of_ker {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  refine Finset.card_bij (fun b hb ↦ g (Finset.mem_image.1 hb).choose) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_image_of_mem g (Finset.mem_image.1 hb).choose_spec.1
  · intro b₁ hb₁ b₂ hb₂ heq
    have h₁ := (Finset.mem_image.1 hb₁).choose_spec
    have h₂ := (Finset.mem_image.1 hb₂).choose_spec
    rw [← h₁.2, ← h₂.2]
    exact (h _ h₁.1 _ h₂.1).2 heq
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    refine ⟨f x, Finset.mem_image_of_mem f hx, ?_⟩
    have h₁ := (Finset.mem_image.1 (Finset.mem_image_of_mem f hx)).choose_spec
    exact (h _ h₁.1 _ hx).1 h₁.2

/-- Vertices linked by edges whose ends have equal labels have equal labels. -/
theorem label_eq_of_linked {st : List (ℕ × ℕ)} {S : G.Edge → Prop}
    (hS : ∀ e, S e → label (G.ends e).1 st = label (G.ends e).2 st) {u v : ℕ}
    (h : G.Linked S u v) : label u st = label v st :=
  (h.iff_of_forall (P := fun x ↦ label u st = label x st) fun e he ↦ by rw [hS e he]).1 rfl

/-- If all vertices have the same label, at most one label is used. -/
private theorem card_image_label_le_one {K : Finset ℕ} {st : List (ℕ × ℕ)}
    (h : ∀ u ∈ K, ∀ v ∈ K, label u st = label v st) :
    (K.image fun v ↦ label v st).card ≤ 1 := by
  refine Finset.card_le_one.2 ?_
  simp only [Finset.mem_image]
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  exact h u hu v hv

@[simp] theorem map_fst_initLabels : G.initLabels.map Prod.fst = G.verts := by
  simp [initLabels, Function.comp_def]

@[simp] theorem map_fst_coverLabels (F : List Bool) :
    (G.coverLabels F).map Prod.fst = G.verts := by
  simp [coverLabels]

/-- The ends of the edges of an edge set given as a list. -/
theorem mem_selectEdges_edges {F : List Bool} {p : ℕ × ℕ} :
    p ∈ selectEdges G.edges F ↔ ∃ e, G.bits F e = true ∧ G.ends e = p := by
  rw [mem_selectEdges]
  constructor
  · rintro ⟨i, hi, h₁, h₂⟩
    exact ⟨⟨i, hi⟩, h₂, h₁⟩
  · rintro ⟨e, h₁, h₂⟩
    exact ⟨e.val, e.isLt, h₂, h₁⟩

/-- **The labels of `coverLabels F` are the components of `F`.** -/
theorem label_coverLabels_eq_iff (hG : G.WF) {F : List Bool} {u v : ℕ} (hu : u ∈ G.verts)
    (hv : v ∈ G.verts) :
    label u (G.coverLabels F) = label v (G.coverLabels F) ↔
      G.Linked (fun e ↦ G.bits F e = true) u v := by
  have hK : ∀ w ∈ G.verts.toFinset, w ∈ G.initLabels.map Prod.fst := by simp
  have hps : ∀ p ∈ selectEdges G.edges F, p.1 ∈ G.verts.toFinset ∧ p.2 ∈ G.verts.toFinset := by
    intro p hp
    obtain ⟨e, -, rfl⟩ := mem_selectEdges_edges.1 hp
    exact ⟨List.mem_toFinset.2 (hG.fst_mem e), List.mem_toFinset.2 (hG.snd_mem e)⟩
  constructor
  · intro h
    refine eqvGen_of_label_eq_mergeScan (R := fun x y ↦ ∃ e, G.bits F e = true ∧
      G.ends e = (x, y)) hK hps ?_ ?_ u (List.mem_toFinset.2 hu) v (List.mem_toFinset.2 hv) h
    · intro x _ y _ hxy
      simp only [initLabels, label_map_self] at hxy
      subst hxy
      exact Relation.EqvGen.refl _
    · intro i hi _
      obtain ⟨e, he, hends⟩ := mem_selectEdges_edges.1 (List.getElem_mem hi)
      exact ⟨e, he, hends⟩
  · refine label_eq_of_linked fun e he ↦ ?_
    have hmem : G.ends e ∈ selectEdges G.edges F := mem_selectEdges_edges.2 ⟨e, he, rfl⟩
    exact label_fst_eq_snd_mergeScan (fun p hp ↦ by simpa using hps p hp) hmem

/-- **The number of components of `F` is the number of labels of `coverLabels F`.** -/
theorem numClasses_eq_card_image_label (hG : G.WF) (F : List Bool) :
    G.numClasses (G.bits F) =
      (G.verts.toFinset.image fun v ↦ label v (G.coverLabels F)).card := by
  unfold numClasses
  refine card_image_eq_of_ker fun x hx y hy ↦ ?_
  rw [List.mem_toFinset] at hx hy
  rw [classOf_eq_classOf_iff hy, label_coverLabels_eq_iff hG hx hy]

/-! ### The tour of an even cover -/

@[simp] theorem length_joinFlags (F : List Bool) : (G.joinFlags F).length = G.edges.length := by
  simp [joinFlags]

/-- The number of `true` entries of a list of Booleans of length `n`, as a sum over `Fin n`. -/
private theorem sum_fin_ite_getD (l : List Bool) : ∀ n, l.length = n →
    ∑ i : Fin n, (if l.getD i false = true then 1 else 0) = l.count true := by
  induction l with
  | nil =>
    intro n hn
    subst hn
    simp
  | cons b l ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      rw [ih n (by simpa using hn), List.count_cons]
      cases b <;> simp [Nat.add_comm]

/-- The number of edges of an edge set given as a list of the right length. -/
theorem size_ind_bits {l : List Bool} (hl : l.length = G.edges.length) :
    G.size (G.ind (G.bits l)) = l.count true := by
  unfold size ind bits
  exact sum_fin_ite_getD l _ hl

/-- The multiplicities of `tourOfCover F`: the edges of `F` once and the joining edges twice. -/
theorem mult_tourOfCover (F : List Bool) :
    G.mult (G.tourOfCover F) = G.ind (G.bits F) + 2 • G.ind (G.bits (G.joinFlags F)) := by
  funext e
  simp only [mult, tourOfCover, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind, bits]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range e.isLt]
  simp only [Option.map_some, Option.getD_some]
  by_cases h₁ : F.getD e false = true <;> by_cases h₂ : (G.joinFlags F).getD e false = true <;>
    simp_all

/-- After the second scan, all vertices of a connected graph have the same label. -/
theorem label_eq_label_joinScan (hG : G.WF) (hc : G.IsConnected) (F : List Bool) {u v : ℕ}
    (hu : u ∈ G.verts) (hv : v ∈ G.verts) :
    label u (mergeScan (G.coverLabels F) G.edges).1 =
      label v (mergeScan (G.coverLabels F) G.edges).1 := by
  refine label_eq_of_linked (S := fun _ ↦ True) (fun e _ ↦ ?_) (hc u hu v hv)
  refine label_fst_eq_snd_mergeScan (fun p hp ↦ ?_) (G.ends_mem e)
  simpa using ⟨(hG.2 p hp).1, (hG.2 p hp).2.1⟩

/-- The edges of `F` are not joining: their ends are already in the same class. -/
theorem getD_joinFlags_eq_false (hG : G.WF) {F : List Bool} {e : G.Edge}
    (he : G.bits F e = true) : (G.joinFlags F).getD e.val false = false := by
  refine getD_mergeScan_eq_false e.isLt (by rw [map_fst_coverLabels]; exact hG.fst_mem e)
    (by rw [map_fst_coverLabels]; exact hG.snd_mem e) ?_
  exact (label_coverLabels_eq_iff hG (hG.fst_mem e) (hG.snd_mem e)).2 (linked_ends he)

/-- The tour of an edge set uses every edge at most twice. -/
theorem tourOfCover_le_two (hG : G.WF) (F : List Bool) (e : G.Edge) :
    G.mult (G.tourOfCover F) e ≤ 2 := by
  rw [mult_tourOfCover]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind]
  by_cases he : G.bits F e = true
  · have h : G.bits (G.joinFlags F) e = false := getD_joinFlags_eq_false hG he
    rw [he, h]
    simp
  · rw [Bool.not_eq_true] at he
    rw [he]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega

/-- **The tour of an edge set with even degrees** is a tour of a connected well-formed graph. -/
theorem isTour_tourOfCover_of_even (hG : G.WF) (hc : G.IsConnected) {F : List Bool}
    (hF : ∀ v ∈ G.verts, Even (G.degOf (G.ind (G.bits F)) v)) :
    G.IsTour (G.mult (G.tourOfCover F)) := by
  refine ⟨fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [mult_tourOfCover, degOf_add, degOf_smul]
    exact (hF v hv).add (even_two_mul _)
  · have hK : ∀ w ∈ G.verts.toFinset, w ∈ (G.coverLabels F).map Prod.fst := by simp
    have hps : ∀ p ∈ G.edges, p.1 ∈ G.verts.toFinset ∧ p.2 ∈ G.verts.toFinset :=
      fun p hp ↦ ⟨List.mem_toFinset.2 (hG.2 p hp).1, List.mem_toFinset.2 (hG.2 p hp).2.1⟩
    refine eqvGen_of_label_eq_mergeScan (R := fun x y ↦ ∃ e, 0 < G.mult (G.tourOfCover F) e ∧
      G.ends e = (x, y)) hK hps ?_ ?_ u (List.mem_toFinset.2 hu) v (List.mem_toFinset.2 hv)
      (label_eq_label_joinScan hG hc F hu hv)
    · intro x hx y hy hxy
      rw [List.mem_toFinset] at hx hy
      have h := ((label_coverLabels_eq_iff hG hx hy).1 hxy).mono (T := fun e ↦
        0 < G.mult (G.tourOfCover F) e) fun e he ↦ by
          rw [mult_tourOfCover]
          simp only [Pi.add_apply, ind, he, ↓reduceIte]
          omega
      exact h
    · intro i hi hflag
      refine ⟨⟨i, hi⟩, ?_, rfl⟩
      rw [mult_tourOfCover]
      have : G.bits (G.joinFlags F) ⟨i, hi⟩ = true := hflag
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind, this, ↓reduceIte]
      omega

/-- **The tour of an even cover** is a tour of a connected well-formed graph. -/
theorem isTour_tourOfCover (hG : G.WF) (hc : G.IsConnected) {F : List Bool}
    (hF : G.IsEvenCover (G.bits F)) : G.IsTour (G.mult (G.tourOfCover F)) :=
  isTour_tourOfCover_of_even hG hc fun _ hv ↦ hF.even hv

/-- **The size of the tour of an edge set** `F` in a connected well-formed graph with a vertex:
the edges of `F` and, doubled, `numClasses F − 1` joining edges. -/
theorem size_tourOfCover_add_two (hG : G.WF) (hc : G.IsConnected) (hcard : 1 ≤ G.card)
    (F : List Bool) :
    G.size (G.mult (G.tourOfCover F)) + 2 =
      G.size (G.ind (G.bits F)) + 2 * G.numClasses (G.bits F) := by
  have hK : ∀ w ∈ G.verts.toFinset, w ∈ (G.coverLabels F).map Prod.fst := by simp
  have hps : ∀ p ∈ G.edges, p.1 ∈ G.verts.toFinset ∧ p.2 ∈ G.verts.toFinset :=
    fun p hp ↦ ⟨List.mem_toFinset.2 (hG.2 p hp).1, List.mem_toFinset.2 (hG.2 p hp).2.1⟩
  have hcount := card_image_label_mergeScan hK hps
  have hone : (G.verts.toFinset.image fun v ↦
      label v (mergeScan (G.coverLabels F) G.edges).1).card = 1 := by
    refine le_antisymm (card_image_label_le_one fun u hu v hv ↦ ?_) ?_
    · exact label_eq_label_joinScan hG hc F (List.mem_toFinset.1 hu) (List.mem_toFinset.1 hv)
    · obtain ⟨v, hv⟩ := List.length_pos_iff_exists_mem.1 hcard
      exact Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.2 hv)⟩
  rw [← numClasses_eq_card_image_label hG, hone] at hcount
  rw [mult_tourOfCover, size_add, size_smul, size_ind_bits (length_joinFlags F)]
  unfold joinFlags
  omega

/-- **The size of the tour of an even cover**: `size + 2 = card + exc F`, in a connected
well-formed graph with a vertex. -/
theorem size_tourOfCover (hG : G.WF) (hc : G.IsConnected) (hcard : 1 ≤ G.card) {F : List Bool}
    (hF : G.IsEvenCover (G.bits F)) :
    G.size (G.mult (G.tourOfCover F)) + 2 = G.card + G.exc (G.bits F) := by
  rw [size_tourOfCover_add_two hG hc hcard, card_add_exc hG hF]

/-- **Upper bound**: for every even cover `F` of a connected well-formed graph with a vertex,
`tsp + 2 ≤ card + exc F`. -/
theorem tsp_add_two_le (hG : G.WF) (hc : G.IsConnected) (hcard : 1 ≤ G.card)
    {F : G.Edge → Bool} (hF : G.IsEvenCover F) : G.tsp + 2 ≤ G.card + G.exc F := by
  have hF' : G.IsEvenCover (G.bits (List.ofFn F)) := by rwa [bits_ofFn]
  have h := size_tourOfCover hG hc hcard hF'
  rw [bits_ofFn] at h
  have := tsp_le (isTour_tourOfCover hG hc hF')
  omega

/-! ### More on tours -/

/-- A connected graph has a tour: every edge twice. -/
theorem isTour_two (hc : G.IsConnected) : G.IsTour fun _ ↦ 2 := by
  refine ⟨fun v _ ↦ ?_, hc.mono fun _ _ ↦ by norm_num⟩
  have : (fun _ ↦ 2 : G.Edge → ℕ) = 2 • (1 : G.Edge → ℕ) := by
    funext e
    simp
  rw [this, degOf_smul]
  exact even_two_mul _

/-- The upper bound with subtraction, for graphs with at least two vertices. -/
theorem tsp_le_card_sub_two_add_exc (hG : G.WF) (hc : G.IsConnected) (hcard : 2 ≤ G.card)
    {F : G.Edge → Bool} (hF : G.IsEvenCover F) : G.tsp ≤ G.card - 2 + G.exc F := by
  have := tsp_add_two_le hG hc (by omega) hF
  omega

end MGraph

end GraphicTSP
