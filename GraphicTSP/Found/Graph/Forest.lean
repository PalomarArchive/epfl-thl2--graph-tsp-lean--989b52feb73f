module

public import GraphicTSP.Found.Encodings
public import GraphicTSP.Found.Graph.Basic
public import Mathlib.Data.List.GetD

/-!
# Spanning trees of a quotient: Kruskal's greedy with labels

For a multigraph `G` and an edge set `Q` (a list `q` of booleans aligned with `G.edges`),
`G.joinTree q` computes a set `D ⊆ Q` of edges forming a spanning tree of the quotient of `G` by the
components of `G − Q`: the edges outside `Q` together with `D` connect all vertices, and `|D| + 1`
is the number of components of `G − Q`.

* `G.numComponents S`: the number of classes of `G.Linked S` on the vertices of `G`.
* `G.kruskal lab ks`: Kruskal's greedy over the edge indices `ks`, with a list `lab` of labels
  aligned with `G.verts`: an edge whose ends carry different labels is accepted, and the label of
  its first end is replaced by that of its second end everywhere. Returns the final labels and the
  accepted edges.
* `G.joinTree q`: run the greedy from distinct labels over the edges outside `q` (without recording
  them) and then over the edges in `q`; the indicator of the accepted edges of `q`.

## Main results

* `joinTree_sub`: `D ⊆ Q`;
* `connectedBy_joinTree`: on a connected well-formed graph, the edges outside `Q` and the edges of
  `D` connect all vertices;
* `card_joinTree`: `|D| + 1 = numComponents (G − Q)` if moreover `G` has a vertex;
* `card_isolated_le`: the vertices without an edge of `S` are at most `numComponents S` (they are
  distinct singleton classes).

Along the way: adding an edge to `S` merges the classes of its ends (`linked_or_eq_iff`), and
labels representing `Linked S` (`IsLabeling`) count its classes (`numComponents_eq_numLabels`).

The algorithm is written for later certification as a polynomial-time function: structural
recursion on the list of edges, labels in a list, nothing noncomputable.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable (G : MGraph)

/-! ### Components -/

open Classical in
/-- The number of connected components of the spanning subgraph of `G` with the edges in `S`:
the number of classes of `G.Linked S` on the vertices of `G`. -/
noncomputable def numComponents (S : G.Edge → Prop) : ℕ :=
  (G.verts.toFinset.image fun v ↦ G.verts.toFinset.filter (G.Linked S v)).card

/-! ### The algorithm -/

/-- The label of the vertex `v` in a list of labels aligned with `G.verts`. -/
def labelOf (lab : List ℕ) (v : ℕ) : ℕ := lab.getD (G.verts.idxOf v) 0

/-- The labels `lab` with every label `x` replaced by `y`. -/
def relabel (lab : List ℕ) (x y : ℕ) : List ℕ := lab.map fun z ↦ if z = x then y else z

/-- **Kruskal's greedy with labels** over the edge indices `ks`, from the labels `lab` (aligned
with `G.verts`): an edge whose ends carry different labels is accepted and the two labels are
merged; an edge whose ends carry the same label is skipped. Returns the final labels and the list
of accepted edges. -/
def kruskal : List ℕ → List ℕ → List ℕ × List ℕ
  | lab, [] => (lab, [])
  | lab, k :: ks =>
    let a := G.labelOf lab (G.edges.getD k (0, 0)).1
    let b := G.labelOf lab (G.edges.getD k (0, 0)).2
    if a = b then kruskal lab ks
    else
      let r := kruskal (relabel lab a b) ks
      (r.1, k :: r.2)

/-- The indices of the edges outside `q`, in order. -/
def edgesOutside (q : List Bool) : List ℕ :=
  (List.range G.edges.length).filter fun k ↦ !q.getD k false

/-- The indices of the edges in `q`, in order. -/
def edgesInside (q : List Bool) : List ℕ :=
  (List.range G.edges.length).filter fun k ↦ q.getD k false

/-- The labels after the greedy over the edges outside `q`: the components of `G − q`. -/
def joinTreeLabels (q : List Bool) : List ℕ := (G.kruskal G.verts (G.edgesOutside q)).1

/-- The accepted edges of `q`, when the greedy continues over the edges in `q`. -/
def joinTreeAcc (q : List Bool) : List ℕ :=
  (G.kruskal (G.joinTreeLabels q) (G.edgesInside q)).2

/-- **A spanning tree of the quotient by the components of `G − q`**: the indicator, aligned with
`G.edges`, of the edges of `q` accepted by Kruskal's greedy run first over the edges outside `q`
(not recorded) and then over the edges in `q`. -/
def joinTree (q : List Bool) : List Bool :=
  (List.range G.edges.length).map fun k ↦ (G.joinTreeAcc q).contains k

/-! ### Linkage -/

variable {G}

/-- A relation that holds between the ends of every edge in `S` contains `Linked S`, if it is
`Linked T`. -/
theorem Linked.of_forall {S T : G.Edge → Prop}
    (h : ∀ e, S e → G.Linked T (G.ends e).1 (G.ends e).2) {u v : ℕ} (huv : G.Linked S u v) :
    G.Linked T u v := by
  induction huv with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    have := h e he
    rwa [hends] at this
  | refl => exact Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `Linked S` only depends on the edges in `S`. -/
theorem linked_congr {S T : G.Edge → Prop} (h : ∀ e, S e ↔ T e) {u v : ℕ} :
    G.Linked S u v ↔ G.Linked T u v :=
  ⟨Linked.mono fun e ↦ (h e).1, Linked.mono fun e ↦ (h e).2⟩

/-- **Adding one edge** `k` to `S` merges the classes of its two ends. -/
theorem linked_or_eq_iff {S : G.Edge → Prop} {k : G.Edge} {u v : ℕ} :
    G.Linked (fun e ↦ S e ∨ e = k) u v ↔ G.Linked S u v ∨
      (G.Linked S u (G.ends k).1 ∧ G.Linked S (G.ends k).2 v) ∨
      (G.Linked S u (G.ends k).2 ∧ G.Linked S (G.ends k).1 v) := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      obtain ⟨e, he | rfl, hends⟩ := hxy
      · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e, he, hends⟩)
      · right; left
        simp only [hends]
        exact ⟨Linked.refl _ _, Linked.refl _ _⟩
    | refl => exact Or.inl (Linked.refl _ _)
    | symm x y _ ih =>
      rcases ih with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h₂.symm, h₁.symm⟩)
      · exact Or.inr (Or.inl ⟨h₂.symm, h₁.symm⟩)
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rcases ih₂ with h' | ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩
      · exact Or.inl (h.trans h')
      · exact Or.inr (Or.inl ⟨h.trans h₁', h₂'⟩)
      · exact Or.inr (Or.inr ⟨h.trans h₁', h₂'⟩)
      · exact Or.inr (Or.inl ⟨h₁, h₂.trans h'⟩)
      · exact Or.inl (h₁.trans (h₁'.symm.trans (h₂.symm.trans h₂')))
      · exact Or.inl (h₁.trans h₂')
      · exact Or.inr (Or.inr ⟨h₁, h₂.trans h'⟩)
      · exact Or.inl (h₁.trans h₂')
      · exact Or.inl (h₁.trans (h₁'.symm.trans (h₂.symm.trans h₂')))
  · have hk : G.Linked (fun e ↦ S e ∨ e = k) (G.ends k).1 (G.ends k).2 :=
      linked_ends (Or.inr rfl)
    have mono : ∀ {x y}, G.Linked S x y → G.Linked (fun e ↦ S e ∨ e = k) x y :=
      fun h ↦ h.mono fun _ he ↦ Or.inl he
    rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact mono h
    · exact ((mono h₁).trans hk).trans (mono h₂)
    · exact ((mono h₁).trans hk.symm).trans (mono h₂)

/-- Adding an edge whose ends are already linked does not change `Linked`. -/
theorem linked_or_eq_iff_of_linked {S : G.Edge → Prop} {k : G.Edge}
    (hk : G.Linked S (G.ends k).1 (G.ends k).2) {u v : ℕ} :
    G.Linked (fun e ↦ S e ∨ e = k) u v ↔ G.Linked S u v := by
  rw [linked_or_eq_iff]
  constructor
  · rintro (h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h
    · exact (h₁.trans hk).trans h₂
    · exact (h₁.trans hk.symm).trans h₂
  · exact Or.inl

/-- Without edges, only equal vertices are linked. -/
theorem linked_false_iff {u v : ℕ} : G.Linked (fun _ ↦ False) u v ↔ u = v := by
  constructor
  · intro h
    exact ((h.iff_of_forall (P := fun x ↦ x = u) fun _ he ↦ he.elim).1 rfl).symm
  · rintro rfl
    exact Linked.refl _ _

/-! ### Labels -/

variable (G)

/-- The list `lab` labels the classes of `Linked S`: it is aligned with `G.verts`, and two
vertices carry the same label exactly when they are linked by `S`. -/
def IsLabeling (lab : List ℕ) (S : G.Edge → Prop) : Prop :=
  lab.length = G.verts.length ∧
    ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.labelOf lab u = G.labelOf lab v ↔ G.Linked S u v

/-- The number of distinct labels of the vertices. -/
def numLabels (lab : List ℕ) : ℕ := (G.verts.toFinset.image (G.labelOf lab)).card

variable {G}

/-- Labelings only depend on `Linked S`. -/
theorem IsLabeling.of_linked_iff {lab : List ℕ} {S T : G.Edge → Prop} (h : G.IsLabeling lab S)
    (hST : ∀ u v, G.Linked S u v ↔ G.Linked T u v) : G.IsLabeling lab T :=
  ⟨h.1, fun u hu v hv ↦ (h.2 u hu v hv).trans (hST u v)⟩

/-- Labelings only depend on the edges in `S`. -/
theorem IsLabeling.congr {lab : List ℕ} {S T : G.Edge → Prop} (h : G.IsLabeling lab S)
    (hST : ∀ e, S e ↔ T e) : G.IsLabeling lab T :=
  h.of_linked_iff fun _ _ ↦ linked_congr hST

/-- The label of a vertex after relabeling. -/
theorem labelOf_relabel {lab : List ℕ} (hlen : lab.length = G.verts.length) {v : ℕ}
    (hv : v ∈ G.verts) (x y : ℕ) :
    G.labelOf (relabel lab x y) v = if G.labelOf lab v = x then y else G.labelOf lab v := by
  have hi : G.verts.idxOf v < lab.length := hlen ▸ List.idxOf_lt_length_of_mem hv
  unfold labelOf relabel
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
    List.getElem_map]

/-- The vertices themselves label the vertices. -/
theorem labelOf_verts {v : ℕ} (hv : v ∈ G.verts) : G.labelOf G.verts v = v := by
  unfold labelOf
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hv), List.getElem_idxOf]

/-- Initially every vertex is its own class. -/
theorem isLabeling_verts : G.IsLabeling G.verts fun _ ↦ False :=
  ⟨rfl, fun u hu v hv ↦ by rw [labelOf_verts hu, labelOf_verts hv, linked_false_iff]⟩

/-- Initially there are as many labels as vertices. -/
theorem numLabels_verts (hG : G.WF) : G.numLabels G.verts = G.verts.length := by
  unfold numLabels
  have h : G.verts.toFinset.image (G.labelOf G.verts) = G.verts.toFinset.image id :=
    Finset.image_congr fun v hv ↦ labelOf_verts (List.mem_toFinset.1 hv)
  rw [h, Finset.image_id, List.toFinset_card_of_nodup hG.nodup]

/-- **Merging two classes**: relabeling the class of one end of `k` by that of the other gives
a labeling of `S` with `k` added. -/
theorem IsLabeling.relabel (hG : G.WF) {lab : List ℕ} {S : G.Edge → Prop}
    (h : G.IsLabeling lab S) (k : G.Edge) :
    G.IsLabeling (MGraph.relabel lab (G.labelOf lab (G.ends k).1) (G.labelOf lab (G.ends k).2))
      (fun e ↦ S e ∨ e = k) := by
  refine ⟨by simp [MGraph.relabel, h.1], fun u hu v hv ↦ ?_⟩
  have ha := hG.fst_mem k
  have hb := hG.snd_mem k
  rw [labelOf_relabel h.1 hu, labelOf_relabel h.1 hv, linked_or_eq_iff, ← h.2 u hu v hv,
    ← h.2 u hu _ ha, ← h.2 _ hb v hv, ← h.2 u hu _ hb, ← h.2 _ ha v hv]
  by_cases hab : G.labelOf lab (G.ends k).1 = G.labelOf lab (G.ends k).2
  · rw [hab]
    split_ifs <;> constructor <;> intro <;> omega
  · split_ifs <;> constructor <;> intro <;> omega

/-- Merging two different classes lowers the number of labels by one. -/
theorem numLabels_relabel {lab : List ℕ} (hlen : lab.length = G.verts.length) {a b : ℕ}
    (ha : a ∈ G.verts) (hb : b ∈ G.verts) (hne : G.labelOf lab a ≠ G.labelOf lab b) :
    G.numLabels (relabel lab (G.labelOf lab a) (G.labelOf lab b)) + 1 = G.numLabels lab := by
  unfold numLabels
  have himage : G.verts.toFinset.image (G.labelOf (relabel lab (G.labelOf lab a)
      (G.labelOf lab b))) = (G.verts.toFinset.image (G.labelOf lab)).erase (G.labelOf lab a) := by
    ext y
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_erase]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [labelOf_relabel hlen hv]
      split_ifs with h
      · exact ⟨Ne.symm hne, b, hb, rfl⟩
      · exact ⟨h, v, hv, rfl⟩
    · rintro ⟨hy, v, hv, rfl⟩
      exact ⟨v, hv, by rw [labelOf_relabel hlen hv]; simp [hy]⟩
  rw [himage, Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha))]
  have : 0 < (G.verts.toFinset.image (G.labelOf lab)).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (List.mem_toFinset.2 ha)⟩
  omega

/-- Two maps on `s` with the same fibres have images of the same size. -/
theorem card_image_eq_of_iff {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) :
    (s.image f).card = (s.image g).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h' : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y := fun x hx y hy ↦
      h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hmem : f a ∈ s.image f ↔ g a ∈ s.image g := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hfy⟩
        exact ⟨y, hy, (h y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _)).1 hfy⟩
      · rintro ⟨y, hy, hgy⟩
        exact ⟨y, hy, (h y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _)).2 hgy⟩
    rw [Finset.image_insert, Finset.image_insert, Finset.card_insert_eq_ite,
      Finset.card_insert_eq_ite, ih h']
    by_cases hf : f a ∈ s.image f
    · simp only [hf, hmem.1 hf, ↓reduceIte]
    · simp only [hf, mt hmem.2 hf, ↓reduceIte]

/-- **Labels count components**: for a labeling of `Linked S`, the number of labels is the number
of components. -/
theorem numComponents_eq_numLabels {lab : List ℕ} {S : G.Edge → Prop}
    (h : G.IsLabeling lab S) : G.numComponents S = G.numLabels lab := by
  classical
  unfold numComponents numLabels
  refine card_image_eq_of_iff fun x hx y hy ↦ ?_
  rw [List.mem_toFinset] at hx hy
  rw [h.2 x hx y hy]
  constructor
  · intro hxy
    have : y ∈ G.verts.toFinset.filter (G.Linked S y) := by
      simpa [List.mem_toFinset] using ⟨hy, Linked.refl S y⟩
    rw [← hxy] at this
    exact (Finset.mem_filter.1 this).2
  · intro hxy
    ext w
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ hxy.symm.trans h, fun h ↦ hxy.trans h⟩

/-! ### Correctness of the greedy -/

/-- The accepted edges form a sublist of the edges. -/
theorem kruskal_sublist (lab ks : List ℕ) : (G.kruskal lab ks).2.Sublist ks := by
  induction ks generalizing lab with
  | nil => exact List.Sublist.slnil
  | cons k ks ih =>
    simp only [kruskal]
    split_ifs
    · exact (ih lab).cons k
    · exact (ih _).cons_cons k

/-- **Kruskal's greedy**: starting from a labeling of `Linked S`, the final labels are a labeling
of `S` with the accepted edges added, the ends of every processed edge are linked by `S` and the
accepted edges, and every accepted edge lowers the number of labels by one. -/
theorem kruskal_spec (hG : G.WF) (ks : List ℕ) (hks : ∀ k ∈ ks, k < G.edges.length) :
    ∀ (lab : List ℕ) (S : G.Edge → Prop), G.IsLabeling lab S →
      G.IsLabeling (G.kruskal lab ks).1 (fun e ↦ S e ∨ e.val ∈ (G.kruskal lab ks).2) ∧
      (∀ e : G.Edge, e.val ∈ ks →
        G.Linked (fun e ↦ S e ∨ e.val ∈ (G.kruskal lab ks).2) (G.ends e).1 (G.ends e).2) ∧
      G.numLabels lab = G.numLabels (G.kruskal lab ks).1 + (G.kruskal lab ks).2.length := by
  induction ks with
  | nil =>
    intro lab S h
    exact ⟨h.congr fun e ↦ by simp [kruskal], fun e he ↦ absurd he List.not_mem_nil,
      by simp [kruskal]⟩
  | cons k ks ih =>
    intro lab S h
    have hk : k < G.edges.length := hks k List.mem_cons_self
    have ih := ih fun k hk ↦ hks k (List.mem_cons_of_mem _ hk)
    set e₀ : G.Edge := ⟨k, hk⟩ with he₀
    have hget : G.edges.getD k (0, 0) = G.ends e₀ := List.getD_eq_getElem _ _ hk
    have hval : ∀ e : G.Edge, e.val = k ↔ e = e₀ := fun e ↦ by rw [he₀, Fin.ext_iff]
    simp only [kruskal, hget]
    split_ifs with hab
    · have hlink : G.Linked S (G.ends e₀).1 (G.ends e₀).2 :=
        (h.2 _ (hG.fst_mem e₀) _ (hG.snd_mem e₀)).1 hab
      obtain ⟨h1, h2, h3⟩ := ih lab S h
      refine ⟨h1, fun e he ↦ ?_, h3⟩
      rcases List.mem_cons.1 he with he | he
      · rw [(hval e).1 he]
        exact hlink.mono fun _ h ↦ Or.inl h
      · exact h2 e he
    · obtain ⟨h1, h2, h3⟩ := ih _ _ (h.relabel hG e₀)
      have hiff : ∀ e : G.Edge, ((S e ∨ e = e₀) ∨ e.val ∈ (G.kruskal (relabel lab
          (G.labelOf lab (G.ends e₀).1) (G.labelOf lab (G.ends e₀).2)) ks).2) ↔
          (S e ∨ e.val ∈ k :: (G.kruskal (relabel lab (G.labelOf lab (G.ends e₀).1)
            (G.labelOf lab (G.ends e₀).2)) ks).2) := fun e ↦ by
        rw [List.mem_cons, hval]
        tauto
      refine ⟨h1.congr hiff, fun e he ↦ ?_, ?_⟩
      · rcases List.mem_cons.1 he with he | he
        · rw [(hval e).1 he]
          exact linked_ends (Or.inr List.mem_cons_self)
        · exact (linked_congr hiff).1 (h2 e he)
      · have := numLabels_relabel h.1 (hG.fst_mem e₀) (hG.snd_mem e₀) hab
        simp only [List.length_cons]
        omega

/-! ### The spanning tree of the quotient -/

variable {q : List Bool}

/-- The edges outside `q` are edges. -/
theorem lt_of_mem_edgesOutside {k : ℕ} (hk : k ∈ G.edgesOutside q) : k < G.edges.length :=
  List.mem_range.1 (List.mem_filter.1 hk).1

/-- The edges in `q` are edges. -/
theorem lt_of_mem_edgesInside {k : ℕ} (hk : k ∈ G.edgesInside q) : k < G.edges.length :=
  List.mem_range.1 (List.mem_filter.1 hk).1

/-- An edge is outside `q` exactly when it is not in `G.edgeSet q`. -/
theorem mem_edgesOutside_iff (e : G.Edge) : e.val ∈ G.edgesOutside q ↔ ¬ G.edgeSet q e := by
  simp [edgesOutside, edgeSet, e.isLt]

/-- An edge is in `q` exactly when it is in `G.edgeSet q`. -/
theorem mem_edgesInside_iff (e : G.Edge) : e.val ∈ G.edgesInside q ↔ G.edgeSet q e := by
  simp [edgesInside, edgeSet, e.isLt]

/-- The edges of `joinTree q` are the accepted edges. -/
theorem edgeSet_joinTree_iff (e : G.Edge) :
    G.edgeSet (G.joinTree q) e ↔ e.val ∈ G.joinTreeAcc q := by
  unfold edgeSet joinTree
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    List.contains_iff_mem]

/-- The accepted edges are edges of `q`. -/
theorem mem_edgesInside_of_mem_joinTreeAcc {k : ℕ} (hk : k ∈ G.joinTreeAcc q) :
    k ∈ G.edgesInside q :=
  (kruskal_sublist _ _).subset hk

/-- **`D ⊆ Q`**: the spanning tree uses only edges of `q`. -/
theorem joinTree_sub (q : List Bool) (e : G.Edge) :
    G.edgeSet (G.joinTree q) e → G.edgeSet q e := fun he ↦
  (mem_edgesInside_iff e).1 (mem_edgesInside_of_mem_joinTreeAcc ((edgeSet_joinTree_iff e).1 he))

/-- The two runs of the greedy, combined: the labels after the first run represent the
components of `G − q`, and all edges are linked by the edges accepted in the two runs. -/
private theorem joinTree_runs (hG : G.WF) :
    G.IsLabeling (G.joinTreeLabels q) (fun e ↦ ¬ G.edgeSet q e) ∧
    G.IsLabeling (G.kruskal (G.joinTreeLabels q) (G.edgesInside q)).1
      (fun e ↦ (False ∨ e.val ∈ (G.kruskal G.verts (G.edgesOutside q)).2) ∨
        e.val ∈ G.joinTreeAcc q) ∧
    (∀ e : G.Edge, G.Linked (fun e ↦ (False ∨ e.val ∈ (G.kruskal G.verts (G.edgesOutside q)).2) ∨
        e.val ∈ G.joinTreeAcc q) (G.ends e).1 (G.ends e).2) ∧
    (∀ e : G.Edge, e.val ∈ (G.kruskal G.verts (G.edgesOutside q)).2 → ¬ G.edgeSet q e) ∧
    G.numLabels (G.joinTreeLabels q) =
      G.numLabels (G.kruskal (G.joinTreeLabels q) (G.edgesInside q)).1 +
        (G.joinTreeAcc q).length := by
  obtain ⟨h1, h2, -⟩ := kruskal_spec hG (G.edgesOutside q) (fun _ ↦ lt_of_mem_edgesOutside)
    G.verts (fun _ ↦ False) isLabeling_verts
  obtain ⟨h1', h2', h3'⟩ := kruskal_spec hG (G.edgesInside q) (fun _ ↦ lt_of_mem_edgesInside)
    _ _ h1
  have hout : ∀ e : G.Edge, e.val ∈ (G.kruskal G.verts (G.edgesOutside q)).2 →
      ¬ G.edgeSet q e := fun e he ↦
    (mem_edgesOutside_iff e).1 ((kruskal_sublist _ _).subset he)
  refine ⟨h1.of_linked_iff fun u v ↦ ⟨fun h ↦ h.mono ?_, fun h ↦ h.of_forall ?_⟩, h1', ?_, hout,
    h3'⟩
  · rintro e (he | he)
    · exact he.elim
    · exact hout e he
  · intro e he
    exact h2 e ((mem_edgesOutside_iff e).2 he)
  · intro e
    by_cases he : G.edgeSet q e
    · exact h2' e ((mem_edgesInside_iff e).2 he)
    · exact (h2 e ((mem_edgesOutside_iff e).2 he)).mono fun _ h ↦ Or.inl h

/-- **Connectivity**: on a connected well-formed graph, the edges outside `q` and the edges of
`joinTree q` connect all vertices. -/
theorem connectedBy_joinTree (hG : G.WF) (hc : G.IsConnected) (q : List Bool) :
    G.ConnectedBy fun e ↦ ¬ G.edgeSet q e ∨ G.edgeSet (G.joinTree q) e := by
  obtain ⟨-, -, hall, hout, -⟩ := joinTree_runs (q := q) hG
  intro u hu v hv
  refine ((hc u hu v hv).of_forall fun e _ ↦ hall e).mono ?_
  rintro e ((he | he) | he)
  · exact he.elim
  · exact Or.inl (hout e he)
  · exact Or.inr ((edgeSet_joinTree_iff e).2 he)

/-- The number of edges of `joinTree q` is the number of accepted edges. -/
theorem card_filter_joinTree :
    (Finset.univ.filter fun e : G.Edge ↦ (G.joinTree q).getD e.val false = true).card =
      (G.joinTreeAcc q).length := by
  have hnd : (G.joinTreeAcc q).Nodup :=
    ((kruskal_sublist _ _).nodup (List.nodup_range.filter _))
  rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_image_of_injective _ Fin.val_injective]
  congr 1
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (edgeSet_joinTree_iff e).1 he
  · intro hx
    have hlt : x < G.edges.length := lt_of_mem_edgesInside (mem_edgesInside_of_mem_joinTreeAcc hx)
    exact ⟨⟨x, hlt⟩, (edgeSet_joinTree_iff (G := G) ⟨x, hlt⟩).2 hx, rfl⟩

/-- **The size of the spanning tree of the quotient**: on a connected well-formed graph with a
vertex, `joinTree q` has one edge less than `G − q` has components. -/
theorem card_joinTree (hG : G.WF) (hc : G.IsConnected) (hne : G.verts ≠ []) (q : List Bool) :
    (Finset.univ.filter fun e : G.Edge ↦ (G.joinTree q).getD e.val false = true).card + 1 =
      G.numComponents fun e ↦ ¬ G.edgeSet q e := by
  obtain ⟨h1, h1', hall, -, hcount⟩ := joinTree_runs (q := q) hG
  rw [card_filter_joinTree, numComponents_eq_numLabels h1, hcount]
  obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hone : G.numLabels (G.kruskal (G.joinTreeLabels q) (G.edgesInside q)).1 = 1 := by
    unfold numLabels
    rw [Finset.card_eq_one]
    refine ⟨G.labelOf (G.kruskal (G.joinTreeLabels q) (G.edgesInside q)).1 v₀, ?_⟩
    ext y
    simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (h1'.2 v hv v₀ hv₀).2 ((hc v hv v₀ hv₀).of_forall fun e _ ↦ hall e)
    · rintro rfl
      exact ⟨v₀, hv₀, rfl⟩
  omega

/-! ### Isolated vertices -/

/-- Vertices without an edge of `S` (selected by any predicate `P`) are distinct singleton
classes, so there are at most `numComponents S` of them. -/
theorem card_filter_le_numComponents (hG : G.WF) (S : G.Edge → Prop) (P : ℕ → Bool)
    (hP : ∀ v ∈ G.verts, P v = true → ∀ e, S e → ¬ G.Incident e v) :
    (G.verts.filter P).length ≤ G.numComponents S := by
  classical
  have hsingle : ∀ v ∈ G.verts, P v = true →
      G.verts.toFinset.filter (G.Linked S v) = {v} := by
    intro v hv hPv
    ext w
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hvw⟩
      by_contra hne
      obtain ⟨e, he, hinc⟩ := hvw.exists_incident_of_ne (Ne.symm hne)
      exact hP v hv hPv e he hinc
    · rintro rfl
      exact ⟨hv, Linked.refl _ _⟩
  have hnd : (G.verts.filter P).Nodup := hG.nodup.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold numComponents
  calc (G.verts.filter P).toFinset.card
      = ((G.verts.filter P).toFinset.image
          fun v ↦ G.verts.toFinset.filter (G.Linked S v)).card := by
        refine (Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_).symm
        simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hx hy
        have hxy' : G.verts.toFinset.filter (G.Linked S x) =
            G.verts.toFinset.filter (G.Linked S y) := hxy
        rw [hsingle x hx.1 hx.2, hsingle y hy.1 hy.2] at hxy'
        exact Finset.singleton_injective hxy'
    _ ≤ _ := by
        refine Finset.card_le_card fun C hC ↦ ?_
        simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter] at hC ⊢
        obtain ⟨v, ⟨hv, -⟩, rfl⟩ := hC
        exact ⟨v, hv, by congr⟩

open Classical in
/-- The vertices without an edge of `S` are at most `numComponents S`. -/
theorem card_isolated_le (hG : G.WF) (S : G.Edge → Prop) :
    (G.verts.filter fun v ↦ decide (∀ e, S e → ¬ G.Incident e v)).length ≤ G.numComponents S :=
  card_filter_le_numComponents hG S _ fun _ _ h ↦ of_decide_eq_true h

end MGraph

end GraphicTSP
