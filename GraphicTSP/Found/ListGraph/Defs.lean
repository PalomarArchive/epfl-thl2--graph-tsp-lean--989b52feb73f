module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Simple graphs as edge lists

A finite simple graph on `ℕ` given as data by a list of edges (`EdgeList`), and the graphs derived
from it: subgraphs induced on a vertex list `W`, without some edges, and with a root edge `ab`
added. (To be ported to `MGraph`.)

* `adjB Γ x y`: `x` and `y` are distinct and `(x, y)` or `(y, x)` is listed in `Γ`, as a Boolean;
  `toGraph Γ` is the simple graph with this adjacency (decidable, computable).
* `restr A W F`: the subgraph of `A` induced on the set `W`, without the edges in `F`; vertices
  outside `W` are isolated, so the vertex type stays `ℕ`. `hg Γ W F` is `restr (toGraph Γ) W F`
  for a list `W` of vertices: the graph `H − F` of the vertex list `W`.
* `rooted G a b`: `G` plus the root edge `ab` (nothing if `a = b`: a loop never helps
  connectivity). `gg Γ W a b F`: the graph `G − F = H − F + ab`.
* `edgeSetOf F`, `blockedB F x y`: a list of edges as a set of `Sym2 ℕ`, and its membership test.
* `delVerts W xs`: `W` without the vertices in `xs`. `nbrsIn Γ W x`: the neighbors of `x` in `W`
  (in the order of `W`); `degIn Γ W x` their number.
-/

@[expose] public section

namespace GraphicTSP.ListGraph

/-! ### The ambient graph -/

/-- A finite simple graph on `ℕ`, given by a list of edges. Listed pairs `(x, x)` are ignored, and
an edge may be listed in either order, or more than once. -/
abbrev EdgeList := List (ℕ × ℕ)

/-- Adjacency in the graph of the edge list `Γ`, as a Boolean: `x ≠ y` and `(x, y)` or `(y, x)` is
listed. -/
def adjB (Γ : EdgeList) (x y : ℕ) : Bool :=
  x != y && (Γ.contains (x, y) || Γ.contains (y, x))

theorem adjB_eq_true {Γ : EdgeList} {x y : ℕ} :
    adjB Γ x y = true ↔ x ≠ y ∧ ((x, y) ∈ Γ ∨ (y, x) ∈ Γ) := by
  simp [adjB]

theorem adjB_comm (Γ : EdgeList) (x y : ℕ) : adjB Γ x y = adjB Γ y x := by
  unfold adjB
  rw [bne_comm, Bool.or_comm]

@[simp] theorem adjB_self (Γ : EdgeList) (x : ℕ) : adjB Γ x x = false := by
  simp [adjB]

/-- The simple graph on `ℕ` with the edges listed in `Γ`. -/
def toGraph (Γ : EdgeList) : SimpleGraph ℕ where
  Adj x y := adjB Γ x y = true
  symm := ⟨fun x y h ↦ by rwa [adjB_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

instance (Γ : EdgeList) : DecidableRel (toGraph Γ).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (adjB Γ x y = true))

theorem toGraph_adj {Γ : EdgeList} {x y : ℕ} :
    (toGraph Γ).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ Γ ∨ (y, x) ∈ Γ) :=
  adjB_eq_true

theorem toGraph_adj_iff_adjB {Γ : EdgeList} {x y : ℕ} :
    (toGraph Γ).Adj x y ↔ adjB Γ x y = true := Iff.rfl

/-- The listed pairs `(x, y)` with `x ≠ y` are edges. -/
theorem toGraph_adj_of_mem {Γ : EdgeList} {x y : ℕ} (h : (x, y) ∈ Γ) (hne : x ≠ y) :
    (toGraph Γ).Adj x y :=
  toGraph_adj.2 ⟨hne, Or.inl h⟩

/-! ### Edge lists as sets of edges -/

/-- The edges listed in `F`, as a set of unordered pairs. -/
def edgeSetOf (F : EdgeList) : Set (Sym2 ℕ) := {e | ∃ p ∈ F, e = s(p.1, p.2)}

/-- `F` lists the edge `xy` (in either order). -/
def blockedB (F : EdgeList) (x y : ℕ) : Bool := F.contains (x, y) || F.contains (y, x)

theorem mem_edgeSetOf {F : EdgeList} {x y : ℕ} :
    s(x, y) ∈ edgeSetOf F ↔ (x, y) ∈ F ∨ (y, x) ∈ F := by
  constructor
  · rintro ⟨⟨p, q⟩, hp, he⟩
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨(x, y), h, rfl⟩
    · exact ⟨(y, x), h, Sym2.eq_swap⟩

theorem blockedB_eq_true {F : EdgeList} {x y : ℕ} :
    blockedB F x y = true ↔ s(x, y) ∈ edgeSetOf F := by
  rw [mem_edgeSetOf]
  simp [blockedB]

@[simp] theorem edgeSetOf_nil : edgeSetOf [] = ∅ := by
  ext e
  simp [edgeSetOf]

theorem edgeSetOf_singleton (x y : ℕ) : edgeSetOf [(x, y)] = {s(x, y)} := by
  ext e
  simp [edgeSetOf]

/-! ### Induced subgraphs without some edges, and root edges -/

/-- The subgraph of `A` induced on `W`, without the edges in `F`. Vertices outside `W` are
isolated, so the vertex type stays `ℕ`. -/
def restr (A : SimpleGraph ℕ) (W : Set ℕ) (F : Set (Sym2 ℕ)) : SimpleGraph ℕ where
  Adj x y := x ∈ W ∧ y ∈ W ∧ A.Adj x y ∧ s(x, y) ∉ F
  symm := ⟨fun x y ⟨hx, hy, h, hF⟩ ↦ ⟨hy, hx, h.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x h ↦ A.loopless.irrefl x h.2.2.1⟩

@[simp] theorem restr_adj {A : SimpleGraph ℕ} {W : Set ℕ} {F : Set (Sym2 ℕ)} {x y : ℕ} :
    (restr A W F).Adj x y ↔ x ∈ W ∧ y ∈ W ∧ A.Adj x y ∧ s(x, y) ∉ F := Iff.rfl

/-- `restr` is monotone in the vertex set and antitone in the deleted edges. -/
theorem restr_mono {A : SimpleGraph ℕ} {W W' : Set ℕ} {F F' : Set (Sym2 ℕ)} (hW : W ⊆ W')
    (hF : F' ⊆ F) : restr A W F ≤ restr A W' F' :=
  fun _ _ ⟨hx, hy, h, he⟩ ↦ ⟨hW hx, hW hy, h, fun h' ↦ he (hF h')⟩

theorem restr_le (A : SimpleGraph ℕ) (W : Set ℕ) (F : Set (Sym2 ℕ)) : restr A W F ≤ A :=
  fun _ _ h ↦ h.2.2.1

/-- Deleting edges from `restr A W F` deletes them from `F`'s complement. -/
theorem deleteEdges_restr (A : SimpleGraph ℕ) (W : Set ℕ) (F F' : Set (Sym2 ℕ)) :
    (restr A W F).deleteEdges F' = restr A W (F ∪ F') := by
  ext x y
  simp only [SimpleGraph.deleteEdges_adj, restr_adj, Set.mem_union, not_or]
  tauto

/-- Two distinct vertices that are reachable in `restr A W F` lie in `W`. -/
theorem Reachable.mem_of_ne_restr {A : SimpleGraph ℕ} {W : Set ℕ} {F : Set (Sym2 ℕ)} {x y : ℕ}
    (h : (restr A W F).Reachable x y) (hne : x ≠ y) : x ∈ W ∧ y ∈ W := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨z, hz, _⟩
  · exact absurd rfl hne
  rcases Relation.ReflTransGen.cases_tail h with rfl | ⟨w, _, hw⟩
  · exact absurd rfl hne
  exact ⟨hz.1, hw.2.1⟩

/-- The graph `G` plus the root edge `ab`; nothing is added when `a = b` (a loop does not change
connectivity). Parallel root edges (`G.Adj a b`) are allowed: deleting the edge `ab` of `G`
(with `restr`'s `F`) keeps the root. -/
def rooted (G : SimpleGraph ℕ) (a b : ℕ) : SimpleGraph ℕ :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

theorem rooted_adj {G : SimpleGraph ℕ} {a b x y : ℕ} :
    (rooted G a b).Adj x y ↔ G.Adj x y ∨ (s(x, y) = s(a, b) ∧ x ≠ y) := by
  simp [rooted, SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]

theorem le_rooted (G : SimpleGraph ℕ) (a b : ℕ) : G ≤ rooted G a b := le_sup_left

theorem rooted_mono {G G' : SimpleGraph ℕ} (h : G ≤ G') (a b : ℕ) :
    rooted G a b ≤ rooted G' a b :=
  sup_le_sup_right h _

theorem rooted_comm (G : SimpleGraph ℕ) (a b : ℕ) : rooted G a b = rooted G b a := by
  simp [rooted, Sym2.eq_swap]

/-- The root edge joins its ends. -/
theorem rooted_reachable (G : SimpleGraph ℕ) (a b : ℕ) : (rooted G a b).Reachable a b := by
  by_cases h : a = b
  · exact h ▸ SimpleGraph.Reachable.refl _
  · exact (rooted_adj.2 (Or.inr ⟨rfl, h⟩)).reachable

/-- With a loop root nothing is added. -/
@[simp] theorem rooted_self (G : SimpleGraph ℕ) (a : ℕ) : rooted G a a = G := by
  ext x y
  simp only [rooted_adj, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hne⟩)
    · exact h
    · exact absurd rfl hne
    · exact absurd rfl hne
  · exact Or.inl

/-! ### The graphs of a vertex list -/

/-- `H − F` for the vertex list `W`: the subgraph of the ambient graph induced on `W`, without the
edges in `F`. -/
abbrev hg (Γ : EdgeList) (W : List ℕ) (F : Set (Sym2 ℕ)) : SimpleGraph ℕ :=
  restr (toGraph Γ) {x | x ∈ W} F

/-- `G − F = H − F + ab` for the vertex list `W` and the root `ab`. -/
abbrev gg (Γ : EdgeList) (W : List ℕ) (a b : ℕ) (F : Set (Sym2 ℕ)) : SimpleGraph ℕ :=
  rooted (hg Γ W F) a b

theorem hg_adj {Γ : EdgeList} {W : List ℕ} {F : Set (Sym2 ℕ)} {x y : ℕ} :
    (hg Γ W F).Adj x y ↔ x ∈ W ∧ y ∈ W ∧ (toGraph Γ).Adj x y ∧ s(x, y) ∉ F := Iff.rfl

theorem hg_mono {Γ : EdgeList} {W W' : List ℕ} {F F' : Set (Sym2 ℕ)} (hW : ∀ x ∈ W, x ∈ W')
    (hF : F' ⊆ F) : hg Γ W F ≤ hg Γ W' F' :=
  restr_mono (fun x hx ↦ hW x hx) hF

/-- `hg` depends on `W` only through its members. -/
theorem hg_congr {Γ : EdgeList} {W W' : List ℕ} (h : ∀ x, x ∈ W ↔ x ∈ W') (F : Set (Sym2 ℕ)) :
    hg Γ W F = hg Γ W' F := by
  ext x y
  simp only [hg_adj, h]

/-! ### Vertex lists -/

/-- `W` without the vertices in `xs`. -/
def delVerts (W xs : List ℕ) : List ℕ := W.filter fun x ↦ !xs.contains x

@[simp] theorem mem_delVerts {W xs : List ℕ} {x : ℕ} : x ∈ delVerts W xs ↔ x ∈ W ∧ x ∉ xs := by
  simp [delVerts]

theorem delVerts_sublist (W xs : List ℕ) : (delVerts W xs).Sublist W := List.filter_sublist

theorem Nodup.delVerts {W : List ℕ} (h : W.Nodup) (xs : List ℕ) : (delVerts W xs).Nodup :=
  h.sublist (delVerts_sublist W xs)

/-- The neighbors of `x` in `W`, in the order of `W`. -/
def nbrsIn (Γ : EdgeList) (W : List ℕ) (x : ℕ) : List ℕ := W.filter (adjB Γ x)

@[simp] theorem mem_nbrsIn {Γ : EdgeList} {W : List ℕ} {x y : ℕ} :
    y ∈ nbrsIn Γ W x ↔ y ∈ W ∧ (toGraph Γ).Adj x y := by
  simp [nbrsIn, toGraph_adj_iff_adjB]

theorem Nodup.nbrsIn {W : List ℕ} (h : W.Nodup) (Γ : EdgeList) (x : ℕ) : (nbrsIn Γ W x).Nodup :=
  h.sublist List.filter_sublist

/-- The number of neighbors of `x` in `W` (counted with the multiplicities of `W`). -/
def degIn (Γ : EdgeList) (W : List ℕ) (x : ℕ) : ℕ := (nbrsIn Γ W x).length

theorem degIn_le_length (Γ : EdgeList) (W : List ℕ) (x : ℕ) : degIn Γ W x ≤ W.length :=
  List.filter_sublist.length_le

/-- `degIn` is monotone along sublists. -/
theorem degIn_le_of_sublist (Γ : EdgeList) {W W' : List ℕ} (h : W.Sublist W') (x : ℕ) :
    degIn Γ W x ≤ degIn Γ W' x :=
  (h.filter _).length_le

/-- With a duplicate-free vertex list, `degIn` counts the neighbors: it is the number of
neighbors in any duplicate-free list with the same members. -/
theorem degIn_congr (Γ : EdgeList) {W W' : List ℕ} (hW : W.Nodup) (hW' : W'.Nodup)
    (h : ∀ y, y ∈ W ↔ y ∈ W') (x : ℕ) : degIn Γ W x = degIn Γ W' x := by
  unfold degIn nbrsIn
  exact ((List.perm_ext_iff_of_nodup hW hW').2 h).filter _ |>.length_eq

end GraphicTSP.ListGraph
