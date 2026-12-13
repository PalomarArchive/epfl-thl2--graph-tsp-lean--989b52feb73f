module

public import GraphicTSP.Block.Spec

/-!
# Ears in a block: the subdivided quotient and the Menger toolkit (§5.5)

The ear procedure of Lemma 5.12 runs on the quotient `Q = bi.quot Gx` of a block (vertex `0`
the parent, vertex `i + 1` the kid `i`). All graph theory is done on the **subdivision** `SQ` of
`Q`: the vertex `v` of `Q` is the node `2 v`, the edge with index `e` is the node `2 e + 1`, and
`2 v`, `2 e + 1` are adjacent when `v` is an end of `e`. Vertex-disjoint paths of `SQ` are vertex-
and edge-disjoint paths of `Q`; parallel edges need no special treatment, and the incidences at a
vertex are the edge nodes at its node.

* `SA Q`: adjacency of `SQ`; `Lk Q X`: linkage inside a node set `X`; `Conn`, `Conn2`: connected,
  and connected after deleting any one node.
* `qg Q l`: `SQ` induced on the node list `l`, the graph handed to the disjoint-paths algorithm.
* `exists_nodup_sublist_chain`: walks shortcut to paths; `cut T p`: a path stopped at its first
  node in `T`.
* `conn2_nodesQ`: a nonseparable `Q` (with two parallel edges when it has two vertices) has a
  `2`-connected subdivision.
-/

@[expose] public section

namespace GraphicTSP

namespace Ears

open MGraph

/-! ### The subdivision -/

section SQ

variable (Q : MGraph)

/-- The ends of the edge with index `e` of `Q`. -/
def qe (e : ℕ) : ℕ × ℕ := Q.edges.getD e (0, 0)

/-- `v` is an end of the edge with index `e` of `Q`. -/
def IsEnd (v e : ℕ) : Prop := e < Q.edges.length ∧ ((qe Q e).1 = v ∨ (qe Q e).2 = v)

/-- The edges of the subdivision: `(2 v, 2 e + 1)` for each end `v` of each edge `e`. -/
def sqEdges : List (ℕ × ℕ) :=
  (List.range Q.edges.length).flatMap fun e ↦
    [(2 * (qe Q e).1, 2 * e + 1), (2 * (qe Q e).2, 2 * e + 1)]

/-- Adjacency in the subdivision. -/
def SA (u v : ℕ) : Prop := (u, v) ∈ sqEdges Q ∨ (v, u) ∈ sqEdges Q

instance (u v : ℕ) : Decidable (SA Q u v) := by unfold SA; infer_instance

/-- The nodes of the subdivision: vertices `2 v`, then edges `2 e + 1`. -/
def nodesQ : List ℕ := Q.verts.map (2 * ·) ++ (List.range Q.edges.length).map (2 * · + 1)

variable {Q}

theorem mem_sqEdges {x y : ℕ} :
    (x, y) ∈ sqEdges Q ↔ ∃ e v, IsEnd Q v e ∧ x = 2 * v ∧ y = 2 * e + 1 := by
  simp only [sqEdges, List.mem_flatMap, List.mem_range, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false, IsEnd]
  constructor
  · rintro ⟨e, he, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨e, _, ⟨he, Or.inl rfl⟩, rfl, rfl⟩
    · exact ⟨e, _, ⟨he, Or.inr rfl⟩, rfl, rfl⟩
  · rintro ⟨e, v, ⟨he, (rfl | rfl)⟩, rfl, rfl⟩
    · exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩

theorem sa_iff {u v : ℕ} : SA Q u v ↔ ∃ e w, IsEnd Q w e ∧
    ((u = 2 * w ∧ v = 2 * e + 1) ∨ (u = 2 * e + 1 ∧ v = 2 * w)) := by
  unfold SA
  rw [mem_sqEdges, mem_sqEdges]
  constructor
  · rintro (⟨e, w, h, rfl, rfl⟩ | ⟨e, w, h, rfl, rfl⟩)
    · exact ⟨e, w, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e, w, h, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨e, w, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨e, w, h, rfl, rfl⟩
    · exact Or.inr ⟨e, w, h, rfl, rfl⟩

theorem SA.symm {u v : ℕ} (h : SA Q u v) : SA Q v u := Or.symm h

theorem SA.ne {u v : ℕ} (h : SA Q u v) : u ≠ v := by
  rw [sa_iff] at h
  obtain ⟨e, w, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h <;> omega

/-- Adjacent nodes have different parities. -/
theorem SA.mod_two {u v : ℕ} (h : SA Q u v) : u % 2 + v % 2 = 1 := by
  rw [sa_iff] at h
  obtain ⟨e, w, -, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h <;> omega

theorem sa_vert_edge {v e : ℕ} : SA Q (2 * v) (2 * e + 1) ↔ IsEnd Q v e := by
  rw [sa_iff]
  constructor
  · rintro ⟨e', w, h, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · obtain rfl : v = w := by omega
      obtain rfl : e = e' := by omega
      exact h
    · omega
  · intro h
    exact ⟨e, v, h, Or.inl ⟨rfl, rfl⟩⟩

theorem sa_edge_vert {v e : ℕ} : SA Q (2 * e + 1) (2 * v) ↔ IsEnd Q v e :=
  ⟨fun h ↦ sa_vert_edge.1 h.symm, fun h ↦ (sa_vert_edge.2 h).symm⟩

theorem IsEnd.lt {v e : ℕ} (h : IsEnd Q v e) : e < Q.edges.length := h.1

/-- In a well-formed `Q`, the two ends of an edge are distinct vertices. -/
theorem qe_mem (hQ : Q.WF) {e : ℕ} (he : e < Q.edges.length) :
    (qe Q e).1 ∈ Q.verts ∧ (qe Q e).2 ∈ Q.verts ∧ (qe Q e).1 ≠ (qe Q e).2 := by
  have : qe Q e ∈ Q.edges := by
    unfold qe; rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
  exact hQ.2 _ this

theorem IsEnd.mem (hQ : Q.WF) {v e : ℕ} (h : IsEnd Q v e) : v ∈ Q.verts := by
  obtain ⟨he, h | h⟩ := h
  · exact h ▸ (qe_mem hQ he).1
  · exact h ▸ (qe_mem hQ he).2.1

/-- An edge has an end other than any given vertex. -/
theorem exists_end_ne (hQ : Q.WF) {e : ℕ} (he : e < Q.edges.length) (z : ℕ) :
    ∃ v, IsEnd Q v e ∧ v ≠ z := by
  by_cases h : (qe Q e).1 = z
  · exact ⟨(qe Q e).2, ⟨he, Or.inr rfl⟩, fun h' ↦ (qe_mem hQ he).2.2 (h.trans h'.symm)⟩
  · exact ⟨(qe Q e).1, ⟨he, Or.inl rfl⟩, h⟩

/-- Two distinct ends of an edge are its two ends. -/
theorem IsEnd.eq_or_eq {v w x e : ℕ} (hv : IsEnd Q v e) (hw : IsEnd Q w e) (hvw : v ≠ w)
    (hx : IsEnd Q x e) : x = v ∨ x = w := by
  obtain ⟨-, hv | hv⟩ := hv <;> obtain ⟨-, hw | hw⟩ := hw <;> obtain ⟨-, hx | hx⟩ := hx <;>
    subst_vars <;> simp_all

theorem mem_nodesQ {x : ℕ} :
    x ∈ nodesQ Q ↔ (∃ v ∈ Q.verts, x = 2 * v) ∨ ∃ e < Q.edges.length, x = 2 * e + 1 := by
  simp only [nodesQ, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨e, he, rfl⟩

theorem nodup_nodesQ (hQ : Q.WF) : (nodesQ Q).Nodup := by
  unfold nodesQ
  refine List.Nodup.append (hQ.1.map fun a b h ↦ by omega)
    ((List.nodup_range).map fun a b h ↦ by omega) ?_
  simp only [List.disjoint_left, List.mem_map, List.mem_range, not_exists, not_and]
  rintro _ ⟨v, -, rfl⟩ e - h
  omega

theorem SA.mem_nodesQ (hQ : Q.WF) {u v : ℕ} (h : SA Q u v) : u ∈ nodesQ Q := by
  rw [sa_iff] at h
  obtain ⟨e, w, hw, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := h
  · exact Ears.mem_nodesQ.2 (Or.inl ⟨w, hw.mem hQ, rfl⟩)
  · exact Ears.mem_nodesQ.2 (Or.inr ⟨e, hw.lt, rfl⟩)

end SQ

/-! ### Linkage inside a node set -/

section Link

variable {Q : MGraph}

/-- One step of `SQ` inside the node set `X`. -/
def Rel (Q : MGraph) (X : ℕ → Prop) (u v : ℕ) : Prop := X u ∧ X v ∧ SA Q u v

/-- `u` and `v` are linked inside `X`. -/
def Lk (Q : MGraph) (X : ℕ → Prop) : ℕ → ℕ → Prop := Relation.ReflTransGen (Rel Q X)

/-- Every two nodes of `X` are linked inside `X`. -/
def Conn (Q : MGraph) (X : ℕ → Prop) : Prop := ∀ u v, X u → X v → Lk Q X u v

/-- The node set `X` without the node `z`. -/
def del (X : ℕ → Prop) (z : ℕ) : ℕ → Prop := fun x ↦ X x ∧ x ≠ z

/-- `X` is connected, and stays connected after deleting any one node. -/
def Conn2 (Q : MGraph) (X : ℕ → Prop) : Prop := Conn Q X ∧ ∀ z, Conn Q (del X z)

theorem Rel.symm {X : ℕ → Prop} {u v : ℕ} (h : Rel Q X u v) : Rel Q X v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Lk.refl (X : ℕ → Prop) (u : ℕ) : Lk Q X u u := Relation.ReflTransGen.refl

theorem Lk.single {X : ℕ → Prop} {u v : ℕ} (h : Rel Q X u v) : Lk Q X u v :=
  Relation.ReflTransGen.single h

theorem Lk.trans {X : ℕ → Prop} {u v w : ℕ} (h₁ : Lk Q X u v) (h₂ : Lk Q X v w) :
    Lk Q X u w := Relation.ReflTransGen.trans h₁ h₂

theorem Lk.symm {X : ℕ → Prop} {u v : ℕ} (h : Lk Q X u v) : Lk Q X v u := by
  induction h with
  | refl => exact Lk.refl _ _
  | tail _ hr ih => exact (Lk.single hr.symm).trans ih

theorem Lk.mono {X Y : ℕ → Prop} (hXY : ∀ x, X x → Y x) {u v : ℕ} (h : Lk Q X u v) :
    Lk Q Y u v := by
  induction h with
  | refl => exact Lk.refl _ _
  | tail _ hr ih => exact ih.trans (Lk.single ⟨hXY _ hr.1, hXY _ hr.2.1, hr.2.2⟩)

/-- Linkage only involves nodes of `X` (or is trivial). -/
theorem Lk.mem {X : ℕ → Prop} {u v : ℕ} (h : Lk Q X u v) : u = v ∨ (X u ∧ X v) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hr ih =>
    rcases ih with rfl | ⟨hu, -⟩
    · exact Or.inr ⟨hr.1, hr.2.1⟩
    · exact Or.inr ⟨hu, hr.2.1⟩

/-- A chain of adjacent nodes of `X` links its first node to each of its nodes. -/
theorem lk_of_chain {X : ℕ → Prop} {a : ℕ} {l : List ℕ} (hc : (a :: l).IsChain (SA Q))
    (hX : ∀ x ∈ a :: l, X x) : ∀ x ∈ a :: l, Lk Q X a x := by
  induction l generalizing a with
  | nil => simp only [List.mem_singleton, forall_eq]; exact Lk.refl _ _
  | cons b l ih =>
    rw [List.isChain_cons_cons] at hc
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Lk.refl _ _
    · have hab : Lk Q X a b := Lk.single ⟨hX _ List.mem_cons_self,
        hX _ (List.mem_cons_of_mem _ List.mem_cons_self), hc.1⟩
      exact hab.trans (ih hc.2 (fun y hy ↦ hX y (List.mem_cons_of_mem _ hy)) x hx)

/-- Any two nodes of a chain of nodes of `X` are linked inside `X`. -/
theorem lk_of_chain' {X : ℕ → Prop} {l : List ℕ} (hc : l.IsChain (SA Q)) (hX : ∀ x ∈ l, X x)
    {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) : Lk Q X x y := by
  cases l with
  | nil => simp at hx
  | cons a l => exact (lk_of_chain hc hX x hx).symm.trans (lk_of_chain hc hX y hy)

/-- A link inside `X` is a chain inside `X`. -/
theorem Lk.exists_chain {X : ℕ → Prop} {u v : ℕ} (h : Lk Q X u v) (hu : X u) :
    ∃ l : List ℕ, (u :: l).IsChain (SA Q) ∧ (∀ x ∈ u :: l, X x) ∧
      (u :: l).getLast (List.cons_ne_nil _ _) = v := by
  obtain ⟨l, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  refine ⟨l, hc.imp fun _ _ h ↦ h.2.2, ?_, hl⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact hu
  · obtain ⟨s, t, hst⟩ := List.append_of_mem hx
    have : ((u :: s) ++ x :: t).IsChain (Rel Q X) := by
      rw [List.cons_append, ← hst]; exact hc
    have h2 := (List.isChain_append.1 this).2.2
    have hne : (u :: s).getLast? = some ((u :: s).getLast (List.cons_ne_nil _ _)) :=
      List.getLast?_eq_some_getLast _
    exact (h2 _ hne x rfl).2.1

end Link

/-! ### Paths from walks -/

section Shortcut

variable {α : Type*}

/-- **Shortcutting**: a nonempty chain contains, as a sublist, a chain without repetitions with
the same first and last entries. -/
theorem exists_nodup_sublist_chain {R : α → α → Prop} :
    ∀ (l : List α), l.IsChain R → l ≠ [] → ∃ l' : List α, l'.Sublist l ∧ l'.Nodup ∧
      l'.IsChain R ∧ l'.head? = l.head? ∧ l'.getLast? = l.getLast?
  | l => fun hc hne ↦ by
    classical
    by_cases hnd : l.Nodup
    · exact ⟨l, List.Sublist.refl _, hnd, hc, rfl, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, [a, a].Sublist l := by
      by_contra h
      exact hnd (List.nodup_iff_sublist.2 fun a ha ↦ h ⟨a, ha⟩)
    obtain ⟨r₁, r₂, rfl, h₁, h₂⟩ := List.cons_sublist_iff.1 ha
    obtain ⟨s, t, rfl⟩ := List.append_of_mem h₁
    have h₂' : a ∈ r₂ := List.singleton_sublist.1 h₂
    obtain ⟨u, w, rfl⟩ := List.append_of_mem h₂'
    -- the list is `s ++ a :: t ++ (u ++ a :: w)`; drop `t ++ u ++ [a]`
    have hlen : (s ++ a :: w).length < (s ++ a :: t ++ (u ++ a :: w)).length := by
      simp only [List.length_append, List.length_cons]; omega
    have hc' : (s ++ a :: w).IsChain R := by
      have hA : (s ++ [a]).IsChain R := by
        have := hc.prefix (l₁ := s ++ [a]) ⟨t ++ (u ++ a :: w), by simp⟩
        exact this
      have hB : ([a] ++ w).IsChain R := by
        have := hc.suffix (l₁ := a :: w) ⟨s ++ a :: t ++ u, by simp⟩
        exact this
      have := hA.append_overlap hB (by simp)
      simpa using this
    obtain ⟨l', hsub, hnd', hc'', hh, hl⟩ :=
      exists_nodup_sublist_chain (s ++ a :: w) hc' (by simp)
    refine ⟨l', hsub.trans ?_, hnd', hc'', ?_, ?_⟩
    · exact (List.Sublist.append_left (List.Sublist.cons_cons a
        ((List.sublist_append_right (t ++ u ++ [a]) w))) s).trans (by simp)
    · rw [hh]; cases s <;> simp
    · rw [hl, show s ++ a :: t ++ (u ++ a :: w) = (s ++ a :: (t ++ u)) ++ (a :: w) by simp,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
termination_by l => l.length

end Shortcut

/-! ### Stopping a path at its first node of a target list -/

/-- `p` up to and including its first node in `T` (all of `p` if there is none). -/
def cut (T : List ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: p => if x ∈ T then [x] else x :: cut T p

theorem cut_prefix (T : List ℕ) : ∀ p : List ℕ, cut T p <+: p
  | [] => List.prefix_refl _
  | x :: p => by
    unfold cut
    split_ifs
    · exact ⟨p, rfl⟩
    · exact (List.prefix_cons_inj x).2 (cut_prefix T p)

theorem cut_head? (T : List ℕ) : ∀ p : List ℕ, (cut T p).head? = p.head?
  | [] => rfl
  | x :: p => by unfold cut; split_ifs <;> rfl

theorem cut_spec (T : List ℕ) : ∀ p : List ℕ, (∃ x ∈ p, x ∈ T) →
    ∃ q t, cut T p = q ++ [t] ∧ t ∈ T ∧ ∀ y ∈ q, y ∉ T
  | [] => by simp
  | x :: p => by
    intro h
    unfold cut
    split_ifs with hx
    · exact ⟨[], x, rfl, hx, by simp⟩
    · have h' : ∃ y ∈ p, y ∈ T := by
        obtain ⟨y, hy, hyT⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd hyT hx
        · exact ⟨y, hy, hyT⟩
      obtain ⟨q, t, hq, ht, hqT⟩ := cut_spec T p h'
      refine ⟨x :: q, t, by rw [hq]; rfl, ht, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact hqT y hy

/-! ### The subdivision induced on a node list -/

section QG

variable (Q : MGraph)

/-- `SQ` induced on the node list `l` (the graph handed to the disjoint-paths algorithm). -/
def qg (l : List ℕ) : MGraph := ⟨l, (sqEdges Q).filter fun p ↦ p.1 ∈ l ∧ p.2 ∈ l⟩

variable {Q}

theorem qg_adj {l : List ℕ} : (qg Q l).Adj = Rel Q (· ∈ l) := by
  funext u v
  apply propext
  constructor
  · rintro ⟨e, he⟩
    have hmem : (qg Q l).ends e ∈ (sqEdges Q).filter fun p ↦ p.1 ∈ l ∧ p.2 ∈ l :=
      List.get_mem _ _
    rw [List.mem_filter] at hmem
    simp only [decide_eq_true_eq] at hmem
    rcases he with he | he <;> rw [he] at hmem
    · exact ⟨hmem.2.1, hmem.2.2, Or.inl hmem.1⟩
    · exact ⟨hmem.2.2, hmem.2.1, Or.inr hmem.1⟩
  · rintro ⟨hu, hv, h | h⟩
    · have hm : (u, v) ∈ (qg Q l).edges := by
        change (u, v) ∈ (sqEdges Q).filter _
        rw [List.mem_filter]; simp [hu, hv, h]
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      exact ⟨i, Or.inl hi⟩
    · have hm : (v, u) ∈ (qg Q l).edges := by
        change (v, u) ∈ (sqEdges Q).filter _
        rw [List.mem_filter]; simp [hu, hv, h]
      obtain ⟨i, hi⟩ := List.get_of_mem hm
      exact ⟨i, Or.inr hi⟩

theorem qg_wf {l : List ℕ} (hl : l.Nodup) : (qg Q l).WF := by
  refine ⟨hl, ?_⟩
  intro p hp
  have hp' : p ∈ (sqEdges Q).filter fun p ↦ p.1 ∈ l ∧ p.2 ∈ l := hp
  rw [List.mem_filter] at hp'
  simp only [decide_eq_true_eq] at hp'
  refine ⟨hp'.2.1, hp'.2.2, ?_⟩
  have : SA Q p.1 p.2 := Or.inl hp'.1
  exact this.ne

theorem qg_isPath {l p : List ℕ} :
    (qg Q l).IsPath p ↔ p ≠ [] ∧ p.Nodup ∧ p.IsChain (Rel Q (· ∈ l)) := by
  unfold MGraph.IsPath; rw [qg_adj]

/-- A chain of `Rel Q X` of length at least two lies in `X`. -/
theorem mem_of_isChain_rel {X : ℕ → Prop} : ∀ {p : List ℕ}, p.IsChain (Rel Q X) →
    2 ≤ p.length → ∀ x ∈ p, X x
  | a :: b :: l, hc, _, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hc.1.1
    · cases l with
      | nil =>
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hc.1.2.1
        · simp at hx
      | cons c l => exact mem_of_isChain_rel hc.2 (by simp) x hx

/-- A chain inside `X` of nodes of `X` is a chain of `Rel Q X`. -/
theorem isChain_rel_of {X : ℕ → Prop} {p : List ℕ} (hc : p.IsChain (SA Q)) (hX : ∀ x ∈ p, X x) :
    p.IsChain (Rel Q X) := by
  induction p with
  | nil => exact List.IsChain.nil
  | cons a p ih =>
    cases p with
    | nil => exact List.IsChain.singleton _
    | cons b p =>
      rw [List.isChain_cons_cons] at hc ⊢
      exact ⟨⟨hX _ List.mem_cons_self, hX _ (by simp), hc.1⟩,
        ih hc.2 fun x hx ↦ hX x (List.mem_cons_of_mem _ hx)⟩

end QG

/-! ### A nonseparable quotient has a `2`-connected subdivision -/

section Nonsep

variable {Q : MGraph}

theorem qe_val (e : Q.Edge) : qe Q e.val = Q.ends e := by
  simp [qe, MGraph.ends]

/-- Linkage in a graph `G` whose edges are edges of `Q` lifts to the subdivision. -/
theorem lk_lift {G : MGraph} {S : G.Edge → Prop} {X : ℕ → Prop}
    (hX : ∀ e : G.Edge, S e → ∃ i, qe Q i = G.ends e ∧ i < Q.edges.length ∧
      X (2 * (G.ends e).1) ∧ X (2 * i + 1) ∧ X (2 * (G.ends e).2))
    {u v : ℕ} (h : G.Linked S u v) : Lk Q X (2 * u) (2 * v) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, hS, he⟩ := hxy
    obtain ⟨i, hi, hlt, h1, h2, h3⟩ := hX e hS
    rw [he] at hi h1 h3
    have hx : IsEnd Q x i := ⟨hlt, Or.inl (by rw [hi])⟩
    have hy : IsEnd Q y i := ⟨hlt, Or.inr (by rw [hi])⟩
    exact (Lk.single ⟨h1, h2, sa_vert_edge.2 hx⟩).trans (Lk.single ⟨h2, h3, sa_edge_vert.2 hy⟩)
  | refl => exact Lk.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Linkage in `Q` lifts to the subdivision. -/
theorem lk_of_linked (hQ : Q.WF) {u v : ℕ} (h : Q.Linked (fun _ ↦ True) u v) :
    Lk Q (· ∈ nodesQ Q) (2 * u) (2 * v) := by
  refine lk_lift (fun e _ ↦ ⟨e.val, qe_val e, e.isLt, ?_, ?_, ?_⟩) h
  · exact mem_nodesQ.2 (Or.inl ⟨_, hQ.fst_mem e, rfl⟩)
  · exact mem_nodesQ.2 (Or.inr ⟨_, e.isLt, rfl⟩)
  · exact mem_nodesQ.2 (Or.inl ⟨_, hQ.snd_mem e, rfl⟩)

/-- Linkage in `Q - z` lifts to the subdivision, avoiding `z` and its edges. -/
theorem lk_of_induce_erase (hQ : Q.WF) {z u w : ℕ}
    (h : (Q.induce (Q.verts.erase z)).Linked (fun _ ↦ True) u w) :
    Lk Q (fun x ↦ x ∈ nodesQ Q ∧ x ≠ 2 * z ∧ ∀ e, IsEnd Q z e → x ≠ 2 * e + 1)
      (2 * u) (2 * w) := by
  refine lk_lift (fun e _ ↦ ?_) h
  have hlt : e.val < (Q.insideIdx (Q.verts.erase z)).length := by
    have := e.isLt; simp only [MGraph.induce, List.length_map] at this; exact this
  set i := (Q.insideIdx (Q.verts.erase z))[e.val] with hi
  have hmem : i ∈ Q.insideIdx (Q.verts.erase z) := List.getElem_mem hlt
  simp only [MGraph.insideIdx, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
  change i < _ ∧ (qe Q i).1 ∈ _ ∧ (qe Q i).2 ∈ _ at hmem
  have hends : (Q.induce (Q.verts.erase z)).ends e = qe Q i := by
    rw [MGraph.ends_eq_getElem]
    simp only [MGraph.induce, List.getElem_map]
    rfl
  have hnd := hQ.1
  have ha := hmem.2.1
  have hb := hmem.2.2
  rw [List.Nodup.mem_erase_iff hnd] at ha hb
  refine ⟨i, hends.symm, hmem.1, ?_, ?_, ?_⟩ <;> (try rw [hends])
  · exact ⟨mem_nodesQ.2 (Or.inl ⟨_, ha.2, rfl⟩), by omega, fun _ _ ↦ by omega⟩
  · refine ⟨mem_nodesQ.2 (Or.inr ⟨_, hmem.1, rfl⟩), by omega, fun e' he' h ↦ ?_⟩
    obtain rfl : i = e' := by omega
    rcases he'.2 with h' | h'
    · exact ha.1 h'
    · exact hb.1 h'
  · exact ⟨mem_nodesQ.2 (Or.inl ⟨_, hb.2, rfl⟩), by omega, fun _ _ ↦ by omega⟩

theorem conn_congr {X Y : ℕ → Prop} (h : ∀ x, X x ↔ Y x) (hX : Conn Q X) : Conn Q Y :=
  fun u v hu hv ↦ (hX u v ((h u).2 hu) ((h v).2 hv)).mono fun x hx ↦ (h x).1 hx

/-- To connect the subdivision minus `z`, it suffices to connect its vertex nodes. -/
theorem conn_del_of_verts (hQ : Q.WF) {z : ℕ}
    (h : ∀ u ∈ Q.verts, ∀ w ∈ Q.verts, 2 * u ≠ z → 2 * w ≠ z →
      Lk Q (del (· ∈ nodesQ Q) z) (2 * u) (2 * w)) :
    Conn Q (del (· ∈ nodesQ Q) z) := by
  -- every node is linked to a vertex node
  have key : ∀ x, del (· ∈ nodesQ Q) z x → ∃ u ∈ Q.verts, 2 * u ≠ z ∧
      Lk Q (del (· ∈ nodesQ Q) z) x (2 * u) := by
    rintro x ⟨hx, hxz⟩
    rcases mem_nodesQ.1 hx with ⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩
    · exact ⟨u, hu, hxz, Lk.refl _ _⟩
    · obtain ⟨v, hv, hvz⟩ : ∃ v, IsEnd Q v e ∧ 2 * v ≠ z := by
        obtain ⟨v, hv, hne⟩ := exists_end_ne hQ he (z / 2)
        exact ⟨v, hv, fun h ↦ hne (by omega)⟩
      exact ⟨v, hv.mem hQ, hvz, Lk.single ⟨⟨hx, hxz⟩,
        ⟨mem_nodesQ.2 (Or.inl ⟨v, hv.mem hQ, rfl⟩), hvz⟩, sa_edge_vert.2 hv⟩⟩
  intro x y hx hy
  obtain ⟨u, hu, huz, hxu⟩ := key x hx
  obtain ⟨w, hw, hwz, hyw⟩ := key y hy
  exact hxu.trans ((h u hu w hw huz hwz).trans hyw.symm)

/-- Three distinct members of a list of length at most two do not exist. -/
theorem eq_of_card_le_two {l : List ℕ} (h2 : l.length ≤ 2) {a b c : ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  by_contra hbc
  have hnd : [a, b, c].Nodup := by simp [hab, hac, hbc]
  have := (hnd.subperm (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption))
    |>.length_le
  simp at this; omega

/-- **The subdivision of a nonseparable quotient is `2`-connected** (two parallel edges are
needed when the quotient has two vertices). -/
theorem conn2_nodesQ (hQ : Q.WF) (hN : Q.Nonsep) (h2 : Q.card = 2 → 2 ≤ Q.edges.length) :
    Conn2 Q (· ∈ nodesQ Q) := by
  have hconn : Conn Q (· ∈ nodesQ Q) := by
    have := conn_del_of_verts hQ (z := 1 + 2 * Q.edges.length)
      (fun u hu w hw _ _ ↦ (lk_of_linked hQ (hN.1 u hu w hw)).mono fun x hx ↦
        ⟨hx, fun h ↦ by
          subst h
          rcases mem_nodesQ.1 hx with ⟨v, -, h⟩ | ⟨e, he, h⟩ <;> omega⟩)
    refine conn_congr (fun x ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩) this
    rintro rfl
    rcases mem_nodesQ.1 h with ⟨v, -, h⟩ | ⟨e, he, h⟩ <;> omega
  refine ⟨hconn, fun z ↦ ?_⟩
  by_cases hz : z ∈ nodesQ Q
  swap
  · exact conn_congr (fun x ↦ ⟨fun h ↦ ⟨h, fun h' ↦ hz (h' ▸ h)⟩, fun h ↦ h.1⟩) hconn
  apply conn_del_of_verts hQ
  intro u hu w hw huz hwz
  rcases mem_nodesQ.1 hz with ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
  · -- deleting a vertex
    have hu' : u ≠ v := fun h ↦ huz (h ▸ rfl)
    have hw' : w ≠ v := fun h ↦ hwz (h ▸ rfl)
    by_cases h3 : 3 ≤ Q.card
    · have hmem : ∀ x ∈ Q.verts, x ≠ v → x ∈ (Q.induce (Q.verts.erase v)).verts := by
        intro x hx hxv
        simp only [MGraph.induce, List.mem_filter, decide_eq_true_eq]
        exact ⟨hx, List.mem_erase_of_ne hxv |>.2 hx⟩
      have := hN.2 h3 v hv u (hmem u hu hu') w (hmem w hw hw')
      exact (lk_of_induce_erase hQ this).mono fun x hx ↦ ⟨hx.1, hx.2.1⟩
    · have : u = w := eq_of_card_le_two (by unfold MGraph.card at h3; omega) hv hu hw
        hu'.symm hw'.symm
      subst this; exact Lk.refl _ _
  · -- deleting an edge
    obtain ⟨ha, hb, hab⟩ := qe_mem hQ he
    set a := (qe Q e).1
    set b := (qe Q e).2
    have hea : IsEnd Q a e := ⟨he, Or.inl rfl⟩
    have heb : IsEnd Q b e := ⟨he, Or.inr rfl⟩
    -- the nodes avoiding a vertex `y` and its edges avoid the edge node of `e` when `y ∈ {a, b}`
    have mono_of : ∀ y, IsEnd Q y e → ∀ x, (x ∈ nodesQ Q ∧ x ≠ 2 * y ∧
        ∀ e', IsEnd Q y e' → x ≠ 2 * e' + 1) → del (· ∈ nodesQ Q) (2 * e + 1) x :=
      fun y hy x hx ↦ ⟨hx.1, hx.2.2 e hy⟩
    by_cases h3 : 3 ≤ Q.card
    · have hmem : ∀ x ∈ Q.verts, ∀ y, x ≠ y → x ∈ (Q.induce (Q.verts.erase y)).verts := by
        intro x hx y hxy
        simp only [MGraph.induce, List.mem_filter, decide_eq_true_eq]
        exact ⟨hx, List.mem_erase_of_ne hxy |>.2 hx⟩
      -- every vertex is linked to `a`
      have toA : ∀ x ∈ Q.verts, Lk Q (del (· ∈ nodesQ Q) (2 * e + 1)) (2 * x) (2 * a) := by
        intro x hx
        by_cases hxb : x = b
        · subst hxb
          obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ Q.verts, c ≠ a ∧ c ≠ b := by
            by_contra hno
            push Not at hno
            have : ∀ c ∈ Q.verts, c = a ∨ c = b := fun c hc ↦ by
              by_cases h : c = a
              · exact Or.inl h
              · exact Or.inr (hno c hc h)
            have hsub : Q.verts ⊆ [a, b] := fun c hc ↦ by
              rcases this c hc with rfl | rfl <;> simp
            have := (hQ.1.subperm hsub).length_le
            unfold MGraph.card at h3; simp at this; omega
          have h1 := hN.2 h3 a ha _ (hmem _ hb a hab.symm) c (hmem c hc a hca)
          have h2 := hN.2 h3 _ hb c (hmem c hc _ hcb) a (hmem a ha _ hab)
          exact ((lk_of_induce_erase hQ h1).mono (mono_of a hea)).trans
            ((lk_of_induce_erase hQ h2).mono (mono_of b heb))
        · have h1 := hN.2 h3 _ hb x (hmem x hx _ hxb) a (hmem a ha _ hab)
          exact (lk_of_induce_erase hQ h1).mono (mono_of b heb)
      exact (toA u hu).trans (toA w hw).symm
    · -- two vertices: a parallel edge
      have hc2 : Q.card = 2 := by
        have := ((show [a, b].Nodup by simp [hab]).subperm (l₂ := Q.verts) (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption)).length_le
        unfold MGraph.card at h3 ⊢; simp at this; omega
      have hE := h2 hc2
      obtain ⟨f, hf, hfe⟩ : ∃ f < Q.edges.length, f ≠ e := by
        by_cases h0 : e = 0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, fun h ↦ h0 h.symm⟩
      obtain ⟨fa, fb, hfab⟩ := qe_mem hQ hf
      have hall : ∀ x ∈ Q.verts, x = (qe Q f).1 ∨ x = (qe Q f).2 := by
        intro x hx
        by_cases h : x = (qe Q f).1
        · exact Or.inl h
        · exact Or.inr (eq_of_card_le_two (by unfold MGraph.card at hc2; omega) fa hx fb
            (Ne.symm h) hfab)
      have hlink : Lk Q (del (· ∈ nodesQ Q) (2 * e + 1)) (2 * (qe Q f).1) (2 * (qe Q f).2) := by
        have hnf : del (· ∈ nodesQ Q) (2 * e + 1) (2 * f + 1) :=
          ⟨mem_nodesQ.2 (Or.inr ⟨f, hf, rfl⟩), by omega⟩
        exact (Lk.single ⟨⟨mem_nodesQ.2 (Or.inl ⟨_, fa, rfl⟩), by omega⟩, hnf,
          sa_vert_edge.2 ⟨hf, Or.inl rfl⟩⟩).trans
          (Lk.single ⟨hnf, ⟨mem_nodesQ.2 (Or.inl ⟨_, fb, rfl⟩), by omega⟩,
            sa_edge_vert.2 ⟨hf, Or.inr rfl⟩⟩)
      rcases hall u hu with rfl | rfl <;> rcases hall w hw with rfl | rfl
      · exact Lk.refl _ _
      · exact hlink
      · exact hlink.symm
      · exact Lk.refl _ _

end Nonsep

/-! ### Routes found by the disjoint-paths algorithm -/

section Routes

variable (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)

/-- The edge nodes at `ρ`: the targets standing for the parent when only the parent is reached
(the targets of the reached set `{ρ}`, §5.5). -/
def fanT (ρ : ℕ) : List ℕ := ((sqEdges Q).filter fun p ↦ p.1 == 2 * ρ).map Prod.snd

/-- The path among `ps` starting at `s`, stopped at its first node of `T`. -/
def routeOf (T : List ℕ) (ps : List (List ℕ)) (s : ℕ) : List ℕ :=
  cut T ((ps.find? fun p ↦ p.head? == some s).getD [])

/-- **Routing a core.** The first and last nodes of the core `c` are routed disjointly inside `l`
to `T` (by the disjoint-paths algorithm), and the core is extended by the two routes. -/
def routeCore (l T c : List ℕ) : Option (List ℕ) :=
  match P (qg Q l, [c.head?.getD 0, c.getLast?.getD 0], T) with
  | some ps => some ((routeOf T ps (c.head?.getD 0)).tail.reverse ++ c ++
      (routeOf T ps (c.getLast?.getD 0)).tail)
  | none => none

/-- A route from `s` inside `l` to `T`, stopped at its first node of `T`. -/
def IsRoute (l T : List ℕ) (s : ℕ) (r : List ℕ) : Prop :=
  r.head? = some s ∧ r.Nodup ∧ r.IsChain (SA Q) ∧ (∀ x ∈ r, x ∈ l) ∧
    ∃ q t, r = q ++ [t] ∧ t ∈ T ∧ ∀ y ∈ q, y ∉ T

variable {P Q}

theorem mem_fanT {ρ t : ℕ} : t ∈ fanT Q ρ ↔ SA Q (2 * ρ) t := by
  simp only [fanT, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists, exists_eq_right]
  constructor
  · intro h
    exact Or.inl h
  · rintro (h | h)
    · exact h
    · obtain ⟨e, v, -, h1, h2⟩ := mem_sqEdges.1 h
      omega

theorem isRoute_cut {l S T p : List ℕ} {s : ℕ} (hp : (qg Q l).PathFrom S T p)
    (hs : p.head? = some s) (hsl : s ∈ l) : IsRoute Q l T s (cut T p) := by
  obtain ⟨hpath, -, hT⟩ := hp
  rw [qg_isPath] at hpath
  obtain ⟨hne, hnd, hc⟩ := hpath
  have hpre := cut_prefix T p
  have hmem : ∀ x ∈ p, x ∈ l := by
    intro x hx
    by_cases h2 : 2 ≤ p.length
    · exact mem_of_isChain_rel hc h2 x hx
    · match p, hne, h2, hs with
      | [a], _, _, hs =>
        simp only [List.mem_cons, List.not_mem_nil, or_false, List.head?_cons,
          Option.some.injEq] at hx hs
        subst hx; subst hs; exact hsl
      | _ :: _ :: _, _, h2, _ => simp at h2
  refine ⟨by rw [cut_head?, hs], hnd.sublist hpre.sublist,
    (hc.prefix hpre).imp fun _ _ h ↦ h.2.2, fun x hx ↦ hmem x (hpre.subset hx), ?_⟩
  apply cut_spec
  obtain ⟨t, ht⟩ := List.getLast?_isSome.2 hne |> Option.isSome_iff_exists.1
  exact ⟨t, List.mem_of_getLast? ht, hT t ht⟩

/-- **What the routing returns** (whenever the algorithm answers): two disjoint routes from the
ends of the core, joined through the core. -/
theorem routeCore_spec (hP : IsDisjointPathsAlg 2 P) {l T c E : List ℕ} (hl : l.Nodup)
    (h12 : c.head?.getD 0 ≠ c.getLast?.getD 0) (hs₁ : c.head?.getD 0 ∈ l)
    (hs₂ : c.getLast?.getD 0 ∈ l) (h : routeCore P Q l T c = some E) :
    ∃ r₁ r₂, IsRoute Q l T (c.head?.getD 0) r₁ ∧ IsRoute Q l T (c.getLast?.getD 0) r₂ ∧
      r₁.Disjoint r₂ ∧ E = r₁.tail.reverse ++ c ++ r₂.tail := by
  unfold routeCore at h
  set s₁ := c.head?.getD 0
  set s₂ := c.getLast?.getD 0
  have hspec := hP.2 (qg Q l) [s₁, s₂] T (qg_wf hl)
  split at h
  · rename_i ps hps
    rw [hps] at hspec
    obtain ⟨hlen, hpaths, hdisj⟩ := hspec
    simp only [Option.some.injEq] at h
    match ps, hlen, hpaths, hdisj with
    | [p, q], _, hpaths, hdisj =>
      have hp := hpaths p (by simp)
      have hq := hpaths q (by simp)
      have hpq : p.Disjoint q := by simpa using hdisj
      obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hp.1.1
      obtain ⟨b, q', rfl⟩ := List.exists_cons_of_ne_nil hq.1.1
      have ha : a = s₁ ∨ a = s₂ := by simpa using hp.2.1 a rfl
      have hb : b = s₁ ∨ b = s₂ := by simpa using hq.2.1 b rfl
      have hab : a ≠ b := fun h ↦ hpq (List.mem_cons_self) (h ▸ List.mem_cons_self)
      have hp' := isRoute_cut hp (s := a) rfl (by rcases ha with rfl | rfl <;> assumption)
      have hq' := isRoute_cut hq (s := b) rfl (by rcases hb with rfl | rfl <;> assumption)
      have hdc : (cut T (a :: p')).Disjoint (cut T (b :: q')) :=
        List.disjoint_of_subset_left (cut_prefix T _).subset
          (List.disjoint_of_subset_right (cut_prefix T _).subset hpq)
      rcases ha with rfl | rfl
      · have hb' : b = s₂ := hb.resolve_left (Ne.symm hab)
        subst hb'
        have e1 : routeOf T [s₁ :: p', s₂ :: q'] s₁ = cut T (s₁ :: p') := by simp [routeOf]
        have e2 : routeOf T [s₁ :: p', s₂ :: q'] s₂ = cut T (s₂ :: q') := by
          simp [routeOf, h12]
        refine ⟨_, _, hp', hq', hdc, ?_⟩
        rw [← h, e1, e2]
      · have hb' : b = s₁ := hb.resolve_right (Ne.symm hab)
        subst hb'
        have e1 : routeOf T [s₂ :: p', s₁ :: q'] s₁ = cut T (s₁ :: q') := by
          simp [routeOf, Ne.symm h12]
        have e2 : routeOf T [s₂ :: p', s₁ :: q'] s₂ = cut T (s₂ :: p') := by simp [routeOf]
        refine ⟨_, _, hq', hp', hdc.symm, ?_⟩
        rw [← h, e1, e2]
  · simp at h

/-- The core extended by two routes from its ends is a chain. -/
theorem join_chain {c r₁ r₂ : List ℕ} (hc : c.IsChain (SA Q)) (hcne : c ≠ [])
    (hc1 : r₁.head? = c.head?) (hc2 : r₂.head? = c.getLast?) (h1 : r₁.IsChain (SA Q))
    (h2 : r₂.IsChain (SA Q)) : (r₁.tail.reverse ++ c ++ r₂.tail).IsChain (SA Q) := by
  obtain ⟨s₁, c', rfl⟩ := List.exists_cons_of_ne_nil hcne
  obtain ⟨t₁, rfl⟩ := List.head?_eq_some_iff.1 (hc1.trans rfl)
  obtain ⟨d, s₂, hd⟩ := (s₁ :: c').eq_nil_or_concat.resolve_left (List.cons_ne_nil _ _)
  rw [List.concat_eq_append] at hd
  rw [hd, List.getLast?_concat] at hc2
  obtain ⟨t₂, rfl⟩ := List.head?_eq_some_iff.1 hc2
  have hrev : (t₁.reverse ++ [s₁]).IsChain (SA Q) := by
    have : (s₁ :: t₁).reverse.IsChain (SA Q) :=
      List.isChain_reverse.2 (h1.imp fun _ _ h ↦ h.symm)
    simpa using this
  have hA : (t₁.reverse ++ (s₁ :: c')).IsChain (SA Q) := by
    have := hrev.append_overlap (l₃ := c') (by simpa using hc) (by simp)
    simpa using this
  simp only [List.tail_cons]
  rw [hd] at hA ⊢
  have := List.IsChain.append_overlap (l₁ := t₁.reverse ++ d) (l₂ := [s₂]) (l₃ := t₂)
    (by simpa using hA) (by simpa using h2) (by simp)
  simpa using this

theorem IsRoute.tail_not_mem_head {l T r : List ℕ} {s : ℕ} (h : IsRoute Q l T s r) :
    s ∉ r.tail := by
  obtain ⟨hh, hnd, -⟩ := h
  cases r with
  | nil => simp at hh
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh; exact (List.nodup_cons.1 hnd).1

theorem IsRoute.ne_nil {l T r : List ℕ} {s : ℕ} (h : IsRoute Q l T s r) : r ≠ [] := by
  rintro rfl; simp [IsRoute] at h

/-- The core extended by two disjoint routes has no repeated node. -/
theorem join_nodup {l T c r₁ r₂ : List ℕ} {s₁ s₂ : ℕ} (hc : c.Nodup)
    (hcl : ∀ x ∈ c, x ∈ l → x = s₁ ∨ x = s₂) (h1 : IsRoute Q l T s₁ r₁)
    (h2 : IsRoute Q l T s₂ r₂) (hd : r₁.Disjoint r₂) :
    (r₁.tail.reverse ++ c ++ r₂.tail).Nodup := by
  have hs₁ : s₁ ∈ r₁ := List.mem_of_mem_head? h1.1
  have hs₂ : s₂ ∈ r₂ := List.mem_of_mem_head? h2.1
  have t1 : ∀ x ∈ r₁.tail, x ∉ c := by
    intro x hx hxc
    rcases hcl x hxc (h1.2.2.2.1 x (List.mem_of_mem_tail hx)) with rfl | rfl
    · exact h1.tail_not_mem_head hx
    · exact hd (List.mem_of_mem_tail hx) hs₂
  have t2 : ∀ x ∈ r₂.tail, x ∉ c := by
    intro x hx hxc
    rcases hcl x hxc (h2.2.2.2.1 x (List.mem_of_mem_tail hx)) with rfl | rfl
    · exact hd hs₁ (List.mem_of_mem_tail hx)
    · exact h2.tail_not_mem_head hx
  have n1 : r₁.tail.Nodup := h1.2.1.sublist (List.tail_sublist _)
  have n2 : r₂.tail.Nodup := h2.2.1.sublist (List.tail_sublist _)
  rw [List.nodup_append, List.nodup_append, List.nodup_reverse]
  refine ⟨⟨n1, hc, fun x hx y hy hxy ↦ t1 x (List.mem_reverse.1 hx) (hxy ▸ hy)⟩, n2, ?_⟩
  intro x hx y hy hxy
  subst hxy
  rcases List.mem_append.1 hx with hx | hx
  · exact hd (List.mem_of_mem_tail (List.mem_reverse.1 hx)) (List.mem_of_mem_tail hy)
  · exact t2 x hy hx

theorem head?_join {c r₁ r₂ : List ℕ} (hc : c ≠ []) (h1 : r₁.head? = c.head?) :
    (r₁.tail.reverse ++ c ++ r₂.tail).head? = r₁.getLast? := by
  obtain ⟨x, c', rfl⟩ := List.exists_cons_of_ne_nil hc
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 (h1.trans rfl)
  rcases t.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
  · simp
  · rw [List.concat_eq_append, ← List.cons_append, List.getLast?_append]; simp

theorem getLast?_join {c r₁ r₂ : List ℕ} (hc : c ≠ []) (h2 : r₂.head? = c.getLast?) :
    (r₁.tail.reverse ++ c ++ r₂.tail).getLast? = r₂.getLast? := by
  obtain ⟨d, y, rfl⟩ := c.eq_nil_or_concat.resolve_left hc
  rw [List.concat_eq_append, List.getLast?_concat] at h2
  rw [List.concat_eq_append]
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 h2
  rcases t.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
  · simp
  · have hb : (y :: (L ++ [b])).getLast? = some b := by
      rw [← List.cons_append, List.getLast?_append]; simp
    simp only [List.concat_eq_append, List.tail_cons, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, hb]

end Routes

/-! ### Ears -/

section Ear

variable {Q : MGraph}

/-- `E` is an **ear** relative to the reached node list `R`: a chain from a reached node through
new nodes `I` (at least one, no repetition) to a reached node; the ends are distinct, unless only
the parent `2 ρ` is reached and `E` is a cycle through it. -/
def IsEar (Q : MGraph) (R : List ℕ) (ρ : ℕ) (E : List ℕ) : Prop :=
  ∃ a I b, E = a :: (I ++ [b]) ∧ I ≠ [] ∧ E.IsChain (SA Q) ∧ a ∈ R ∧ b ∈ R ∧
    (∀ x ∈ I, x ∉ R) ∧ I.Nodup ∧ (a ≠ b ∨ (3 ≤ I.length ∧ ∀ x, x ∈ R ↔ x = 2 * ρ))

/-- The interior of an ear. -/
theorem IsEar.dest {R : List ℕ} {ρ a b : ℕ} {I : List ℕ} (hE : IsEar Q R ρ (a :: (I ++ [b]))) :
    I ≠ [] ∧ (a :: (I ++ [b])).IsChain (SA Q) ∧ a ∈ R ∧ b ∈ R ∧ (∀ x ∈ I, x ∉ R) ∧ I.Nodup ∧
      (a ≠ b ∨ (3 ≤ I.length ∧ ∀ x, x ∈ R ↔ x = 2 * ρ)) := by
  obtain ⟨a', I', b', he, hI, hc, ha, hb, hIR, hnd, hab⟩ := hE
  simp only [List.cons.injEq] at he
  obtain ⟨rfl, h2⟩ := he
  obtain ⟨rfl, h3⟩ := List.append_inj' h2 rfl
  simp only [List.cons.injEq, and_true] at h3
  subst h3
  exact ⟨hI, hc, ha, hb, hIR, hnd, hab⟩

def inner (E : List ℕ) : List ℕ := E.tail.dropLast

theorem inner_eq {a b : ℕ} {I : List ℕ} : inner (a :: (I ++ [b])) = I := by
  simp [inner]

/-- `R` is closed: with an edge node, it contains the nodes of both ends. -/
def Closed (Q : MGraph) (R : List ℕ) : Prop := ∀ e v, IsEnd Q v e → 2 * e + 1 ∈ R → 2 * v ∈ R
/-- The shape of a core extended by two routes. -/
theorem join_form {r₁ r₂ q₁ q₂ M : List ℕ} {s₁ s₂ t₁ t₂ : ℕ} (hr₁ : r₁ = q₁ ++ [t₁])
    (hh₁ : r₁.head? = some s₁) (hr₂ : r₂ = q₂ ++ [t₂]) (hh₂ : r₂.head? = some s₂) :
    r₁.tail.reverse ++ (s₁ :: (M ++ [s₂])) ++ r₂.tail =
      t₁ :: ((q₁.reverse ++ M ++ q₂) ++ [t₂]) := by
  subst hr₁ hr₂
  cases q₁ with
  | nil =>
    simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh₁; subst hh₁
    cases q₂ with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh₂; subst hh₂; simp
    | cons x q₂ =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh₂; subst hh₂; simp
  | cons y q₁ =>
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh₁; subst hh₁
    cases q₂ with
    | nil =>
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh₂; subst hh₂; simp
    | cons x q₂ =>
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh₂; subst hh₂; simp

theorem IsRoute.split {l T r : List ℕ} {s : ℕ} (h : IsRoute Q l T s r) :
    ∃ q t, r = q ++ [t] ∧ t ∈ T ∧ ∀ y ∈ q, y ∉ T := h.2.2.2.2

/-- **Ear from routes.** A core `s₁ :: M ++ [s₂]` whose middle avoids `l` and `R`, extended by
disjoint routes inside `l` to `R`, is an ear relative to `R` with distinct ends. -/
theorem isEar_join {l R M r₁ r₂ : List ℕ} {ρ s₁ s₂ : ℕ}
    (hc : (s₁ :: (M ++ [s₂])).IsChain (SA Q)) (hnd : (s₁ :: (M ++ [s₂])).Nodup) (hM : M ≠ [])
    (hMl : ∀ x ∈ M, x ∉ l) (hMR : ∀ x ∈ M, x ∉ R) (h1 : IsRoute Q l R s₁ r₁)
    (h2 : IsRoute Q l R s₂ r₂) (hd : r₁.Disjoint r₂) :
    IsEar Q R ρ (r₁.tail.reverse ++ (s₁ :: (M ++ [s₂])) ++ r₂.tail) := by
  have hcl : ∀ x ∈ s₁ :: (M ++ [s₂]), x ∈ l → x = s₁ ∨ x = s₂ := by
    intro x hx hxl
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Or.inl rfl
    · exact absurd hxl (hMl x hx)
    · exact Or.inr rfl
  have hnd' := join_nodup hnd hcl h1 h2 hd
  have hch := join_chain hc (List.cons_ne_nil _ _) (by rw [h1.1]; rfl)
    (by rw [h2.1, ← List.cons_append, List.getLast?_concat]) h1.2.2.1 h2.2.2.1
  obtain ⟨q₁, t₁, e₁, ht₁, hq₁⟩ := h1.split
  obtain ⟨q₂, t₂, e₂, ht₂, hq₂⟩ := h2.split
  rw [join_form e₁ h1.1 e₂ h2.1] at hnd' hch ⊢
  refine ⟨t₁, q₁.reverse ++ M ++ q₂, t₂, rfl, by simp [hM], hch, ht₁, ht₂, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_reverse] at hx
    rcases hx with (hx | hx) | hx
    · exact hq₁ x hx
    · exact hMR x hx
    · exact hq₂ x hx
  · exact ((List.nodup_cons.1 hnd').2).sublist (List.sublist_append_left _ _)
  · refine Or.inl fun h ↦ hd (show t₁ ∈ r₁ by rw [e₁]; simp) (h ▸ show t₂ ∈ r₂ by rw [e₂]; simp)

/-- A route to the parent node and the edge nodes at the parent, from another node, ends at an
edge node at the parent. -/
theorem IsRoute.fan_last {l r : List ℕ} {ρ s : ℕ} (h : IsRoute Q l (2 * ρ :: fanT Q ρ) s r)
    (hs : s ≠ 2 * ρ) : ∃ q t, r = q ++ [t] ∧ t ∈ fanT Q ρ ∧ ∀ y ∈ q, y ∉ 2 * ρ :: fanT Q ρ := by
  obtain ⟨q, t, rfl, ht, hq⟩ := h.split
  refine ⟨q, t, rfl, ?_, hq⟩
  rcases List.mem_cons.1 ht with rfl | ht
  · exfalso
    rcases q.eq_nil_or_concat with rfl | ⟨q', y, rfl⟩
    · exact hs (by simpa using h.1.symm)
    · have hc := h.2.2.1
      have : [y, 2 * ρ] <:+ q'.concat y ++ [2 * ρ] := ⟨q', by simp⟩
      have hy : SA Q y (2 * ρ) := by simpa using hc.suffix this
      exact hq y (by simp) (List.mem_cons_of_mem _ (mem_fanT.2 hy.symm))
  · exact ht

/-- **Ear through the parent from routes** (only the parent reached). A core avoiding `2 ρ`, with
ends that are not `2 ρ`, extended by disjoint routes to the edge nodes at the parent and closed
through `2 ρ`, is a closed ear. -/
theorem isEar_fan_wrap {l R M r₁ r₂ : List ℕ} {ρ s₁ s₂ : ℕ}
    (hc : (s₁ :: (M ++ [s₂])).IsChain (SA Q)) (hnd : (s₁ :: (M ++ [s₂])).Nodup) (hM : M ≠ [])
    (hMl : ∀ x ∈ M, x ∉ l) (hMρ : 2 * ρ ∉ M) (hs₁ : s₁ ≠ 2 * ρ) (hs₂ : s₂ ≠ 2 * ρ)
    (hR : ∀ x, x ∈ R ↔ x = 2 * ρ) (h1 : IsRoute Q l (2 * ρ :: fanT Q ρ) s₁ r₁)
    (h2 : IsRoute Q l (2 * ρ :: fanT Q ρ) s₂ r₂) (hd : r₁.Disjoint r₂) :
    IsEar Q R ρ (2 * ρ :: ((r₁.tail.reverse ++ (s₁ :: (M ++ [s₂])) ++ r₂.tail) ++ [2 * ρ])) := by
  have hcl : ∀ x ∈ s₁ :: (M ++ [s₂]), x ∈ l → x = s₁ ∨ x = s₂ := by
    intro x hx hxl
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Or.inl rfl
    · exact absurd hxl (hMl x hx)
    · exact Or.inr rfl
  have hnd' := join_nodup hnd hcl h1 h2 hd
  have hch := join_chain hc (List.cons_ne_nil _ _) (by rw [h1.1]; rfl)
    (by rw [h2.1, ← List.cons_append, List.getLast?_concat]) h1.2.2.1 h2.2.2.1
  obtain ⟨q₁, t₁, e₁, ht₁, hq₁⟩ := h1.fan_last hs₁
  obtain ⟨q₂, t₂, e₂, ht₂, hq₂⟩ := h2.fan_last hs₂
  rw [join_form e₁ h1.1 e₂ h2.1] at hnd' hch ⊢
  set I := q₁.reverse ++ M ++ q₂
  have hρ : ∀ x ∈ t₁ :: (I ++ [t₂]), x ≠ 2 * ρ := by
    intro x hx hx'
    subst hx'
    simp only [I, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil,
      or_false] at hx
    rcases hx with hx | ((hx | hx) | hx) | hx
    · rw [← hx, mem_fanT] at ht₁; exact (ht₁.ne) rfl
    · exact hq₁ _ hx List.mem_cons_self
    · exact hMρ hx
    · exact hq₂ _ hx List.mem_cons_self
    · rw [← hx, mem_fanT] at ht₂; exact (ht₂.ne) rfl
  refine ⟨2 * ρ, t₁ :: (I ++ [t₂]), 2 * ρ, by simp, by simp, ?_, (hR _).2 rfl, (hR _).2 rfl,
    fun x hx hxR ↦ hρ x hx ((hR x).1 hxR), hnd', Or.inr ⟨?_, hR⟩⟩
  · have h3 : (t₁ :: (I ++ [t₂]) ++ [2 * ρ]).IsChain (SA Q) := by
      refine hch.append (List.IsChain.singleton _) ?_
      intro x hx y hy
      rw [show t₁ :: (I ++ [t₂]) = (t₁ :: I) ++ [t₂] by simp, List.getLast?_concat] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx hy
      exact (mem_fanT.1 ht₂).symm
    rw [show t₁ :: (I ++ [t₂]) ++ [2 * ρ] = t₁ :: (I ++ [t₂] ++ [2 * ρ]) by simp] at h3
    exact h3.cons (by simpa using mem_fanT.1 ht₁)
  · simp only [I, List.length_cons, List.length_append, List.length_reverse]
    have := List.length_pos_of_ne_nil hM
    omega

/-- **Ear through the parent from one route** (only the parent reached). A core from `2 ρ` whose
other end is not at the parent, extended by a route to the edge nodes at the parent and closed
through `2 ρ`, is a closed ear. -/
theorem isEar_fan_open {l R M r₁ r₂ : List ℕ} {ρ s₂ : ℕ}
    (hc : (2 * ρ :: (M ++ [s₂])).IsChain (SA Q)) (hnd : (2 * ρ :: (M ++ [s₂])).Nodup)
    (hM : M ≠ []) (hMl : ∀ x ∈ M, x ∉ l) (hs₂ : s₂ ≠ 2 * ρ) (hs₂' : s₂ ∉ fanT Q ρ)
    (hR : ∀ x, x ∈ R ↔ x = 2 * ρ) (h1 : IsRoute Q l (2 * ρ :: fanT Q ρ) (2 * ρ) r₁)
    (h2 : IsRoute Q l (2 * ρ :: fanT Q ρ) s₂ r₂) (hd : r₁.Disjoint r₂) :
    IsEar Q R ρ ((r₁.tail.reverse ++ (2 * ρ :: (M ++ [s₂])) ++ r₂.tail) ++ [2 * ρ]) := by
  have hcl : ∀ x ∈ 2 * ρ :: (M ++ [s₂]), x ∈ l → x = 2 * ρ ∨ x = s₂ := by
    intro x hx hxl
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · exact Or.inl rfl
    · exact absurd hxl (hMl x hx)
    · exact Or.inr rfl
  have hnd' := join_nodup hnd hcl h1 h2 hd
  have hch := join_chain hc (List.cons_ne_nil _ _) (by rw [h1.1]; rfl)
    (by rw [h2.1, ← List.cons_append, List.getLast?_concat]) h1.2.2.1 h2.2.2.1
  obtain ⟨q₁, t₁, e₁, ht₁, hq₁⟩ := h1.split
  have hq₁0 : q₁ = [] := by
    rcases q₁ with _ | ⟨y, q₁⟩
    · rfl
    · have : y = 2 * ρ := by simpa [e₁] using h1.1
      exact absurd List.mem_cons_self (this ▸ hq₁ y List.mem_cons_self)
  subst hq₁0
  have ht₁ : t₁ = 2 * ρ := by simpa [e₁] using h1.1
  subst ht₁
  obtain ⟨q₂, t₂, e₂, ht₂, hq₂⟩ := h2.fan_last hs₂
  have hq₂ne : q₂ ≠ [] := by
    rintro rfl
    have : t₂ = s₂ := by simpa [e₂] using h2.1
    exact hs₂' (this ▸ ht₂)
  rw [join_form e₁ h1.1 e₂ h2.1] at hnd' hch ⊢
  simp only [List.reverse_nil, List.nil_append] at hnd' hch ⊢
  have hρ : ∀ x ∈ M ++ q₂ ++ [t₂], x ≠ 2 * ρ := by
    intro x hx hx'
    subst hx'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | hx) | hx
    · exact (List.nodup_cons.1 hnd').1 (by simp [hx])
    · exact hq₂ _ hx List.mem_cons_self
    · rw [← hx, mem_fanT] at ht₂; exact (ht₂.ne) rfl
  refine ⟨2 * ρ, M ++ q₂ ++ [t₂], 2 * ρ, by simp, by simp, ?_, (hR _).2 rfl, (hR _).2 rfl,
    fun x hx hxR ↦ hρ x hx ((hR x).1 hxR), (List.nodup_cons.1 hnd').2, Or.inr ⟨?_, hR⟩⟩
  · have h3 : (2 * ρ :: (M ++ q₂ ++ [t₂]) ++ [2 * ρ]).IsChain (SA Q) := by
      refine hch.append (List.IsChain.singleton _) ?_
      intro x hx y hy
      rw [show 2 * ρ :: (M ++ q₂ ++ [t₂]) = (2 * ρ :: (M ++ q₂)) ++ [t₂] by simp,
        List.getLast?_concat] at hx
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
      subst hx hy
      exact (mem_fanT.1 ht₂).symm
    simpa using h3
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have := List.length_pos_of_ne_nil hM
    have := List.length_pos_of_ne_nil hq₂ne
    omega


/-- The neighbor of an edge node is a vertex node of one of its ends. -/
theorem sa_edge_eq {p e : ℕ} (h : SA Q p (2 * e + 1)) : ∃ w, p = 2 * w ∧ IsEnd Q w e := by
  rw [sa_iff] at h
  obtain ⟨e', w, hw, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ := h
  · obtain rfl : e = e' := by omega
    exact ⟨w, h1, hw⟩
  · omega

/-- The neighbors of an interior node of an ear. -/
theorem ear_pred {R : ℕ → ℕ → Prop} {a b m : ℕ} {I₁ I₂ : List ℕ}
    (hc : (a :: ((I₁ ++ m :: I₂) ++ [b])).IsChain R) :
    ∃ x, R x m ∧ ((I₁ = [] ∧ x = a) ∨ x ∈ I₁) := by
  have hp : (a :: (I₁ ++ [m])).IsChain R := hc.prefix ⟨I₂ ++ [b], by simp⟩
  rcases I₁.eq_nil_or_concat with rfl | ⟨I₀, x, rfl⟩
  · exact ⟨a, by simpa using hp, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨x, ?_, Or.inr (by simp)⟩
    have : [x, m] <:+ a :: (I₀.concat x ++ [m]) := ⟨a :: I₀, by simp⟩
    simpa using hp.suffix this

theorem ear_succ {R : ℕ → ℕ → Prop} {a b m : ℕ} {I₁ I₂ : List ℕ}
    (hc : (a :: ((I₁ ++ m :: I₂) ++ [b])).IsChain R) :
    ∃ y, R m y ∧ ((I₂ = [] ∧ y = b) ∨ y ∈ I₂) := by
  have hs : (m :: (I₂ ++ [b])).IsChain R := hc.suffix ⟨a :: I₁, by simp⟩
  cases I₂ with
  | nil => exact ⟨b, by simpa using hs, Or.inl ⟨rfl, rfl⟩⟩
  | cons y t =>
    exact ⟨y, (List.isChain_cons_cons.1 (by simpa using hs)).1, Or.inr (by simp)⟩

/-- The ends of an ear relative to a closed set are vertex nodes. -/
theorem IsEar.ends_even {R : List ℕ} {ρ a b : ℕ} {I : List ℕ} (hR : Closed Q R)
    (hE : IsEar Q R ρ (a :: (I ++ [b]))) : a % 2 = 0 ∧ b % 2 = 0 := by
  obtain ⟨hI, hc, ha, hb, hIR, -, -⟩ := hE.dest
  obtain ⟨y, I₁, rfl⟩ := List.exists_cons_of_ne_nil hI
  obtain ⟨I₂, z, hz⟩ := (y :: I₁).eq_nil_or_concat.resolve_left (List.cons_ne_nil _ _)
  rw [List.concat_eq_append] at hz
  constructor
  · by_contra hodd
    have hsa : SA Q a y := by
      simp only [List.cons_append, List.isChain_cons_cons] at hc; exact hc.1
    obtain ⟨e, rfl⟩ : ∃ e, a = 2 * e + 1 := ⟨a / 2, by omega⟩
    obtain ⟨w, rfl, hw⟩ := sa_edge_eq hsa.symm
    exact hIR _ List.mem_cons_self (hR e w hw ha)
  · by_contra hodd
    have hsa : SA Q z b := by
      rw [hz] at hc
      have : [z, b] <:+ a :: (I₂ ++ [z] ++ [b]) := ⟨a :: I₂, by simp⟩
      simpa using hc.suffix this
    obtain ⟨e, rfl⟩ : ∃ e, b = 2 * e + 1 := ⟨b / 2, by omega⟩
    obtain ⟨w, rfl, hw⟩ := sa_edge_eq hsa
    exact hIR _ (by rw [hz]; simp) (hR e w hw hb)

/-- Adding an ear keeps the reached set closed. -/
theorem IsEar.closed {R : List ℕ} {ρ a b : ℕ} {I : List ℕ} (hR : Closed Q R)
    (hE : IsEar Q R ρ (a :: (I ++ [b]))) : Closed Q (R ++ I) := by
  obtain ⟨-, hc, ha, hb, hIR, hnd, hab⟩ := hE.dest
  intro e v hv hmem
  rcases List.mem_append.1 hmem with h | h
  · exact List.mem_append_left _ (hR e v hv h)
  obtain ⟨I₁, I₂, rfl⟩ := List.append_of_mem h
  obtain ⟨x, hx, hx'⟩ := ear_pred hc
  obtain ⟨y, hy, hy'⟩ := ear_succ hc
  obtain ⟨w₁, rfl, he₁⟩ := sa_edge_eq hx
  obtain ⟨w₂, rfl, he₂⟩ := sa_edge_eq hy.symm
  have hin : ∀ z, z ∈ I₁ ∨ z ∈ I₂ → z ∈ I₁ ++ (2 * e + 1) :: I₂ := by
    rintro z (hz | hz) <;> simp [hz]
  have hne : w₁ ≠ w₂ := by
    rintro rfl
    rcases hx' with ⟨rfl, hxa⟩ | hx' <;> rcases hy' with ⟨rfl, hyb⟩ | hy'
    · rcases hab with hab | ⟨h3, -⟩
      · exact hab (hxa.symm.trans hyb)
      · simp at h3
    · exact hIR _ (hin _ (Or.inr hy')) (hxa ▸ ha)
    · exact hIR _ (hin _ (Or.inl hx')) (hyb ▸ hb)
    · rw [List.nodup_append] at hnd
      exact hnd.2.2 _ hx' _ (List.mem_cons_of_mem _ hy') rfl
  rcases IsEnd.eq_or_eq he₁ he₂ hne hv with rfl | rfl
  · rcases hx' with ⟨-, hxa⟩ | hx'
    · rw [hxa]; exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (hin _ (Or.inl hx'))
  · rcases hy' with ⟨-, hyb⟩ | hy'
    · rw [hyb]; exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (hin _ (Or.inr hy'))

/-- **Adding an ear keeps the reached set `2`-connected** (one deleted node). -/
theorem IsEar.conn_del {R : List ℕ} {ρ a b z : ℕ} {I : List ℕ}
    (hRz : Conn Q (del (· ∈ R) z)) (hE : IsEar Q R ρ (a :: (I ++ [b]))) :
    Conn Q (del (· ∈ R ++ I) z) := by
  obtain ⟨hI, hc, ha, hb, hIR, hnd, hab⟩ := hE.dest
  have hX : ∀ x, x ∈ a :: (I ++ [b]) → x ≠ z → del (· ∈ R ++ I) z x := by
    intro x hx hxz
    refine ⟨?_, hxz⟩
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | hx
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ hx
    · subst hx; exact List.mem_append_left _ hb
  by_cases hcl : a = z ∧ b = z
  · -- the cycle through the parent with the parent deleted: the interior is a chain
    obtain ⟨haz, hbz⟩ := hcl
    have hIc : I.IsChain (SA Q) := hc.tail.left_of_append
    intro u v hu hv
    have hmem : ∀ x, del (· ∈ R ++ I) z x → x ∈ I := by
      rintro x ⟨hx, hxz⟩
      rcases List.mem_append.1 hx with h | h
      · rcases hab with hab | ⟨-, hR⟩
        · exact absurd (haz.trans hbz.symm) hab
        · exact absurd ((((hR x).1 h).trans ((hR a).1 ha).symm).trans haz) hxz
      · exact h
    exact lk_of_chain' hIc (fun x hx ↦ ⟨List.mem_append_right _ hx,
      fun h ↦ hIR x hx (by rw [h, ← haz]; exact ha)⟩) (hmem u hu) (hmem v hv)
  -- every node reaches `R` minus `z`
  have reach : ∀ u, del (· ∈ R ++ I) z u →
      ∃ r, del (· ∈ R) z r ∧ Lk Q (del (· ∈ R ++ I) z) u r := by
    rintro u ⟨hu, huz⟩
    rcases List.mem_append.1 hu with hu | hu
    · exact ⟨u, ⟨hu, huz⟩, Lk.refl _ _⟩
    obtain ⟨I₁, I₂, rfl⟩ := List.append_of_mem hu
    have hpre : (a :: (I₁ ++ [u])).IsChain (SA Q) :=
      hc.prefix ⟨I₂ ++ [b], by simp⟩
    have hsuf : (u :: (I₂ ++ [b])).IsChain (SA Q) :=
      hc.suffix ⟨a :: I₁, by simp⟩
    by_cases h1 : z ∈ a :: (I₁ ++ [u])
    · by_cases h2 : z ∈ u :: (I₂ ++ [b])
      · exfalso
        have hnd' := hnd
        rw [List.nodup_append, List.nodup_cons] at hnd'
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with rfl | h1 | rfl
        · rcases h2 with h2 | h2 | rfl
          · exact huz h2.symm
          · exact hIR z (by simp [h2]) ha
          · exact hcl ⟨rfl, rfl⟩
        · rcases h2 with rfl | h2 | rfl
          · exact huz rfl
          · exact hnd'.2.2 _ h1 _ (List.mem_cons_of_mem _ h2) rfl
          · exact hIR z (by simp [h1]) hb
        · exact huz rfl
      · refine ⟨b, ⟨hb, fun h ↦ h2 (by simp [h])⟩, ?_⟩
        exact lk_of_chain hsuf (fun x hx ↦ hX x (by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | hx | rfl <;> simp_all) (fun h ↦ h2 (h ▸ hx)))
          b (by simp)
    · refine ⟨a, ⟨ha, fun h ↦ h1 (by simp [h])⟩, ?_⟩
      exact (lk_of_chain hpre (fun x hx ↦ hX x (by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | hx | rfl <;> simp_all) (fun h ↦ h1 (h ▸ hx)))
          u (by simp)).symm
  intro u v hu hv
  obtain ⟨r, hr, hur⟩ := reach u hu
  obtain ⟨r', hr', hvr⟩ := reach v hv
  have hrr : Lk Q (del (· ∈ R ++ I) z) r r' :=
    (hRz r r' hr hr').mono fun x hx ↦ ⟨List.mem_append_left _ hx.1, hx.2⟩
  exact hur.trans (hrr.trans hvr.symm)

/-- A node outside a list. -/
theorem le_foldr_max : ∀ {l : List ℕ} {x : ℕ}, x ∈ l → x ≤ l.foldr max 0
  | y :: l, x, hx => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max hx).trans (le_max_right _ _)

theorem exists_not_mem (l : List ℕ) : ∃ z, z ∉ l :=
  ⟨l.foldr max 0 + 1, fun h ↦ absurd (le_foldr_max h) (by omega)⟩

theorem conn_iff_del {X : List ℕ} {z : ℕ} (hz : z ∉ X) :
    Conn Q (· ∈ X) ↔ Conn Q (del (· ∈ X) z) :=
  ⟨conn_congr fun _ ↦ ⟨fun h ↦ ⟨h, fun h' ↦ hz (h' ▸ h)⟩, fun h ↦ h.1⟩,
    conn_congr fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun h' ↦ hz (h' ▸ h)⟩⟩⟩

/-- **Adding an ear keeps the reached set `2`-connected.** -/
theorem IsEar.conn2 {R : List ℕ} {ρ a b : ℕ} {I : List ℕ} (hR : Conn2 Q (· ∈ R))
    (hE : IsEar Q R ρ (a :: (I ++ [b]))) : Conn2 Q (· ∈ R ++ I) := by
  refine ⟨?_, fun z ↦ hE.conn_del (hR.2 z)⟩
  obtain ⟨z, hz⟩ := exists_not_mem (R ++ I)
  exact (conn_iff_del hz).2 (hE.conn_del (hR.2 z))

/-- The single parent node is `2`-connected. -/
theorem conn2_single (x : ℕ) : Conn2 Q (· ∈ [x]) := by
  refine ⟨fun u v hu hv ↦ ?_, fun z u v hu hv ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
    subst hu; subst hv; exact Lk.refl _ _
  · have h1 : u = x := by simpa using hu.1
    have h2 : v = x := by simpa using hv.1
    subst h1 h2; exact Lk.refl _ _

theorem closed_single (ρ : ℕ) : Closed Q [2 * ρ] := by
  intro e v _ h; simp at h; omega

/-- **Counting an ear**: between two vertex nodes, the interior has one more edge node than
vertex nodes. -/
theorem count_inner : ∀ {a b : ℕ} {I : List ℕ}, (a :: (I ++ [b])).IsChain (SA Q) →
    a % 2 = 0 → b % 2 = 0 →
    I.countP (fun x ↦ x % 2 = 1) = I.countP (fun x ↦ x % 2 = 0) + 1
  | a, b, [], hc, ha, hb => by
    have h : SA Q a b := by simpa using hc
    have := h.mod_two; omega
  | a, b, [c], hc, ha, hb => by
    have h := List.isChain_cons_cons.1 (show (a :: c :: [b]).IsChain (SA Q) by simpa using hc)
    have := h.1.mod_two
    have hc1 : c % 2 = 1 := by omega
    simp [hc1]
  | a, b, c :: d :: I, hc, ha, hb => by
    have h := List.isChain_cons_cons.1 (show (a :: c :: d :: (I ++ [b])).IsChain (SA Q) by
      simpa using hc)
    have h2 := List.isChain_cons_cons.1 h.2
    have hca := h.1.mod_two
    have hcd := h2.1.mod_two
    have ih := count_inner (a := d) (b := b) (I := I) h2.2 (by omega) hb
    simp only [List.countP_cons] at ih ⊢
    split_ifs <;> simp_all

end Ear

/-! ### Menger through the disjoint-paths algorithm -/

section Menger

variable {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}

/-- A link inside `X` gives a path inside `X`. -/
theorem Lk.exists_path {X : ℕ → Prop} {u v : ℕ} (h : Lk Q X u v) (hu : X u) :
    ∃ L : List ℕ, L.head? = some u ∧ L.getLast? = some v ∧ L.Nodup ∧ L.IsChain (SA Q) ∧
      ∀ x ∈ L, X x := by
  obtain ⟨l, hc, hX, hl⟩ := h.exists_chain hu
  obtain ⟨L, hsub, hnd, hLc, hh, ht⟩ :=
    exists_nodup_sublist_chain (u :: l) hc (List.cons_ne_nil _ _)
  refine ⟨L, by simpa using hh, ?_, hnd, hLc, fun x hx ↦ hX x (hsub.subset hx)⟩
  rw [ht, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl]

/-- A node linked to a different node has a neighbor. -/
theorem Lk.exists_nbr {X : ℕ → Prop} {u v : ℕ} (h : Lk Q X u v) (hu : X u) (huv : u ≠ v) :
    ∃ x, SA Q u x ∧ X x := by
  obtain ⟨L, hh, hl, -, hc, hX⟩ := h.exists_path hu
  match L, hh, hl, hc, hX with
  | [_], hh, hl, _, _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    exact absurd (hh.symm.trans hl) huv
  | _ :: x :: _, hh, _, hc, hX =>
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    exact ⟨x, (List.isChain_cons_cons.1 hc).1, hX x (by simp)⟩

theorem pathFrom_qg {l S T L : List ℕ} (hne : L ≠ []) (hnd : L.Nodup) (hc : L.IsChain (SA Q))
    (hl : ∀ x ∈ L, x ∈ l) (hS : ∀ a ∈ L.head?, a ∈ S) (hT : ∀ b ∈ L.getLast?, b ∈ T) :
    (qg Q l).PathFrom S T L :=
  ⟨qg_isPath.2 ⟨hne, hnd, isChain_rel_of hc hl⟩, hS, hT⟩

theorem pathFrom_of_head {G : MGraph} {S S' T p : List ℕ} (hp : G.PathFrom S T p)
    (h : ∀ a ∈ p.head?, a ∈ S') : G.PathFrom S' T p :=
  ⟨hp.1, h, hp.2.2⟩

/-- **Menger through the algorithm**: if no single node meets every path from `S` to `T`, the
algorithm returns two paths. -/
theorem oracle_some (hP : IsDisjointPathsAlg 2 P) {l S T : List ℕ} (hl : l.Nodup)
    (hM : ∀ y, ∃ p, (qg Q l).PathFrom S T p ∧ y ∉ p) :
    ∃ ps, P (qg Q l, S, T) = some ps := by
  have h := hP.2 (qg Q l) S T (qg_wf hl)
  rcases hps : P (qg Q l, S, T) with _ | ps
  · rw [hps] at h
    obtain ⟨Y, hY, hsep⟩ := h
    exfalso
    match Y, hY with
    | [], _ =>
      obtain ⟨p, hp, -⟩ := hM 0
      obtain ⟨y, hy, -⟩ := hsep p hp
      simp at hy
    | [y], _ =>
      obtain ⟨p, hp, hyp⟩ := hM y
      obtain ⟨y', hy', hy'p⟩ := hsep p hp
      simp only [List.mem_singleton] at hy'
      exact hyp (hy' ▸ hy'p)
    | _ :: _ :: _, h => simp at h
  · exact ⟨ps, rfl⟩

theorem routeCore_isSome (hP : IsDisjointPathsAlg 2 P) {l T c : List ℕ} (hl : l.Nodup)
    (hM : ∀ y, ∃ p, (qg Q l).PathFrom [c.head?.getD 0, c.getLast?.getD 0] T p ∧ y ∉ p) :
    ∃ E, routeCore P Q l T c = some E := by
  obtain ⟨ps, hps⟩ := oracle_some hP hl hM
  unfold routeCore; rw [hps]; exact ⟨_, rfl⟩

/-- Two distinct sources and two distinct targets in a `2`-connected `l`: no single node meets
every path. -/
theorem menger_two {l T : List ℕ} {a b t t' : ℕ} (hX : Conn2 Q (· ∈ l)) (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (ht : t ∈ T) (ht' : t' ∈ T) (htl : t ∈ l) (htl' : t' ∈ l)
    (htt : t ≠ t') (y : ℕ) : ∃ p, (qg Q l).PathFrom [a, b] T p ∧ y ∉ p := by
  obtain ⟨s, hs, hsl, hsy⟩ : ∃ s, s ∈ [a, b] ∧ s ∈ l ∧ s ≠ y := by
    by_cases hy : a = y
    · exact ⟨b, by simp, hb, fun h ↦ hab (hy.trans h.symm)⟩
    · exact ⟨a, by simp, ha, hy⟩
  obtain ⟨r, hr, hrl, hry⟩ : ∃ r, r ∈ T ∧ r ∈ l ∧ r ≠ y := by
    by_cases hy : t = y
    · exact ⟨t', ht', htl', fun h ↦ htt (hy.trans h.symm)⟩
    · exact ⟨t, ht, htl, hy⟩
  obtain ⟨L, hh, hlast, hnd, hc, hL⟩ :=
    (hX.2 y s r ⟨hsl, hsy⟩ ⟨hrl, hry⟩).exists_path ⟨hsl, hsy⟩
  refine ⟨L, pathFrom_qg (by rintro rfl; simp at hh) hnd hc (fun x hx ↦ (hL x hx).1) ?_ ?_,
    fun h ↦ (hL y h).2 rfl⟩
  · intro x hx; rw [hh, Option.mem_some_iff] at hx; exact hx ▸ hs
  · intro x hx; rw [hlast, Option.mem_some_iff] at hx; exact hx ▸ hr

theorem mem_filter_ne {l : List ℕ} {x w : ℕ} : x ∈ l.filter (· ≠ w) ↔ x ∈ l ∧ x ≠ w := by
  simp

/-- The sources of a turn at `w` are the edge nodes at `w`. With `2 w` deleted, no single node
meets every path from them to `T` (two distinct targets, `2 w` not a target). -/
theorem menger_src {N T : List ℕ} {w t t' : ℕ} (hN : Conn2 Q (· ∈ N)) (hw : 2 * w ∈ N)
    (hwT : 2 * w ∉ T) (ht : t ∈ T) (ht' : t' ∈ T) (htN : t ∈ N) (htN' : t' ∈ N) (htt : t ≠ t')
    (y : ℕ) : ∃ p, (qg Q (N.filter (· ≠ 2 * w))).PathFrom (fanT Q w) T p ∧ y ∉ p := by
  obtain ⟨r, hr, hrN, hry⟩ : ∃ r, r ∈ T ∧ r ∈ N ∧ r ≠ y := by
    by_cases hy : t = y
    · exact ⟨t', ht', htN', fun h ↦ htt (hy.trans h.symm)⟩
    · exact ⟨t, ht, htN, hy⟩
  have hrw : r ≠ 2 * w := fun h ↦ hwT (h ▸ hr)
  obtain ⟨L, hh, hlast, hnd, hc, hL⟩ : ∃ L : List ℕ, L.head? = some (2 * w) ∧
      L.getLast? = some r ∧ L.Nodup ∧ L.IsChain (SA Q) ∧ ∀ x ∈ L, x ∈ N ∧ (x ≠ y ∨ x = 2 * w) := by
    by_cases hyw : y = 2 * w
    · obtain ⟨L, h1, h2, h3, h4, h5⟩ := (hN.1 _ _ hw hrN).exists_path hw
      exact ⟨L, h1, h2, h3, h4, fun x hx ↦ ⟨h5 x hx, by
        by_cases hxy : x = y
        · exact Or.inr (hxy.trans hyw)
        · exact Or.inl hxy⟩⟩
    · obtain ⟨L, h1, h2, h3, h4, h5⟩ := (hN.2 y _ _ ⟨hw, fun h ↦ hyw h.symm⟩
        ⟨hrN, hry⟩).exists_path ⟨hw, fun h ↦ hyw h.symm⟩
      exact ⟨L, h1, h2, h3, h4, fun x hx ↦ ⟨(h5 x hx).1, Or.inl (h5 x hx).2⟩⟩
  obtain ⟨L', rfl⟩ : ∃ L', L = 2 * w :: L' := by
    cases L with
    | nil => simp at hh
    | cons x L' => simp only [List.head?_cons, Option.some.injEq] at hh; exact ⟨L', by rw [hh]⟩
  obtain ⟨z, L'', rfl⟩ : ∃ z L'', L' = z :: L'' := by
    cases L' with
    | nil => simp at hlast; exact absurd hlast.symm hrw
    | cons z L'' => exact ⟨z, L'', rfl⟩
  have hwL' : 2 * w ∉ z :: L'' := (List.nodup_cons.1 hnd).1
  refine ⟨z :: L'', pathFrom_qg (List.cons_ne_nil _ _) (List.nodup_cons.1 hnd).2 hc.tail ?_ ?_ ?_,
    ?_⟩
  · intro x hx
    rw [mem_filter_ne]
    exact ⟨(hL x (List.mem_cons_of_mem _ hx)).1, fun h ↦ hwL' (h ▸ hx)⟩
  · intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
    exact mem_fanT.2 (List.isChain_cons_cons.1 hc).1
  · intro x hx
    rw [List.getLast?_cons_cons] at hlast
    rw [hlast, Option.mem_some_iff] at hx; exact hx ▸ hr
  · intro hy
    rcases (hL y (List.mem_cons_of_mem _ hy)).2 with h | h
    · exact h rfl
    · exact hwL' (h ▸ hy)

/-- Every source reaches a target with `2 w` deleted. -/
theorem reach_src {N T : List ℕ} {w s t : ℕ} (hN : Conn2 Q (· ∈ N)) (hs : s ∈ N)
    (hsw : s ≠ 2 * w) (ht : t ∈ T) (htN : t ∈ N) (htw : t ≠ 2 * w) :
    ∃ p, (qg Q (N.filter (· ≠ 2 * w))).PathFrom [s] T p := by
  obtain ⟨L, hh, hlast, hnd, hc, hL⟩ := (hN.2 (2 * w) s t ⟨hs, hsw⟩ ⟨htN, htw⟩).exists_path
    ⟨hs, hsw⟩
  refine ⟨L, pathFrom_qg (by rintro rfl; simp at hh) hnd hc
    (fun x hx ↦ mem_filter_ne.2 (hL x hx)) ?_ ?_⟩
  · intro x hx; rw [hh, Option.mem_some_iff] at hx; simp [hx]
  · intro x hx; rw [hlast, Option.mem_some_iff] at hx; exact hx ▸ ht

/-- Two sources are **blocked** if one node meets every path from them to `T`. -/
def Blocked (Q : MGraph) (l T : List ℕ) (a b : ℕ) : Prop :=
  ∃ y, ∀ p, (qg Q l).PathFrom [a, b] T p → y ∈ p

theorem blocked_refl {l T : List ℕ} {a : ℕ} : Blocked Q l T a a := by
  refine ⟨a, fun p hp ↦ ?_⟩
  obtain ⟨⟨hne, -⟩, hS, -⟩ := hp
  obtain ⟨x, p', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := hS x rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at this
  simp [this]

theorem Blocked.symm {l T : List ℕ} {a b : ℕ} (h : Blocked Q l T a b) : Blocked Q l T b a := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, fun p hp ↦ hy p (pathFrom_of_head hp fun x hx ↦ ?_)⟩
  have := hp.2.1 x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
  tauto

/-- Splicing two paths through a common node. -/
theorem splice {l S₁ S₂ T π₁ π₂ p₁ p₂ : List ℕ} {x : ℕ}
    (hπ : (qg Q l).PathFrom S₁ T (π₁ ++ x :: π₂)) (hp : (qg Q l).PathFrom S₂ T (p₁ ++ x :: p₂)) :
    ∃ L, (qg Q l).PathFrom S₁ T L ∧ ∀ z ∈ L, z ∈ π₁ ∨ z = x ∨ z ∈ p₂ := by
  obtain ⟨⟨-, -, hπc⟩, hπS, -⟩ := hπ
  obtain ⟨⟨-, -, hpc⟩, -, hpT⟩ := hp
  have h1 : (π₁ ++ [x]).IsChain (qg Q l).Adj := hπc.prefix ⟨π₂, by simp⟩
  have h2 : ([x] ++ p₂).IsChain (qg Q l).Adj := hpc.suffix ⟨p₁, by simp⟩
  have hW : (π₁ ++ [x] ++ p₂).IsChain (qg Q l).Adj := h1.append_overlap h2 (by simp)
  obtain ⟨L, hsub, hnd, hc, hh, ht⟩ := exists_nodup_sublist_chain _ hW (by simp)
  refine ⟨L, ⟨⟨?_, hnd, hc⟩, ?_, ?_⟩, ?_⟩
  · rintro rfl; cases π₁ <;> simp at hh
  · rw [hh]; intro a ha; apply hπS
    cases π₁ <;> simpa using ha
  · rw [ht]; intro b hb; apply hpT
    rw [List.append_assoc, List.singleton_append,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hb
    rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  · intro z hz
    have := hsub.subset hz
    simp only [List.mem_append, List.mem_singleton] at this
    tauto

theorem head_mem_pair {G : MGraph} {a b : ℕ} {T p : List ℕ} (hp : G.PathFrom [a, b] T p) :
    ∃ h, p.head? = some h ∧ (h = a ∨ h = b) := by
  obtain ⟨⟨hne, -⟩, hS, -⟩ := hp
  obtain ⟨x, p', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := hS x rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  exact ⟨x, rfl, this⟩

theorem head_of_single {G : MGraph} {b : ℕ} {T p : List ℕ} (hp : G.PathFrom [b] T p) :
    p.head? = some b := by
  obtain ⟨⟨hne, -⟩, hS, -⟩ := hp
  obtain ⟨x, p', rfl⟩ := List.exists_cons_of_ne_nil hne
  have := hS x rfl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  simp [this]

theorem pathFrom_pair {G : MGraph} {a b : ℕ} {S T p : List ℕ} (hp : G.PathFrom S T p)
    (h : p.head? = some a) : G.PathFrom [a, b] T p ∧ G.PathFrom [b, a] T p :=
  ⟨pathFrom_of_head hp fun x hx ↦ by rw [h, Option.mem_some_iff] at hx; simp [hx],
    pathFrom_of_head hp fun x hx ↦ by rw [h, Option.mem_some_iff] at hx; simp [hx]⟩

/-- **Being blocked is transitive** (on a source that reaches a target). -/
theorem Blocked.trans {l T : List ℕ} {a b c : ℕ} (hb : ∃ p, (qg Q l).PathFrom [b] T p)
    (h1 : Blocked Q l T a b) (h2 : Blocked Q l T b c) : Blocked Q l T a c := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  obtain ⟨π, hπ⟩ := hb
  have hπb : π.head? = some b := head_of_single hπ
  have hxπ : x ∈ π := hx π (pathFrom_pair hπ hπb).2
  have hyπ : y ∈ π := hy π (pathFrom_pair hπ hπb).1
  have hnd : π.Nodup := hπ.1.2.1
  obtain ⟨π₁, π₂, hπe⟩ := List.append_of_mem hxπ
  by_cases hyπ₁ : y ∈ π₁
  · -- `y` comes first on `π`: `x` blocks `a, c`
    obtain ⟨σ₁, σ₂, rfl⟩ := List.append_of_mem hyπ₁
    have hxσ : x ∉ σ₁ := by
      intro h
      rw [hπe, List.nodup_append] at hnd
      exact hnd.2.2 x (by simp [h]) x List.mem_cons_self rfl
    refine ⟨x, fun p hp ↦ ?_⟩
    obtain ⟨h, hh, rfl | rfl⟩ := head_mem_pair hp
    · exact hx p (pathFrom_pair hp hh).1
    · have hyp : y ∈ p := hy p (pathFrom_pair hp hh).2
      obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hyp
      have hπ' : (qg Q l).PathFrom [b] T (σ₁ ++ y :: (σ₂ ++ x :: π₂)) := by
        rw [hπe] at hπ; simpa using hπ
      obtain ⟨L, hL, hLm⟩ := splice hπ' hp
      have hLb : L.head? = some b := head_of_single hL
      rcases hLm x (hx L (pathFrom_pair hL hLb).2) with h | h | h
      · exact absurd h hxσ
      · simp [h]
      · simp [h]
  · -- `x` comes first on `π`: `y` blocks `a, c`
    refine ⟨y, fun p hp ↦ ?_⟩
    obtain ⟨h, hh, rfl | rfl⟩ := head_mem_pair hp
    · have hxp : x ∈ p := hx p (pathFrom_pair hp hh).1
      obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hxp
      obtain ⟨L, hL, hLm⟩ := splice (hπe ▸ hπ) hp
      have hLb : L.head? = some b := head_of_single hL
      rcases hLm y (hy L (pathFrom_pair hL hLb).1) with h | h | h
      · exact absurd h hyπ₁
      · simp [h]
      · simp [h]
    · exact hy p (pathFrom_pair hp hh).2

theorem not_blocked_iff {l T : List ℕ} {a b : ℕ} :
    ¬Blocked Q l T a b ↔ ∀ y, ∃ p, (qg Q l).PathFrom [a, b] T p ∧ y ∉ p := by
  constructor
  · intro h y
    by_contra hc
    exact h ⟨y, fun p hp ↦ by by_contra hy; exact hc ⟨p, hp, hy⟩⟩
  · rintro h ⟨y, hy⟩
    obtain ⟨p, hp, hyp⟩ := h y
    exact hyp (hy p hp)

/-- Two paths returned by the algorithm start at an unblocked pair of sources. -/
theorem exists_unblocked (hP : IsDisjointPathsAlg 2 P) {l Src T : List ℕ} (hl : l.Nodup)
    (hM : ∀ y, ∃ p, (qg Q l).PathFrom Src T p ∧ y ∉ p) :
    ∃ s ∈ Src, ∃ s' ∈ Src, ¬Blocked Q l T s s' := by
  obtain ⟨ps, hps⟩ := oracle_some hP hl hM
  have h := hP.2 (qg Q l) Src T (qg_wf hl)
  rw [hps] at h
  obtain ⟨hlen, hpath, hdisj⟩ := h
  match ps, hlen, hpath, hdisj with
  | [p₁, p₂], _, hpath, hdisj =>
    have h1 := hpath p₁ (by simp)
    have h2 := hpath p₂ (by simp)
    have hd : p₁.Disjoint p₂ := by simpa using hdisj
    obtain ⟨s, p₁', rfl⟩ := List.exists_cons_of_ne_nil h1.1.1
    obtain ⟨s', p₂', rfl⟩ := List.exists_cons_of_ne_nil h2.1.1
    refine ⟨s, h1.2.1 s rfl, s', h2.2.1 s' rfl, ?_⟩
    rintro ⟨y, hy⟩
    exact hd (hy _ (pathFrom_pair h1 rfl).1) (hy _ (pathFrom_pair h2 rfl).2)

theorem blocked_of_eqvGen {l T Src : List ℕ} {C : List (ℕ × ℕ)}
    (hreach : ∀ s ∈ Src, ∃ p, (qg Q l).PathFrom [s] T p)
    (hC : ∀ p ∈ C, p.1 ∈ Src ∧ p.2 ∈ Src) (hB : ∀ p ∈ C, Blocked Q l T p.1 p.2) {a b : ℕ}
    (h : Relation.EqvGen (fun a b ↦ (a, b) ∈ C) a b) :
    (a ∈ Src ↔ b ∈ Src) ∧ (a ∈ Src → Blocked Q l T a b) := by
  induction h with
  | rel a b hab => exact ⟨⟨fun _ ↦ (hC _ hab).2, fun _ ↦ (hC _ hab).1⟩, fun _ ↦ hB _ hab⟩
  | refl a => exact ⟨Iff.rfl, fun _ ↦ blocked_refl⟩
  | symm a b _ ih => exact ⟨ih.1.symm, fun hb ↦ (ih.2 (ih.1.2 hb)).symm⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, fun ha ↦
      (ih1.2 ha).trans (hreach b (ih1.1.1 ha)) (ih2.2 (ih1.1.1 ha))⟩

/-- **A connected compatibility graph has an unblocked pair** when some pair of sources is
unblocked (Lemma 5.17). -/
theorem exists_compat_unblocked {l T Src : List ℕ} {C : List (ℕ × ℕ)}
    (hreach : ∀ s ∈ Src, ∃ p, (qg Q l).PathFrom [s] T p)
    (hC : ∀ p ∈ C, p.1 ∈ Src ∧ p.2 ∈ Src)
    (hconn : ∀ s ∈ Src, ∀ s' ∈ Src, Relation.EqvGen (fun a b ↦ (a, b) ∈ C) s s')
    (hun : ∃ s ∈ Src, ∃ s' ∈ Src, ¬Blocked Q l T s s') :
    ∃ p ∈ C, ¬Blocked Q l T p.1 p.2 := by
  by_contra hcon
  have hB : ∀ p ∈ C, Blocked Q l T p.1 p.2 := fun p hp ↦ by
    by_contra h; exact hcon ⟨p, hp, h⟩
  obtain ⟨s, hs, s', hs', hn⟩ := hun
  exact hn ((blocked_of_eqvGen hreach hC hB (hconn s hs s' hs')).2 hs)

end Menger

/-! ### The constructions: turns, extensions, completions -/

section Constructions

variable (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)

/-- **A prescribed turn at `w`**: the first compatible pair `(s, s')` of edge nodes at `w` whose
core `s, 2 w, s'` can be routed inside `l` to `T`. -/
def findTurn (l T : List ℕ) (w : ℕ) (C : List (ℕ × ℕ)) : Option (List ℕ) :=
  C.findSome? fun p ↦ routeCore P Q l T [p.1, 2 * w, p.2]

/-- The targets of routing relative to `R`: the parent node and the edge nodes at the parent when
only the parent is reached, `R` itself otherwise. -/
def targets (ρ : ℕ) (R : List ℕ) : List ℕ := if R = [2 * ρ] then 2 * ρ :: fanT Q ρ else R

/-- Close a routed list through the parent when only the parent is reached. -/
def closeFan (ρ : ℕ) (R J : List ℕ) : List ℕ :=
  if R = [2 * ρ] then (if J.head? = some (2 * ρ) then J else 2 * ρ :: J) ++ [2 * ρ] else J

/-- **A turn at `w`** relative to the reached list `R`, through a pair of `C`. -/
def turnEar (ρ : ℕ) (R : List ℕ) (w : ℕ) (C : List (ℕ × ℕ)) : Option (List ℕ) :=
  (findTurn P Q ((nodesQ Q).filter (· ≠ 2 * w)) (targets Q ρ R) w C).map (closeFan ρ R)

/-- The ear `E`, reversed if it ends at the parent. -/
def orient (ρ : ℕ) (E : List ℕ) : List ℕ := if E.getLast? = some (2 * ρ) then E.reverse else E

/-- **Extension of the ear `E`** (relative to `Rn`) back to the prefix `Rj ⊆ Rn`: its ends are
routed disjointly inside `Rn` to `Rj` (Lemma 5.18). -/
def extendEar (ρ : ℕ) (Rn Rj E : List ℕ) : Option (List ℕ) :=
  (routeCore P Q Rn (targets Q ρ Rj) (orient ρ E)).map (closeFan ρ Rj)

/-- **Completion at a split vertex** `v` along the edge `e` (other end `u`): the core
`2 v, 2 e + 1, 2 u` routed to `R` (Lemma 5.19). -/
def completeEar (R : List ℕ) (v e u : ℕ) : Option (List ℕ) :=
  routeCore P Q ((nodesQ Q).filter (· ≠ 2 * e + 1)) R [2 * v, 2 * e + 1, 2 * u]

variable {P Q}

theorem findTurn_spec {w : ℕ} {l T : List ℕ} {C : List (ℕ × ℕ)} {J : List ℕ}
    (h : findTurn P Q l T w C = some J) : ∃ p ∈ C, routeCore P Q l T [p.1, 2 * w, p.2] = some J :=
  List.exists_of_findSome?_eq_some h

theorem exists_ne_of_ne_single {R : List ℕ} {a : ℕ} (hR : R.Nodup) (ha : a ∈ R)
    (hne : R ≠ [a]) : ∃ x ∈ R, x ≠ a := by
  by_contra h
  have h' : ∀ x ∈ R, x = a := fun x hx ↦ by by_contra hx'; exact h ⟨x, hx, hx'⟩
  have hlen := (hR.subperm (l₂ := [a]) fun x hx ↦ by simp [h' x hx]).length_le
  match R, hlen, ha with
  | [x], _, _ => exact hne (by rw [h' x (by simp)])

theorem IsRoute.self {l T r : List ℕ} {s : ℕ} (h : IsRoute Q l T s r) (hs : s ∈ T) : r = [s] := by
  obtain ⟨q, t, rfl, -, hq⟩ := h.split
  cases q with
  | nil => simpa using h.1
  | cons y q =>
    have : y = s := by simpa using h.1
    exact absurd (this ▸ hs) (hq y List.mem_cons_self)

theorem getLast?_ear {a b : ℕ} {I : List ℕ} : (a :: (I ++ [b])).getLast? = some b := by
  rw [← List.cons_append, List.getLast?_concat]

theorem mem_inner_join {l T M r₁ r₂ : List ℕ} {s₁ s₂ : ℕ} (h1 : IsRoute Q l T s₁ r₁)
    (h2 : IsRoute Q l T s₂ r₂) {x : ℕ} (hx : x ∈ s₁ :: (M ++ [s₂])) (hxT : x ∉ T) :
    x ∈ inner (r₁.tail.reverse ++ (s₁ :: (M ++ [s₂])) ++ r₂.tail) := by
  obtain ⟨q₁, t₁, e₁, ht₁, -⟩ := h1.split
  obtain ⟨q₂, t₂, e₂, ht₂, -⟩ := h2.split
  rw [join_form e₁ h1.1 e₂ h2.1, inner_eq]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  · cases q₁ with
    | nil =>
      have : t₁ = x := by simpa [e₁] using h1.1
      exact absurd (this ▸ ht₁) hxT
    | cons y q₁ =>
      have : y = x := by simpa [e₁] using h1.1
      simp [this]
  · simp [hx]
  · cases q₂ with
    | nil =>
      have : t₂ = x := by simpa [e₂] using h2.1
      exact absurd (this ▸ ht₂) hxT
    | cons y q₂ =>
      have : y = x := by simpa [e₂] using h2.1
      simp [this]

theorem sa_odd {u v : ℕ} (h : SA Q (2 * u) v) : v % 2 = 1 := by
  have := h.mod_two; omega

/-- **Turns are ears**: a turn found at an unreached `w` is an ear through a pair of `C`. -/
theorem turnEar_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF) {R E : List ℕ}
    {C : List (ℕ × ℕ)} {ρ w : ℕ} (hwR : 2 * w ∉ R)
    (hC : ∀ p ∈ C, p.1 ∈ fanT Q w ∧ p.2 ∈ fanT Q w ∧ p.1 ≠ p.2)
    (h : turnEar P Q ρ R w C = some E) :
    IsEar Q R ρ E ∧ ∃ p ∈ C, [p.1, 2 * w, p.2] <:+: E := by
  unfold turnEar at h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨p, hp, hr⟩ := findTurn_spec hJ
  obtain ⟨h1, h2, h12⟩ := hC p hp
  have hs1 : SA Q (2 * w) p.1 := mem_fanT.1 h1
  have hs2 : SA Q (2 * w) p.2 := mem_fanT.1 h2
  have hl : ((nodesQ Q).filter (· ≠ 2 * w)).Nodup := (nodup_nodesQ hQ).filter _
  have hl1 : p.1 ∈ (nodesQ Q).filter (· ≠ 2 * w) :=
    mem_filter_ne.2 ⟨hs1.symm.mem_nodesQ hQ, hs1.ne.symm⟩
  have hl2 : p.2 ∈ (nodesQ Q).filter (· ≠ 2 * w) :=
    mem_filter_ne.2 ⟨hs2.symm.mem_nodesQ hQ, hs2.ne.symm⟩
  obtain ⟨r₁, r₂, hr₁, hr₂, hd, rfl⟩ :=
    routeCore_spec hP hl (by simpa using h12) (by simpa using hl1) (by simpa using hl2) hr
  simp only [List.head?_cons, Option.getD_some, List.getLast?_cons_cons,
    List.getLast?_singleton] at hr₁ hr₂
  have hc : (p.1 :: ([2 * w] ++ [p.2])).IsChain (SA Q) := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    exact ⟨hs1.symm, hs2⟩
  have hp1 := sa_odd hs1
  have hp2 := sa_odd hs2
  have hnd : (p.1 :: ([2 * w] ++ [p.2])).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨fun h ↦ by omega, h12⟩, fun h ↦ by omega⟩
  have hMl : ∀ x ∈ [2 * w], x ∉ (nodesQ Q).filter (· ≠ 2 * w) := by
    intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp
  have hinf : [p.1, 2 * w, p.2] <:+: r₁.tail.reverse ++ [p.1, 2 * w, p.2] ++ r₂.tail :=
    ⟨r₁.tail.reverse, r₂.tail, rfl⟩
  by_cases hR : R = [2 * ρ]
  · simp only [targets, hR, ↓reduceIte] at hr₁ hr₂
    have hρ1 : p.1 ≠ 2 * ρ := fun h ↦ by omega
    have hρ2 : p.2 ≠ 2 * ρ := fun h ↦ by omega
    obtain ⟨q₁, t₁, e₁, ht₁, -⟩ := hr₁.fan_last hρ1
    have hhead : (r₁.tail.reverse ++ [p.1, 2 * w, p.2] ++ r₂.tail).head? ≠ some (2 * ρ) := by
      rw [head?_join (by simp) (by rw [hr₁.1]; rfl), e₁, List.getLast?_concat]
      intro h; simp only [Option.some.injEq] at h; subst h
      exact (mem_fanT.1 ht₁).ne rfl
    simp only [closeFan, hR, ↓reduceIte, hhead]
    refine ⟨?_, p, hp, hinf.trans ⟨[2 * ρ], [2 * ρ], by simp⟩⟩
    exact isEar_fan_wrap (M := [2 * w]) hc hnd (by simp) hMl
      (by simp only [List.mem_singleton]; intro h; exact hwR (by rw [hR]; simp [h]))
      hρ1 hρ2 (by simp) hr₁ hr₂ hd
  · simp only [targets, hR, ↓reduceIte] at hr₁ hr₂
    simp only [closeFan, hR, ↓reduceIte]
    exact ⟨isEar_join (M := [2 * w]) hc hnd (by simp) hMl
      (by simp only [List.mem_singleton]; rintro x rfl; exact hwR) hr₁ hr₂ hd, p, hp, hinf⟩

/-- **Turns exist** at an unreached `w` with a connected graph `C` of pairs of its edge nodes. -/
theorem turnEar_exists (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF) (hN : Conn2 Q (· ∈ nodesQ Q))
    {R : List ℕ} {C : List (ℕ × ℕ)} {ρ w : ℕ} (hRN : ∀ x ∈ R, x ∈ nodesQ Q) (hRd : R.Nodup)
    (hRρ : 2 * ρ ∈ R) (hwR : 2 * w ∉ R) (hw : 2 * w ∈ nodesQ Q)
    (hC : ∀ p ∈ C, p.1 ∈ fanT Q w ∧ p.2 ∈ fanT Q w)
    (hconn : ∀ s ∈ fanT Q w, ∀ s' ∈ fanT Q w, Relation.EqvGen (fun a b ↦ (a, b) ∈ C) s s') :
    ∃ E, turnEar P Q ρ R w C = some E := by
  obtain ⟨t, t', ht, ht', htN, htN', htt, hwT⟩ : ∃ t t', t ∈ targets Q ρ R ∧
      t' ∈ targets Q ρ R ∧ t ∈ nodesQ Q ∧ t' ∈ nodesQ Q ∧ t ≠ t' ∧ 2 * w ∉ targets Q ρ R := by
    unfold targets
    by_cases hR : R = [2 * ρ]
    · simp only [hR, ↓reduceIte]
      have hρw : 2 * ρ ≠ 2 * w := fun h ↦ hwR (h ▸ hRρ)
      obtain ⟨x, hx, hxN⟩ := (hN.1 _ _ (hRN _ hRρ) hw).exists_nbr (hRN _ hRρ) hρw
      refine ⟨2 * ρ, x, by simp, by simp [mem_fanT, hx], hRN _ hRρ, hxN, hx.ne, ?_⟩
      simp only [List.mem_cons, mem_fanT, not_or]
      exact ⟨fun h ↦ hρw h.symm, fun h ↦ by have := h.mod_two; omega⟩
    · simp only [hR, ↓reduceIte]
      obtain ⟨x, hx, hxρ⟩ := exists_ne_of_ne_single hRd hRρ hR
      exact ⟨2 * ρ, x, hRρ, hx, hRN _ hRρ, hRN _ hx, hxρ.symm, hwR⟩
  have hl : ((nodesQ Q).filter (· ≠ 2 * w)).Nodup := (nodup_nodesQ hQ).filter _
  have hsrc : ∀ s ∈ fanT Q w, s ∈ nodesQ Q ∧ s ≠ 2 * w := fun s hs ↦
    ⟨(mem_fanT.1 hs).symm.mem_nodesQ hQ, (mem_fanT.1 hs).ne.symm⟩
  have hun := exists_unblocked hP hl (menger_src hN hw hwT ht ht' htN htN' htt)
  have hreach : ∀ s ∈ fanT Q w, ∃ p,
      (qg Q ((nodesQ Q).filter (· ≠ 2 * w))).PathFrom [s] (targets Q ρ R) p := fun s hs ↦
    reach_src hN (hsrc s hs).1 (hsrc s hs).2 ht htN (fun h ↦ hwT (h ▸ ht))
  obtain ⟨p, hp, hnb⟩ := exists_compat_unblocked hreach hC hconn hun
  obtain ⟨J, hJ⟩ := routeCore_isSome (c := [p.1, 2 * w, p.2]) hP hl
    (fun y ↦ by simpa using not_blocked_iff.1 hnb y)
  have hs : (findTurn P Q ((nodesQ Q).filter (· ≠ 2 * w)) (targets Q ρ R) w C).isSome :=
    List.findSome?_isSome_iff.2 ⟨p, hp, by rw [hJ]; rfl⟩
  obtain ⟨J', hJ'⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨_, by unfold turnEar; rw [hJ']; rfl⟩

theorem IsEar.reverse {R : List ℕ} {ρ : ℕ} {E : List ℕ} (h : IsEar Q R ρ E) :
    IsEar Q R ρ E.reverse := by
  obtain ⟨a, I, b, rfl, hI, hc, ha, hb, hIR, hnd, hab⟩ := h
  refine ⟨b, I.reverse, a, by simp, by simpa using hI, ?_, hb, ha,
    fun x hx ↦ hIR x (List.mem_reverse.1 hx), List.nodup_reverse.2 hnd, ?_⟩
  · exact List.isChain_reverse.2 (hc.imp fun _ _ h ↦ h.symm)
  · rcases hab with h | ⟨h3, hR⟩
    · exact Or.inl (Ne.symm h)
    · exact Or.inr ⟨by simpa using h3, hR⟩

/-- An ear relative to a reached list with a node besides the parent is open; oriented, it does
not end at the parent. -/
theorem orient_spec {R E : List ℕ} {ρ : ℕ} (hE : IsEar Q R ρ E) (hbig : ∃ x ∈ R, x ≠ 2 * ρ) :
    ∃ a I b, orient ρ E = a :: (I ++ [b]) ∧ IsEar Q R ρ (a :: (I ++ [b])) ∧ b ≠ 2 * ρ ∧
      a ≠ b ∧ (orient ρ E = E ∨ orient ρ E = E.reverse) := by
  have hopen : ∀ {a b : ℕ} {I : List ℕ}, IsEar Q R ρ (a :: (I ++ [b])) → a ≠ b := by
    intro a b I h
    rcases h.dest.2.2.2.2.2.2 with h | ⟨-, hR⟩
    · exact h
    · obtain ⟨x, hx, hxρ⟩ := hbig; exact absurd ((hR x).1 hx) hxρ
  have hE0 := hE
  obtain ⟨a, I, b, rfl, -⟩ := hE0
  by_cases hb : (a :: (I ++ [b])).getLast? = some (2 * ρ)
  · have ho : orient ρ (a :: (I ++ [b])) = (a :: (I ++ [b])).reverse := by
      unfold orient; simp only [hb, ↓reduceIte]
    rw [getLast?_ear, Option.some.injEq] at hb
    subst hb
    have hr := hE.reverse
    refine ⟨2 * ρ, I.reverse, a, by rw [ho]; simp, by simpa using hr, hopen hE,
      (hopen hE).symm, Or.inr ho⟩
  · have ho : orient ρ (a :: (I ++ [b])) = a :: (I ++ [b]) := by
      unfold orient; simp only [hb, ↓reduceIte]
    rw [getLast?_ear] at hb
    exact ⟨a, I, b, ho, hE, fun h ↦ hb (by rw [h]), hopen hE, Or.inl ho⟩

/-- **Extensions are ears** relative to the prefix, containing the original ear (perhaps
reversed) and having as interior all its nodes outside the prefix. -/
theorem extendEar_spec (hP : IsDisjointPathsAlg 2 P) {Rn Rj E E2 : List ℕ} {ρ : ℕ}
    (hRn : Rn.Nodup) (hcl : Closed Q Rn) (hsub : ∀ x ∈ Rj, x ∈ Rn)
    (hbig : ∃ x ∈ Rn, x ≠ 2 * ρ) (hE : IsEar Q Rn ρ E) (h : extendEar P Q ρ Rn Rj E = some E2) :
    IsEar Q Rj ρ E2 ∧ (E <:+: E2 ∨ E.reverse <:+: E2) ∧ ∀ x ∈ E, x ∉ Rj → x ∈ inner E2 := by
  obtain ⟨a, I, b, hor, hE', hb2, hab, hor'⟩ := orient_spec hE hbig
  unfold extendEar at h
  rw [hor] at h
  obtain ⟨J, hJ, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hI, hc, ha, hb, hIR, hInd, -⟩ := hE'.dest
  obtain ⟨r₁, r₂, hr₁, hr₂, hd, rfl⟩ := routeCore_spec hP hRn (by simpa [getLast?_ear] using hab)
    (by simpa using ha) (by simpa [getLast?_ear] using hb) hJ
  simp only [List.head?_cons, Option.getD_some, getLast?_ear] at hr₁ hr₂
  have hnd : (a :: (I ++ [b])).Nodup := by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨?_, hInd, by simp, ?_⟩
    · simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h ↦ hIR a h ha, hab⟩
    · intro x hx y hy hxy; simp only [List.mem_singleton] at hy; subst hxy hy
      exact hIR x hx hb
  have hMl : ∀ x ∈ I, x ∉ Rn := hIR
  have hmemE : ∀ x, x ∈ E ↔ x ∈ a :: (I ++ [b]) := by
    intro x; rcases hor' with h | h <;> rw [← hor, h]; simp
  have hsufE : (E <:+: (a :: (I ++ [b])) ∨ E.reverse <:+: (a :: (I ++ [b]))) := by
    rcases hor' with h | h
    · rw [← hor, h]; exact Or.inl (List.infix_refl _)
    · rw [← hor, h]; exact Or.inr (by simp)
  have hinf : (a :: (I ++ [b])) <:+: r₁.tail.reverse ++ (a :: (I ++ [b])) ++ r₂.tail :=
    ⟨r₁.tail.reverse, r₂.tail, rfl⟩
  have hab' : b ≠ 2 * ρ := hb2
  have hbe : b % 2 = 0 := (hE'.ends_even hcl).2
  have hbf : b ∉ fanT Q ρ := fun h ↦ by have := sa_odd (mem_fanT.1 h); omega
  by_cases hR : Rj = [2 * ρ]
  · subst hR
    simp only [targets, ↓reduceIte] at hr₁ hr₂
    have hRj : ∀ x, x ∈ [2 * ρ] ↔ x = 2 * ρ := by simp
    by_cases ha2 : a = 2 * ρ
    · subst ha2
      have e₁ := hr₁.self (by simp)
      subst e₁
      simp only [List.tail_cons, List.reverse_nil, List.nil_append, closeFan, ↓reduceIte,
        List.cons_append, List.head?_cons]
      refine ⟨?_, ?_, ?_⟩
      · have := isEar_fan_open (R := [2 * ρ]) hc hnd hI hMl hab' hbf hRj hr₁ hr₂ hd
        simpa using this
      · rcases hsufE with h | h
        · exact Or.inl (h.trans ⟨[], r₂.tail ++ [2 * ρ], by simp⟩)
        · exact Or.inr (h.trans ⟨[], r₂.tail ++ [2 * ρ], by simp⟩)
      · intro x hx hxR
        rw [hmemE] at hx
        simp only [List.mem_singleton] at hxR
        rw [show 2 * ρ :: (I ++ [b] ++ r₂.tail ++ [2 * ρ]) =
          2 * ρ :: ((I ++ [b] ++ r₂.tail) ++ [2 * ρ]) by simp, inner_eq]
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx | rfl
        · exact absurd rfl hxR
        · simp [hx]
        · simp
    · obtain ⟨q₁, t₁, e₁, ht₁, -⟩ := hr₁.fan_last ha2
      have hhead : (r₁.tail.reverse ++ (a :: (I ++ [b])) ++ r₂.tail).head? ≠ some (2 * ρ) := by
        rw [head?_join (by simp) (by rw [hr₁.1]; rfl), e₁, List.getLast?_concat]
        intro h; simp only [Option.some.injEq] at h; subst h
        exact (mem_fanT.1 ht₁).ne rfl
      simp only [closeFan, ↓reduceIte, hhead, List.cons_append]
      refine ⟨?_, ?_, ?_⟩
      · exact isEar_fan_wrap (R := [2 * ρ]) hc hnd hI hMl
          (fun h ↦ hIR _ h (hsub _ (by simp))) ha2 hab' hRj hr₁ hr₂ hd
      · rcases hsufE with h | h
        · exact Or.inl (h.trans (hinf.trans ⟨[2 * ρ], [2 * ρ], by simp⟩))
        · exact Or.inr (h.trans (hinf.trans ⟨[2 * ρ], [2 * ρ], by simp⟩))
      · intro x hx _
        rw [hmemE] at hx
        rw [inner_eq]
        simp only [List.mem_append]
        exact Or.inl (Or.inr hx)
  · simp only [targets, hR, ↓reduceIte] at hr₁ hr₂
    simp only [closeFan, hR, ↓reduceIte]
    refine ⟨isEar_join hc hnd hI hMl (fun x hx hxR ↦ hIR x hx (hsub x hxR)) hr₁ hr₂ hd, ?_, ?_⟩
    · rcases hsufE with h | h
      · exact Or.inl (h.trans hinf)
      · exact Or.inr (h.trans hinf)
    · intro x hx hxR
      exact mem_inner_join hr₁ hr₂ ((hmemE x).1 hx) hxR

/-- **Extensions exist** in a `2`-connected reached list. -/
theorem extendEar_exists (hP : IsDisjointPathsAlg 2 P) {Rn Rj E : List ℕ} {ρ : ℕ}
    (hRn : Rn.Nodup) (hRn2 : Conn2 Q (· ∈ Rn)) (hsub : ∀ x ∈ Rj, x ∈ Rn) (hRj : Rj.Nodup)
    (hRjρ : 2 * ρ ∈ Rj) (hbig : ∃ x ∈ Rn, x ≠ 2 * ρ) (hE : IsEar Q Rn ρ E) :
    ∃ E2, extendEar P Q ρ Rn Rj E = some E2 := by
  obtain ⟨a, I, b, hor, hE', -, hab, -⟩ := orient_spec hE hbig
  obtain ⟨-, -, ha, hb, -⟩ := hE'.dest
  obtain ⟨t', ht', htN', htt⟩ : ∃ t', t' ∈ targets Q ρ Rj ∧ t' ∈ Rn ∧ 2 * ρ ≠ t' := by
    unfold targets
    by_cases hR : Rj = [2 * ρ]
    · simp only [hR, ↓reduceIte]
      obtain ⟨x, hx, hxρ⟩ := hbig
      have hρ := hsub _ hRjρ
      obtain ⟨y, hy, hyN⟩ := (hRn2.1 _ _ hρ hx).exists_nbr hρ (Ne.symm hxρ)
      exact ⟨y, by simp [mem_fanT, hy], hyN, hy.ne⟩
    · simp only [hR, ↓reduceIte]
      obtain ⟨x, hx, hxρ⟩ := exists_ne_of_ne_single hRj hRjρ hR
      exact ⟨x, hx, hsub _ hx, Ne.symm hxρ⟩
  have ht : 2 * ρ ∈ targets Q ρ Rj := by
    unfold targets; split_ifs <;> simp_all
  obtain ⟨J, hJ⟩ := routeCore_isSome (Q := Q) (c := a :: (I ++ [b])) hP hRn
    (fun y ↦ by
      simpa [getLast?_ear] using
        menger_two hRn2 ha hb hab ht ht' (hsub _ hRjρ) htN' htt y)
  exact ⟨_, by unfold extendEar; rw [hor, hJ]; rfl⟩

/-- The neighbors of an inner node of a chain. -/
theorem chain_nbrs {A B : List ℕ} {x : ℕ} (hc : (A ++ x :: B).IsChain (SA Q)) (hA : A ≠ [])
    (hB : B ≠ []) : ∃ y₁ ∈ A, ∃ y₂ ∈ B, SA Q y₁ x ∧ SA Q x y₂ := by
  obtain ⟨A', y₁, rfl⟩ := A.eq_nil_or_concat.resolve_left hA
  obtain ⟨y₂, B', rfl⟩ := List.exists_cons_of_ne_nil hB
  rw [List.concat_eq_append, List.append_assoc, List.singleton_append,
    List.isChain_append_cons_cons, List.isChain_cons_cons] at hc
  exact ⟨y₁, by simp, y₂, by simp, hc.2.1, hc.2.2.1⟩

/-- **Completions are ears** starting at `2 v` along the edge node `2 e + 1`. -/
theorem completeEar_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF) {R E : List ℕ}
    {ρ v e u : ℕ} (hv : 2 * v ∈ R) (heR : 2 * e + 1 ∉ R) (hve : IsEnd Q v e)
    (hue : IsEnd Q u e) (huv : u ≠ v) (h : completeEar P Q R v e u = some E) :
    IsEar Q R ρ E ∧ ∃ E', E = 2 * v :: (2 * e + 1) :: E' := by
  have hl : ((nodesQ Q).filter (· ≠ 2 * e + 1)).Nodup := (nodup_nodesQ hQ).filter _
  have hvN : 2 * v ∈ (nodesQ Q).filter (· ≠ 2 * e + 1) :=
    mem_filter_ne.2 ⟨Ears.mem_nodesQ.2 (Or.inl ⟨v, hve.mem hQ, rfl⟩), by omega⟩
  have huN : 2 * u ∈ (nodesQ Q).filter (· ≠ 2 * e + 1) :=
    mem_filter_ne.2 ⟨Ears.mem_nodesQ.2 (Or.inl ⟨u, hue.mem hQ, rfl⟩), by omega⟩
  unfold completeEar at h
  obtain ⟨r₁, r₂, hr₁, hr₂, hd, rfl⟩ := routeCore_spec hP hl (by simp; omega)
    (by simpa using hvN) (by simpa using huN) h
  simp only [List.head?_cons, Option.getD_some, List.getLast?_cons_cons,
    List.getLast?_singleton] at hr₁ hr₂
  have e₁ := hr₁.self hv
  subst e₁
  have hc : (2 * v :: ([2 * e + 1] ++ [2 * u])).IsChain (SA Q) := by
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    exact ⟨sa_vert_edge.2 hve, (sa_vert_edge.2 hue).symm⟩
  have hnd : (2 * v :: ([2 * e + 1] ++ [2 * u])).Nodup := by
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, not_false_eq_true, and_true]
    omega
  refine ⟨isEar_join (M := [2 * e + 1]) hc hnd (by simp) (by simp) (by simpa using heR) hr₁
    hr₂ hd, 2 * u :: r₂.tail, by simp⟩

/-- **Completions exist**: from a reached `v`, along an unreached edge `e` to its other end `u`,
back to the reached list avoiding `v`. -/
theorem completeEar_exists (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF)
    (hN : Conn2 Q (· ∈ nodesQ Q)) {R : List ℕ} {ρ v e u : ℕ} (hv : 2 * v ∈ R) (hρ : 2 * ρ ∈ R)
    (hρv : ρ ≠ v) (hve : IsEnd Q v e) (hue : IsEnd Q u e) (huv : u ≠ v)
    (hρN : 2 * ρ ∈ nodesQ Q) :
    ∃ E, completeEar P Q R v e u = some E := by
  have hl : ((nodesQ Q).filter (· ≠ 2 * e + 1)).Nodup := (nodup_nodesQ hQ).filter _
  have hvN' : 2 * v ∈ nodesQ Q := Ears.mem_nodesQ.2 (Or.inl ⟨v, hve.mem hQ, rfl⟩)
  have huN' : 2 * u ∈ nodesQ Q := Ears.mem_nodesQ.2 (Or.inl ⟨u, hue.mem hQ, rfl⟩)
  have hvN : 2 * v ∈ (nodesQ Q).filter (· ≠ 2 * e + 1) := mem_filter_ne.2 ⟨hvN', by omega⟩
  unfold completeEar
  apply routeCore_isSome hP hl
  intro y
  simp only [List.head?_cons, Option.getD_some, List.getLast?_cons_cons,
    List.getLast?_singleton]
  by_cases hy : y = 2 * v
  · subst hy
    obtain ⟨L, hh, hlast, hnd, hc, hL⟩ := (hN.2 (2 * v) (2 * u) (2 * ρ) ⟨huN', by omega⟩
      ⟨hρN, by omega⟩).exists_path ⟨huN', by omega⟩
    have heL : 2 * e + 1 ∉ L := by
      intro hm
      obtain ⟨A, B, rfl⟩ := List.append_of_mem hm
      have hA : A ≠ [] := by rintro rfl; simp at hh; omega
      have hB : B ≠ [] := by
        rintro rfl
        rw [List.getLast?_concat, Option.some.injEq] at hlast
        omega
      obtain ⟨y₁, hy₁, y₂, hy₂, hs₁, hs₂⟩ := chain_nbrs hc hA hB
      obtain ⟨w₁, rfl, hw₁⟩ := sa_edge_eq hs₁
      obtain ⟨w₂, rfl, hw₂⟩ := sa_edge_eq hs₂.symm
      have hv₁ : w₁ ≠ v := fun h ↦ (hL _ (by simp [h ▸ hy₁])).2 rfl
      have hv₂ : w₂ ≠ v := fun h ↦ (hL _ (by simp [h ▸ hy₂])).2 rfl
      have e₁ := (IsEnd.eq_or_eq hue hve huv hw₁).resolve_right hv₁
      have e₂ := (IsEnd.eq_or_eq hue hve huv hw₂).resolve_right hv₂
      rw [List.nodup_append] at hnd
      exact hnd.2.2 _ hy₁ _ (List.mem_cons_of_mem _ hy₂) (by rw [e₁, e₂])
    refine ⟨L, pathFrom_qg (by rintro rfl; simp at hh) hnd hc ?_ ?_ ?_, fun h ↦ (hL _ h).2 rfl⟩
    · intro x hx
      exact mem_filter_ne.2 ⟨(hL x hx).1, fun h ↦ heL (h ▸ hx)⟩
    · intro x hx; rw [hh, Option.mem_some_iff] at hx; simp [← hx]
    · intro x hx; rw [hlast, Option.mem_some_iff] at hx; exact hx ▸ hρ
  · refine ⟨[2 * v], pathFrom_qg (by simp) (by simp) (List.isChain_singleton _)
      (by simpa using hvN) (by simp) (by simpa using hv), by simpa using hy⟩

end Constructions

end Ears

end GraphicTSP
