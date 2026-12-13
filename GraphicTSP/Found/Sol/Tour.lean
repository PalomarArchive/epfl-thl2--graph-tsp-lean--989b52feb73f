module

public import GraphicTSP.Found.Sol.Price
public import GraphicTSP.Found.Graph.Read
public import GraphicTSP.Found.Graph.Euler

/-!
# Tours: the doubled tree, bounds on `tsp`, checking tours

* **Tours** (`MGraph.IsTour`): partial, with no odd vertex, at price their size
  (`IsTour.isPartial`, `IsTour.oddCount_eq_zero`, `IsTour.oddSet_eq_nil`, `IsTour.price_eq_size`,
  `isTour_iff_isPartial_oddCount`).
* **The doubled tree** `G.doubledTree` (`connectAtPrice` of the empty multiset): every edge of a
  spanning tree twice. On a connected well-formed graph it is a tour (`isTour_doubledTree`) of size
  `2 (n − 1)` (`size_doubledTree`) with multiplicities at most two (`doubledTree_le_two`).
* **Bounds on `tsp`**: `tsp_le_two_mul` (`tsp ≤ 2 (n − 1)`); every tour on at least two vertices
  has at least `n` edges (`card_le_size_of_isTour`, each vertex has degree at least two), so
  `card_le_tsp` (`n ≤ tsp`) and `IsSimpleConn.card_le_tsp`; a partial solution has at least
  `n − 1` edges (`card_le_size_add_one_of_isPartial`).
* **Checking** (for well-formed graphs): `isPartialB (G, l)` decides whether the support of `l`
  connects all vertices (component labels of `Found/Graph/EvenCover.lean`, `isPartialB_iff`);
  `isTourB` adds the parity of every degree, computed from the lists (`degOf_mult_eq_sum`,
  `isTourB_iff`); `isConnectedB` decides connectivity (`isConnectedB_iff`).
* **The boundary**: `isSimpleConn_ofSimpleGraph`, a connected simple graph on `Fin n` with
  `2 ≤ n` is, as a multigraph, simple and connected with at least two vertices.
* **The box guarantee** (`BoxGuarantee`): monotone in `η` and in `α` (`BoxGuarantee.mono`,
  `BoxGuarantee.mono_alpha`).
* **The weak repair form**: for `tsp ≥ n` and `q ≥ 0`, the bound `p + (tsp − n) + 35 q n + r` of
  Theorem 9.2 is at most `p + 2 (tsp − n) + 50 q n + r` (`repair_le_weak`,
  `le_weak_repair`, and `IsSimpleConn.le_weak_repair` on simple connected graphs).
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-! ### Tours -/

section Tours

variable {m : G.Edge → ℕ}

theorem IsTour.isPartial (h : G.IsTour m) : G.IsPartial m := h.2

theorem IsTour.oddSet_eq_nil (h : G.IsTour m) : G.oddSet m = [] := oddSet_eq_nil_iff.2 h.1

theorem IsTour.oddCount_eq_zero (h : G.IsTour m) : G.oddCount m = 0 :=
  oddCount_eq_zero_iff.2 h.1

theorem IsTour.price_eq_size (h : G.IsTour m) : G.price m = G.size m :=
  h.isPartial.price_eq_size

/-- A tour is a partial solution without odd vertices. -/
theorem isTour_iff_isPartial_oddCount : G.IsTour m ↔ G.IsPartial m ∧ G.oddCount m = 0 := by
  rw [oddCount_eq_zero_iff, IsTour, IsPartial, and_comm]

/-- In a well-formed graph with at least two vertices, every vertex has another one. -/
theorem exists_ne_of_two_le_card (hG : G.WF) (h2 : 2 ≤ G.card) (v : ℕ) :
    ∃ w ∈ G.verts, w ≠ v := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hrep : G.verts = List.replicate G.card v := List.eq_replicate_iff.2 ⟨rfl, hno⟩
  have hnd := hG.nodup
  rw [hrep, List.nodup_replicate] at hnd
  omega

/-- A partial solution on at least two vertices has degree at least one at every vertex. -/
theorem IsPartial.one_le_degOf (hG : G.WF) (h2 : 2 ≤ G.card) (hm : G.IsPartial m) {v : ℕ}
    (hv : v ∈ G.verts) : 1 ≤ G.degOf m v := by
  obtain ⟨w, hw, hwv⟩ := exists_ne_of_two_le_card hG h2 v
  obtain ⟨e, he, hinc⟩ := (hm v hv w hw).exists_incident_of_ne (Ne.symm hwv)
  exact he.trans_le (le_degOf m hinc)

/-- **A tour on at least two vertices has at least `n` edges**: every vertex has positive even
degree. -/
theorem card_le_size_of_isTour (hG : G.WF) (h2 : 2 ≤ G.card) (hm : G.IsTour m) :
    G.card ≤ G.size m := by
  have hdeg : ∀ v ∈ G.verts.toFinset, 2 ≤ G.degOf m v := fun v hv ↦ by
    rw [List.mem_toFinset] at hv
    have h1 := hm.isPartial.one_le_degOf hG h2 hv
    obtain ⟨k, hk⟩ := hm.1 v hv
    omega
  have hsum := Finset.sum_le_sum hdeg
  rw [sum_degOf hG, Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hG.nodup] at hsum
  unfold card
  omega

/-- A partial solution has at least `n − 1` edges. -/
theorem card_le_size_add_one_of_isPartial (hG : G.WF) (hm : G.IsPartial m) :
    G.card ≤ G.size m + 1 := by
  have h := card_le_numComponents_add_size hG.nodup m
  have := isPartial_iff_numComponents_le_one.1 hm
  omega

/-- **`n ≤ tsp`** on a connected well-formed graph with at least two vertices. -/
theorem card_le_tsp (hG : G.WF) (hc : G.IsConnected) (h2 : 2 ≤ G.card) : G.card ≤ G.tsp := by
  obtain ⟨m, hm, hs⟩ := exists_isTour_size_eq ⟨_, isTour_two hc⟩
  rw [← hs]
  exact card_le_size_of_isTour hG h2 hm

/-- **`n ≤ tsp`** on a simple connected graph. -/
theorem IsSimpleConn.card_le_tsp (h : G.IsSimpleConn) : G.card ≤ G.tsp :=
  MGraph.card_le_tsp h.wf h.isConnected h.two_le_card

end Tours

/-! ### The doubled tree -/

variable (G) in
/-- **The doubled tree**: every edge of a spanning tree of `G` (of the quotient by the empty edge
set) twice, as multiplicities aligned with `G.edges`. -/
def doubledTree : List ℕ := connectAtPrice (G, [])

@[simp] theorem mult_nil : G.mult [] = 0 := by
  funext e
  simp [mult]

@[simp] theorem length_doubledTree : G.doubledTree.length = G.edges.length :=
  length_connectAtPrice []

/-- The doubled tree is a tour of a connected well-formed graph. -/
theorem isTour_doubledTree (hG : G.WF) (hc : G.IsConnected) : G.IsTour (G.mult G.doubledTree) :=
  isTour_connectAtPrice hG hc fun v _ ↦ by simp

/-- The doubled tree has `2 (n − 1)` edges. -/
theorem size_doubledTree (hG : G.WF) (hc : G.IsConnected) :
    G.size (G.mult G.doubledTree) = 2 * (G.card - 1) := by
  rw [doubledTree, size_connectAtPrice hG hc, mult_nil, price_zero hG.nodup]

/-- The doubled tree uses every edge at most twice. -/
theorem doubledTree_le_two (hG : G.WF) (e : G.Edge) : G.mult G.doubledTree e ≤ 2 :=
  connectAtPrice_le_two hG (fun e ↦ by simp) e

/-- **`tsp ≤ 2 (n − 1)`** on a connected well-formed graph. -/
theorem tsp_le_two_mul (hG : G.WF) (hc : G.IsConnected) : G.tsp ≤ 2 * (G.card - 1) := by
  rw [← size_doubledTree hG hc]
  exact tsp_le (isTour_doubledTree hG hc)

/-! ### Checking partial solutions and tours -/

/-- Whether the support of `l` (aligned with `G.edges`) connects all vertices: all vertices carry
the label of the first one in the component labeling of the support. -/
def isPartialB (p : MGraph × List ℕ) : Bool :=
  p.1.verts.all fun v ↦ label v (p.1.coverLabels (p.1.supportBits p.2)) ==
    label (p.1.verts.headD 0) (p.1.coverLabels (p.1.supportBits p.2))

/-- Whether `l` (aligned with `G.edges`) is a tour: partial, with even degrees computed from the
lists. -/
def isTourB (p : MGraph × List ℕ) : Bool :=
  isPartialB p && p.1.verts.all fun v ↦ ((p.1.edgesAtN v).map fun i ↦ p.2.getD i 0).sum % 2 == 0

/-- Whether `G` is connected. -/
def isConnectedB (G : MGraph) : Bool := isPartialB (G, G.edges.map fun _ ↦ 1)

/-- The degree of a solution, computed from the lists. -/
theorem degOf_mult_eq_sum (l : List ℕ) (v : ℕ) :
    G.degOf (G.mult l) v = ((G.edgesAtN v).map fun i ↦ l.getD i 0).sum := by
  unfold degOf
  rw [← Finset.sum_filter, ← List.sum_toFinset _ (G.nodup_edgesAtN v)]
  have hset : (G.edgesAtN v).toFinset =
      (Finset.univ.filter fun e : G.Edge ↦ G.Incident e v).map Fin.valEmbedding := by
    ext n
    simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · intro h
      exact ⟨⟨n, lt_of_mem_edgesAtN h⟩, val_mem_edgesAtN_iff.1 h, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact val_mem_edgesAtN_iff.2 he
  rw [hset, Finset.sum_map]
  rfl

/-- **`isPartialB` decides partial solutions** on well-formed graphs. -/
theorem isPartialB_iff (hG : G.WF) (l : List ℕ) :
    isPartialB (G, l) = true ↔ G.IsPartial (G.mult l) := by
  have key : ∀ u ∈ G.verts, ∀ v ∈ G.verts,
      label u (G.coverLabels (G.supportBits l)) = label v (G.coverLabels (G.supportBits l)) ↔
        G.Linked (fun e ↦ 0 < G.mult l e) u v := fun u hu v hv ↦ by
    rw [label_coverLabels_eq_iff hG hu hv]
    exact linked_congr fun e ↦ by rw [bits_supportBits, decide_eq_true_eq]
  simp only [isPartialB, List.all_eq_true, beq_iff_eq]
  by_cases hne : G.verts = []
  · simp only [IsPartial, ConnectedBy, hne, List.not_mem_nil, false_imp_iff, imp_true_iff]
  · obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil hne
    have hr : r ∈ G.verts := hrs ▸ List.mem_cons_self
    have hhead : G.verts.headD 0 = r := by rw [hrs]; rfl
    rw [hhead]
    constructor
    · intro h u hu v hv
      exact ((key u hu r hr).1 (h u hu)).trans ((key v hv r hr).1 (h v hv)).symm
    · intro h v hv
      exact (key v hv r hr).2 (h v hv r hr)

/-- **`isTourB` decides tours** on well-formed graphs. -/
theorem isTourB_iff (hG : G.WF) (l : List ℕ) : isTourB (G, l) = true ↔ G.IsTour (G.mult l) := by
  rw [isTourB, Bool.and_eq_true, isPartialB_iff hG, IsTour, and_comm]
  refine and_congr ?_ Iff.rfl
  simp only [List.all_eq_true, beq_iff_eq, ← degOf_mult_eq_sum, Nat.even_iff]

/-- **`isConnectedB` decides connectivity** of well-formed graphs. -/
theorem isConnectedB_iff (hG : G.WF) : isConnectedB G = true ↔ G.IsConnected := by
  rw [isConnectedB, isPartialB_iff hG]
  have h : ∀ e : G.Edge, 0 < G.mult (G.edges.map fun _ ↦ 1) e := fun e ↦ by
    simp [mult, List.getD_eq_getElem?_getD]
  exact ⟨fun hp ↦ ConnectedBy.mono (fun _ _ ↦ trivial) hp,
    fun hc ↦ ConnectedBy.mono (fun e _ ↦ h e) hc⟩

end MGraph

/-! ### The boundary -/

section Boundary

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The edges of `ofSimpleGraph G` are distinct. -/
theorem nodup_edges_ofSimpleGraph : (ofSimpleGraph G).edges.Nodup := by
  classical
  unfold ofSimpleGraph
  refine List.nodup_flatMap.2 ⟨fun i _ ↦ ?_, (List.nodup_finRange n).pairwise_of_forall_ne
    fun a _ b _ hab ↦ ?_⟩
  · refine ((List.nodup_finRange n).filter _).map fun j j' h ↦ ?_
    simp only [Prod.mk.injEq, true_and] at h
    exact Fin.ext h
  · simp only [Function.onFun]
    intro p hp hp'
    simp only [List.mem_map, List.mem_filter] at hp hp'
    obtain ⟨_, _, rfl⟩ := hp
    obtain ⟨_, _, h⟩ := hp'
    simp only [Prod.mk.injEq] at h
    exact hab (Fin.ext h.1.symm)

/-- **A connected simple graph** on `Fin n` with `2 ≤ n` is, as a multigraph, simple and
connected with at least two vertices. -/
theorem isSimpleConn_ofSimpleGraph (hn : 2 ≤ n) (hc : G.Connected) :
    (ofSimpleGraph G).IsSimpleConn := by
  refine ⟨⟨wf_ofSimpleGraph G, nodup_edges_ofSimpleGraph.map_on fun x hx y hy hxy ↦ ?_⟩,
    fun u hu v hv ↦ ?_, by rwa [card_ofSimpleGraph]⟩
  · obtain ⟨i, j, hij, -, rfl⟩ := (mem_edges_ofSimpleGraph G).1 hx
    obtain ⟨i', j', hij', -, rfl⟩ := (mem_edges_ofSimpleGraph G).1 hy
    rcases Sym2.eq_iff.1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · have h1' : i = j' := Fin.ext h1
      have h2' : j = i' := Fin.ext h2
      subst h1' h2'
      exact absurd (hij.trans hij') (lt_irrefl _)
  · rw [verts_ofSimpleGraph, List.mem_range] at hu hv
    have key : ∀ a b : Fin n, Relation.ReflTransGen G.Adj a b →
        (ofSimpleGraph G).Linked (fun _ ↦ True) a b := by
      intro a b hab
      induction hab with
      | refl => exact MGraph.Linked.refl _ _
      | tail _ hbc ih =>
        obtain ⟨e, he⟩ := (adj_ofSimpleGraph G).2 hbc
        exact ih.trans (he.linked trivial)
    exact key ⟨u, hu⟩ ⟨v, hv⟩
      ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩))

end Boundary

/-! ### The box guarantee -/

section Box

variable {α α' η η' : ℚ} {G : MGraph} {m : G.Edge → ℕ}

/-- **The box guarantee is monotone in `η`.** -/
theorem BoxGuarantee.mono (h : BoxGuarantee α η G m) (hη : η ≤ η') : BoxGuarantee α η' G m := by
  have hc : (0 : ℚ) ≤ G.card := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hη hc
  exact ⟨h.1.trans this, h.2.trans (by linarith)⟩

/-- The box guarantee is monotone in `α`. -/
theorem BoxGuarantee.mono_alpha (h : BoxGuarantee α η G m) (hα : α ≤ α') :
    BoxGuarantee α' η G m := by
  have ht : (0 : ℚ) ≤ G.tsp := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hα ht
  exact ⟨h.1, h.2.trans (by linarith)⟩

end Box

/-! ### The weak repair form -/

/-- **The weak repair form**: for `tsp ≥ n` and `q ≥ 0`, the bound `p + (tsp − n) + 35 q n + r` of
Theorem 9.2 is at most the weak bound `p + 2 (tsp − n) + 50 q n + r`. -/
theorem repair_le_weak {G : MGraph} {p q r : ℚ} (hq : 0 ≤ q) (htsp : G.card ≤ G.tsp) :
    p + ((G.tsp : ℚ) - G.card) + 35 * q * G.card + r ≤
      p + 2 * ((G.tsp : ℚ) - G.card) + 50 * q * G.card + r := by
  have h1 : (G.card : ℚ) ≤ G.tsp := by exact_mod_cast htsp
  have h2 : (0 : ℚ) ≤ q * G.card := mul_nonneg hq (Nat.cast_nonneg _)
  linarith

/-- A quantity within the sharp repair bound is within the weak one. -/
theorem le_weak_repair {G : MGraph} {x p q r : ℚ} (hq : 0 ≤ q) (htsp : G.card ≤ G.tsp)
    (h : x ≤ p + ((G.tsp : ℚ) - G.card) + 35 * q * G.card + r) :
    x ≤ p + 2 * ((G.tsp : ℚ) - G.card) + 50 * q * G.card + r :=
  h.trans (repair_le_weak hq htsp)

/-- The weak repair form on a simple connected graph. -/
theorem MGraph.IsSimpleConn.le_weak_repair {G : MGraph} (hG : G.IsSimpleConn) {x p q r : ℚ}
    (hq : 0 ≤ q) (h : x ≤ p + ((G.tsp : ℚ) - G.card) + 35 * q * G.card + r) :
    x ≤ p + 2 * ((G.tsp : ℚ) - G.card) + 50 * q * G.card + r :=
  GraphicTSP.le_weak_repair hq hG.card_le_tsp h

end GraphicTSP
