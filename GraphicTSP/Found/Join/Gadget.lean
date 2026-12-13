module

public import GraphicTSP.Found.Join.Defs
public import GraphicTSP.Found.Matching.Truncation
public import GraphicTSP.Found.Matching.TruncPolyTime
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# The gadget of a `T`-join: perfect matchings are `T`-joins

The second half of the general minimum `T`-join algorithm (Theorem 2.10, Lemma 2.12): for a
well-formed multigraph `H` and a list `T` of vertices, the **gadget** `gadget H T` is a
multigraph whose perfect matchings correspond to the `T`-joins of `H` (edge sets odd exactly at
the vertices of `H` in `T`), with the same weights. It generalizes the truncation `trunc` of
`Found/Matching/TruncDefs.lean`, which is the case of a cubic `H` with `T = V(H)`.

## The gadget

Write `m` for the number of edges of `H`.

* The **ports** `2 i`, `2 i + 1` of the edge `i` are its two ends (`Matching.ports`,
  `Matching.portVertex`, `Matching.portsAt`); the **port edges** `(2 i, 2 i + 1)` come first, at
  the positions of the edges of `H` (`gEdge`).
* The **dummy vertex** `dummy H v = 2 m + v` is present at `v` when the degree of `v` plus
  `[v ∈ T]` is odd (`needsDummy`). The **items** at `v` are its ports and its dummy (`items`); their
  number has the parity of `[v ∈ T]` (`length_items_mod`).
* At every vertex the items are joined by a complete graph (`clique`, the pairs `x < y`).

## Main results

* `gadget_wf`: the gadget of a well-formed multigraph is well formed;
* `parity_restrictG`: a perfect matching `M` of the gadget restricts on the port edges to a
  `T`-join of `H` (`restrictG`): the edges leaving the items at `v` are the port edges of the
  edges at `v`, and a perfect matching meets this cut with the parity of the number of items;
* `isPerfectMatching_extendG`, `restrictG_extendG`: conversely every `T`-join `K` is the
  restriction of a perfect matching `extendG K`: the port edges of `K`, and at every vertex the
  free items (ports of edges outside `K`, and the dummy), an even number, paired consecutively
  (`pairUp`);
* `weight_gadgetCost`: with costs on the port edges and `0` on the clique edges, the weight of an
  edge set of the gadget is the weight of its restriction;
* `gadget_polytime`, `gadgetCost_polytime`: the gadget and its costs are computed in polynomial
  time (vertex numbers in unary, costs in binary).
-/

@[expose] public section

namespace GraphicTSP

namespace TJoin

open Finset Matching

variable (H : MGraph) (T : List ℕ)

/-! ### Definitions -/

/-- The dummy vertex at `v`. -/
def dummy (v : ℕ) : ℕ := 2 * H.edges.length + v

/-- `v` gets a dummy vertex: its number of ports plus `[v ∈ T]` is odd. -/
def needsDummy (v : ℕ) : Bool :=
  ((portsAt H v).length + if T.contains v then 1 else 0) % 2 == 1

/-- The items at `v`: its ports, and its dummy vertex if it has one. -/
def items (v : ℕ) : List ℕ := portsAt H v ++ if needsDummy H T v then [dummy H v] else []

/-- The complete graph on the entries of a list: the pairs `(x, y)` with `x < y`. -/
def clique (l : List ℕ) : List (ℕ × ℕ) :=
  l.flatMap fun x ↦ (l.filter fun y ↦ decide (x < y)).map fun y ↦ (x, y)

/-- The dummy vertices. -/
def dummies : List ℕ := (H.verts.filter (needsDummy H T)).map (dummy H)

/-- The clique edges: the complete graph on the items at each vertex. -/
def cliqueEdges : List (ℕ × ℕ) := H.verts.flatMap fun v ↦ clique (items H T v)

/-- **The gadget** of `H` and `T`: the ports and the dummy vertices, joined by the port edges
(first, at the positions of the edges of `H`) and the clique edges. -/
def gadget : MGraph where
  verts := ports H ++ dummies H T
  edges := portEdges H ++ cliqueEdges H T

/-- Costs on the gadget: `c i` on the port edge of the edge `i`, `0` on the clique edges. -/
def gadgetCost (c : List ℕ) : List ℕ :=
  (List.range (gadget H T).edges.length).map fun j ↦
    if j < H.edges.length then c.getD j 0 else 0

/-- The vertex of `H` owning a vertex of the gadget. -/
def owner (x : ℕ) : ℕ :=
  if x < 2 * H.edges.length then portVertex H x else x - 2 * H.edges.length

/-- Consecutive pairs `(min, max)` of the entries of a list. -/
def pairUp : List ℕ → List (ℕ × ℕ)
  | a :: b :: l => (min a b, max a b) :: pairUp l
  | _ => []

variable {H T}

/-! ### Items -/

theorem contains_ite (v : ℕ) :
    (if T.contains v then 1 else 0) = if v ∈ T then 1 else 0 := by
  by_cases hT : v ∈ T <;> simp [hT]

theorem mem_items {x v : ℕ} : x ∈ items H T v ↔
    (x < 2 * H.edges.length ∧ portVertex H x = v) ∨
      (needsDummy H T v = true ∧ x = dummy H v) := by
  unfold items
  rw [List.mem_append, mem_portsAt]
  split_ifs with h <;> simp [h]

theorem lt_of_mem_items {x v : ℕ} (h : x ∈ items H T v) :
    x < 2 * H.edges.length ∨ x = dummy H v := by
  rcases mem_items.1 h with ⟨hx, -⟩ | ⟨-, hx⟩
  · exact .inl hx
  · exact .inr hx

/-- A port is an item exactly at its vertex. -/
theorem port_mem_items {x v : ℕ} (hx : x < 2 * H.edges.length) :
    x ∈ items H T v ↔ portVertex H x = v := by
  rw [mem_items]
  constructor
  · rintro (⟨-, h⟩ | ⟨-, rfl⟩)
    · exact h
    · simp [dummy] at hx
  · exact fun h ↦ .inl ⟨hx, h⟩

theorem owner_of_mem_items {x v : ℕ} (h : x ∈ items H T v) : owner H x = v := by
  rcases mem_items.1 h with ⟨hx, rfl⟩ | ⟨-, rfl⟩
  · simp [owner, hx]
  · simp [owner, dummy]

theorem items_nodup (v : ℕ) : (items H T v).Nodup := by
  unfold items
  split_ifs
  · rw [List.nodup_append]
    refine ⟨portsAt_nodup v, List.nodup_singleton _, fun a ha b hb ↦ ?_⟩
    rw [List.mem_singleton] at hb
    rw [mem_portsAt] at ha
    subst hb
    simp only [dummy]
    omega
  · simpa using portsAt_nodup (K := H) v

/-- The number of items at `v` has the parity of `[v ∈ T]`. -/
theorem length_items_mod (v : ℕ) :
    (items H T v).length % 2 = if v ∈ T then 1 else 0 := by
  unfold items needsDummy
  rw [contains_ite]
  by_cases hT : v ∈ T <;> by_cases hp : (portsAt H v).length % 2 = 0 <;>
    simp only [hT, ite_true, ite_false] <;> split_ifs with h <;>
    simp only [beq_iff_eq] at h <;> simp <;> omega

/-! ### The vertices and edges of the gadget -/

theorem mem_dummies {x : ℕ} :
    x ∈ dummies H T ↔ ∃ v ∈ H.verts, needsDummy H T v = true ∧ dummy H v = x := by
  simp [dummies, and_assoc]

theorem items_sub {v : ℕ} (hv : v ∈ H.verts) {x : ℕ} (hx : x ∈ items H T v) :
    x ∈ (gadget H T).verts := by
  simp only [gadget, List.mem_append]
  rcases mem_items.1 hx with ⟨hx, -⟩ | ⟨hd, rfl⟩
  · exact .inl (mem_ports.2 hx)
  · exact .inr (mem_dummies.2 ⟨v, hv, hd, rfl⟩)

/-- Every vertex of the gadget is an item at its owner, a vertex of `H`. -/
theorem mem_items_owner (hH : H.WF) {x : ℕ} (hx : x ∈ (gadget H T).verts) :
    owner H x ∈ H.verts ∧ x ∈ items H T (owner H x) := by
  simp only [gadget, List.mem_append] at hx
  rcases hx with hx | hx
  · have hx' := mem_ports.1 hx
    have hown : owner H x = portVertex H x := by simp [owner, hx']
    rw [hown]
    exact ⟨portVertex_mem hH hx', (port_mem_items hx').2 rfl⟩
  · obtain ⟨v, hv, hd, rfl⟩ := mem_dummies.1 hx
    rw [owner_of_mem_items (mem_items.2 (.inr ⟨hd, rfl⟩))]
    exact ⟨hv, mem_items.2 (.inr ⟨hd, rfl⟩)⟩

theorem mem_clique {l : List ℕ} {p : ℕ × ℕ} : p ∈ clique l ↔ p.1 ∈ l ∧ p.2 ∈ l ∧ p.1 < p.2 := by
  simp only [clique, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hxy⟩, rfl⟩
    exact ⟨hx, hy, hxy⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.1, h1, p.2, ⟨h2, h3⟩, rfl⟩

theorem clique_nodup {l : List ℕ} (hl : l.Nodup) : (clique l).Nodup := by
  unfold clique
  rw [List.nodup_flatMap]
  refine ⟨fun x _ ↦ (hl.filter _).map fun a b h ↦ (Prod.mk.inj h).2, hl.imp fun hne ↦ ?_⟩
  intro p hp hp'
  simp only [List.mem_map] at hp hp'
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, h⟩ := hp'
  exact hne (Prod.mk.inj h).1.symm

theorem mem_cliqueEdges {p : ℕ × ℕ} :
    p ∈ cliqueEdges H T ↔ ∃ v ∈ H.verts, p ∈ clique (items H T v) := by
  simp [cliqueEdges]

theorem length_portEdges : (portEdges H).length = H.edges.length := by simp [portEdges]

theorem length_gadget_edges :
    (gadget H T).edges.length = H.edges.length + (cliqueEdges H T).length := by
  simp [gadget, length_portEdges]

/-- The gadget of a well-formed multigraph is well formed. -/
theorem gadget_wf (hH : H.WF) : (gadget H T).WF := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · simp only [gadget]
    rw [List.nodup_append]
    refine ⟨ports_nodup, (hH.nodup.filter _).map fun a b h ↦ by simpa [dummy] using h,
      fun a ha b hb ↦ ?_⟩
    obtain ⟨v, -, -, rfl⟩ := mem_dummies.1 hb
    have := mem_ports.1 ha
    simp only [dummy]
    omega
  · simp only [gadget, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [portEdges, List.mem_map, List.mem_range] at hp
      obtain ⟨i, hi, rfl⟩ := hp
      simp only [gadget, List.mem_append, mem_ports]
      omega
    · obtain ⟨v, hv, hp⟩ := mem_cliqueEdges.1 hp
      obtain ⟨h1, h2, h3⟩ := mem_clique.1 hp
      exact ⟨items_sub hv h1, items_sub hv h2, h3.ne⟩

/-- The port edge of the edge `i` of `H`, as an edge of the gadget (at the same position). -/
def gEdge (i : H.Edge) : (gadget H T).Edge := ⟨i, by rw [length_gadget_edges]; omega⟩

@[simp] theorem gEdge_val (i : H.Edge) : (gEdge (T := T) i : ℕ) = i := rfl

theorem gEdge_injective : Function.Injective (gEdge (H := H) (T := T)) :=
  fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- `gEdge` as an embedding. -/
def gEmb : H.Edge ↪ (gadget H T).Edge := ⟨gEdge, gEdge_injective⟩

theorem ends_gEdge (i : H.Edge) :
    (gadget H T).ends (gEdge i) = (2 * (i : ℕ), 2 * (i : ℕ) + 1) := by
  simp [MGraph.ends, gEdge, gadget, portEdges, List.getElem_append_left]

/-- Every edge of the gadget is a port edge or a clique edge at some vertex. -/
theorem eq_gEdge_or (e : (gadget H T).Edge) :
    (∃ i, e = gEdge i) ∨ ∃ v ∈ H.verts, (gadget H T).ends e ∈ clique (items H T v) := by
  by_cases h : (e : ℕ) < H.edges.length
  · exact .inl ⟨⟨e, h⟩, Fin.ext rfl⟩
  · refine .inr (mem_cliqueEdges.1 ?_)
    have hlt : (e : ℕ) < (portEdges H ++ cliqueEdges H T).length := e.isLt
    have hle : (portEdges H).length ≤ e := by
      rw [length_portEdges]
      omega
    have h1 : (gadget H T).ends e = (portEdges H ++ cliqueEdges H T)[(e : ℕ)]'hlt := rfl
    rw [h1, List.getElem_append_right hle]
    exact List.getElem_mem _

/-- The two ports of an edge are never items at the same vertex. -/
theorem not_both_ports (hH : H.WF) {v i : ℕ} (hi : i < H.edges.length)
    (h1 : 2 * i ∈ items H T v) (h2 : 2 * i + 1 ∈ items H T v) : False := by
  rw [port_mem_items (by omega)] at h1
  rw [port_mem_items (by omega)] at h2
  rw [show 2 * i = 2 * ((⟨i, hi⟩ : H.Edge) : ℕ) from rfl, portVertex_two_mul] at h1
  rw [show 2 * i + 1 = 2 * ((⟨i, hi⟩ : H.Edge) : ℕ) + 1 from rfl,
    portVertex_two_mul_add_one] at h2
  exact hH.fst_ne_snd _ (h1.trans h2.symm)

/-! ### Degrees in the gadget -/

open Classical in
/-- The number of port edges with a property `R` at a vertex `x` of the gadget. -/
theorem countP_portEdges (R : ℕ × ℕ → Prop) (x : ℕ) :
    (portEdges H).countP (fun p ↦ decide (R p ∧ (p.1 = x ∨ p.2 = x))) =
      if x < 2 * H.edges.length ∧ R (2 * (x / 2), 2 * (x / 2) + 1) then 1 else 0 := by
  rw [portEdges, List.countP_map]
  by_cases hx : x < 2 * H.edges.length ∧ R (2 * (x / 2), 2 * (x / 2) + 1)
  · rw [ite_eq_left hx]
    have h1 := List.count_eq_one_of_mem (a := x / 2) List.nodup_range
      (List.mem_range.2 (show x / 2 < H.edges.length by omega))
    refine (List.countP_congr fun i _ ↦ ?_).trans h1
    simp only [Function.comp, decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨-, h⟩
      omega
    · rintro rfl
      exact ⟨hx.2, by omega⟩
  · rw [ite_eq_right hx, List.countP_eq_zero]
    intro i hi
    simp only [Function.comp, decide_eq_true_eq, not_and]
    intro hRi h
    have : i = x / 2 := by omega
    subst this
    exact hx ⟨by simp at hi; omega, hRi⟩

open Classical in
/-- The degree at a vertex `x` of the gadget of an edge set given by a property `R` of the ends:
the port edges at `x`, and the clique edges at the owner of `x`. -/
theorem degIn_gadget (hH : H.WF) (R : ℕ × ℕ → Prop) {x : ℕ} (hx : x ∈ (gadget H T).verts) :
    degIn (gadget H T) (fun e ↦ R ((gadget H T).ends e)) x =
      (if x < 2 * H.edges.length ∧ R (2 * (x / 2), 2 * (x / 2) + 1) then 1 else 0) +
        (clique (items H T (owner H x))).countP
          (fun p ↦ decide (R p ∧ (p.1 = x ∨ p.2 = x))) := by
  have hcount : degIn (gadget H T) (fun e ↦ R ((gadget H T).ends e)) x =
      (gadget H T).edges.countP (fun p ↦ decide (R p ∧ (p.1 = x ∨ p.2 = x))) := by
    unfold degIn
    convert card_filter_ends (G := gadget H T) (fun p ↦ R p ∧ (p.1 = x ∨ p.2 = x)) using 2
    exact Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hcount, ← countP_portEdges R x]
  simp only [gadget, List.countP_append]
  congr 1
  rw [cliqueEdges, List.countP_flatMap,
    list_sum_map_eq_single hH.nodup (mem_items_owner hH hx).1 _ ?_]
  · rfl
  intro w _ hne
  simp only [Function.comp]
  rw [List.countP_eq_zero]
  intro p hp
  obtain ⟨h1, h2, -⟩ := mem_clique.1 hp
  simp only [decide_eq_true_eq, not_and, not_or]
  intro _
  refine ⟨fun h ↦ hne ?_, fun h ↦ hne ?_⟩
  · rw [← h, owner_of_mem_items h1]
  · rw [← h, owner_of_mem_items h2]

/-! ### Perfect matchings give joins -/

/-- The restriction of an edge set of the gadget to the port edges, as an edge set of `H`. -/
def restrictG (M : (gadget H T).Edge → Prop) (i : H.Edge) : Prop := M (gEdge i)

/-- The cut of the items at `v` contains the port edge of `i` exactly when `i` is at `v`. -/
theorem crosses_gEdge (hH : H.WF) (v : ℕ) (i : H.Edge) :
    Crosses (gadget H T) (items H T v) (gEdge i) ↔ H.Incident i v := by
  have hne := hH.fst_ne_snd i
  have hi := i.isLt
  simp only [Crosses, ends_gEdge, MGraph.Incident]
  rw [port_mem_items (by omega), port_mem_items (by omega), portVertex_two_mul,
    portVertex_two_mul_add_one]
  by_cases ha : (H.ends i).1 = v <;> by_cases hb : (H.ends i).2 = v <;> simp_all

/-- No clique edge crosses the set of items at a vertex. -/
theorem not_crosses_clique (v : ℕ) {e : (gadget H T).Edge}
    (he : ∃ w ∈ H.verts, (gadget H T).ends e ∈ clique (items H T w)) :
    ¬ Crosses (gadget H T) (items H T v) e := by
  obtain ⟨w, -, hx⟩ := he
  obtain ⟨h1, h2, -⟩ := mem_clique.1 hx
  have o1 := owner_of_mem_items h1
  have o2 := owner_of_mem_items h2
  have key : ((gadget H T).ends e).1 ∈ items H T v ↔ ((gadget H T).ends e).2 ∈ items H T v := by
    constructor
    · intro ha
      have := owner_of_mem_items ha
      rw [o1] at this
      subst this
      exact h2
    · intro hb
      have := owner_of_mem_items hb
      rw [o2] at this
      subst this
      exact h1
  simp only [Crosses]
  tauto

open Classical in
/-- **A perfect matching of the gadget restricts to a `T`-join**: at every vertex `v`, the port
edges of `M` at `v` are the edges of `M` leaving the items at `v`, an odd number of them exactly
when the number of items is odd, that is when `v ∈ T`. -/
theorem parity_restrictG (hH : H.WF) {M : (gadget H T).Edge → Prop}
    (hM : IsPerfectMatching (gadget H T) M) {v : ℕ} (hv : v ∈ H.verts) :
    degIn H (restrictG M) v % 2 = 1 ↔ v ∈ T := by
  have h := sum_degIn_list (gadget_wf hH).fst_ne_snd M (items H T v)
  rw [Finset.sum_congr rfl fun x hx ↦ hM x (items_sub hv (List.mem_toFinset.1 hx)),
    Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup (items_nodup v)] at h
  have hset : (univ.filter fun e ↦ M e ∧ Crosses (gadget H T) (items H T v) e) =
      (univ.filter fun i ↦ restrictG M i ∧ H.Incident i v).map gEmb := by
    refine Finset.ext fun e ↦ ?_
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, gEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hMe, hc⟩
      rcases eq_gEdge_or e with ⟨i, rfl⟩ | hw
      · exact ⟨i, ⟨hMe, (crosses_gEdge hH v i).1 hc⟩, rfl⟩
      · exact absurd hc (not_crosses_clique v hw)
    · rintro ⟨i, ⟨hMi, hi⟩, rfl⟩
      exact ⟨hMi, (crosses_gEdge hH v i).2 hi⟩
  rw [hset, Finset.card_map] at h
  have hmod := length_items_mod (H := H) (T := T) v
  have hdeg : degIn H (restrictG M) v =
      (univ.filter fun i ↦ restrictG M i ∧ H.Incident i v).card := rfl
  rw [hdeg]
  by_cases hT : v ∈ T <;> simp only [hT, ite_true, ite_false, iff_true, iff_false] at hmod ⊢ <;>
    omega

/-! ### Pairing -/

theorem mem_pairUp : ∀ {l : List ℕ} {p : ℕ × ℕ}, p ∈ pairUp l →
    p.1 ∈ l ∧ p.2 ∈ l ∧ (l.Nodup → p.1 < p.2)
  | [], _, h => by simp [pairUp] at h
  | [_], _, h => by simp [pairUp] at h
  | a :: b :: l, p, h => by
    simp only [pairUp, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨?_, ?_, fun hnd ↦ ?_⟩
      · rcases min_choice a b with h | h <;> simp [h]
      · rcases max_choice a b with h | h <;> simp [h]
      · have hab : a ≠ b := fun h ↦ (List.nodup_cons.1 hnd).1 (by simp [h])
        exact min_lt_max.2 hab
    · obtain ⟨h1, h2, h3⟩ := mem_pairUp h
      exact ⟨by simp [h1], by simp [h2], fun hnd ↦ h3 (List.nodup_cons.1 hnd).2.of_cons⟩

theorem pairUp_nodup : ∀ {l : List ℕ}, l.Nodup → (pairUp l).Nodup
  | [], _ => by simp [pairUp]
  | [_], _ => by simp [pairUp]
  | a :: b :: l, hnd => by
    rw [pairUp, List.nodup_cons]
    refine ⟨fun hmem ↦ ?_, pairUp_nodup (List.nodup_cons.1 hnd).2.of_cons⟩
    obtain ⟨h1, -, -⟩ := mem_pairUp hmem
    have ha : a ∉ l := fun h ↦ (List.nodup_cons.1 hnd).1 (by simp [h])
    have hb : b ∉ l := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    rcases min_choice a b with h | h <;> rw [h] at h1 <;> contradiction

/-- Each entry of a repetition-free list of even length is in exactly one pair. -/
theorem countP_pairUp (x : ℕ) : ∀ {l : List ℕ}, l.Nodup → l.length % 2 = 0 →
    (pairUp l).countP (fun p ↦ decide (p.1 = x ∨ p.2 = x)) = if x ∈ l then 1 else 0
  | [], _, _ => by simp [pairUp]
  | [_], _, h => by simp at h
  | a :: b :: l, hnd, h => by
    have ha : a ∉ l := fun h ↦ (List.nodup_cons.1 hnd).1 (by simp [h])
    have hb : b ∉ l := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    have hab : a ≠ b := fun h ↦ (List.nodup_cons.1 hnd).1 (by simp [h])
    rw [pairUp, List.countP_cons,
      countP_pairUp x (List.nodup_cons.1 hnd).2.of_cons (by simp at h; omega)]
    have hmm : (min a b = x ∨ max a b = x) ↔ (a = x ∨ b = x) := by
      rcases le_total a b with hle | hle
      · simp [min_eq_left hle, max_eq_right hle]
      · simp [min_eq_right hle, max_eq_left hle, or_comm]
    simp only [hmm, List.mem_cons]
    by_cases hxa : a = x
    · subst hxa
      simp [ha]
    · by_cases hxb : b = x
      · subst hxb
        simp [hb, hxa, Ne.symm hxa]
      · simp [hxa, hxb, Ne.symm hxa, Ne.symm hxb]

/-- Counting the pairs of a sublist of a repetition-free list. -/
theorem countP_mem_and {l l' : List (ℕ × ℕ)} (hl : l.Nodup) (hl' : l'.Nodup)
    (hsub : ∀ p ∈ l', p ∈ l) (Q : ℕ × ℕ → Prop) [DecidablePred Q] :
    l.countP (fun p ↦ decide (p ∈ l' ∧ Q p)) = l'.countP fun p ↦ decide (Q p) := by
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (hl.filter _) (hl'.filter _)]
  intro p
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hsub p h1, h1, h2⟩

/-! ### Joins give perfect matchings -/

open Classical in
/-- The **free items** at `v` for the join `K`: the dummy, and the ports of the edges outside
`K`. -/
noncomputable def freeItems (K : H.Edge → Prop) (v : ℕ) : List ℕ :=
  (items H T v).filter fun x ↦ !decide (x < 2 * H.edges.length ∧ liftSet H K (x / 2))

theorem mem_freeItems {K : H.Edge → Prop} {v x : ℕ} :
    x ∈ freeItems (T := T) K v ↔
      x ∈ items H T v ∧ ¬ (x < 2 * H.edges.length ∧ liftSet H K (x / 2)) := by
  classical
  unfold freeItems
  rw [List.mem_filter]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]

theorem freeItems_nodup (K : H.Edge → Prop) (v : ℕ) : (freeItems (T := T) K v).Nodup :=
  (items_nodup v).filter _

open Classical in
/-- The free items and the degree of the join make up the items. -/
theorem length_freeItems_add (hH : H.WF) (K : H.Edge → Prop) (v : ℕ) :
    (freeItems (T := T) K v).length + degIn H K v = (items H T v).length := by
  rw [List.length_eq_length_filter_add (fun x ↦ !decide (x < 2 * H.edges.length ∧
      liftSet H K (x / 2))) (l := items H T v), freeItems]
  congr 1
  simp only [Bool.not_not]
  rw [← List.countP_eq_length_filter, items, List.countP_append, ← countP_portsAt_liftSet hH]
  have h0 : (if needsDummy H T v then [dummy H v] else []).countP
      (fun x ↦ decide (x < 2 * H.edges.length ∧ liftSet H K (x / 2))) = 0 := by
    split_ifs
    · simp [dummy]
    · rfl
  rw [h0, add_zero]
  refine List.countP_congr fun x hx ↦ ?_
  rw [mem_portsAt] at hx
  simp [hx.1]

open Classical in
/-- The pairs of the perfect matching of the gadget given by the join `K`: the port edges of the
edges of `K`, and the consecutive pairs of the free items at every vertex. -/
def matchR (K : H.Edge → Prop) (p : ℕ × ℕ) : Prop :=
  (p.2 = p.1 + 1 ∧ p.1 % 2 = 0 ∧ liftSet H K (p.1 / 2)) ∨
    ∃ v ∈ H.verts, p ∈ pairUp (freeItems (T := T) K v)

/-- **The perfect matching of the gadget given by a join** `K`. -/
def extendG (K : H.Edge → Prop) : (gadget H T).Edge → Prop :=
  fun e ↦ matchR (T := T) K ((gadget H T).ends e)

theorem matchR_port (hH : H.WF) (K : H.Edge → Prop) {i : ℕ} (hi : i < H.edges.length) :
    matchR (T := T) K (2 * i, 2 * i + 1) ↔ liftSet H K i := by
  unfold matchR
  constructor
  · rintro (⟨-, -, h⟩ | ⟨v, -, hp⟩)
    · simpa using h
    · obtain ⟨h1, h2, -⟩ := mem_pairUp hp
      exact (not_both_ports hH hi (mem_freeItems.1 h1).1 (mem_freeItems.1 h2).1).elim
  · intro h
    exact .inl ⟨rfl, by omega, by simpa using h⟩

theorem matchR_clique (hH : H.WF) (K : H.Edge → Prop) {w : ℕ} (hw : w ∈ H.verts) {p : ℕ × ℕ}
    (hp : p ∈ clique (items H T w)) :
    matchR (T := T) K p ↔ p ∈ pairUp (freeItems (T := T) K w) := by
  obtain ⟨h1, h2, -⟩ := mem_clique.1 hp
  unfold matchR
  constructor
  · rintro (⟨h, h', hK⟩ | ⟨v, -, hv⟩)
    · obtain ⟨hlt, -⟩ := hK
      obtain ⟨a, b⟩ := p
      simp only at h h' hlt h1 h2
      subst h
      have ha : a = 2 * (a / 2) := by omega
      rw [ha] at h1 h2
      exact (not_both_ports hH hlt h1 h2).elim
    · obtain ⟨g1, -, -⟩ := mem_pairUp hv
      have := owner_of_mem_items (mem_freeItems.1 g1).1
      rw [owner_of_mem_items h1] at this
      rwa [this]
  · exact fun h ↦ .inr ⟨w, hw, h⟩

theorem pairUp_sub_clique (K : H.Edge → Prop) (w : ℕ) {p : ℕ × ℕ}
    (hp : p ∈ pairUp (freeItems (T := T) K w)) : p ∈ clique (items H T w) := by
  obtain ⟨h1, h2, h3⟩ := mem_pairUp hp
  exact mem_clique.2 ⟨(mem_freeItems.1 h1).1, (mem_freeItems.1 h2).1,
    h3 (freeItems_nodup K w)⟩

open Classical in
/-- **A `T`-join gives a perfect matching of the gadget.** -/
theorem isPerfectMatching_extendG (hH : H.WF) {K : H.Edge → Prop}
    (hK : ∀ v ∈ H.verts, (degIn H K v % 2 = 1 ↔ v ∈ T)) :
    IsPerfectMatching (gadget H T) (extendG K) := by
  intro x hx
  obtain ⟨hw, hxw⟩ := mem_items_owner hH hx
  set w := owner H x with hwdef
  unfold extendG
  rw [degIn_gadget hH _ hx]
  -- the clique edges
  have heven : (freeItems (T := T) K w).length % 2 = 0 := by
    have h1 := length_freeItems_add (T := T) hH K w
    have h2 := length_items_mod (H := H) (T := T) w
    have h3 := hK w hw
    by_cases hT : w ∈ T <;> simp only [hT, ite_true, ite_false, iff_true, iff_false] at h2 h3 <;>
      omega
  have hcl : (clique (items H T w)).countP
      (fun p ↦ decide (matchR (T := T) K p ∧ (p.1 = x ∨ p.2 = x))) =
        if x ∈ freeItems (T := T) K w then 1 else 0 := by
    rw [List.countP_congr (q := fun p ↦ decide (p ∈ pairUp (freeItems (T := T) K w) ∧
      (p.1 = x ∨ p.2 = x))) fun p hp ↦ by simp only [decide_eq_true_eq, matchR_clique hH K hw hp]]
    rw [countP_mem_and (clique_nodup (items_nodup w)) (pairUp_nodup (freeItems_nodup K w))
      (fun p hp ↦ pairUp_sub_clique K w hp),
      countP_pairUp x (freeItems_nodup K w) heven]
  rw [hcl]
  -- the port edge
  have hport : (x < 2 * H.edges.length ∧ matchR (T := T) K (2 * (x / 2), 2 * (x / 2) + 1)) ↔
      (x < 2 * H.edges.length ∧ liftSet H K (x / 2)) := by
    constructor
    · rintro ⟨hlt, h⟩
      exact ⟨hlt, (matchR_port hH K (by omega)).1 h⟩
    · rintro ⟨hlt, h⟩
      exact ⟨hlt, (matchR_port hH K (by omega)).2 h⟩
  rw [if_congr hport rfl rfl]
  have hfree : x ∈ freeItems (T := T) K w ↔ ¬ (x < 2 * H.edges.length ∧ liftSet H K (x / 2)) := by
    rw [mem_freeItems]
    exact and_iff_right hxw
  by_cases hP : x < 2 * H.edges.length ∧ liftSet H K (x / 2)
  · rw [ite_eq_left hP, ite_eq_right (by rw [hfree]; exact not_not.2 hP)]
  · rw [ite_eq_right hP, ite_eq_left (hfree.2 hP)]

/-- The perfect matching of a join restricts to the join. -/
theorem restrictG_extendG (hH : H.WF) (K : H.Edge → Prop) :
    restrictG (extendG (T := T) K) = K := by
  funext i
  apply propext
  unfold restrictG extendG
  rw [ends_gEdge, matchR_port hH K i.isLt, liftSet_coe]

/-- A `T`-join of `H` gives a perfect matching of the gadget. -/
theorem exists_isPerfectMatching (hH : H.WF) {K : H.Edge → Prop}
    (hK : ∀ v ∈ H.verts, (degIn H K v % 2 = 1 ↔ v ∈ T)) :
    ∃ M, IsPerfectMatching (gadget H T) M :=
  ⟨_, isPerfectMatching_extendG hH hK⟩

/-! ### Weights -/

theorem length_gadgetCost (c : List ℕ) :
    (gadgetCost H T c).length = (gadget H T).edges.length := by
  simp [gadgetCost]

theorem getD_gadgetCost (c : List ℕ) {j : ℕ} (hj : j < (gadget H T).edges.length) :
    (gadgetCost H T c).getD j 0 = if j < H.edges.length then c.getD j 0 else 0 := by
  rw [gadgetCost, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getElem_range]

open Classical in
/-- With costs vanishing on the clique edges, the weight of an edge set of the gadget is the
weight of its restriction to the port edges. -/
theorem weight_gadgetCost (c : List ℕ) (M : (gadget H T).Edge → Prop) :
    (gadget H T).weight (gadgetCost H T c) M = ∑ i ∈ univ.filter (restrictG M), c.getD i 0 := by
  unfold MGraph.weight
  have hsub : (univ.filter (restrictG M)).map gEmb ⊆ univ.filter M := by
    intro e he
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, gEmb,
      Function.Embedding.coeFn_mk] at he ⊢
    obtain ⟨i, hi, rfl⟩ := he
    exact hi
  rw [← Finset.sum_subset hsub ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [gEmb, Function.Embedding.coeFn_mk, gEdge_val]
    have hi : (i : ℕ) < (gadget H T).edges.length := (gEdge (T := T) i).isLt
    rw [getD_gadgetCost c hi]
    simp [i.isLt]
  · intro e he hne
    rw [getD_gadgetCost c e.isLt, ite_eq_right_iff]
    intro hlt
    refine absurd ?_ hne
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, gEmb,
      Function.Embedding.coeFn_mk]
    exact ⟨⟨e, hlt⟩, (Finset.mem_filter.1 he).2, Fin.ext rfl⟩

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- A multigraph with a list of vertices. -/
abbrev encGT : MGraph × List ℕ ↪ List Bool := encPair encMGraph (encList encUnary)

theorem needsDummy_polytime : ComputableInPolyTime
    (fun p : (MGraph × List ℕ) × ℕ ↦ needsDummy p.1.1 p.1.2 p.2) (encPair encGT encUnary)
    encBool := by
  unfold needsDummy
  polytime

/-- Composable form of `needsDummy`. -/
@[fun_prop]
theorem needsDummy' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ needsDummy (f a) (g a) (h a)) input encBool :=
  needsDummy_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem clique_polytime :
    ComputableInPolyTime clique (encList encUnary) (encList (encPair encUnary encUnary)) := by
  unfold clique
  polytime

/-- Composable form of `clique`. -/
@[fun_prop]
theorem clique' {f : α → List ℕ} (hf : ComputableInPolyTime f input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ clique (f a)) input (encList (encPair encUnary encUnary)) :=
  clique_polytime.comp hf

theorem items_polytime : ComputableInPolyTime
    (fun p : (MGraph × List ℕ) × ℕ ↦ items p.1.1 p.1.2 p.2) (encPair encGT encUnary)
    (encList encUnary) := by
  unfold items dummy
  polytime

/-- Composable form of `items`. -/
@[fun_prop]
theorem items' {f : α → MGraph} {g : α → List ℕ} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ items (f a) (g a) (h a)) input (encList encUnary) :=
  items_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-- **The gadget** is computed in polynomial time. -/
theorem gadget_polytime :
    ComputableInPolyTime (fun p : MGraph × List ℕ ↦ gadget p.1 p.2) encGT encMGraph := by
  unfold gadget dummies cliqueEdges dummy
  have h1 := portEdges_polytime
  polytime

/-- The costs of the gadget are computed in polynomial time (in binary). -/
theorem gadgetCost_polytime : ComputableInPolyTime
    (fun p : (MGraph × List ℕ) × List ℕ ↦ gadgetCost p.1.1 p.1.2 p.2)
    (encPair encGT (encList encNat)) (encList encNat) := by
  unfold gadgetCost
  have h := gadget_polytime
  polytime

end PolyTime

end TJoin

end GraphicTSP
