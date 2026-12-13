module

public import GraphicTSP.Found.Spec
public import GraphicTSP.Found.Matching.Truncation

/-!
# The cubic inflation of a multigraph

Inflation (Lemma 2.16), a step in the proof of the 2/3 theorem (Theorem 2.13): a well-formed
multigraph `G` without bridges becomes a well-formed **cubic** multigraph without bridges,
`inflate G`, whose even edge sets restrict to even edge sets of `G`.

* The vertices of `inflate G` are the ports of `G` (`Matching.ports`): `2 i` and `2 i + 1` are the
  first and the second end of the edge `i`.
* Its edges are first the **original edges** `(2 i, 2 i + 1)`, one for each edge `i` of `G` and at
  the same position (`origEdge`), then the **cycle edges** (`cycleEdges`): for each vertex `v` of
  `G`, the cycle through the ports at `v` in increasing order (`cyc`; two ports give two parallel
  edges, and an isolated vertex gives nothing).

Main facts, for a well-formed `G` without bridges (so without vertices of degree one,
`deg_ne_one`):

* `inflate G` is well formed and cubic (`inflate_wf`, `inflate_isCubic`);
* it has no bridges (`noBridge_inflate`): an original edge lies on the image of a cycle of `G`,
  and a cycle edge on the cycle through the ports of its vertex;
* an edge set of `inflate G` with even degree at every port restricts, on the original edges, to an
  edge set of `G` with even degree at every vertex (`even_restrict`): the degree at `v` of the
  restriction is the number of original edges leaving the ports at `v`, which has the parity of the
  sum of the degrees at these ports;
* a sum over the edges of `inflate G` that vanishes on the cycle edges is a sum over the edges of
  `G` (`sum_inflate`).
-/

@[expose] public section

namespace GraphicTSP.TwoThirds

open Finset Matching

/-! ### Cycles through a list -/

/-- The cycle through the entries of a list, in order: the pairs of consecutive entries and the
pair of the last and the first entry. Two entries give two parallel pairs; one entry a loop. -/
def cyc (l : List ℕ) : List (ℕ × ℕ) := l.zip (l.rotate 1)

theorem length_cyc (l : List ℕ) : (cyc l).length = l.length := by
  simp [cyc]

/-- The pairs of the cycle through `l`, by position. -/
theorem mem_cyc {l : List ℕ} {x : ℕ × ℕ} :
    x ∈ cyc l ↔ ∃ k < l.length, x = (l.getD k 0, l.getD ((k + 1) % l.length) 0) := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : k < l.length := by rwa [length_cyc] at hk
    have hd : (k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    refine ⟨k, hk', ?_⟩
    simp [cyc, List.getElem_zip, List.getElem_rotate, List.getElem?_eq_getElem hk',
      List.getElem?_eq_getElem hd]
  · rintro ⟨k, hk, rfl⟩
    have hd : (k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
    refine ⟨k, by rwa [length_cyc], ?_⟩
    simp [cyc, List.getElem_zip, List.getElem_rotate, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hd]

/-- Both entries of a pair of the cycle through `l` are entries of `l`. -/
theorem mem_of_mem_cyc {l : List ℕ} {x : ℕ × ℕ} (hx : x ∈ cyc l) : x.1 ∈ l ∧ x.2 ∈ l := by
  have h := List.of_mem_zip (a := x.1) (b := x.2) (by simpa [cyc] using hx)
  exact ⟨h.1, (List.mem_rotate).1 h.2⟩

/-- Entries of a repetition-free list at two positions are equal only at equal positions. -/
theorem getD_inj {l : List ℕ} (hl : l.Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (h : l.getD i 0 = l.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (hl.getElem_inj_iff).1 h

/-- The cycle through a repetition-free list of length other than one has no loops. -/
theorem ne_of_mem_cyc {l : List ℕ} (hl : l.Nodup) (h1 : l.length ≠ 1) {x : ℕ × ℕ}
    (hx : x ∈ cyc l) : x.1 ≠ x.2 := by
  obtain ⟨k, hk, rfl⟩ := mem_cyc.1 hx
  intro h
  have hd : (k + 1) % l.length < l.length := Nat.mod_lt _ (by omega)
  have := getD_inj hl hk hd h
  rcases Nat.lt_or_ge (k + 1) l.length with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at this
    omega
  · have hk1 : k + 1 = l.length := by omega
    rw [hk1, Nat.mod_self] at this
    omega

/-- Counting the pairs at `p`, when no pair has both entries `p`. -/
theorem countP_or_eq_add (L : List (ℕ × ℕ)) {p : ℕ} (h : ∀ x ∈ L, ¬ (x.1 = p ∧ x.2 = p)) :
    L.countP (fun x ↦ decide (x.1 = p ∨ x.2 = p)) =
      (L.map Prod.fst).count p + (L.map Prod.snd).count p := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha := h a (by simp)
    have ih' := ih fun x hx ↦ h x (by simp [hx])
    simp only [List.countP_cons, List.map_cons, List.count_cons, ih']
    by_cases h1 : a.1 = p <;> by_cases h2 : a.2 = p <;> simp_all <;> omega

/-- In the cycle through a repetition-free list of length other than one, every entry lies on
exactly two pairs. -/
theorem countP_cyc {l : List ℕ} (hl : l.Nodup) (h1 : l.length ≠ 1) {p : ℕ} (hp : p ∈ l) :
    (cyc l).countP (fun x ↦ decide (x.1 = p ∨ x.2 = p)) = 2 := by
  rw [countP_or_eq_add _ fun x hx h ↦ ne_of_mem_cyc hl h1 hx (h.1.trans h.2.symm), cyc,
    List.map_fst_zip (by simp), List.map_snd_zip (by simp), (List.rotate_perm l 1).count_eq,
    List.count_eq_one_of_mem hl hp]

/-- A number that is not an entry of `l` lies on no pair of the cycle through `l`. -/
theorem countP_cyc_of_not_mem {l : List ℕ} {p : ℕ} (hp : p ∉ l) :
    (cyc l).countP (fun x ↦ decide (x.1 = p ∨ x.2 = p)) = 0 := by
  rw [List.countP_eq_zero]
  intro x hx
  have := mem_of_mem_cyc hx
  simp only [decide_eq_true_eq, not_or]
  exact ⟨fun h ↦ hp (h ▸ this.1), fun h ↦ hp (h ▸ this.2)⟩

/-- **A cycle minus one pair is connected**: if an equivalence relates the two entries of every
pair of the cycle through `l` except possibly the pair at position `j`, it relates all entries of
`l`. -/
theorem rel_of_cyc {R : ℕ → ℕ → Prop} (hR : Equivalence R) {l : List ℕ} (j : ℕ)
    (h : ∀ k < l.length, k ≠ j → R (l.getD k 0) (l.getD ((k + 1) % l.length) 0)) :
    ∀ a ∈ l, ∀ b ∈ l, R a b := by
  set d := l.length with hd
  -- forward from the first entry, up to position `j`
  have fwd : ∀ k, k < d → k ≤ j → R (l.getD 0 0) (l.getD k 0) := by
    intro k
    induction k with
    | zero => exact fun _ _ ↦ hR.refl _
    | succ k ih =>
      intro hk hkj
      have := h k (by omega) (by omega)
      rw [Nat.mod_eq_of_lt hk] at this
      exact hR.trans (ih (by omega) (by omega)) this
  -- backward from the last entry, down to position `j + 1`
  have bwd : ∀ m k, k + m + 1 = d → j < k → R (l.getD k 0) (l.getD 0 0) := by
    intro m
    induction m with
    | zero =>
      intro k hk hjk
      have := h k (by omega) (by omega)
      rwa [show k + 1 = d by omega, Nat.mod_self] at this
    | succ m ih =>
      intro k hk hjk
      have := h k (by omega) (by omega)
      rw [Nat.mod_eq_of_lt (by omega)] at this
      exact hR.trans this (ih (k + 1) (by omega) (by omega))
  have root : ∀ k, k < d → R (l.getD 0 0) (l.getD k 0) := by
    intro k hk
    by_cases hkj : k ≤ j
    · exact fwd k hk hkj
    · exact hR.symm (bwd (d - k - 1) k (by omega) (by omega))
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hb
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hi']
  exact hR.trans (hR.symm (root i hi)) (root i' hi')

/-! ### The inflation -/

variable {G : MGraph}

/-- The cycle edges of the inflation: for each vertex of `G`, the cycle through its ports. -/
def cycleEdges (G : MGraph) : List (ℕ × ℕ) := G.verts.flatMap fun v ↦ cyc (portsAt G v)

/-- The **cubic inflation** of `G`: the ports of `G`, joined by the original edges `(2 i, 2 i + 1)`
and, at each vertex of `G`, by the cycle through its ports. -/
def inflate (G : MGraph) : MGraph where
  verts := ports G
  edges := portEdges G ++ cycleEdges G

theorem length_inflate_edges :
    (inflate G).edges.length = G.edges.length + (cycleEdges G).length := by
  simp [inflate, portEdges]

/-- The original edge `i` of `G` as an edge of the inflation (at the same position). -/
def origEdge (G : MGraph) (i : G.Edge) : (inflate G).Edge :=
  ⟨i, by rw [length_inflate_edges]; omega⟩

@[simp] theorem origEdge_val (i : G.Edge) : (origEdge G i : ℕ) = i := rfl

theorem origEdge_injective : Function.Injective (origEdge G) :=
  fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- `origEdge` as an embedding. -/
def origEmb (G : MGraph) : G.Edge ↪ (inflate G).Edge := ⟨origEdge G, origEdge_injective⟩

theorem ends_origEdge (i : G.Edge) :
    (inflate G).ends (origEdge G i) = (2 * (i : ℕ), 2 * (i : ℕ) + 1) := by
  simp [MGraph.ends, origEdge, inflate, portEdges, List.getElem_append_left]

/-- Every edge of the inflation is an original edge or a cycle edge at some vertex. -/
theorem eq_origEdge_or (e : (inflate G).Edge) :
    (∃ i, e = origEdge G i) ∨
      (G.edges.length ≤ e ∧ ∃ v ∈ G.verts, (inflate G).ends e ∈ cyc (portsAt G v)) := by
  by_cases h : (e : ℕ) < G.edges.length
  · exact .inl ⟨⟨e, h⟩, Fin.ext rfl⟩
  · refine .inr ⟨by omega, ?_⟩
    have hmem : (inflate G).ends e ∈ cycleEdges G := by
      have hlt : (e : ℕ) < (portEdges G ++ cycleEdges G).length := e.isLt
      have hle : (portEdges G).length ≤ e := by
        rw [show (portEdges G).length = G.edges.length by simp [portEdges]]
        omega
      have h1 : (inflate G).ends e = (portEdges G ++ cycleEdges G)[(e : ℕ)]'hlt := rfl
      rw [h1, List.getElem_append_right hle]
      exact List.getElem_mem _
    simpa [cycleEdges, List.mem_flatMap] using hmem

/-- A pair of the cycle through the ports at a vertex is an edge of the inflation. -/
theorem mem_inflate_edges {v : ℕ} (hv : v ∈ G.verts) {x : ℕ × ℕ} (hx : x ∈ cyc (portsAt G v)) :
    x ∈ (inflate G).edges := by
  simp only [inflate, List.mem_append, cycleEdges, List.mem_flatMap]
  exact .inr ⟨v, hv, hx⟩

/-! ### Degrees -/

/-- The number of ports at a vertex is its degree. -/
theorem length_portsAt (hG : G.WF) (v : ℕ) : (portsAt G v).length = G.deg v := by
  have h := countP_portsAt hG (fun _ ↦ True) v
  simp only [decide_true, List.countP_true, true_and] at h
  rw [h]
  rfl

/-- **No vertex of degree one**: in a well-formed graph without bridges, the edge at a vertex of
degree one would be a bridge. -/
theorem deg_ne_one (hG : G.WF) (hbr : G.NoBridge) (v : ℕ) : G.deg v ≠ 1 := by
  intro h1
  obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h1
  have hmem : ∀ e, G.Incident e v ↔ e = f := fun e ↦ by
    have : e ∈ univ.filter (fun e ↦ G.Incident e v) ↔ e ∈ ({f} : Finset _) := by rw [hf]
    simpa using this
  have hfv := (hmem f).2 rfl
  have hlink := hbr f
  have hne := hG.fst_ne_snd f
  -- the edges other than `f` link the two ends of `f`, so there is one at `v`
  have key : ∃ u, u ≠ v ∧ G.Linked (fun e ↦ e ≠ f) v u := by
    rcases hfv with h | h
    · exact ⟨_, fun h' ↦ hne (h.trans h'.symm), h ▸ hlink⟩
    · exact ⟨_, fun h' ↦ hne (h'.trans h.symm), h ▸ hlink.symm⟩
  obtain ⟨u, hu, hl⟩ := key
  obtain ⟨e, he, hev⟩ := hl.exists_incident_of_ne hu.symm
  exact he ((hmem e).1 hev)

theorem mem_portsAt_two_mul (i : G.Edge) : 2 * (i : ℕ) ∈ portsAt G (G.ends i).1 :=
  mem_portsAt.2 ⟨by omega, portVertex_two_mul i⟩

theorem mem_portsAt_two_mul_add_one (i : G.Edge) :
    2 * (i : ℕ) + 1 ∈ portsAt G (G.ends i).2 :=
  mem_portsAt.2 ⟨by omega, portVertex_two_mul_add_one i⟩

/-- The inflation of a well-formed graph without vertices of degree one is well formed. -/
theorem inflate_wf (hG : G.WF) (h1 : ∀ v ∈ G.verts, G.deg v ≠ 1) : (inflate G).WF := by
  refine ⟨ports_nodup, fun x hx ↦ ?_⟩
  simp only [inflate, List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [portEdges, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    change 2 * i ∈ ports G ∧ 2 * i + 1 ∈ ports G ∧ _
    simp only [mem_ports]
    omega
  · simp only [cycleEdges, List.mem_flatMap] at hx
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨ha, hb⟩ := mem_of_mem_cyc hx
    refine ⟨(List.mem_filter.1 ha).1, (List.mem_filter.1 hb).1, ?_⟩
    exact ne_of_mem_cyc (portsAt_nodup v) (by rw [length_portsAt hG]; exact h1 v hv) hx

/-- The inflation of a well-formed graph without vertices of degree one is cubic. -/
theorem inflate_isCubic (hG : G.WF) (h1 : ∀ v ∈ G.verts, G.deg v ≠ 1) :
    (inflate G).IsCubic := by
  intro p hp
  have hp' : p < 2 * G.edges.length := mem_ports.1 hp
  have hdeg : (inflate G).deg p =
      (inflate G).edges.countP (fun x ↦ decide (x.1 = p ∨ x.2 = p)) := by
    unfold MGraph.deg
    convert card_filter_ends (G := inflate G) (fun x ↦ x.1 = p ∨ x.2 = p) using 2
    rfl
  rw [hdeg]
  simp only [inflate, List.countP_append]
  have hport : (portEdges G).countP (fun x ↦ decide (x.1 = p ∨ x.2 = p)) = 1 := by
    rw [portEdges, List.countP_map]
    have h := List.count_eq_one_of_mem (a := p / 2) List.nodup_range
      (List.mem_range.2 (show p / 2 < G.edges.length by omega))
    refine (List.countP_congr fun i _ ↦ ?_).trans h
    simp only [Function.comp, decide_eq_true_eq, beq_iff_eq]
    omega
  have hcyc : (cycleEdges G).countP (fun x ↦ decide (x.1 = p ∨ x.2 = p)) = 2 := by
    have hv := portVertex_mem hG hp'
    rw [cycleEdges, List.countP_flatMap,
      list_sum_map_eq_single hG.nodup hv _ ?_]
    · exact countP_cyc (portsAt_nodup _) (by rw [length_portsAt hG]; exact h1 _ hv)
        (mem_portsAt_portVertex hp')
    · intro w _ hne
      exact countP_cyc_of_not_mem fun h ↦ hne (mem_portsAt.1 h).2.symm
  rw [hport, hcyc]

/-! ### No bridges -/

/-- **Linking along a map**: if the images of the ends of every edge of `G` in `S` are linked in
`K` by `T`, then so are the images of any two vertices linked by `S`. -/
theorem linked_map {K : MGraph} {S : G.Edge → Prop} {T : K.Edge → Prop} (φ : ℕ → ℕ)
    (hφ : ∀ e, S e → K.Linked T (φ (G.ends e).1) (φ (G.ends e).2)) {u v : ℕ}
    (h : G.Linked S u v) : K.Linked T (φ u) (φ v) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    have := hφ e he
    rwa [hends] at this
  | refl x => exact MGraph.Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The two entries of a pair of the edge list are linked by `T` if every edge with these ends
satisfies `T`. -/
theorem linked_of_mem_edges {K : MGraph} {T : K.Edge → Prop} {x : ℕ × ℕ} (hx : x ∈ K.edges)
    (hT : ∀ e, K.ends e = x → T e) : K.Linked T x.1 x.2 := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  exact Relation.EqvGen.rel _ _ ⟨n, hT n hn, hn⟩

/-- **The ports at a vertex stay linked after deleting any one edge** of the inflation: the cycle
through them loses at most one pair. -/
theorem linked_portsAt (f : (inflate G).Edge) {w : ℕ} (hw : w ∈ G.verts) {p q : ℕ}
    (hp : p ∈ portsAt G w) (hq : q ∈ portsAt G w) :
    (inflate G).Linked (fun e ↦ e ≠ f) p q := by
  set l := portsAt G w with hl
  have hnd : l.Nodup := portsAt_nodup w
  have hpair : ∀ k < l.length, (l.getD k 0, l.getD ((k + 1) % l.length) 0) ≠ (inflate G).ends f →
      (inflate G).Linked (fun e ↦ e ≠ f) (l.getD k 0) (l.getD ((k + 1) % l.length) 0) := by
    intro k hk hne
    exact linked_of_mem_edges (x := (l.getD k 0, l.getD ((k + 1) % l.length) 0))
      (mem_inflate_edges hw (mem_cyc.2 ⟨k, hk, rfl⟩)) fun e he hef ↦ hne (hef ▸ he.symm)
  by_cases hj : ∃ j < l.length, (inflate G).ends f = (l.getD j 0, l.getD ((j + 1) % l.length) 0)
  · obtain ⟨j, hj, hfj⟩ := hj
    refine rel_of_cyc (MGraph.equivalence_linked _) j (fun k hk hkj ↦ hpair k hk fun h ↦ hkj ?_)
      p hp q hq
    rw [hfj] at h
    exact getD_inj hnd hk hj (Prod.mk.inj h).1
  · simp only [not_exists, not_and] at hj
    exact rel_of_cyc (MGraph.equivalence_linked _) l.length
      (fun k hk _ ↦ hpair k hk fun h ↦ hj k hk h.symm) p hp q hq

/-- **The inflation has no bridges.** An original edge `i` lies on the image of a path of `G`
avoiding `i` (between consecutive edges, the cycle at a vertex links their ports); a cycle edge
lies on the cycle through the ports of its vertex. -/
theorem noBridge_inflate (hG : G.WF) (hbr : G.NoBridge) : (inflate G).NoBridge := by
  intro f
  rcases eq_origEdge_or f with ⟨i, rfl⟩ | ⟨-, v, hv, hx⟩
  · -- the first port at each vertex represents the vertex
    set φ : ℕ → ℕ := fun x ↦ (portsAt G x).getD 0 0 with hφ
    have hrep : ∀ {x p : ℕ}, x ∈ G.verts → p ∈ portsAt G x →
        (inflate G).Linked (fun e ↦ e ≠ origEdge G i) (φ x) p := by
      intro x p hx hp
      have hpos : 0 < (portsAt G x).length := List.length_pos_of_mem hp
      refine linked_portsAt _ hx ?_ hp
      change (portsAt G x).getD 0 0 ∈ _
      rw [List.getD_eq_getElem _ _ hpos]
      exact List.getElem_mem _
    have hstep : ∀ e : G.Edge, e ≠ i →
        (inflate G).Linked (fun e ↦ e ≠ origEdge G i) (φ (G.ends e).1) (φ (G.ends e).2) := by
      intro e hei
      have hport : (inflate G).Linked (fun e ↦ e ≠ origEdge G i) (2 * (e : ℕ)) (2 * (e : ℕ) + 1) :=
        Relation.EqvGen.rel _ _ ⟨origEdge G e, fun h ↦ hei (origEdge_injective h), ends_origEdge e⟩
      exact ((hrep (hG.fst_mem e) (mem_portsAt_two_mul e)).trans hport).trans
        (hrep (hG.snd_mem e) (mem_portsAt_two_mul_add_one e)).symm
    have hmid := linked_map (S := fun e ↦ e ≠ i) φ (fun e he ↦ hstep e he) (hbr i)
    rw [ends_origEdge]
    exact ((hrep (hG.fst_mem i) (mem_portsAt_two_mul i)).symm.trans hmid).trans
      (hrep (hG.snd_mem i) (mem_portsAt_two_mul_add_one i))
  · obtain ⟨ha, hb⟩ := mem_of_mem_cyc hx
    exact linked_portsAt f hv ha hb

/-! ### Even sets restrict to even sets -/

/-- The cut of the ports at `v` contains the original edge `i` exactly when `i` is at `v`. -/
theorem crosses_origEdge (hG : G.WF) (v : ℕ) (i : G.Edge) :
    Crosses (inflate G) (portsAt G v) (origEdge G i) ↔ G.Incident i v := by
  have hne := hG.fst_ne_snd i
  have hi := i.isLt
  simp only [Crosses, ends_origEdge, mem_portsAt, portVertex_two_mul,
    portVertex_two_mul_add_one, MGraph.Incident]
  have h1 : 2 * (i : ℕ) < 2 * G.edges.length := by omega
  have h2 : 2 * (i : ℕ) + 1 < 2 * G.edges.length := by omega
  simp only [h1, h2, true_and]
  by_cases ha : (G.ends i).1 = v <;> by_cases hb : (G.ends i).2 = v <;> simp_all

/-- No cycle edge crosses the set of ports at a vertex. -/
theorem not_crosses_cyc (v : ℕ) {e : (inflate G).Edge} {w : ℕ}
    (hx : (inflate G).ends e ∈ cyc (portsAt G w)) : ¬ Crosses (inflate G) (portsAt G v) e := by
  obtain ⟨h1, h2⟩ := mem_of_mem_cyc hx
  rw [mem_portsAt] at h1 h2
  simp only [Crosses, mem_portsAt, h1.1, h2.1, h1.2, h2.2, true_and]
  tauto

open Classical in
/-- **Even sets restrict to even sets**: if an edge set of the inflation has even degree at every
port, its original edges have even degree at every vertex of `G` (double counting over the ports
at the vertex, whose cut consists of the original edges at it). -/
theorem even_restrict (hG : G.WF) (h1 : ∀ v ∈ G.verts, G.deg v ≠ 1)
    {C : (inflate G).Edge → Prop} (hC : ∀ p ∈ (inflate G).verts, Even (degIn (inflate G) C p))
    {v : ℕ} : Even (degIn G (fun i ↦ C (origEdge G i)) v) := by
  have h := sum_degIn_list (inflate_wf hG h1).fst_ne_snd C (portsAt G v)
  have hset : (univ.filter fun e ↦ C e ∧ Crosses (inflate G) (portsAt G v) e) =
      (univ.filter fun i ↦ C (origEdge G i) ∧ G.Incident i v).map (origEmb G) := by
    refine Finset.ext fun e ↦ ?_
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, origEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hCe, hc⟩
      rcases eq_origEdge_or e with ⟨i, rfl⟩ | ⟨-, w, -, hx⟩
      · exact ⟨i, ⟨hCe, (crosses_origEdge hG v i).1 hc⟩, rfl⟩
      · exact absurd hc (not_crosses_cyc v hx)
    · rintro ⟨i, ⟨hCi, hi⟩, rfl⟩
      exact ⟨hCi, (crosses_origEdge hG v i).2 hi⟩
  rw [hset, Finset.card_map] at h
  have heven : Even (∑ p ∈ (portsAt G v).toFinset, degIn (inflate G) C p) :=
    Finset.even_sum _ fun p hp ↦ hC p (List.mem_filter.1 (List.mem_toFinset.1 hp)).1
  rw [h] at heven
  exact (Nat.even_add.1 heven).1 (even_two_mul _)

/-- A sum over the edges of the inflation that vanishes on the cycle edges is a sum over the
edges of `G`. -/
theorem sum_inflate {M : Type*} [AddCommMonoid M] (g : (inflate G).Edge → M)
    (hg : ∀ e : (inflate G).Edge, G.edges.length ≤ e → g e = 0) :
    ∑ e, g e = ∑ i : G.Edge, g (origEdge G i) := by
  have h := Finset.sum_map univ (origEmb G) g
  simp only [origEmb, Function.Embedding.coeFn_mk] at h
  rw [← h]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ hg e ?_).symm
  by_contra hlt
  exact he (Finset.mem_map.2 ⟨⟨e, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)

end GraphicTSP.TwoThirds
