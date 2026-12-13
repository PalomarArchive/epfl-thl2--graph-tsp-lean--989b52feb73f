module

public import GraphicTSP.Found.Matching.Cert
public import GraphicTSP.Found.Matching.TruncDefs

/-!
# The truncation: perfect matchings are `V(K)`-joins

For a well-formed cubic multigraph `K`, the truncation `trunc K` (`Found/Matching/TruncDefs.lean`)
replaces every vertex by a triangle on its three ports. We prove:

* `trunc K` is well formed and cubic (`trunc_wf`, `trunc_isCubic`);
* a perfect matching `M` of `trunc K` restricts on the port edges to a `V(K)`-join
  (`isVJoin_of_isPerfectMatching`), and every `V(K)`-join `Q` is the restriction of a perfect
  matching `joinMatching K Q` (`isPerfectMatching_joinMatching`, `joinMatching_portEdge`); the
  join `E(K)` gives the perfect matching of all port edges, so `trunc K` has a perfect matching
  (`exists_isPerfectMatching_trunc`);
* costs that vanish on triangle edges make the weight of `M` the weight of its restriction
  (`weight_truncCost`);
* if `K` is bridgeless, the cut of every odd set of `trunc K` has at least three edges
  (`three_le_card_crosses`).

The truncation of a bridgeless cubic graph is the standard device; the correspondence with joins
is the case `T = V` of the gadget reduction of `T`-joins to perfect matchings.
-/

@[expose] public section

namespace GraphicTSP.Matching

open Finset

variable {K : MGraph}

/-! ### Ports -/

theorem flatMap_range_two_mul (n : ℕ) :
    (List.range n).flatMap (fun i ↦ [2 * i, 2 * i + 1]) = List.range (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      List.range_succ, List.range_succ]
    simp

theorem ports_eq_range : ports K = List.range (2 * K.edges.length) :=
  flatMap_range_two_mul _

theorem mem_ports {p : ℕ} : p ∈ ports K ↔ p < 2 * K.edges.length := by
  rw [ports_eq_range, List.mem_range]

theorem ports_nodup : (ports K).Nodup := by
  rw [ports_eq_range]
  exact List.nodup_range

theorem portVertex_two_mul (i : K.Edge) : portVertex K (2 * i) = (K.ends i).1 := by
  simp [portVertex, MGraph.ends, List.getD_eq_getElem?_getD]

theorem portVertex_two_mul_add_one (i : K.Edge) : portVertex K (2 * i + 1) = (K.ends i).2 := by
  have h1 : (2 * (i : ℕ) + 1) % 2 = 1 := by omega
  have h2 : (2 * (i : ℕ) + 1) / 2 = i := by omega
  simp [portVertex, MGraph.ends, List.getD_eq_getElem?_getD, h1, h2]

/-- The port `p` of an edge `i` (`p / 2 = i`) sits at one of the ends of `i`. -/
theorem portVertex_eq (p : ℕ) (hp : p < 2 * K.edges.length) :
    portVertex K p = if p % 2 = 0 then (K.ends ⟨p / 2, by omega⟩).1
      else (K.ends ⟨p / 2, by omega⟩).2 := by
  have h : p / 2 < K.edges.length := by omega
  simp [portVertex, MGraph.ends, List.getD_eq_getElem?_getD, h]

theorem mem_portsAt {p v : ℕ} :
    p ∈ portsAt K v ↔ p < 2 * K.edges.length ∧ portVertex K p = v := by
  simp [portsAt, mem_ports]

theorem portsAt_nodup (v : ℕ) : (portsAt K v).Nodup :=
  ports_nodup.filter _

theorem portVertex_mem (hK : K.WF) {p : ℕ} (hp : p < 2 * K.edges.length) :
    portVertex K p ∈ K.verts := by
  rw [portVertex_eq p hp]
  split_ifs
  · exact hK.fst_mem _
  · exact hK.snd_mem _

/-- Two distinct ports at the same vertex of a loopless graph belong to distinct edges. -/
theorem div_two_ne_of_mem_portsAt (hK : K.WF) {v a b : ℕ} (ha : a ∈ portsAt K v)
    (hb : b ∈ portsAt K v) (hab : a ≠ b) : a / 2 ≠ b / 2 := by
  rw [mem_portsAt] at ha hb
  intro h
  have hlt : a / 2 < K.edges.length := by omega
  have hne := hK.fst_ne_snd ⟨a / 2, hlt⟩
  rw [portVertex_eq a ha.1] at ha
  rw [portVertex_eq b hb.1] at hb
  have hb' : (⟨b / 2, by omega⟩ : K.Edge) = ⟨a / 2, hlt⟩ := Fin.ext h.symm
  rw [hb'] at hb
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one b with h1 | h1
  · omega
  · simp only [h0, h1, ite_true, one_ne_zero, ite_false] at ha hb
    exact hne (ha.2.trans hb.2.symm)
  · simp only [h0, h1, ite_true, one_ne_zero, ite_false] at ha hb
    exact hne (hb.2.trans ha.2.symm)
  · omega

/-- A sum over a repetition-free list of a function vanishing off one listed element. -/
theorem list_sum_map_eq_single {l : List ℕ} (hl : l.Nodup) {v₀ : ℕ} (h0 : v₀ ∈ l)
    (g : ℕ → ℕ) (hg : ∀ w ∈ l, w ≠ v₀ → g w = 0) : (l.map g).sum = g v₀ := by
  rw [← List.sum_toFinset _ hl]
  exact Finset.sum_eq_single v₀ (fun w hw hne ↦ hg w (List.mem_toFinset.1 hw) hne)
    (fun h ↦ absurd (List.mem_toFinset.2 h0) h)

open Classical in
/-- Counting the ports at `v` by a property of their edge counts the edges at `v` with that
property. -/
theorem countP_portsAt (hK : K.WF) (P : ℕ → Prop) (v : ℕ) :
    (portsAt K v).countP (fun p ↦ decide (P (p / 2))) =
      (univ.filter fun e : K.Edge ↦ P e ∧ K.Incident e v).card := by
  rw [portsAt, List.countP_filter, ports, List.countP_flatMap, Finset.card_filter]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (2 * (i : ℕ) + 1) / 2 = i := by omega
  have hne := hK.fst_ne_snd i
  simp only [Function.comp, List.countP_cons, List.countP_nil, zero_add,
    Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), h1, portVertex_two_mul,
    portVertex_two_mul_add_one, MGraph.Incident]
  by_cases hP : P i <;> by_cases ha : (K.ends i).1 = v <;> by_cases hb : (K.ends i).2 = v <;>
    simp_all

/-- In a cubic graph every vertex has exactly three ports. -/
theorem length_portsAt (hK : K.WF) (hcub : K.IsCubic) {v : ℕ} (hv : v ∈ K.verts) :
    (portsAt K v).length = 3 := by
  have h := countP_portsAt hK (fun _ ↦ True) v
  simp only [decide_true, List.countP_true, true_and] at h
  rw [h, ← hcub v hv]
  rfl

/-- In a cubic graph the ports at a vertex are three distinct numbers. -/
theorem portsAt_eq (hK : K.WF) (hcub : K.IsCubic) {v : ℕ} (hv : v ∈ K.verts) :
    ∃ a b c, portsAt K v = [a, b, c] ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, b, c, h⟩ := List.length_eq_three.1 (length_portsAt hK hcub hv)
  have hnd := portsAt_nodup (K := K) v
  rw [h] at hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil] at hnd
  exact ⟨a, b, c, h, hnd.1.1, hnd.1.2, hnd.2.1⟩

/-! ### Triangles -/

theorem triangle_cons (a b c : ℕ) : triangle [a, b, c] = [(a, b), (a, c), (b, c)] := rfl

/-- The ends of a triangle edge at a vertex of a cubic graph are two distinct ports at it. -/
theorem mem_triangle (hK : K.WF) (hcub : K.IsCubic) {v : ℕ} (hv : v ∈ K.verts) {x : ℕ × ℕ}
    (hx : x ∈ triangle (portsAt K v)) :
    x.1 ∈ portsAt K v ∧ x.2 ∈ portsAt K v ∧ x.1 ≠ x.2 := by
  obtain ⟨a, b, c, h, hab, hac, hbc⟩ := portsAt_eq hK hcub hv
  rw [h] at hx ⊢
  rw [triangle_cons] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> simp [hab, hac, hbc]

theorem countP_triangle (a b c : ℕ) (f : ℕ × ℕ → Bool) :
    (triangle [a, b, c]).countP f =
      (if f (a, b) then 1 else 0) + (if f (a, c) then 1 else 0) + (if f (b, c) then 1 else 0) := by
  simp only [triangle_cons, List.countP_cons, List.countP_nil]
  omega

/-! ### The edges of the truncation -/

theorem length_triangleEdges : (triangleEdges K).length = 3 * K.verts.length := by
  simp [triangleEdges, triangle, List.length_flatMap, mul_comm]

theorem length_trunc_edges :
    (trunc K).edges.length = K.edges.length + 3 * K.verts.length := by
  simp [trunc, portEdges, length_triangleEdges]

/-- The port edge of the edge `i` of `K`, as an edge of the truncation (at the same position). -/
def portEdge (K : MGraph) (i : K.Edge) : (trunc K).Edge :=
  ⟨i, by rw [length_trunc_edges]; omega⟩

@[simp] theorem portEdge_val (i : K.Edge) : (portEdge K i : ℕ) = i := rfl

theorem portEdge_injective : Function.Injective (portEdge K) :=
  fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- `portEdge` as an embedding. -/
def portEmb (K : MGraph) : K.Edge ↪ (trunc K).Edge := ⟨portEdge K, portEdge_injective⟩

theorem ends_portEdge (i : K.Edge) :
    (trunc K).ends (portEdge K i) = (2 * (i : ℕ), 2 * (i : ℕ) + 1) := by
  simp [MGraph.ends, portEdge, trunc, portEdges, List.getElem_append_left]

/-- Every edge of the truncation is a port edge or a triangle edge at some vertex. -/
theorem eq_portEdge_or (e : (trunc K).Edge) :
    (∃ i, e = portEdge K i) ∨
      (K.edges.length ≤ e ∧ ∃ v ∈ K.verts, (trunc K).ends e ∈ triangle (portsAt K v)) := by
  by_cases h : (e : ℕ) < K.edges.length
  · exact .inl ⟨⟨e, h⟩, Fin.ext rfl⟩
  · refine .inr ⟨by omega, ?_⟩
    have hmem : (trunc K).ends e ∈ triangleEdges K := by
      have hlt : (e : ℕ) < (portEdges K ++ triangleEdges K).length := e.isLt
      have hle : (portEdges K).length ≤ e := by
        rw [show (portEdges K).length = K.edges.length by simp [portEdges]]
        omega
      have h1 : (trunc K).ends e = (portEdges K ++ triangleEdges K)[(e : ℕ)]'hlt := rfl
      rw [h1, List.getElem_append_right hle]
      exact List.getElem_mem _
    simpa [triangleEdges, List.mem_flatMap] using hmem

/-- Every triangle pair is an edge of the truncation. -/
theorem exists_ends_eq {v : ℕ} (hv : v ∈ K.verts) {x : ℕ × ℕ} (hx : x ∈ triangle (portsAt K v)) :
    ∃ e : (trunc K).Edge, (trunc K).ends e = x := by
  have : x ∈ (trunc K).edges := by
    simp only [trunc, List.mem_append, triangleEdges, List.mem_flatMap]
    exact .inr ⟨v, hv, hx⟩
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 this
  exact ⟨n, hn⟩

/-- The truncation of a well-formed cubic multigraph is well formed. -/
theorem trunc_wf (hK : K.WF) (hcub : K.IsCubic) : (trunc K).WF := by
  refine ⟨ports_nodup, fun x hx ↦ ?_⟩
  simp only [trunc, List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [portEdges, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    change 2 * i ∈ ports K ∧ 2 * i + 1 ∈ ports K ∧ _
    simp only [mem_ports]
    omega
  · simp only [triangleEdges, List.mem_flatMap] at hx
    obtain ⟨v, hv, hx⟩ := hx
    obtain ⟨h1, h2, h3⟩ := mem_triangle hK hcub hv hx
    exact ⟨(List.mem_filter.1 h1).1, (List.mem_filter.1 h2).1, h3⟩

/-! ### Degrees in the truncation -/

open Classical in
/-- The degree at the port `p` of an edge set of the truncation given by a property `R` of the
ends: the port edge of `p`, plus the triangle edges at `p`. -/
theorem degIn_trunc (hK : K.WF) (hcub : K.IsCubic) (R : ℕ × ℕ → Prop) {p : ℕ}
    (hp : p < 2 * K.edges.length) :
    degIn (trunc K) (fun e ↦ R ((trunc K).ends e)) p =
      (if R (2 * (p / 2), 2 * (p / 2) + 1) then 1 else 0) +
        (triangle (portsAt K (portVertex K p))).countP
          (fun x ↦ decide (R x ∧ (x.1 = p ∨ x.2 = p))) := by
  have hcount : degIn (trunc K) (fun e ↦ R ((trunc K).ends e)) p =
      (trunc K).edges.countP (fun x ↦ decide (R x ∧ (x.1 = p ∨ x.2 = p))) := by
    unfold degIn
    convert card_filter_ends (G := trunc K) (fun x ↦ R x ∧ (x.1 = p ∨ x.2 = p)) using 2
    exact Finset.filter_congr fun _ _ ↦ Iff.rfl
  rw [hcount]
  simp only [trunc, List.countP_append]
  congr 1
  · rw [portEdges, List.countP_map]
    by_cases hR : R (2 * (p / 2), 2 * (p / 2) + 1)
    · simp only [hR, ↓reduceIte]
      have h1 := List.count_eq_one_of_mem (a := p / 2) List.nodup_range
        (List.mem_range.2 (show p / 2 < K.edges.length by omega))
      refine (List.countP_congr fun i _ ↦ ?_).trans h1
      simp only [Function.comp, decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨-, h⟩
        omega
      · rintro rfl
        exact ⟨hR, by omega⟩
    · simp only [hR, ↓reduceIte]
      rw [List.countP_eq_zero]
      intro i _
      simp only [Function.comp, decide_eq_true_eq, not_and]
      intro hRi h
      have : i = p / 2 := by omega
      exact hR (this ▸ hRi)
  · rw [triangleEdges, List.countP_flatMap,
      list_sum_map_eq_single hK.nodup (portVertex_mem hK hp) _ ?_]
    · rfl
    intro w hw hne
    simp only [Function.comp]
    rw [List.countP_eq_zero]
    intro x hx
    obtain ⟨h1, h2, -⟩ := mem_triangle hK hcub hw hx
    rw [mem_portsAt] at h1 h2
    simp only [decide_eq_true_eq, not_and, not_or]
    intro _
    exact ⟨fun h ↦ hne (h ▸ h1.2).symm, fun h ↦ hne (h ▸ h2.2).symm⟩

theorem mem_portsAt_portVertex {p : ℕ} (hp : p < 2 * K.edges.length) :
    p ∈ portsAt K (portVertex K p) :=
  mem_portsAt.2 ⟨hp, rfl⟩

/-- The truncation of a well-formed cubic multigraph is cubic. -/
theorem trunc_isCubic (hK : K.WF) (hcub : K.IsCubic) : (trunc K).IsCubic := by
  intro p hp
  have hp' : p < 2 * K.edges.length := mem_ports.1 hp
  rw [← degIn_true]
  rw [degIn_trunc hK hcub (fun _ ↦ True) hp']
  have hmem := mem_portsAt_portVertex (K := K) hp'
  obtain ⟨a, b, c, hl, hab, hac, hbc⟩ := portsAt_eq hK hcub (portVertex_mem hK hp')
  rw [hl] at hmem ⊢
  rw [countP_triangle]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl <;> simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]

/-! ### Joins give perfect matchings -/

/-- An edge set of `K` as a property of edge numbers. -/
def liftSet (K : MGraph) (Q : K.Edge → Prop) (i : ℕ) : Prop :=
  ∃ h : i < K.edges.length, Q ⟨i, h⟩

theorem liftSet_coe (Q : K.Edge → Prop) (e : K.Edge) : liftSet K Q e ↔ Q e :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨e.isLt, h⟩⟩

/-- The pair `x` of ports belongs to the perfect matching of the truncation of a join `q`: a port
edge if its edge is in `q`, a triangle edge if neither of its two edges is. -/
def matchOf (q : ℕ → Prop) (x : ℕ × ℕ) : Prop :=
  if x.1 / 2 = x.2 / 2 then q (x.1 / 2) else ¬ q (x.1 / 2) ∧ ¬ q (x.2 / 2)

/-- The **perfect matching of the truncation of a join** `Q`: the port edges of the edges in `Q`,
and at every vertex where `Q` has degree one the triangle edge joining the other two ports. -/
def joinMatching (K : MGraph) (Q : K.Edge → Prop) : (trunc K).Edge → Prop :=
  fun e ↦ matchOf (liftSet K Q) ((trunc K).ends e)

/-- The restriction of an edge set of the truncation to the port edges, as an edge set of `K`. -/
def restrict (K : MGraph) (M : (trunc K).Edge → Prop) : K.Edge → Prop :=
  fun i ↦ M (portEdge K i)

theorem restrict_joinMatching (Q : K.Edge → Prop) : restrict K (joinMatching K Q) = Q := by
  funext i
  have h2 : (2 * (i : ℕ) + 1) / 2 = i := by omega
  simp [restrict, joinMatching, ends_portEdge, matchOf, h2, liftSet_coe]

open Classical in
/-- The degree of a join at a vertex counts the ports at the vertex whose edge is in the join. -/
theorem countP_portsAt_liftSet (hK : K.WF) (Q : K.Edge → Prop) (v : ℕ) :
    (portsAt K v).countP (fun p ↦ decide (liftSet K Q (p / 2))) = degIn K Q v := by
  rw [countP_portsAt hK, degIn]
  exact congrArg Finset.card (Finset.filter_congr fun e _ ↦ by rw [liftSet_coe])

open Classical in
/-- For a `V(K)`-join `Q` of a cubic `K`, `joinMatching K Q` is a perfect matching of the
truncation. -/
theorem isPerfectMatching_joinMatching (hK : K.WF) (hcub : K.IsCubic) {Q : K.Edge → Prop}
    (hQ : K.IsVJoin Q) : IsPerfectMatching (trunc K) (joinMatching K Q) := by
  intro p hp
  have hp' : p < 2 * K.edges.length := mem_ports.1 hp
  have hv := portVertex_mem hK hp'
  have hodd := hQ _ hv
  rw [← degIn, ← countP_portsAt_liftSet hK] at hodd
  unfold joinMatching
  rw [degIn_trunc hK hcub _ hp']
  have hmem := mem_portsAt_portVertex (K := K) hp'
  obtain ⟨a, b, c, hl, hab, hac, hbc⟩ := portsAt_eq hK hcub hv
  have hma : a ∈ portsAt K (portVertex K p) := by rw [hl]; simp
  have hmb : b ∈ portsAt K (portVertex K p) := by rw [hl]; simp
  have hmc : c ∈ portsAt K (portVertex K p) := by rw [hl]; simp
  have hab2 := div_two_ne_of_mem_portsAt hK hma hmb hab
  have hac2 := div_two_ne_of_mem_portsAt hK hma hmc hac
  have hbc2 := div_two_ne_of_mem_portsAt hK hmb hmc hbc
  have hport : matchOf (liftSet K Q) (2 * (p / 2), 2 * (p / 2) + 1) ↔ liftSet K Q (p / 2) := by
    have h2 : (2 * (p / 2) + 1) / 2 = p / 2 := by omega
    simp [matchOf, h2]
  rw [hl] at hmem hodd ⊢
  rw [countP_triangle]
  simp only [hport]
  simp only [matchOf, hab2, hac2, hbc2, ite_false]
  simp only [List.countP_cons, List.countP_nil] at hodd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl
  · by_cases hA : liftSet K Q (p / 2) <;> by_cases hB : liftSet K Q (b / 2) <;>
      by_cases hC : liftSet K Q (c / 2) <;>
      simp [hA, hB, hC, hab.symm, hac.symm, Nat.odd_iff] at hodd ⊢
  · by_cases hA : liftSet K Q (a / 2) <;> by_cases hB : liftSet K Q (p / 2) <;>
      by_cases hC : liftSet K Q (c / 2) <;>
      simp [hA, hB, hC, hab, hbc.symm, Nat.odd_iff] at hodd ⊢
  · by_cases hA : liftSet K Q (a / 2) <;> by_cases hB : liftSet K Q (b / 2) <;>
      by_cases hC : liftSet K Q (p / 2) <;>
      simp [hA, hB, hC, hac, hbc, Nat.odd_iff] at hodd ⊢

/-- The truncation of a well-formed cubic multigraph has a perfect matching: the port edges (the
matching of the join `E(K)`). -/
theorem exists_isPerfectMatching_trunc (hK : K.WF) (hcub : K.IsCubic) :
    ∃ M, IsPerfectMatching (trunc K) M := by
  refine ⟨joinMatching K fun _ ↦ True, isPerfectMatching_joinMatching hK hcub fun v hv ↦ ?_⟩
  have h := hcub v hv
  simp only [MGraph.deg] at h
  simp only [true_and, h]
  decide

/-! ### Perfect matchings give joins -/

/-- The cut of the ports at `v` contains the port edge of `i` exactly when `i` is at `v`. -/
theorem crosses_portEdge (hK : K.WF) (v : ℕ) (i : K.Edge) :
    Crosses (trunc K) (portsAt K v) (portEdge K i) ↔ K.Incident i v := by
  have hne := hK.fst_ne_snd i
  have hi := i.isLt
  simp only [Crosses, ends_portEdge, mem_portsAt, portVertex_two_mul,
    portVertex_two_mul_add_one, MGraph.Incident]
  have h1 : 2 * (i : ℕ) < 2 * K.edges.length := by omega
  have h2 : 2 * (i : ℕ) + 1 < 2 * K.edges.length := by omega
  simp only [h1, h2, true_and]
  by_cases ha : (K.ends i).1 = v <;> by_cases hb : (K.ends i).2 = v <;> simp_all

/-- No triangle edge crosses the set of ports at a vertex. -/
theorem not_crosses_portsAt (hK : K.WF) (hcub : K.IsCubic) (v : ℕ) {e : (trunc K).Edge}
    (he : ∃ w ∈ K.verts, (trunc K).ends e ∈ triangle (portsAt K w)) :
    ¬ Crosses (trunc K) (portsAt K v) e := by
  obtain ⟨w, hw, hx⟩ := he
  obtain ⟨h1, h2, -⟩ := mem_triangle hK hcub hw hx
  rw [mem_portsAt] at h1 h2
  simp only [Crosses, mem_portsAt, h1.1, h2.1, h1.2, h2.2, true_and]
  tauto

/-- The ports at a vertex of a cubic graph form an odd set of the truncation. -/
theorem isOddSet_portsAt (hK : K.WF) (hcub : K.IsCubic) {v : ℕ} (hv : v ∈ K.verts) :
    IsOddSet (trunc K) (portsAt K v) :=
  ⟨portsAt_nodup v, fun _ hp ↦ (List.mem_filter.1 hp).1,
    by rw [length_portsAt hK hcub hv]; decide⟩

open Classical in
/-- **A perfect matching of the truncation restricts to a `V(K)`-join**: at every vertex `v`, the
port edges in `M` at `v` form the cut of the three ports at `v`, which a perfect matching meets an
odd number of times. -/
theorem isVJoin_restrict (hK : K.WF) (hcub : K.IsCubic) {M : (trunc K).Edge → Prop}
    (hM : IsPerfectMatching (trunc K) M) : K.IsVJoin (restrict K M) := by
  intro v hv
  have h := odd_card_crosses_of_isPerfectMatching (trunc_wf hK hcub) hM
    (isOddSet_portsAt hK hcub hv)
  have hset : (univ.filter fun e ↦ M e ∧ Crosses (trunc K) (portsAt K v) e) =
      (univ.filter fun i ↦ restrict K M i ∧ K.Incident i v).map (portEmb K) := by
    refine Finset.ext fun e ↦ ?_
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, portEmb,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hMe, hc⟩
      rcases eq_portEdge_or e with ⟨i, rfl⟩ | ⟨-, hw⟩
      · exact ⟨i, ⟨hMe, (crosses_portEdge hK v i).1 hc⟩, rfl⟩
      · exact absurd hc (not_crosses_portsAt hK hcub v hw)
    · rintro ⟨i, ⟨hMi, hi⟩, rfl⟩
      exact ⟨hMi, (crosses_portEdge hK v i).2 hi⟩
  rw [hset, Finset.card_map] at h
  exact h

/-! ### Weights -/

theorem getD_truncCost (f : ℕ → ℕ) (j : ℕ) :
    (truncCost K f).getD j 0 = if j < K.edges.length then f j else 0 := by
  unfold truncCost
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.getElem?_replicate]
    split_ifs <;> rfl

open Classical in
/-- With costs vanishing on the triangle edges, the weight of an edge set of the truncation is the
weight of its restriction to the port edges. -/
theorem weight_truncCost (f : ℕ → ℕ) (M : (trunc K).Edge → Prop) :
    (trunc K).weight (truncCost K f) M = ∑ i ∈ univ.filter (restrict K M), f i := by
  unfold MGraph.weight
  have hsub : (univ.filter (restrict K M)).map (portEmb K) ⊆ univ.filter M := by
    intro e he
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, portEmb,
      Function.Embedding.coeFn_mk] at he ⊢
    obtain ⟨i, hi, rfl⟩ := he
    exact hi
  rw [← Finset.sum_subset hsub ?_, Finset.sum_map]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [portEmb, Function.Embedding.coeFn_mk, portEdge_val]
    rw [getD_truncCost]
    simp [i.isLt]
  · intro e he hne
    rw [getD_truncCost, ite_eq_right_iff]
    intro hlt
    refine absurd ?_ hne
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, portEmb,
      Function.Embedding.coeFn_mk]
    exact ⟨⟨e, hlt⟩, (Finset.mem_filter.1 he).2, Fin.ext rfl⟩

open Classical in
/-- The weight of the perfect matching of a join is the weight of the join. -/
theorem weight_joinMatching (f : ℕ → ℕ) (Q : K.Edge → Prop) :
    (trunc K).weight (truncCost K f) (joinMatching K Q) = ∑ i ∈ univ.filter Q, f i := by
  rw [weight_truncCost, restrict_joinMatching]

/-! ### Odd cuts of the truncation of a bridgeless graph -/

theorem crosses_iff (G : MGraph) (S : List ℕ) {e : G.Edge} {x : ℕ × ℕ} (h : G.ends e = x) :
    Crosses G S e ↔ (x.1 ∈ S ↔ x.2 ∉ S) := by
  rw [Crosses, h]

open Classical in
/-- If at most one edge of the truncation crosses `S`, the three ports at every vertex lie all in
`S` or all outside `S`. -/
theorem portsAt_mem_iff_of_subsingleton (hK : K.WF) (hcub : K.IsCubic) {S : List ℕ}
    (honly : ∀ e e' : (trunc K).Edge, Crosses (trunc K) S e → Crosses (trunc K) S e' → e = e')
    {w : ℕ} (hw : w ∈ K.verts) {p : ℕ} (hp : p ∈ portsAt K w) :
    p ∈ S ↔ (portsAt K w).getD 0 0 ∈ S := by
  obtain ⟨a, b, c, hl, hab, hac, hbc⟩ := portsAt_eq hK hcub hw
  have hx : ∀ y ∈ [(a, b), (a, c), (b, c)], ∃ e : (trunc K).Edge, (trunc K).ends e = y :=
    fun y hy ↦ exists_ends_eq hw (by rw [hl, triangle_cons]; exact hy)
  obtain ⟨e₁, h₁⟩ := hx (a, b) (by simp)
  obtain ⟨e₂, h₂⟩ := hx (a, c) (by simp)
  obtain ⟨e₃, h₃⟩ := hx (b, c) (by simp)
  have c₁ := crosses_iff (trunc K) S h₁
  have c₂ := crosses_iff (trunc K) S h₂
  have c₃ := crosses_iff (trunc K) S h₃
  have hends : ∀ {e e' : (trunc K).Edge} {x y : ℕ × ℕ}, (trunc K).ends e = x →
      (trunc K).ends e' = y → e = e' → x = y :=
    fun hx hy h ↦ hx.symm.trans ((congrArg (trunc K).ends h).trans hy)
  have n₁₂ : e₁ ≠ e₂ := fun h ↦ hbc (Prod.mk.inj (hends h₁ h₂ h)).2
  have n₁₃ : e₁ ≠ e₃ := fun h ↦ hab (Prod.mk.inj (hends h₁ h₃ h)).1
  have n₂₃ : e₂ ≠ e₃ := fun h ↦ hab (Prod.mk.inj (hends h₂ h₃ h)).1
  rw [hl] at hp ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  simp only [List.getD_cons_zero]
  simp only at c₁ c₂ c₃
  have hb : b ∈ S ↔ a ∈ S := by
    by_contra hne
    have x₁ : Crosses (trunc K) S e₁ := c₁.2 (by clear * - hne; tauto)
    by_cases hca : c ∈ S ↔ a ∈ S
    · exact n₁₃ (honly _ _ x₁ (c₃.2 (by clear * - hne hca; tauto)))
    · exact n₁₂ (honly _ _ x₁ (c₂.2 (by clear * - hca; tauto)))
  have hc : c ∈ S ↔ a ∈ S := by
    by_contra hne
    exact n₂₃ (honly _ _ (c₂.2 (by clear * - hne; tauto)) (c₃.2 (by clear * - hne hb; tauto)))
  rcases hp with rfl | rfl | rfl
  · exact Iff.rfl
  · exact hb
  · exact hc

open Classical in
/-- **Odd cuts of the truncation of a bridgeless cubic graph have at least three edges.** The cut
of an odd set is odd (the truncation is cubic). A single crossing edge would make every triangle
lie on one side, so it would be a port edge whose edge is a bridge of `K`. -/
theorem three_le_card_crosses (hK : K.WF) (hcub : K.IsCubic) (hbr : K.IsBridgeless)
    {S : List ℕ} (hS : IsOddSet (trunc K) S) :
    3 ≤ (univ.filter (Crosses (trunc K) S)).card := by
  have hodd := odd_card_crosses_of_isCubic (trunc_wf hK hcub) (trunc_isCubic hK hcub) hS
  by_contra hlt
  have h1 : (univ.filter (Crosses (trunc K) S)).card = 1 := by
    obtain ⟨k, hk⟩ := hodd
    rw [hk] at hlt ⊢
    omega
  obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h1
  have hmemf : ∀ e, Crosses (trunc K) S e ↔ e = f := fun e ↦ by
    have : e ∈ univ.filter (Crosses (trunc K) S) ↔ e ∈ ({f} : Finset _) := by rw [hf]
    simpa using this
  have honly : ∀ e e', Crosses (trunc K) S e → Crosses (trunc K) S e' → e = e' :=
    fun e e' he he' ↦ ((hmemf e).1 he).trans ((hmemf e').1 he').symm
  set P : ℕ → Prop := fun w ↦ (portsAt K w).getD 0 0 ∈ S with hP
  have hmono : ∀ w ∈ K.verts, ∀ p ∈ portsAt K w, (p ∈ S ↔ P w) :=
    fun w hw p hp ↦ portsAt_mem_iff_of_subsingleton hK hcub honly hw hp
  have hport : ∀ i : K.Edge,
      Crosses (trunc K) S (portEdge K i) ↔ (P (K.ends i).1 ↔ ¬ P (K.ends i).2) := by
    intro i
    have hi := i.isLt
    have h₁ : 2 * (i : ℕ) ∈ portsAt K (K.ends i).1 :=
      mem_portsAt.2 ⟨by omega, portVertex_two_mul i⟩
    have h₂ : 2 * (i : ℕ) + 1 ∈ portsAt K (K.ends i).2 :=
      mem_portsAt.2 ⟨by omega, portVertex_two_mul_add_one i⟩
    rw [crosses_iff (trunc K) S (ends_portEdge i), hmono _ (hK.fst_mem i) _ h₁,
      hmono _ (hK.snd_mem i) _ h₂]
  rcases eq_portEdge_or f with ⟨i₀, rfl⟩ | ⟨-, w, hw, hx⟩
  · have hagree : ∀ e, e ≠ i₀ → (P (K.ends e).1 ↔ P (K.ends e).2) := by
      intro e he
      have hnc : ¬ Crosses (trunc K) S (portEdge K e) :=
        fun hc ↦ he (portEdge_injective ((hmemf _).1 hc))
      rw [hport] at hnc
      tauto
    have hlink := hbr.2 i₀ _ (hK.fst_mem i₀) _ (hK.snd_mem i₀)
    have := MGraph.Linked.iff_of_forall hagree hlink
    have hc := (hport i₀).1 ((hmemf _).2 rfl)
    tauto
  · obtain ⟨h₁, h₂, -⟩ := mem_triangle hK hcub hw hx
    have hc := (hmemf f).2 rfl
    rw [Crosses, hmono w hw _ h₁, hmono w hw _ h₂] at hc
    tauto

end GraphicTSP.Matching
