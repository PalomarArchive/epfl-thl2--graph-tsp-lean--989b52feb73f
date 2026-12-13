module

public import GraphicTSP.Ring.Simplify
public import GraphicTSP.Block.Circle
public import GraphicTSP.Block.NetAlg
public import GraphicTSP.Block.CircleOwned
public import GraphicTSP.Mass.Combine

/-!
# The generic network, and at least three used sites (Lemma 6.11)

For a simplified configuration without remaining variable groups (in particular with at most two
used sites, §6.5), the generic network (Lemma 6.9(b)) is the circle network of `Block`
(`Circle.net`, Lemma 5.7) with every binary link as a chord between its two sites (coefficient
`C₁ − C₀`), and the fixed part and the costs `C₀` in the constant:

* `Ring.binNet`: the network, with rules (the circle rules of `Circle.net`, one two-state rule pair
  per binary link, one constant rule for the fixed part);
* `Ring.binNet_spec`: it is well formed, sound on the piece, bridgeless, with the incidences of
  the piece at coefficient `0`, and its value is `4k/3 + F' − 4/3` (Lemma 6.9(b));
* `Ring.binNet_thirds`, `Ring.binNet_owned`: its constants are in thirds and its auxiliary
  vertices `⟪cyc[i], i⟫` are owned by the cycle;
* `Ring.binNet_inc`, `Ring.binNet_aux`: its incidences are the input's, its auxiliary names are
  fresh names of the input's tag.

With at least three used sites (Lemma 6.11), the connector network `Ring.conNet` (Definition 6.10)
has the circle, one connector `⟪cyc[x], 1⟫` per used site `x` (joined to the circle vertex
`⟪cyc[x], 0⟫`), the binary links between connectors, and the variable groups with their links to
the connectors, with the affine cost of equation (6.2) (edges named by their indices):

* `Ring.conNet_value`: its value is `4k/3 + F' − 2`;
* `Ring.conH_noBridge`, `Ring.deg_kc`: its auxiliary graph has no bridge and degree three at the
  circle vertices of the used sites, so the 2/3 theorem (Theorem 2.13, `TwoThirdsSpec`, through
  `Net.minSel`) gives a selection of cost at most the value, of degree two at those vertices;
* `Ring.real51`: the closed solution of a selection: the circle with multiplicity one on selected
  edges and two on the others except at most two omitted ones (before `x`, and at `y` when the
  connector at `y` is selected), the binary links at their selected states, the attached
  realizations of the variable groups (in case (b) without the provision of one group), and the
  fixed part; `Ring.real51_size` bounds its size by the cost of the selection;
* `Ring.lemma51`, `Ring.lemma51_simplify`: the closed solution `Ring.closed51` lies inside the
  piece and is connected and even on it, of size at most `4k/3 + F' − 2`.

For the input itself, with its variable groups (Lemma 6.9(a), with `F' = F`), the generic network
`Ring.genNet` is the circle network of `Block` on the cycle, owned by the cycle, with the outer
incidences and the reversed links of the variable groups, combined with the groups by
`Mass.combine` (Definition 7.6); `Ring.genericRes` adds the closed solution computed by `Mass`:

* `Ring.GenOK`: the hypotheses of `IsRingAlg`'s correctness clause (owned variable groups whose
  auxiliary names avoid all link names and the incidence names of the piece);
* `Ring.GenOK.valid_genericRes`, `inc_genericRes`, `aux_genericRes`, `value_genericRes`
  (`4k/3 + F − 4/3`), `closed_genericRes`, `Ring.thirds_genericRes`, `owned_genericRes`;
* `Ring.res51`: the generic network with the closed solution of Lemma 6.11 for the simplified
  configuration; `Ring.GenOK.valid_res51` and `Ring.GenOK.ringOutcome_three`: with at least
  three used sites, the two candidates satisfy `RingOutcome` with `F' = F`.
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph RingIn

namespace Ring

variable {Gx : MGraph} {ri : RingIn}

/-! ### Delta lists and pointwise sums -/

/-- A list aligned with the host edges as a delta list. -/
def deltaOf (m : List ℕ) : List (ℕ × ℤ) :=
  (List.range m.length).map fun i ↦ (i, (m.getD i 0 : ℤ))

theorem deltaAt_range_map (f : ℕ → ℤ) (n i : ℕ) :
    deltaAt ((List.range n).map fun j ↦ (j, f j)) i = if i < n then f i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, deltaAt_append, ih]
    simp only [List.map_cons, List.map_nil, deltaAt_singleton]
    by_cases h1 : i < n
    · have h2 : n ≠ i := by omega
      have h3 : i < n + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
    · by_cases h2 : n = i
      · subst h2; simp
      · have h3 : ¬ i < n + 1 := by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]

theorem deltaAt_deltaOf (m : List ℕ) (i : ℕ) : deltaAt (deltaOf m) i = (m.getD i 0 : ℤ) := by
  rw [deltaOf, deltaAt_range_map]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by omega)]; rfl

theorem getD_addL {n : ℕ} {a b : List ℕ} (ha : a.length = n) (hb : b.length = n) (i : ℕ) :
    (addL n a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  by_cases hi : i < n
  · rw [addL, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  · rw [List.getD_eq_default _ _ (by rw [length_addL]; omega),
      List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

theorem map_getD_range {α β : Type*} (l : List α) (f : α → β) (d : α) :
    (List.range l.length).map (fun t ↦ f (l.getD t d)) = l.map f := by
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h₂)]

/-! ### Binary links with signal names -/

/-- The binary links with their signal names `freshName tag (k + t)`. -/
def binNames (tag k : ℕ) (bins : List Bin) : List (Bin × ℕ) :=
  (List.range bins.length).map fun t ↦ (bins.getD t Bin.dflt, freshName tag (k + t))

/-- The two-state rules of the binary links. -/
def binRules (L : List (Bin × ℕ)) : List Rule :=
  L.flatMap fun p ↦ Rule.twoState p.2 (deltaOf p.1.m0) (deltaOf p.1.m1)

/-- The realized binary links under `σ`, as a list aligned with the host edges. -/
def selBins (n : ℕ) (σ : ℕ → Bool) : List (Bin × ℕ) → List ℕ
  | [] => List.replicate n 0
  | p :: L => addL n (p.1.m (σ p.2)) (selBins n σ L)

theorem length_selBins (n : ℕ) (σ : ℕ → Bool) (L : List (Bin × ℕ)) :
    (selBins n σ L).length = n := by
  cases L <;> simp [selBins, length_addL]

theorem Bin.length_m {b : Bin} (hb : b.OK Gx ri) (β : Bool) : (b.m β).length = Gx.edges.length :=
  (hb.2.2.2.2.2.2 β).1

theorem evalRules_binRules {L : List (Bin × ℕ)} (hL : ∀ p ∈ L, p.1.OK Gx ri) (σ : ℕ → Bool)
    (i : ℕ) : evalRules (binRules L) σ i = ((selBins Gx.edges.length σ L).getD i 0 : ℤ) := by
  induction L with
  | nil =>
    simp only [binRules, List.flatMap_nil, evalRules_nil, selBins]
    by_cases hi : i < Gx.edges.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]; rfl
    · rw [List.getD_eq_default _ _ (by simpa using hi)]; rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    rw [binRules, List.flatMap_cons, evalRules_append, ← binRules,
      ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq), evalRules_twoState, selBins,
      getD_addL (Bin.length_m hp _) (length_selBins _ _ _)]
    cases σ p.2 <;> simp [deltaAt_deltaOf, Bin.m]

theorem selBins_spec {σ : ℕ → Bool} {L : List (Bin × ℕ)} (hL : ∀ p ∈ L, p.1.OK Gx ri) :
    (selBins Gx.edges.length σ L).sum = (L.map fun p ↦ p.1.C (σ p.2)).sum ∧
      Gx.InsideOn (Gx.mult (selBins Gx.edges.length σ L)) ri.W ∧
      (∀ v ∈ ri.W, v ∉ ri.cyc → Even (Gx.degOf (Gx.mult (selBins Gx.edges.length σ L)) v)) ∧
      (∀ i < ri.k, Gx.degOf (Gx.mult (selBins Gx.edges.length σ L)) (ri.pos i) % 2 =
        (L.filter fun p ↦ σ p.2 && (i == p.1.x || i == p.1.y)).length % 2) ∧
      AttOn Gx (Gx.mult (selBins Gx.edges.length σ L)) (L.flatMap fun p ↦ p.1.U) ri.cyc := by
  induction L with
  | nil =>
    simp only [selBins]
    obtain ⟨-, -, hin, hev, -⟩ := fixPiece_zero (Gx := Gx) (ri := ri)
    refine ⟨by simp, hin, fun v hv _ ↦ hev v hv, fun i hi ↦ ?_, fun u hu ↦ by simp at hu⟩
    have := Nat.even_iff.1 (hev _ (List.mem_append_left _ (pos_mem _ hi)))
    simpa using this
  | cons p L ih =>
    obtain ⟨hs, hin, hev, hpar, hatt⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨-, -, -, hUW, -, -, hβ⟩ := hL p List.mem_cons_self
    obtain ⟨hbl, hbin, hbev, hbpar, hbatt, -⟩ := hβ (σ p.2)
    have hsubW : p.1.U ++ ri.cyc ⊆ ri.W :=
      List.append_subset.2 ⟨hUW, List.subset_append_left _ _⟩
    simp only [selBins, mult_addL]
    refine ⟨?_, insideOn_add (insideOn_mono hbin hsubW) hin, fun v hv hvc ↦ ?_,
      fun i hi ↦ ?_, ?_⟩
    · rw [sum_addL hbl (length_selBins _ _ _), hs]; simp [Bin.C]
    · rw [MGraph.degOf_add]
      refine Even.add ?_ (hev v hv hvc)
      by_cases hvU : v ∈ p.1.U
      · exact hbev v hvU
      · rw [degOf_eq_zero_of_insideOn hbin (by simp [hvU, hvc])]; exact ⟨0, rfl⟩
    · rw [MGraph.degOf_add, Nat.add_mod, hbpar i hi, hpar i hi, List.filter_cons]
      cases (σ p.2 && (i == p.1.x || i == p.1.y))
      · simp
      · simp; omega
    · simp only [List.flatMap_cons]
      exact (hbatt.mono le_add_left_pos).append (hatt.mono le_add_right_pos)

/-! ### The network -/

/-- The circle vertex of position `i`: `⟪cyc[i], i⟫`, owned by the cycle vertex. -/
abbrev cv (ri : RingIn) (i : ℕ) : ℕ := Nat.pair (ri.pos i) i

/-- **The generic network** (Lemma 6.9(b)) of a configuration without variable groups: the
circle network of `Block` (vertices `cv i` owned by the cycle, edge names `Circle.name`,
constant `2k − 4`, coefficient `4/k − 1`), each binary link a chord between its sites (name
`freshName tag (k + t)`, coefficient `C₁ − C₀`), the fixed part and the costs `C₀` in the
constant, the incidences of the piece attached at their sites. -/
def binNet (ri : RingIn) (cf : Cfg) : Net where
  H := ⟨(List.range ri.k).map (cv ri),
    (List.range ri.k).map (fun i ↦ (cv ri i, cv ri ((i + 1) % ri.k))) ++
      (List.range cf.bins.length).map fun t ↦
        (cv ri (cf.bins.getD t Bin.dflt).x, cv ri (cf.bins.getD t Bin.dflt).y)⟩
  aux := Circle.names ri.tag 0 ri.k ++
    (List.range cf.bins.length).map fun t ↦ freshName ri.tag (ri.k + t)
  inc := ri.inc
  att := ri.inc.map fun j ↦ cv ri (ri.cyc.idxOf j.port)
  ext := ri.inc.map fun j ↦ extName j.edge
  c0 := 2 * (ri.k : ℚ) - 4 + cf.fixd.sum + (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum
  cAux := List.replicate ri.k (4 / (ri.k : ℚ) - 1) ++
    (List.range cf.bins.length).map fun t ↦
      ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0
  cExt := List.replicate ri.inc.length 0
  rules := Circle.rules ri.tag 0 ri.k ri.ces ++ binRules (binNames ri.tag ri.k cf.bins) ++
    [Rule.const (deltaOf cf.fixd)]

/-! ### Adding edges to a bridgeless graph -/

/-- Edges of a prefix graph link in the larger graph. -/
theorem linked_prefix {H K : MGraph} {rest : List (ℕ × ℕ)} (hK : K.edges = H.edges ++ rest)
    {S : H.Edge → Prop} {T : K.Edge → Prop}
    (hST : ∀ e : H.Edge, S e → ∀ h : e.val < K.edges.length, T ⟨e.val, h⟩) {a b : ℕ}
    (h : H.Linked S a b) : K.Linked T a b := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, hS, he⟩ := hab
    have hlt : e.val < K.edges.length := by rw [hK, List.length_append]; have := e.isLt; omega
    have hg : K.edges.getD e.val (0, 0) = H.edges.getD e.val (0, 0) := by
      rw [hK, List.getD_append _ _ _ _ e.isLt]
    have hends : K.ends ⟨e.val, hlt⟩ = (a, b) := by
      rw [ends_eq_getD]; change K.edges.getD e.val (0, 0) = (a, b)
      rw [hg, ← ends_eq_getD, he]
    exact Relation.EqvGen.rel _ _ ⟨⟨e.val, hlt⟩, hST e hS hlt, hends⟩
  | refl => exact MGraph.Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding edges on the same vertices keeps a graph bridgeless. -/
theorem bridgeless_append {H K : MGraph} {rest : List (ℕ × ℕ)} (hV : K.verts = H.verts)
    (hK : K.edges = H.edges ++ rest) (hH : H.IsBridgeless) : K.IsBridgeless := by
  refine ⟨fun u hu v hv ↦ linked_prefix hK (S := fun _ ↦ True) (fun _ _ _ ↦ trivial)
    (hH.1 u (hV ▸ hu) v (hV ▸ hv)), fun f u hu v hv ↦ ?_⟩
  by_cases hf : f.val < H.edges.length
  · exact linked_prefix hK (S := fun e ↦ e ≠ ⟨f.val, hf⟩)
      (fun e he h (heq : (⟨e.val, h⟩ : K.Edge) = f) ↦ he (Fin.ext (by
        have := congrArg Fin.val heq; exact this)))
      (hH.2 ⟨f.val, hf⟩ u (hV ▸ hu) v (hV ▸ hv))
  · exact linked_prefix hK (S := fun _ ↦ True)
      (fun e _ h (heq : (⟨e.val, h⟩ : K.Edge) = f) ↦ hf ((congrArg Fin.val heq) ▸ e.isLt))
      (hH.1 u (hV ▸ hu) v (hV ▸ hv))

/-! ### The generic network without variable groups -/

section binNet

variable {cf : Cfg}

theorem cv_injective (ri : RingIn) : Function.Injective (cv ri) :=
  fun _ _ h ↦ (Nat.pair_eq_pair.1 h).2

/-- The circle of a valid ring input satisfies the hypotheses of the circle network of `Block`. -/
theorem circleOK (hOK : ri.OK Gx) : Circle.OK Gx ri.cyc ri.ces ri.inc :=
  ⟨hOK.four_le, fun _ hi ↦ hOK.ce_lt hi, fun _ hi ↦ hOK.ce_ends hi, fun _ hj ↦ hOK.port_mem hj,
    hOK.incOK.1⟩

theorem binNames_ok (hcf : cf.OK Gx ri) : ∀ p ∈ binNames ri.tag ri.k cf.bins, p.1.OK Gx ri := by
  intro p hp
  simp only [binNames, List.mem_map, List.mem_range] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rw [List.getD_eq_getElem _ _ ht]
  exact hcf.2.2.2.2.2.1 _ (List.getElem_mem _)

theorem binNet_wf (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) : (binNet ri cf).WF := by
  have hk := hOK.four_le
  have hinj := cv_injective ri
  have hb : ∀ t < cf.bins.length, (cf.bins.getD t Bin.dflt).OK Gx ri := fun t ht ↦ by
    rw [List.getD_eq_getElem _ _ ht]; exact hcf.2.2.2.2.2.1 _ (List.getElem_mem _)
  refine ⟨⟨List.nodup_range.map hinj, ?_⟩, by simp [binNet, Circle.names],
    by simp [binNet], by simp [binNet], by simp [binNet], ?_, rfl, ?_⟩
  · intro q hq
    simp only [binNet, List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩,
        List.mem_map.2 ⟨_, List.mem_range.2 (Nat.mod_lt _ (by omega)), rfl⟩,
        fun h ↦ Circle.nx_ne (by omega) hi (hinj h).symm⟩
    · obtain ⟨hx, hy, hxy, -⟩ := hb t ht
      exact ⟨List.mem_map.2 ⟨_, List.mem_range.2 hx, rfl⟩,
        List.mem_map.2 ⟨_, List.mem_range.2 hy, rfl⟩, fun h ↦ hxy (hinj h)⟩
  · intro a ha
    simp only [binNet, List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact List.mem_map.2 ⟨_, List.mem_range.2 (idxOf_lt (hOK.port_mem hj)), rfl⟩
  · simp only [binNet, Circle.names]
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨List.nodup_range.map fun a b h ↦ by
          have := Circle.freshName_injective _ h; omega,
        List.nodup_range.map fun a b h ↦ by have := Circle.freshName_injective _ h; omega, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map, List.mem_range] at ha hb
      obtain ⟨i, hi, rfl⟩ := ha
      obtain ⟨t, -, rfl⟩ := hb
      have := Circle.freshName_injective _ hab
      omega
    · have : (ri.inc.map fun j ↦ extName j.edge) = (ri.inc.map Inc.edge).map extName := by
        rw [List.map_map]; rfl
      rw [this]
      exact hOK.incOK.1.map fun a b h ↦ by simp only [extName] at h; omega
    · intro a ha b hb hab
      simp only [List.mem_append, List.mem_map, List.mem_range] at ha hb
      obtain ⟨j, -, rfl⟩ := hb
      rcases ha with ⟨i, -, rfl⟩ | ⟨t, -, rfl⟩
      · exact Circle.freshName_ne_extName _ _ _ hab
      · exact Circle.freshName_ne_extName _ _ _ hab

theorem binNet_bridgeless (hOK : ri.OK Gx) : (binNet ri cf).H.IsBridgeless :=
  bridgeless_append (H := Circle.cycleGraph (cv ri) ri.k) rfl rfl
    (Circle.cycleGraph_bridgeless (k_pos hOK))

theorem realize_binNet (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (σ : ℕ → Bool) (i : ℕ) :
    (binNet ri cf).realize σ i = (∑ l ∈ range ri.k, if ri.ces.getD l 0 = i then
        (Circle.mult ri.k (Circle.sel ri.tag 0 σ) l : ℤ) else 0) +
      ((selBins Gx.edges.length σ (binNames ri.tag ri.k cf.bins)).getD i 0 : ℤ) +
      (cf.fixd.getD i 0 : ℤ) := by
  simp only [Net.realize, binNet]
  rw [evalRules_append, evalRules_append, Circle.evalRules_rules _ _ (k_pos hOK),
    evalRules_binRules (binNames_ok hcf), evalRules_const, deltaAt_deltaOf]

theorem realizeOn_binNet (hOK : ri.OK Gx) (hcf : cf.OK Gx ri) (σ : ℕ → Bool) :
    (binNet ri cf).realizeOn Gx σ =
      Circle.lift Gx ri.ces ri.k (Circle.mult ri.k (Circle.sel ri.tag 0 σ)) +
        Gx.mult (selBins Gx.edges.length σ (binNames ri.tag ri.k cf.bins)) + Gx.mult cf.fixd := by
  funext e
  simp only [Net.realizeOn, Pi.add_apply, Circle.lift, MGraph.mult]
  rw [realize_binNet hOK hcf]
  have : (∑ l ∈ range ri.k, if ri.ces.getD l 0 = e.val then
      (Circle.mult ri.k (Circle.sel ri.tag 0 σ) l : ℤ) else 0) =
      ((∑ l ∈ range ri.k, if ri.ces.getD l 0 = e.val then
        Circle.mult ri.k (Circle.sel ri.tag 0 σ) l else 0 : ℕ) : ℤ) := by
    push_cast; rfl
  rw [this, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]

/-- An even selection selects, at the circle vertex of position `p`, an even number of circle
edges, binary links and incidences. -/
theorem binNet_even_at {σ : ℕ → Bool} (hσ : (binNet ri cf).EvenSel σ) {p : ℕ} (hp : p < ri.k) :
    Even ((∑ i ∈ range ri.k, if (i = p ∨ (i + 1) % ri.k = p) ∧
        Circle.sel ri.tag 0 σ i = true then 1 else 0) +
      (∑ t ∈ range cf.bins.length, if ((cf.bins.getD t Bin.dflt).x = p ∨
        (cf.bins.getD t Bin.dflt).y = p) ∧ σ (freshName ri.tag (ri.k + t)) = true then 1 else 0) +
      ri.inc.countP (fun j ↦ ri.cyc.idxOf j.port == p && σ (extName j.edge))) := by
  have h := hσ (cv ri p) (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩)
  simp only [binNet, Circle.names] at h
  rw [List.zip_append (by simp), List.filter_append, List.length_append, List.zip_map',
    List.zip_map', List.zip_map', ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_map,
    List.countP_map, List.countP_map, Circle.countP_range, Circle.countP_range] at h
  refine (congrArg Even ?_).mp h
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        (cv_injective ri).eq_iff, Circle.sel]
      exact if_congr Iff.rfl rfl rfl
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        (cv_injective ri).eq_iff]
  · exact List.countP_congr fun j _ ↦ by
      simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq, (cv_injective ri).eq_iff]

theorem sum_at_two (hOK : ri.OK Gx) (f : ℕ → ℕ) {p : ℕ} (hp : p < ri.k) :
    (∑ i ∈ range ri.k, f i * ((if i = p then 1 else 0) +
      (if (i + 1) % ri.k = p then 1 else 0))) = f p + f (ri.pv p) := by
  have hne := pv_ne hOK hp
  have : ∀ i ∈ range ri.k, f i * ((if i = p then 1 else 0) +
      (if (i + 1) % ri.k = p then 1 else 0)) =
      (if i = p then f i else 0) + (if i = ri.pv p then f i else 0) := by
    intro i hi
    have e : (i + 1) % ri.k = p ↔ i = ri.pv p := nx_eq_iff (Finset.mem_range.1 hi) hp
    simp only [e]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hp, pv_lt hOK]

theorem ite_or_and (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (h : ¬ (A ∧ B)) :
    (if (A ∨ B) ∧ C then 1 else 0 : ℕ) =
      (if C then 1 else 0) * ((if A then 1 else 0) + (if B then 1 else 0)) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp_all

theorem sum_at_two' (hOK : ri.OK Gx) (y : ℕ → Bool) {p : ℕ} (hp : p < ri.k) :
    (∑ i ∈ range ri.k, if (i = p ∨ (i + 1) % ri.k = p) ∧ y i = true then 1 else 0) =
      (if y p then 1 else 0) + (if y (ri.pv p) then 1 else 0) := by
  rw [← sum_at_two hOK (fun i ↦ if y i then 1 else 0) hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne := pv_ne hOK hp
  have e : (i + 1) % ri.k = p ↔ i = ri.pv p := nx_eq_iff (Finset.mem_range.1 hi) hp
  rw [ite_or_and _ _ _ fun ⟨a, b⟩ ↦ hne ((e.1 b).symm.trans a)]

/-- The parity of the circle realization at position `p`: the selected circle edges there. -/
theorem circle_par (hOK : ri.OK Gx) (hG : Gx.WF) (y : ℕ → Bool) {p : ℕ} (hp : p < ri.k) :
    Gx.degOf (Circle.lift Gx ri.ces ri.k (Circle.mult ri.k y)) (ri.pos p) % 2 =
      ((if y p then 1 else 0) + (if y (ri.pv p) then 1 else 0)) % 2 := by
  have h := (circleOK hOK).degOf_lift hG (Circle.mult ri.k y) (ri.pos p)
  have hk : ri.k = ri.cyc.length := rfl
  rw [← hk] at h
  have e : ∀ i ∈ range ri.k, Circle.mult ri.k y i *
      ((if Circle.pos ri.cyc i = ri.pos p then 1 else 0) +
        (if Circle.pos ri.cyc ((i + 1) % ri.k) = ri.pos p then 1 else 0)) =
      Circle.mult ri.k y i * ((if i = p then 1 else 0) +
        (if (i + 1) % ri.k = p then 1 else 0)) := by
    intro i hi
    have e1 : Circle.pos ri.cyc i = ri.pos p ↔ i = p := pos_inj hOK (Finset.mem_range.1 hi) hp
    have e2 : Circle.pos ri.cyc ((i + 1) % ri.k) = ri.pos p ↔ (i + 1) % ri.k = p :=
      pos_inj hOK (Nat.mod_lt _ (k_pos hOK)) hp
    simp only [e1, e2]
  rw [Finset.sum_congr rfl e, sum_at_two hOK _ hp] at h
  rw [h, Nat.add_mod, Circle.mult_mod, Circle.mult_mod]
  split_ifs <;> omega

theorem cost_binNet (σ : ℕ → Bool) : (binNet ri cf).cost σ =
    2 * (ri.k : ℚ) - 4 + cf.fixd.sum + (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum +
      (4 / (ri.k : ℚ) - 1) * (List.range ri.k).countP (Circle.sel ri.tag 0 σ) +
      ((List.range cf.bins.length).map fun t ↦ if σ (freshName ri.tag (ri.k + t)) then
        ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0).sum := by
  simp only [Net.cost, binNet, Circle.names]
  have h1 := Circle.zip_replicate_map (List.range ri.k) (Circle.name ri.tag 0)
    (4 / (ri.k : ℚ) - 1)
  have h2 := Circle.zip_replicate_map ri.inc (fun j ↦ extName j.edge) 0
  rw [List.length_range] at h1
  rw [List.zip_append (by simp), List.map_append, List.sum_append, h1, h2, List.zip_map',
    List.map_map, List.map_map, List.map_map]
  have h3 : (ri.inc.map ((fun p : ℕ × ℚ ↦ if σ p.1 = true then p.2 else 0) ∘
      fun j ↦ (extName j.edge, (0 : ℚ)))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    simp
  rw [h3, add_zero]
  have h4 := Net.sum_map_ite_const (List.range ri.k) (fun i ↦ Circle.sel ri.tag 0 σ i = true)
    (4 / (ri.k : ℚ) - 1)
  simp only [Bool.decide_eq_true] at h4
  have h5 : ((List.range ri.k).map ((fun p : ℕ × ℚ ↦ if σ p.1 = true then p.2 else 0) ∘
      fun i ↦ (Circle.name ri.tag 0 i, 4 / (ri.k : ℚ) - 1))).sum =
      ((List.range ri.k).map fun i ↦ if Circle.sel ri.tag 0 σ i = true then
        4 / (ri.k : ℚ) - 1 else 0).sum := rfl
  rw [h5, h4]
  have h6 : ((List.range cf.bins.length).map ((fun p : ℕ × ℚ ↦ if σ p.1 = true then p.2 else 0) ∘
      fun t ↦ (freshName ri.tag (ri.k + t), ((cf.bins.getD t Bin.dflt).C1 : ℚ) -
        (cf.bins.getD t Bin.dflt).C0))).sum =
      ((List.range cf.bins.length).map fun t ↦ if σ (freshName ri.tag (ri.k + t)) then
        ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0).sum := rfl
  rw [h6]
  ring

theorem sum_C1_sub (l : List Bin) : 2 * (l.map fun b ↦ ((b.C1 : ℚ) - b.C0)).sum =
    3 * (l.map Bin.val).sum - 3 * (l.map fun b ↦ (b.C0 : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, Bin.val] at ih ⊢
    linarith

theorem value_binNet (hOK : ri.OK Gx) (hvars : cf.vars = []) :
    (binNet ri cf).value = 4 / 3 * ri.k + cf.F - 4 / 3 := by
  have hk : (0 : ℚ) < ri.k := by exact_mod_cast k_pos hOK
  simp only [Net.value, binNet, Cfg.F, hvars, List.map_nil, List.sum_nil, add_zero,
    List.sum_append, List.sum_replicate, nsmul_eq_mul]
  have e1 : (List.range cf.bins.length).map (fun t ↦ ((cf.bins.getD t Bin.dflt).C1 : ℚ) -
      (cf.bins.getD t Bin.dflt).C0) = cf.bins.map fun b ↦ (b.C1 : ℚ) - b.C0 :=
    map_getD_range cf.bins (fun b ↦ (b.C1 : ℚ) - b.C0) Bin.dflt
  have e2 := sum_C1_sub cf.bins
  have : (ri.k : ℚ) * (4 / ri.k - 1) = 4 - ri.k := by field_simp
  rw [e1, this]
  linarith

theorem binNames_U (cf : Cfg) :
    cf.bins.flatMap Bin.U ⊆ (binNames ri.tag ri.k cf.bins).flatMap fun p ↦ p.1.U := by
  intro u hu
  obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 hu
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hb
  refine List.mem_flatMap.2 ⟨(cf.bins.getD t Bin.dflt, freshName ri.tag (ri.k + t)), ?_, ?_⟩
  · exact List.mem_map.2 ⟨t, List.mem_range.2 ht, rfl⟩
  · rw [List.getD_eq_getElem _ _ ht]; exact hub

/-- The binary-link part of the parity at position `p`. -/
theorem binNames_par (cf : Cfg) (σ : ℕ → Bool) (p : ℕ) :
    ((binNames ri.tag ri.k cf.bins).filter fun q ↦ σ q.2 && (p == q.1.x || p == q.1.y)).length =
      ∑ t ∈ range cf.bins.length, if ((cf.bins.getD t Bin.dflt).x = p ∨
        (cf.bins.getD t Bin.dflt).y = p) ∧ σ (freshName ri.tag (ri.k + t)) = true then 1
        else 0 := by
  rw [binNames, List.filter_map, List.length_map, ← List.countP_eq_length_filter,
    Circle.countP_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact if_congr ⟨fun h ↦ ⟨h.2.imp Eq.symm Eq.symm, h.1⟩, fun h ↦ ⟨h.2, h.1.imp Eq.symm Eq.symm⟩⟩
    rfl rfl

/-- **Soundness of the generic network** without variable groups. -/
theorem binNet_sound (hOK : ri.OK Gx) (hG : Gx.WF) (hcf : cf.OK Gx ri) (hvars : cf.vars = []) :
    (binNet ri cf).Sound Gx ri.W := by
  intro σ hσ
  have hO := circleOK hOK
  have hL := binNames_ok hcf
  obtain ⟨hsum, hin, hev, hpar, hatt⟩ := selBins_spec (σ := σ) hL
  have hfix := hcf.fixPiece
  have hon := realizeOn_binNet hOK hcf σ
  have hk : ri.k = ri.cyc.length := rfl
  have hc0 : ∀ i, 0 ≤ ∑ l ∈ range ri.k, if ri.ces.getD l 0 = i then
      (Circle.mult ri.k (Circle.sel ri.tag 0 σ) l : ℤ) else 0 :=
    fun i ↦ Finset.sum_nonneg fun l _ ↦ by split_ifs <;> positivity
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [realize_binNet hOK hcf]
    have := hc0 i
    positivity
  · rw [realize_binNet hOK hcf]
    have h1 : (∑ l ∈ range ri.k, if ri.ces.getD l 0 = i then
        (Circle.mult ri.k (Circle.sel ri.tag 0 σ) l : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have := hOK.ce_lt (Finset.mem_range.1 hl)
        have hne : ri.ces.getD l 0 ≠ i := by unfold RingIn.ce at this; omega
        simp only [hne, ↓reduceIte]
    rw [h1, List.getD_eq_default _ _ (by rw [length_selBins]; exact hi),
      List.getD_eq_default _ _ (by rw [hcf.1]; exact hi)]
    rfl
  · rw [hon]
    exact insideOn_add (insideOn_add (insideOn_mono (hk ▸ hO.insideOn_lift _)
      (List.subset_append_left _ _)) hin) hfix.2.2.1
  · rw [hon]
    have hc : Gx.ConnOn (Circle.lift Gx ri.ces ri.k (Circle.mult ri.k (Circle.sel ri.tag 0 σ)))
        ri.cyc := hk ▸ hO.connOn_lift fun i i' _ _ h h' ↦ Circle.mult_eq_zero_unique h h'
    have hle1 : ∀ e, 0 < Circle.lift Gx ri.ces ri.k (Circle.mult ri.k (Circle.sel ri.tag 0 σ)) e →
        0 < (Circle.lift Gx ri.ces ri.k (Circle.mult ri.k (Circle.sel ri.tag 0 σ)) +
          Gx.mult (selBins Gx.edges.length σ (binNames ri.tag ri.k cf.bins)) +
          Gx.mult cf.fixd) e := fun e h ↦ le_add_left_pos e (le_add_left_pos e h)
    have hle2 : ∀ e, 0 < Gx.mult (selBins Gx.edges.length σ (binNames ri.tag ri.k cf.bins)) e →
        0 < (Circle.lift Gx ri.ces ri.k (Circle.mult ri.k (Circle.sel ri.tag 0 σ)) +
          Gx.mult (selBins Gx.edges.length σ (binNames ri.tag ri.k cf.bins)) +
          Gx.mult cf.fixd) e := fun e h ↦ le_add_left_pos e (le_add_right_pos e h)
    have hA := connOn_append_of_attOn (connOn_of_le hle1 hc)
      ((hatt.mono hle2).append (hfix.2.2.2.2.mono le_add_right_pos))
    refine connOn_of_subset hA fun v hv ↦ ?_
    have := hcf.2.2.2.2.2.2.2 hv
    rw [hvars] at this
    simp only [List.flatMap_nil, List.append_nil, List.mem_append] at this ⊢
    rcases this with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (binNames_U cf h))
  · rw [Net.oddAt_iff_countP rfl, hon, MGraph.degOf_add, MGraph.degOf_add]
    change _ ↔ ri.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) % 2 = 1
    by_cases hvc : v ∈ ri.cyc
    · obtain ⟨p, hp, rfl⟩ : ∃ p < ri.k, ri.pos p = v :=
        ⟨_, idxOf_lt hvc, pos_idxOf hvc⟩
      have h1 := circle_par hOK hG (Circle.sel ri.tag 0 σ) hp
      have h2 := hpar p hp
      have h3 := Nat.even_iff.1 (hfix.2.2.2.1 _ (List.mem_append_left _ (pos_mem _ hp)))
      have h4 := Nat.even_iff.1 (binNet_even_at hσ hp)
      rw [sum_at_two' hOK _ hp, binNames_par] at *
      have h5 : ri.inc.countP (fun j ↦ ri.cyc.idxOf j.port == p && σ (extName j.edge)) =
          ri.inc.countP (fun j ↦ j.port == ri.pos p && σ (extName j.edge)) := by
        refine List.countP_congr fun j hj ↦ ?_
        have := pos_beq hOK hp (hOK.port_mem hj)
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at this
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨a, b⟩; exact ⟨(this.2 a.symm).symm, b⟩
        · rintro ⟨a, b⟩; exact ⟨(this.1 a.symm).symm, b⟩
      rw [h5] at h4
      omega
    · have h1 : Gx.degOf (Circle.lift Gx ri.ces ri.k (Circle.mult ri.k (Circle.sel ri.tag 0 σ)))
          v = 0 := degOf_eq_zero_of_insideOn (hk ▸ hO.insideOn_lift _) hvc
      have h2 := Nat.even_iff.1 (hev v hv hvc)
      have h3 := Nat.even_iff.1 (hfix.2.2.2.1 v hv)
      have h4 : ri.inc.countP (fun j ↦ j.port == v && σ (extName j.edge)) = 0 := by
        rw [List.countP_eq_zero]
        intro j hj
        have : j.port ≠ v := fun h ↦ hvc (h ▸ hOK.port_mem hj)
        simp [this]
      rw [h1, h4]
      omega
  · rw [hon, MGraph.size_add, MGraph.size_add, size_mult (length_selBins _ _ _),
      size_mult hcf.1, hsum, cost_binNet]
    have hs := hO.size_lift (Circle.mult ri.k (Circle.sel ri.tag 0 σ))
    rw [← hk] at hs
    rw [hs]
    have hm := Circle.sum_mult_le hOK.four_le (Circle.sel ri.tag 0 σ)
    have hb : ((((binNames ri.tag ri.k cf.bins).map fun p ↦ p.1.C (σ p.2)).sum : ℕ) : ℚ) =
        (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum +
          ((List.range cf.bins.length).map fun t ↦ if σ (freshName ri.tag (ri.k + t)) then
            ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0).sum := by
      rw [← map_getD_range cf.bins (fun b ↦ (b.C0 : ℚ)) Bin.dflt, ← List.sum_map_add,
        binNames, List.map_map, Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun t _ ↦ ?_
      simp only [Function.comp_apply]
      cases σ (freshName ri.tag (ri.k + t)) <;> simp [Bin.C, Bin.m, Bin.C0, Bin.C1]
    push_cast at hb hm ⊢
    linarith

/-- **The generic network without variable groups** (Lemma 6.9(b)): well formed, sound on
the piece, bridgeless, the incidences of the piece at coefficient `0`, of value
`4k/3 + F' − 4/3`. -/
theorem binNet_spec (hOK : ri.OK Gx) (hG : Gx.WF) (hcf : cf.OK Gx ri) (hvars : cf.vars = []) :
    (binNet ri cf).WF ∧ (binNet ri cf).Sound Gx ri.W ∧ (binNet ri cf).H.IsBridgeless ∧
      IncOK Gx ri.W (binNet ri cf).inc ∧ (∀ c ∈ (binNet ri cf).cExt, 0 ≤ c) ∧
      (binNet ri cf).value = 4 / 3 * ri.k + cf.F - 4 / 3 := by
  refine ⟨binNet_wf hOK hcf, binNet_sound hOK hG hcf hvars, binNet_bridgeless hOK, hOK.incOK,
    fun c hc ↦ ?_, value_binNet hOK hvars⟩
  simp only [binNet, List.mem_replicate] at hc
  rw [hc.2]

/-! ### Denominators (for `Net.Thirds`) -/

theorem den_three_mul_intCast (z : ℤ) : (3 * (z : ℚ)).den = 1 := by
  rw [show (3 * (z : ℚ)) = ((3 * z : ℤ) : ℚ) by push_cast; ring]
  exact Rat.den_intCast _

/-- The constant of the generic network is an integer, hence a multiple of `1/3`. -/
theorem binNet_c0_thirds : (3 * (binNet ri cf).c0).den = 1 := by
  have : (binNet ri cf).c0 = ((2 * (ri.k : ℤ) - 4 + (cf.fixd.sum : ℤ) +
      (cf.bins.map fun b ↦ (b.C0 : ℤ)).sum : ℤ) : ℚ) := by
    simp only [binNet]
    push_cast
    simp only [List.map_map, Function.comp_def, Int.cast_natCast]
  rw [this]
  exact den_three_mul_intCast _

theorem binNet_cExt_thirds : ∀ q ∈ (binNet ri cf).cExt, (3 * q).den = 1 := by
  intro q hq
  simp only [binNet, List.mem_replicate] at hq
  rw [hq.2, mul_zero]
  rfl

/-- The auxiliary vertices of the generic network are owned by the cycle. -/
theorem binNet_owned : (binNet ri cf).Owned ri.W := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  rw [Nat.unpair_pair]
  exact List.mem_append_left _ (pos_mem _ (List.mem_range.1 hi))

theorem binNet_inc : (binNet ri cf).inc = ri.inc := rfl

/-- The auxiliary names of the generic network are fresh names of the input's tag. -/
theorem binNet_aux : ∀ s ∈ (binNet ri cf).aux, ∃ i, s = freshName ri.tag i := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨0 + i, rfl⟩
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨ri.k + t, rfl⟩

/-- The generic network is `Thirds`. -/
theorem binNet_thirds : (binNet ri cf).Thirds :=
  ⟨binNet_c0_thirds, binNet_cExt_thirds⟩

end binNet

/-! ### The connector network (Definition 6.10) -/

/-- The circle vertex `⟪cyc[i], 0⟫` of the connector network. -/
def kc (ri : RingIn) (i : ℕ) : ℕ := Nat.pair (ri.pos i) 0

/-- The connector vertex `⟪cyc[i], 1⟫` at the site `i`. -/
def kn (ri : RingIn) (i : ℕ) : ℕ := Nat.pair (ri.pos i) 1

/-- The site of a link: the position of its far end. -/
def site (ri : RingIn) (j : Inc) : ℕ := ri.cyc.idxOf j.far

/-- The chosen segment: the first one whose ends are not joined by a binary link. -/
def Cfg.j0 (cf : Cfg) (ri : RingIn) : ℕ :=
  firstIdx (fun j ↦ cf.bins.all fun b ↦ !b.spans (cf.seg ri j)) (cf.us ri).length

/-- The first end `x` of the chosen segment. -/
def Cfg.sx (cf : Cfg) (ri : RingIn) : ℕ := (cf.seg ri (cf.j0 ri)).1

/-- The second end `y` of the chosen segment. -/
def Cfg.sy (cf : Cfg) (ri : RingIn) : ℕ := (cf.seg ri (cf.j0 ri)).2

/-- A link to a site other than `x` and `y`. -/
def Cfg.far (cf : Cfg) (ri : RingIn) (j : Inc) : Bool :=
  site ri j != cf.sx ri && site ri j != cf.sy ri

/-- The designated link of a group: its first link to a site other than `x` and `y`. -/
def Cfg.dsg (cf : Cfg) (ri : RingIn) (g : Group) : ℕ :=
  firstIdx (fun t ↦ cf.far ri (g.net.inc.getD t ⟨0, 0, 0⟩)) g.net.inc.length

/-- The links of a group network as edges of the connector network. -/
def links (ri : RingIn) (N : Net) : List (ℕ × ℕ) :=
  (N.att.zip N.inc).map fun p ↦ (p.1, kn ri (site ri p.2))

/-- The block of a group: its auxiliary edges, then its links. -/
def blk (ri : RingIn) (g : Group) : List (ℕ × ℕ) := g.net.H.edges ++ links ri g.net

/-- The weights of the links: `cExt + 1`, less `2` on the designated link `d` (its provision). -/
def linkWd (N : Net) (d : ℕ) : List ℚ :=
  (List.range N.inc.length).map fun t ↦ N.cExt.getD t 0 + 1 - if t = d then 2 else 0

/-- The weights of the block of a group. -/
def blkW (cf : Cfg) (ri : RingIn) (g : Group) : List ℚ :=
  g.net.cAux ++ linkWd g.net (cf.dsg ri g)

/-- The auxiliary graph of the connector network: the circle, one connector per used site, the
binary links between connectors, and the groups with their links to the connectors. -/
def conH (ri : RingIn) (cf : Cfg) : MGraph :=
  ⟨(List.range ri.k).map (kc ri) ++ (cf.us ri).map (kn ri) ++
      cf.vars.flatMap fun g ↦ g.net.H.verts,
    (List.range ri.k).map (fun i ↦ (kc ri i, kc ri ((i + 1) % ri.k))) ++
      (cf.us ri).map (fun x ↦ (kc ri x, kn ri x)) ++
      cf.bins.map (fun b ↦ (kn ri b.x, kn ri b.y)) ++ cf.vars.flatMap (blk ri)⟩

/-- **The connector network** (Definition 6.10): edges named by their indices, without
incidences, with the affine cost of equation (6.2): `k + |J|` on the circle, `−2` on the first
missing edge of the segment `e` before `x` (coefficient `+1` on its last edge) and on the
connector at `y`, the binary links and the groups (with the provision of their designated
links), and the fixed part. -/
def conNet (ri : RingIn) (cf : Cfg) : Net where
  H := conH ri cf
  aux := List.range (conH ri cf).edges.length
  inc := []
  att := []
  ext := []
  c0 := (cf.fixd.sum : ℚ) + (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum +
    (cf.vars.map fun g ↦ g.net.c0 + 2).sum + 2 * ri.k - 2
  cAux := (List.range ri.k).map (fun i ↦ if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) ++
    (cf.us ri).map (fun x ↦ if x = cf.sy ri then (-2 : ℚ) else 0) ++
    cf.bins.map (fun b ↦ (b.C1 : ℚ) - b.C0) ++ cf.vars.flatMap (blkW cf ri)
  cExt := []
  rules := []

/-- The circle vertices at the used sites, where degree two is required. -/
def conD (ri : RingIn) (cf : Cfg) : List ℕ := (cf.us ri).map (kc ri)

/-- The hypotheses of Lemma 6.11 on a configuration: valid, simplified, at least three used
sites, the variable groups taken from the input (without repetition) with owned networks. -/
structure ConOK (Gx : MGraph) (ri : RingIn) (cf : Cfg) : Prop where
  ok : ri.OK Gx
  hcf : cf.OK Gx ri
  simple : cf.Simple ri
  three : 3 ≤ (cf.us ri).length
  sub : cf.vars.Sublist ri.gs
  own : ∀ g ∈ cf.vars, g.net.Owned g.U

section con

variable {cf : Cfg}

theorem unpair_kc (i : ℕ) : Nat.unpair (kc ri i) = (ri.pos i, 0) := Nat.unpair_pair _ _

theorem unpair_kn (i : ℕ) : Nat.unpair (kn ri i) = (ri.pos i, 1) := Nat.unpair_pair _ _

theorem kc_ne_kn (i j : ℕ) : kc ri i ≠ kn ri j := fun h ↦ by
  have := congrArg (fun v ↦ (Nat.unpair v).2) h
  simp [unpair_kc, unpair_kn] at this

theorem kc_inj (hOK : ri.OK Gx) {i j : ℕ} (hi : i < ri.k) (hj : j < ri.k) :
    kc ri i = kc ri j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrArg (fun v ↦ (Nat.unpair v).1) h
  simp only [unpair_kc] at this
  exact (pos_inj hOK hi hj).1 this

theorem kn_inj (hOK : ri.OK Gx) {i j : ℕ} (hi : i < ri.k) (hj : j < ri.k) :
    kn ri i = kn ri j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have := congrArg (fun v ↦ (Nat.unpair v).1) h
  simp only [unpair_kn] at this
  exact (pos_inj hOK hi hj).1 this

namespace ConOK

variable (h : ConOK Gx ri cf)
include h

theorem var {g : Group} (hg : g ∈ cf.vars) :
    g.var = true ∧ g.Valid Gx ri.cyc ∧ g.U ⊆ ri.W ∧ 3 ≤ (Cfg.sites ri g).length :=
  h.hcf.2.2.2.2.2.2.1 g hg

theorem valid {g : Group} (hg : g ∈ cf.vars) :
    g.U ≠ [] ∧ g.U.Nodup ∧ g.U ⊆ Gx.verts ∧ g.U.Disjoint ri.cyc ∧ g.net.WF ∧
      g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧ IncOK Gx g.U g.net.inc ∧
      (∀ j ∈ g.net.inc, j.far ∈ ri.cyc) ∧ g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected :=
  valid_var (h.var hg).2.1 (h.var hg).1

theorem wf {g : Group} (hg : g ∈ cf.vars) : g.net.WF := (h.valid hg).2.2.2.2.1

/-- The vertices of the variable groups are distinct. -/
theorem U_nodup : (cf.vars.flatMap Group.U).Nodup := by
  have := h.ok.W_nodup
  unfold RingIn.W at this
  exact (List.nodup_append.1 this).2.1.sublist (h.sub.flatMap _)

theorem U_disj_cyc {g : Group} (hg : g ∈ cf.vars) {v : ℕ} (hv : v ∈ g.U) : v ∉ ri.cyc :=
  fun hc ↦ (h.valid hg).2.2.2.1 hv hc

/-- The vertices of a group network are owned by the group, hence off the circle. -/
theorem own_mem {g : Group} (hg : g ∈ cf.vars) {v : ℕ} (hv : v ∈ g.net.H.verts) :
    (Nat.unpair v).1 ∈ g.U := h.own g hg v hv

theorem ne_kc {g : Group} (hg : g ∈ cf.vars) {v : ℕ} (hv : v ∈ g.net.H.verts) (i : ℕ)
    (hi : i < ri.k) : v ≠ kc ri i := by
  rintro rfl
  have := h.own_mem hg hv
  rw [unpair_kc] at this
  exact h.U_disj_cyc hg this (pos_mem _ hi)

theorem ne_kn {g : Group} (hg : g ∈ cf.vars) {v : ℕ} (hv : v ∈ g.net.H.verts) (i : ℕ)
    (hi : i < ri.k) : v ≠ kn ri i := by
  rintro rfl
  have := h.own_mem hg hv
  rw [unpair_kn] at this
  exact h.U_disj_cyc hg this (pos_mem _ hi)

/-- Distinct groups have disjoint vertex lists in their networks. -/
theorem verts_pairwise :
    cf.vars.Pairwise (Function.onFun List.Disjoint fun g ↦ g.net.H.verts) := by
  have hp := (List.nodup_flatMap.1 h.U_nodup).2
  refine List.Pairwise.imp_of_mem ?_ hp
  intro a b ha hb hab v hva hvb
  exact hab (h.own_mem ha hva) (h.own_mem hb hvb)

theorem site_lt {g : Group} (hg : g ∈ cf.vars) {j : Inc} (hj : j ∈ g.net.inc) :
    site ri j < ri.k :=
  idxOf_lt ((h.valid hg).2.2.2.2.2.2.2.2.1 j hj)

theorem site_mem_us {g : Group} (hg : g ∈ cf.vars) {j : Inc} (hj : j ∈ g.net.inc) :
    site ri j ∈ cf.us ri := by
  rw [mem_us_iff h.hcf]
  simp only [Cfg.used, List.mem_dedup, List.mem_append, List.mem_flatMap]
  refine Or.inr ⟨g, hg, ?_⟩
  simp only [Cfg.sites, List.mem_dedup, List.mem_map]
  exact ⟨j, hj, rfl⟩

end ConOK

theorem us_lt {x : ℕ} (hx : x ∈ cf.us ri) : x < ri.k := (mem_us.1 hx).1

/-! #### Well-formedness -/

theorem mem_links {N : Net} {p : ℕ × ℕ} (hp : p ∈ links ri N) :
    ∃ j ∈ N.inc, p.1 ∈ N.att ∧ p.2 = kn ri (site ri j) := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact ⟨q.2, (List.of_mem_zip hq).2, (List.of_mem_zip hq).1, rfl⟩

theorem length_links (N : Net) (hN : N.WF) : (links ri N).length = N.inc.length := by
  simp [links, hN.aligned.2.2.1]

theorem length_blk {g : Group} (hN : g.net.WF) :
    (blk ri g).length = g.net.H.edges.length + g.net.inc.length := by
  rw [blk, List.length_append, length_links _ hN]

theorem conH_wf (h : ConOK Gx ri cf) : (conH ri cf).WF := by
  have hOK := h.ok
  have hk := hOK.four_le
  refine ⟨?_, ?_⟩
  · refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact List.nodup_range.map_on fun a ha b hb hab ↦
        (kc_inj hOK (List.mem_range.1 ha) (List.mem_range.1 hb)).1 hab
    · exact (us_nodup cf).map_on fun a ha b hb hab ↦
        (kn_inj hOK (us_lt ha) (us_lt hb)).1 hab
    · intro a ha b hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact kc_ne_kn i j
    · exact List.nodup_flatMap.2 ⟨fun g hg ↦ (h.wf hg).1.1, h.verts_pairwise⟩
    · intro a ha b hb hab
      subst hab
      obtain ⟨g, hg, hv⟩ := List.mem_flatMap.1 hb
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact h.ne_kc hg hv i (List.mem_range.1 hi) rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        exact h.ne_kn hg hv i (us_lt hi) rfl
  · intro p hp
    simp only [conH, List.mem_append] at hp ⊢
    rcases hp with ((hp | hp) | hp) | hp
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      have hi' := List.mem_range.1 hi
      have hn : (i + 1) % ri.k < ri.k := Nat.mod_lt _ (by omega)
      refine ⟨Or.inl (Or.inl (List.mem_map.2 ⟨i, hi, rfl⟩)),
        Or.inl (Or.inl (List.mem_map.2 ⟨_, List.mem_range.2 hn, rfl⟩)), fun he ↦ ?_⟩
      exact Circle.nx_ne (by omega) hi' ((kc_inj hOK hi' hn).1 he).symm
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact ⟨Or.inl (Or.inl (List.mem_map.2 ⟨x, List.mem_range.2 (us_lt hx), rfl⟩)),
        Or.inl (Or.inr (List.mem_map.2 ⟨x, hx, rfl⟩)), kc_ne_kn x x⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hx, hy⟩ := bin_mem_us h.hcf hb
      obtain ⟨hxk, hyk, hxy, -⟩ := h.hcf.2.2.2.2.2.1 b hb
      exact ⟨Or.inl (Or.inr (List.mem_map.2 ⟨_, hx, rfl⟩)),
        Or.inl (Or.inr (List.mem_map.2 ⟨_, hy, rfl⟩)),
        fun he ↦ hxy ((kn_inj hOK hxk hyk).1 he)⟩
    · obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨h1, h2, h3⟩ := (h.wf hg).1.2 p hp
        exact ⟨Or.inr (List.mem_flatMap.2 ⟨g, hg, h1⟩), Or.inr (List.mem_flatMap.2 ⟨g, hg, h2⟩),
          h3⟩
      · obtain ⟨j, hj, h1, h2⟩ := mem_links hp
        have ha := (h.wf hg).2.2.2.2.2.1 _ h1
        refine ⟨Or.inr (List.mem_flatMap.2 ⟨g, hg, ha⟩),
          Or.inl (Or.inr (h2 ▸ List.mem_map.2 ⟨_, h.site_mem_us hg hj, rfl⟩)), ?_⟩
        rw [h2]
        exact h.ne_kn hg ha _ (h.site_lt hg hj)

theorem length_blkW {g : Group} (hN : g.net.WF) :
    (blkW cf ri g).length = (blk ri g).length := by
  rw [blkW, length_blk hN, List.length_append, hN.aligned.2.1]
  simp [linkWd]

theorem conNet_wf (h : ConOK Gx ri cf) : (conNet ri cf).WF := by
  refine ⟨conH_wf h, by simp [conNet], ?_, rfl, rfl, by simp [conNet], rfl, ?_⟩
  · simp only [conNet, conH, List.length_append, List.length_map, List.length_range,
      List.length_flatMap]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun g hg ↦ length_blkW (h.wf hg))
  · simp only [conNet, List.append_nil]
    exact List.nodup_range

/-! #### The chosen segment `xy` -/

theorem j0_lt (h : ConOK Gx ri cf) : cf.j0 ri < (cf.us ri).length := by
  obtain ⟨j, hj, hb⟩ := h.simple.2 h.three
  exact firstIdx_lt hj (List.all_eq_true.2 fun b hb' ↦ by simp [hb b hb'])

theorem j0_spans (h : ConOK Gx ri cf) : ∀ b ∈ cf.bins, b.spans (cf.seg ri (cf.j0 ri)) = false := by
  intro b hb
  have h2 : (!b.spans (cf.seg ri (cf.j0 ri))) = true :=
    List.all_eq_true.1 (firstIdx_true (j0_lt h)) b hb
  simpa using h2

theorem us_pos (h : ConOK Gx ri cf) : 0 < (cf.us ri).length := by have := h.three; omega

theorem sx_mem (h : ConOK Gx ri cf) : cf.sx ri ∈ cf.us ri := getD_mem' 0 (j0_lt h)

theorem sy_mem (h : ConOK Gx ri cf) : cf.sy ri ∈ cf.us ri :=
  getD_mem' 0 (Nat.mod_lt _ (us_pos h))

theorem sx_lt (h : ConOK Gx ri cf) : cf.sx ri < ri.k := us_lt (sx_mem h)

theorem sy_lt (h : ConOK Gx ri cf) : cf.sy ri < ri.k := us_lt (sy_mem h)

theorem sx_ne_sy (h : ConOK Gx ri cf) : cf.sx ri ≠ cf.sy ri := by
  have h3 := h.three
  have hj := j0_lt h
  intro he
  have hi := (us_getD_inj cf hj (Nat.mod_lt _ (us_pos h))).1 he
  rcases Nat.lt_or_ge (cf.j0 ri + 1) (cf.us ri).length with h1 | h1
  · rw [Nat.mod_eq_of_lt h1] at hi; omega
  · have h2 : cf.j0 ri + 1 = (cf.us ri).length := by omega
    rw [h2, Nat.mod_self] at hi; omega

/-- The used sites increase strictly. -/
theorem us_lt_iff {a b : ℕ} (ha : a < (cf.us ri).length) (hb : b < (cf.us ri).length) :
    (cf.us ri).getD a 0 < (cf.us ri).getD b 0 ↔ a < b := by
  have hs : (cf.us ri).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
  constructor
  · intro hlt
    by_contra hc
    rcases Nat.lt_or_ge b a with h1 | h1
    · exact absurd (List.pairwise_iff_getElem.1 hs b a hb ha h1) (by omega)
    · have : a = b := by omega
      subst this; omega
  · intro hlt
    exact List.pairwise_iff_getElem.1 hs a b ha hb hlt

/-- The offset of a position from `x`, along the circle. -/
def Cfg.offx (cf : Cfg) (ri : RingIn) (p : ℕ) : ℕ := (p + ri.k - cf.sx ri) % ri.k

theorem offx_add (h : ConOK Gx ri cf) {p : ℕ} (hp : p < ri.k) :
    (cf.sx ri + cf.offx ri p) % ri.k = p := by
  have hx := sx_lt h
  unfold Cfg.offx
  rw [Nat.add_mod_mod, show cf.sx ri + (p + ri.k - cf.sx ri) = p + ri.k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hp]

theorem offx_lt (h : ConOK Gx ri cf) (p : ℕ) : cf.offx ri p < ri.k :=
  Nat.mod_lt _ (k_pos h.ok)

theorem offx_of_add (h : ConOK Gx ri cf) {t : ℕ} (ht : t < ri.k) :
    cf.offx ri ((cf.sx ri + t) % ri.k) = t := by
  have hx := sx_lt h
  unfold Cfg.offx
  rcases Nat.lt_or_ge (cf.sx ri + t) ri.k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, show cf.sx ri + t + ri.k - cf.sx ri = t + ri.k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have e1 : (cf.sx ri + t) % ri.k = cf.sx ri + t - ri.k := by
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
    rw [e1, show cf.sx ri + t - ri.k + ri.k - cf.sx ri = t by omega, Nat.mod_eq_of_lt ht]

theorem offx_sx (h : ConOK Gx ri cf) : cf.offx ri (cf.sx ri) = 0 := by
  have := offx_of_add h (t := 0) (k_pos h.ok)
  rwa [Nat.add_zero, Nat.mod_eq_of_lt (sx_lt h)] at this

theorem offx_inj (h : ConOK Gx ri cf) {p q : ℕ} (hp : p < ri.k) (hq : q < ri.k)
    (he : cf.offx ri p = cf.offx ri q) : p = q := by
  rw [← offx_add h hp, ← offx_add h hq, he]

theorem offx_of_ge (h : ConOK Gx ri cf) {p : ℕ} (hp : p < ri.k) (hxp : cf.sx ri ≤ p) :
    cf.offx ri p = p - cf.sx ri := by
  unfold Cfg.offx
  rw [show p + ri.k - cf.sx ri = (p - cf.sx ri) + ri.k by have := sx_lt h; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (show p - cf.sx ri < ri.k by omega)]

theorem offx_of_lt (h : ConOK Gx ri cf) {p : ℕ} (hpx : p < cf.sx ri) :
    cf.offx ri p = p + ri.k - cf.sx ri := by
  unfold Cfg.offx
  exact Nat.mod_eq_of_lt (show p + ri.k - cf.sx ri < ri.k by have := sx_lt h; omega)

/-- **No used site inside the segment `xy`.** -/
theorem not_used_inside (h : ConOK Gx ri cf) {p : ℕ} (hp : p < ri.k) (h0 : 0 < cf.offx ri p)
    (h1 : cf.offx ri p < cf.offx ri (cf.sy ri)) : p ∉ cf.us ri := by
  intro hpu
  have hn := h.three
  have hj := j0_lt h
  obtain ⟨m, hm, hpm⟩ := List.getElem_of_mem hpu
  have hpm' : (cf.us ri).getD m 0 = p := by rw [List.getD_eq_getElem _ _ hm]; exact hpm
  have hx := sx_lt h
  have hy := sy_lt h
  have hsx : cf.sx ri = (cf.us ri).getD (cf.j0 ri) 0 := rfl
  have hsy : cf.sy ri = (cf.us ri).getD ((cf.j0 ri + 1) % (cf.us ri).length) 0 := rfl
  have hpx0 : p ≠ cf.sx ri := fun he ↦ by rw [he, offx_sx h] at h0; omega
  rcases Nat.lt_or_ge (cf.j0 ri + 1) (cf.us ri).length with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at hsy
    have hxy' : cf.sx ri < cf.sy ri := by rw [hsx, hsy]; exact (us_lt_iff hj hl).2 (by omega)
    rw [offx_of_ge h hy hxy'.le] at h1
    rcases Nat.lt_or_ge p (cf.sx ri) with hpx | hpx
    · rw [offx_of_lt h hpx] at h1
      omega
    · rw [offx_of_ge h hp hpx] at h1
      have a1 := (us_lt_iff hj hm).1 (by rw [← hsx, hpm']; omega)
      have a2 := (us_lt_iff hm hl).1 (by rw [← hsy, hpm']; omega)
      omega
  · have hl' : cf.j0 ri + 1 = (cf.us ri).length := by omega
    rw [hl', Nat.mod_self] at hsy
    have hyx : cf.sy ri < cf.sx ri := by
      rw [hsx, hsy]; exact (us_lt_iff (us_pos h) hj).2 (by omega)
    rw [offx_of_lt h hyx] at h1
    rcases Nat.lt_or_ge p (cf.sx ri) with hpx | hpx
    · rw [offx_of_lt h hpx] at h1
      have := (us_lt_iff hm (us_pos h)).1 (by rw [← hsy, hpm']; omega)
      omega
    · have := (us_lt_iff hj hm).1 (by rw [← hsx, hpm']; omega)
      omega

/-- The designated link of a variable group goes to a site other than `x` and `y`. -/
theorem dsg_lt (h : ConOK Gx ri cf) {g : Group} (hg : g ∈ cf.vars) :
    cf.dsg ri g < g.net.inc.length := by
  by_contra hc
  have hc' : g.net.inc.length ≤
      firstIdx (fun t ↦ cf.far ri (g.net.inc.getD t ⟨0, 0, 0⟩)) g.net.inc.length := by
    unfold Cfg.dsg at hc; omega
  have hall : ∀ t < g.net.inc.length, cf.far ri (g.net.inc.getD t ⟨0, 0, 0⟩) = false :=
    fun t ht ↦ firstIdx_min (lt_of_lt_of_le ht hc')
  have hsub : Cfg.sites ri g ⊆ [cf.sx ri, cf.sy ri] := by
    intro s hs
    simp only [Cfg.sites, List.mem_dedup, List.mem_map] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hj
    have := hall t ht
    rw [List.getD_eq_getElem _ _ ht] at this
    simp only [Cfg.far, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact this.imp id id
  have h4 : (Cfg.sites ri g).length ≤ [cf.sx ri, cf.sy ri].length :=
    (List.subperm_of_subset (List.nodup_dedup _) hsub).length_le
  have h3 := (h.var hg).2.2.2
  simp only [List.length_cons, List.length_nil] at h4
  omega

theorem dsg_far (h : ConOK Gx ri cf) {g : Group} (hg : g ∈ cf.vars) :
    cf.far ri (g.net.inc.getD (cf.dsg ri g) ⟨0, 0, 0⟩) = true :=
  firstIdx_true (dsg_lt h hg)

/-! #### The value -/

theorem sum_flatMap' {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a ↦ (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem sum_linkWd {N : Net} (hN : N.WF) {d : ℕ} (hd : d < N.inc.length) :
    (linkWd N d).sum = N.cExt.sum + N.inc.length - 2 := by
  have hlen : N.cExt.length = N.inc.length := hN.aligned.2.2.2.2
  rw [linkWd, Circle.list_sum_range]
  have : ∀ t ∈ range N.inc.length, N.cExt.getD t 0 + 1 - (if t = d then (2 : ℚ) else 0) =
      N.cExt.getD t 0 + 1 - (if d = t then 2 else 0) := fun t _ ↦ by
    by_cases ht : t = d
    · subst ht; simp
    · simp [ht, Ne.symm ht]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, ← hlen, sum_range_getD]
  simp only [Finset.mem_range, hlen, hd, ↓reduceIte, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]

theorem conNet_value (h : ConOK Gx ri cf) :
    (conNet ri cf).value = 4 / 3 * ri.k + cf.F - 2 := by
  have hx := sx_lt h
  have h1 : ((List.range ri.k).map (fun i ↦ if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1)).sum =
      2 - ri.k := by
    rw [Circle.list_sum_range]
    have : ∀ i ∈ range ri.k, (if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) =
        -1 + if ri.pv (cf.sx ri) = i then 2 else 0 := fun i _ ↦ by
      by_cases hi : i = ri.pv (cf.sx ri)
      · subst hi; norm_num
      · simp [hi, Ne.symm hi]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_range, pv_lt h.ok, ↓reduceIte, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have h2 : ((cf.us ri).map (fun x ↦ if x = cf.sy ri then (-2 : ℚ) else 0)).sum = -2 := by
    have e : (cf.us ri).map (fun x ↦ if x = cf.sy ri then (-2 : ℚ) else 0) =
        (cf.us ri).map (fun x ↦ if cf.sy ri = x then (-2 : ℚ) else 0) :=
      List.map_congr_left fun x _ ↦ by by_cases hx : x = cf.sy ri <;> simp [hx, eq_comm]
    rw [e, Net.sum_map_ite_eq (us_nodup (ri := ri) cf)]
    simp [sy_mem h]
  have h3 : (cf.vars.flatMap (blkW cf ri)).sum =
      (cf.vars.map fun g ↦ g.net.cAux.sum + g.net.cExt.sum + (g.net.inc.length : ℚ) - 2).sum := by
    rw [sum_flatMap']
    congr 1
    refine List.map_congr_left fun g hg ↦ ?_
    rw [blkW, List.sum_append, sum_linkWd (h.wf hg) (dsg_lt h hg)]
    ring
  have hF : cf.F = (cf.fixd.sum : ℚ) + (cf.bins.map Bin.val).sum +
      (cf.vars.map fun g ↦ g.net.c0 + 2 / 3 * (g.net.cAux.sum + g.net.cExt.sum) +
        2 / 3 * ((g.net.inc.length : ℚ) + 1)).sum := by
    rw [Cfg.F]
    congr 1
    exact congrArg List.sum (List.map_congr_left fun g hg ↦ charge_var (h.var hg).1)
  have hb : (cf.bins.map Bin.val).sum = (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum +
      2 / 3 * (cf.bins.map fun b ↦ (b.C1 : ℚ) - b.C0).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun b _ ↦ by rw [Bin.val]; ring)
  have hv : (cf.vars.map fun g ↦ g.net.c0 + 2 / 3 * (g.net.cAux.sum + g.net.cExt.sum) +
      2 / 3 * ((g.net.inc.length : ℚ) + 1)).sum = (cf.vars.map fun g ↦ g.net.c0 + 2).sum +
      2 / 3 * (cf.vars.map fun g ↦
        g.net.cAux.sum + g.net.cExt.sum + (g.net.inc.length : ℚ) - 2).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun g _ ↦ by ring)
  simp only [Net.value, conNet, List.sum_append, h1, h2, h3, List.sum_nil, add_zero]
  rw [hF, hb, hv]
  ring

/-! #### Edges of the connector network by index -/

/-- A default group. -/
def gdflt : Group := ⟨false, [], ⟨⟨[], []⟩, [], [], [], [], 0, [], [], []⟩, []⟩

/-- The offset of the block of the variable group `t` among the group blocks. -/
def pre (ri : RingIn) (cf : Cfg) (t : ℕ) : ℕ :=
  ((cf.vars.take t).map fun g ↦ (blk ri g).length).sum

/-- The index of the first edge of the block of the variable group `t`. -/
def goff (ri : RingIn) (cf : Cfg) (t : ℕ) : ℕ :=
  ri.k + (cf.us ri).length + cf.bins.length + pre ri cf t

theorem cntInc_zero {E : List (ℕ × ℕ)} {v : ℕ} (hE : ∀ p ∈ E, p.1 ≠ v ∧ p.2 ≠ v)
    (l : List Bool) (off : ℕ) : cntInc E l off v = 0 := by
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have := hE _ (getD_mem' (0, 0) (Finset.mem_range.1 hi))
  rw [beq_eq_false_iff_ne.2 this.1, beq_eq_false_iff_ne.2 this.2]
  rfl

theorem cntInc_flatMap {α : Type*} (L : List α) (f : α → List (ℕ × ℕ)) (d : α) (l : List Bool)
    (off v : ℕ) : cntInc (L.flatMap f) l off v = ∑ t ∈ range L.length,
      cntInc (f (L.getD t d)) l (off + ((L.take t).map fun a ↦ (f a).length).sum) v := by
  induction L generalizing off with
  | nil => simp [cntInc]
  | cons a L ih =>
    rw [List.flatMap_cons, cntInc_append, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
      List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
    ring

theorem cntInc_congr {E E' : List (ℕ × ℕ)} {v : ℕ} (hlen : E.length = E'.length)
    (h : ∀ i < E.length, ((E.getD i (0, 0)).1 == v || (E.getD i (0, 0)).2 == v) =
      ((E'.getD i (0, 0)).1 == v || (E'.getD i (0, 0)).2 == v)) (l : List Bool) (off : ℕ) :
    cntInc E l off v = cntInc E' l off v := by
  unfold cntInc
  rw [← hlen]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

theorem getD_flatMap {α β : Type*} (L : List α) (f : α → List β) (d : α) (b : β) {t i : ℕ}
    (ht : t < L.length) (hi : i < (f (L.getD t d)).length) :
    (L.flatMap f).getD (((L.take t).map fun a ↦ (f a).length).sum + i) b =
      (f (L.getD t d)).getD i b := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a L ih =>
    rw [List.flatMap_cons]
    cases t with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.getD_cons_zero]
      simp only [List.getD_cons_zero] at hi
      exact List.getD_append _ _ _ _ hi
    | succ t =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]
      simp only [List.getD_cons_succ] at hi
      rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      exact ih (by simpa using ht) hi

theorem length_flatMap_pre {α : Type*} (L : List α) (f : α → List (ℕ × ℕ)) {t : ℕ}
    (ht : t < L.length) (d : α) :
    ((L.take t).map fun a ↦ (f a).length).sum + (f (L.getD t d)).length ≤
      (L.flatMap f).length := by
  induction L generalizing t with
  | nil => simp at ht
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append]
    cases t with
    | zero => simp
    | succ t =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ]
      have := ih (t := t) (by simpa using ht)
      omega

theorem exists_block {α : Type*} (L : List α) (f : α → List (ℕ × ℕ)) (d : α) {m : ℕ}
    (hm : m < (L.flatMap f).length) : ∃ t < L.length, ∃ i < (f (L.getD t d)).length,
      m = ((L.take t).map fun a ↦ (f a).length).sum + i := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a L ih =>
    rw [List.flatMap_cons, List.length_append] at hm
    rcases Nat.lt_or_ge m (f a).length with h1 | h1
    · exact ⟨0, by simp, m, by simpa using h1, by simp⟩
    · obtain ⟨t, ht, i, hi, he⟩ := ih (m := m - (f a).length) (by omega)
      refine ⟨t + 1, by simpa using ht, i, by simpa using hi, ?_⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      omega

section edges

variable {cf : Cfg}

theorem length_conH (cf : Cfg) : (conH ri cf).edges.length =
    ri.k + (cf.us ri).length + cf.bins.length + (cf.vars.flatMap (blk ri)).length := by
  simp [conH, Nat.add_assoc]

theorem cnt_split (cf : Cfg) (l : List Bool) (v : ℕ) :
    cntInc (conH ri cf).edges l 0 v =
      cntInc ((List.range ri.k).map fun i ↦ (kc ri i, kc ri ((i + 1) % ri.k))) l 0 v +
      cntInc ((cf.us ri).map fun x ↦ (kc ri x, kn ri x)) l ri.k v +
      cntInc (cf.bins.map fun b ↦ (kn ri b.x, kn ri b.y)) l
        (ri.k + (cf.us ri).length) v +
      cntInc (cf.vars.flatMap (blk ri)) l (ri.k + (cf.us ri).length + cf.bins.length) v := by
  change cntInc (_ ++ _ ++ _ ++ _) l 0 v = _
  rw [cntInc_append, cntInc_append, cntInc_append]
  simp only [List.length_map, List.length_range, Nat.zero_add, List.length_append]

theorem cnt_groups (cf : Cfg) (l : List Bool) (v : ℕ) :
    cntInc (cf.vars.flatMap (blk ri)) l (ri.k + (cf.us ri).length + cf.bins.length) v =
      ∑ t ∈ range cf.vars.length, cntInc (blk ri (cf.vars.getD t gdflt)) l (goff ri cf t) v := by
  rw [cntInc_flatMap _ _ gdflt]
  rfl

theorem blk_getD (g : Group) (hN : g.net.WF) {i : ℕ} (hi : i < (blk ri g).length) :
    (blk ri g).getD i (0, 0) = if i < g.net.H.edges.length then g.net.H.edges.getD i (0, 0)
      else (g.net.att.getD (i - g.net.H.edges.length) 0,
        kn ri (site ri (g.net.inc.getD (i - g.net.H.edges.length) ⟨0, 0, 0⟩))) := by
  rw [length_blk hN] at hi
  have hatt := hN.aligned.2.2.1
  unfold blk
  split_ifs with h1
  · exact List.getD_append _ _ _ _ h1
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have ht : i - g.net.H.edges.length < g.net.att.length := by omega
    rw [links, List.getD_eq_getElem _ _ (by simp [hatt]; omega), List.getElem_map,
      List.getElem_zip, List.getD_eq_getElem _ _ ht,
      List.getD_eq_getElem _ _ (by omega)]

/-- The block of a group counts at the vertices of its network as `closeAt` does. -/
theorem cnt_blk_closeAt (h : ConOK Gx ri cf) {g : Group} (hg : g ∈ cf.vars) {v : ℕ}
    (hv : v ∈ g.net.H.verts) (l : List Bool) (off : ℕ) :
    cntInc (blk ri g) l off v = cntInc g.net.closeAt.edges l off v := by
  have hN := h.wf hg
  have hatt := hN.aligned.2.2.1
  have hlen : (blk ri g).length = g.net.closeAt.edges.length := by
    rw [length_blk hN, closeAt_eq]; simp [hatt]
  refine cntInc_congr hlen (fun i hi ↦ ?_) l off
  rw [blk_getD g hN hi, closeAt_getD hN]
  rw [length_blk hN] at hi
  split_ifs with h1
  · rfl
  · have hr : (root g.net == v) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; exact root_not_mem hv
    have hk : (kn ri (site ri (g.net.inc.getD (i - g.net.H.edges.length) ⟨0, 0, 0⟩)) == v) =
        false := by
      rw [beq_eq_false_iff_ne]
      intro he
      have hj := getD_mem' (⟨0, 0, 0⟩ : Inc) (show i - g.net.H.edges.length < g.net.inc.length
        by omega)
      exact h.ne_kn hg hv _ (h.site_lt hg hj) he.symm
    rw [hr, hk]

theorem cnt_kc (h : ConOK Gx ri cf) {p : ℕ} (hp : p < ri.k) (l : List Bool) :
    cntInc (conH ri cf).edges l 0 (kc ri p) =
      (if l.getD p false then 1 else 0) + (if l.getD (ri.pv p) false then 1 else 0) +
      if p ∈ cf.us ri then (if l.getD (ri.k + (cf.us ri).idxOf p) false then 1 else 0)
      else 0 := by
  have hOK := h.ok
  have hk := hOK.four_le
  rw [cnt_split]
  have h3 : cntInc (cf.bins.map fun b ↦ (kn ri b.x, kn ri b.y)) l
      (ri.k + (cf.us ri).length) (kc ri p) = 0 :=
    cntInc_zero (fun q hq ↦ by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hq
      exact ⟨(kc_ne_kn _ _).symm, (kc_ne_kn _ _).symm⟩) _ _
  have h4 : cntInc (cf.vars.flatMap (blk ri)) l (ri.k + (cf.us ri).length + cf.bins.length)
      (kc ri p) = 0 := by
    refine cntInc_zero (fun q hq ↦ ?_) _ _
    obtain ⟨g, hg, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, -⟩ := (h.wf hg).1.2 q hq
      exact ⟨h.ne_kc hg h1 p hp, h.ne_kc hg h2 p hp⟩
    · obtain ⟨j, hj, h1, h2⟩ := mem_links hq
      exact ⟨h.ne_kc hg ((h.wf hg).2.2.2.2.2.1 _ h1) p hp, h2 ▸ (kc_ne_kn _ _).symm⟩
  rw [h3, h4]
  simp only [Nat.add_zero]
  congr 1
  · unfold cntInc
    rw [List.length_map, List.length_range]
    have : ∀ i ∈ range ri.k, (if ((((List.range ri.k).map fun i ↦
        (kc ri i, kc ri ((i + 1) % ri.k))).getD i (0, 0)).1 == kc ri p ||
        (((List.range ri.k).map fun i ↦ (kc ri i, kc ri ((i + 1) % ri.k))).getD i
          (0, 0)).2 == kc ri p) && l.getD (0 + i) false then 1 else 0) =
        (if p = i then (if l.getD p false then 1 else 0) else 0) +
          (if ri.pv p = i then (if l.getD (ri.pv p) false then 1 else 0) else 0) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hn : (i + 1) % ri.k < ri.k := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range,
        Nat.zero_add]
      have e1 : (kc ri i == kc ri p) = (i == p) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact kc_inj hOK hi' hp
      have e2 : (kc ri ((i + 1) % ri.k) == kc ri p) = (i == ri.pv p) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, kc_inj hOK hn hp]
        exact nx_eq_iff hi' hp
      simp only [e1, e2]
      have hne := pv_ne hOK hp
      by_cases h1 : i = p
      · subst h1; simp [hne]
      · by_cases h2 : i = ri.pv p
        · subst h2; simp [Ne.symm h1]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [hp, pv_lt hOK]
  · unfold cntInc
    rw [List.length_map]
    by_cases hpu : p ∈ cf.us ri
    · simp only [hpu, ↓reduceIte]
      have : ∀ j ∈ range (cf.us ri).length, (if ((((cf.us ri).map fun x ↦
          (kc ri x, kn ri x)).getD j (0, 0)).1 == kc ri p ||
          (((cf.us ri).map fun x ↦ (kc ri x, kn ri x)).getD j (0, 0)).2 == kc ri p) &&
          l.getD (ri.k + j) false then 1 else 0) =
          if (cf.us ri).idxOf p = j then
            (if l.getD (ri.k + (cf.us ri).idxOf p) false then 1 else 0) else 0 := by
        intro j hj
        have hj' := Finset.mem_range.1 hj
        rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
        have hjk := us_lt (List.getElem_mem hj')
        have e1 : (kc ri (cf.us ri)[j] == kc ri p) = ((cf.us ri).idxOf p == j) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, kc_inj hOK hjk hp]
          constructor
          · rintro rfl; exact (us_nodup cf).idxOf_getElem _ _
          · rintro rfl; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hpu)
        have e2 : (kn ri (cf.us ri)[j] == kc ri p) = false := by
          rw [beq_eq_false_iff_ne]; exact (kc_ne_kn _ _).symm
        rw [e1, e2, Bool.or_false]
        by_cases hj2 : (cf.us ri).idxOf p = j
        · subst hj2; simp
        · simp [hj2]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
      simp [List.idxOf_lt_length_of_mem hpu]
    · simp only [hpu, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_range.1 hj
      rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
      have hjk := us_lt (List.getElem_mem hj')
      have e1 : (kc ri (cf.us ri)[j] == kc ri p) = false := by
        rw [beq_eq_false_iff_ne, Ne, kc_inj hOK hjk hp]
        rintro rfl; exact hpu (List.getElem_mem hj')
      have e2 : (kn ri (cf.us ri)[j] == kc ri p) = false := by
        rw [beq_eq_false_iff_ne]; exact (kc_ne_kn _ _).symm
      simp [e1, e2]

/-- The selected links of a block at the site `p`. -/
def lkCnt (ri : RingIn) (g : Group) (l : List Bool) (off p : ℕ) : ℕ :=
  ∑ s ∈ range g.net.inc.length, if site ri (g.net.inc.getD s ⟨0, 0, 0⟩) = p ∧
    l.getD (off + g.net.H.edges.length + s) false = true then 1 else 0

theorem cnt_blk_kn (h : ConOK Gx ri cf) {g : Group} (hg : g ∈ cf.vars) {p : ℕ} (hp : p < ri.k)
    (l : List Bool) (off : ℕ) : cntInc (blk ri g) l off (kn ri p) = lkCnt ri g l off p := by
  have hN := h.wf hg
  have hatt := hN.aligned.2.2.1
  rw [blk, cntInc_append]
  have h1 : cntInc g.net.H.edges l off (kn ri p) = 0 := cntInc_zero (fun q hq ↦ by
    obtain ⟨h1, h2, -⟩ := hN.1.2 q hq
    exact ⟨h.ne_kn hg h1 p hp, h.ne_kn hg h2 p hp⟩) _ _
  rw [h1, Nat.zero_add]
  unfold cntInc lkCnt
  rw [length_links _ hN]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.1 hs
  have hj := getD_mem' (⟨0, 0, 0⟩ : Inc) hs'
  rw [links, List.getD_eq_getElem _ _ (by simp [hatt]; omega), List.getElem_map,
    List.getElem_zip, List.getD_eq_getElem _ _ hs']
  have ha : g.net.att[s]'(by omega) ∈ g.net.H.verts := hN.2.2.2.2.2.1 _ (List.getElem_mem _)
  have e1 : (g.net.att[s]'(by omega) == kn ri p) = false := by
    rw [beq_eq_false_iff_ne]; exact h.ne_kn hg ha p hp
  have e2 : (kn ri (site ri g.net.inc[s]) == kn ri p) = (site ri g.net.inc[s] == p) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    rw [List.getD_eq_getElem _ _ hs'] at hj
    exact kn_inj h.ok (h.site_lt hg hj) hp
  rw [e1, e2, Bool.false_or]
  simp only [Bool.and_eq_true, beq_iff_eq]

theorem cnt_kn (h : ConOK Gx ri cf) {p : ℕ} (hp : p < ri.k) (l : List Bool) :
    cntInc (conH ri cf).edges l 0 (kn ri p) =
      (if p ∈ cf.us ri then (if l.getD (ri.k + (cf.us ri).idxOf p) false then 1 else 0)
        else 0) +
      (∑ t ∈ range cf.bins.length, if ((cf.bins.getD t Bin.dflt).x = p ∨
        (cf.bins.getD t Bin.dflt).y = p) ∧
        l.getD (ri.k + (cf.us ri).length + t) false = true then 1 else 0) +
      ∑ t ∈ range cf.vars.length, lkCnt ri (cf.vars.getD t gdflt) l (goff ri cf t) p := by
  have hOK := h.ok
  rw [cnt_split, cnt_groups]
  have h1 : cntInc ((List.range ri.k).map fun i ↦ (kc ri i, kc ri ((i + 1) % ri.k))) l 0
      (kn ri p) = 0 :=
    cntInc_zero (fun q hq ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
      exact ⟨kc_ne_kn _ _, kc_ne_kn _ _⟩) _ _
  rw [h1, Nat.zero_add]
  congr 1
  · congr 1
    · unfold cntInc
      rw [List.length_map]
      by_cases hpu : p ∈ cf.us ri
      · simp only [hpu, ↓reduceIte]
        have : ∀ j ∈ range (cf.us ri).length, (if ((((cf.us ri).map fun x ↦
            (kc ri x, kn ri x)).getD j (0, 0)).1 == kn ri p ||
            (((cf.us ri).map fun x ↦ (kc ri x, kn ri x)).getD j (0, 0)).2 == kn ri p) &&
            l.getD (ri.k + j) false then 1 else 0) =
            if (cf.us ri).idxOf p = j then
              (if l.getD (ri.k + (cf.us ri).idxOf p) false then 1 else 0) else 0 := by
          intro j hj
          have hj' := Finset.mem_range.1 hj
          rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
          have hjk := us_lt (List.getElem_mem hj')
          have e1 : (kn ri (cf.us ri)[j] == kn ri p) = ((cf.us ri).idxOf p == j) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, kn_inj hOK hjk hp]
            constructor
            · rintro rfl; exact (us_nodup cf).idxOf_getElem _ _
            · rintro rfl; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hpu)
          have e2 : (kc ri (cf.us ri)[j] == kn ri p) = false := by
            rw [beq_eq_false_iff_ne]; exact kc_ne_kn _ _
          rw [e1, e2, Bool.false_or]
          by_cases hj2 : (cf.us ri).idxOf p = j
          · subst hj2; simp
          · simp [hj2]
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
        simp [List.idxOf_lt_length_of_mem hpu]
      · simp only [hpu, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj' := Finset.mem_range.1 hj
        rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
        have hjk := us_lt (List.getElem_mem hj')
        have e1 : (kn ri (cf.us ri)[j] == kn ri p) = false := by
          rw [beq_eq_false_iff_ne, Ne, kn_inj hOK hjk hp]
          rintro rfl; exact hpu (List.getElem_mem hj')
        have e2 : (kc ri (cf.us ri)[j] == kn ri p) = false := by
          rw [beq_eq_false_iff_ne]; exact kc_ne_kn _ _
        simp [e1, e2]
    · unfold cntInc
      rw [List.length_map]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht' := Finset.mem_range.1 ht
      rw [List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_map,
        List.getD_eq_getElem _ _ ht']
      obtain ⟨hx, hy, -⟩ := h.hcf.2.2.2.2.2.1 _ (List.getElem_mem ht')
      have e1 : (kn ri cf.bins[t].x == kn ri p) = (cf.bins[t].x == p) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact kn_inj hOK hx hp
      have e2 : (kn ri cf.bins[t].y == kn ri p) = (cf.bins[t].y == p) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact kn_inj hOK hy hp
      rw [e1, e2]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    exact cnt_blk_kn h (getD_mem' gdflt ht') hp l _

/-- Vertices of distinct group networks are distinct. -/
theorem verts_disj (h : ConOK Gx ri cf) {t t' : ℕ} (ht : t < cf.vars.length)
    (ht' : t' < cf.vars.length) (hne : t ≠ t') :
    (cf.vars.getD t gdflt).net.H.verts.Disjoint (cf.vars.getD t' gdflt).net.H.verts := by
  have hp := List.pairwise_iff_getElem.1 h.verts_pairwise
  rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht']
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact hp t t' ht ht' h1
  · exact (hp t' t ht' ht h1).symm

theorem cnt_grp (h : ConOK Gx ri cf) {t : ℕ} (ht : t < cf.vars.length) {v : ℕ}
    (hv : v ∈ (cf.vars.getD t gdflt).net.H.verts) (l : List Bool) :
    cntInc (conH ri cf).edges l 0 v =
      cntInc (cf.vars.getD t gdflt).net.closeAt.edges l (goff ri cf t) v := by
  have hg := getD_mem' gdflt ht
  have hvk : ∀ i < ri.k, v ≠ kc ri i := fun i hi ↦ h.ne_kc hg hv i hi
  have hvn : ∀ i < ri.k, v ≠ kn ri i := fun i hi ↦ h.ne_kn hg hv i hi
  rw [cnt_split, cnt_groups]
  have h1 : cntInc ((List.range ri.k).map fun i ↦ (kc ri i, kc ri ((i + 1) % ri.k))) l 0 v = 0 :=
    cntInc_zero (fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
      exact ⟨(hvk i (List.mem_range.1 hi)).symm,
        (hvk _ (Nat.mod_lt _ (k_pos h.ok))).symm⟩) _ _
  have h2 : cntInc ((cf.us ri).map fun x ↦ (kc ri x, kn ri x)) l ri.k v = 0 :=
    cntInc_zero (fun q hq ↦ by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
      exact ⟨(hvk x (us_lt hx)).symm, (hvn x (us_lt hx)).symm⟩) _ _
  have h3 : cntInc (cf.bins.map fun b ↦ (kn ri b.x, kn ri b.y)) l (ri.k + (cf.us ri).length)
      v = 0 :=
    cntInc_zero (fun q hq ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
      obtain ⟨hx, hy, -⟩ := h.hcf.2.2.2.2.2.1 b hb
      exact ⟨(hvn _ hx).symm, (hvn _ hy).symm⟩) _ _
  rw [h1, h2, h3]
  simp only [Nat.zero_add]
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_range.2 ht)]
  · exact cnt_blk_closeAt h hg hv l _
  · intro t' ht' hne
    have ht'' := Finset.mem_range.1 ht'
    have hg' := getD_mem' gdflt ht''
    have hd := verts_disj h ht ht'' (Ne.symm hne)
    refine cntInc_zero (fun q hq ↦ ?_) _ _
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2, -⟩ := (h.wf hg').1.2 q hq
      exact ⟨fun he ↦ hd hv (he ▸ h1), fun he ↦ hd hv (he ▸ h2)⟩
    · obtain ⟨j, hj, h1, h2⟩ := mem_links hq
      refine ⟨fun he ↦ hd hv (he ▸ (h.wf hg').2.2.2.2.2.1 _ h1), fun he ↦ ?_⟩
      rw [h2] at he
      exact hvn _ (h.site_lt hg' hj) he.symm

/-- The degree of the circle vertex at a used site is three. -/
theorem deg_kc (h : ConOK Gx ri cf) {x : ℕ} (hx : x ∈ cf.us ri) :
    (conH ri cf).deg (kc ri x) = 3 := by
  have hxk := us_lt hx
  have h1 : (conH ri cf).ind ((conH ri cf).bits
      (List.replicate (conH ri cf).edges.length true)) = 1 := by
    funext e
    simp [MGraph.ind, MGraph.bits, List.getD_eq_getElem?_getD, e.isLt]
  rw [MGraph.deg_eq_degOf_one, ← h1, degOf_bits, cnt_kc h hxk]
  have hl : ∀ i < (conH ri cf).edges.length,
      (List.replicate (conH ri cf).edges.length true).getD i false = true := fun i hi ↦ by
    simp [List.getD_eq_getElem?_getD, hi]
  have hE := length_conH (ri := ri) cf
  rw [hl _ (by omega), hl _ (by have := pv_lt h.ok x; omega),
    hl _ (by have := List.idxOf_lt_length_of_mem hx; omega)]
  simp [hx]

/-! #### Selections of the connector network -/

/-- The selection `σ` as a list aligned with the edges of the connector network. -/
def selL (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) : List Bool :=
  (List.range (conH ri cf).edges.length).map σ

theorem selL_getD (σ : ℕ → Bool) {i : ℕ} (hi : i < (conH ri cf).edges.length) :
    (selL ri cf σ).getD i false = σ i := by
  rw [selL, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem countP_atNames_con (σ : ℕ → Bool) (x : ℕ) :
    ((conNet ri cf).atNames x).countP σ = cntInc (conH ri cf).edges (selL ri cf σ) 0 x := by
  simp only [Net.atNames, List.countP_append, Net.countP_map_snd_filter]
  have h0 : (((conNet ri cf).att.zip (conNet ri cf).ext).filter fun p ↦
      (p.1 == x) && σ p.2) = [] := rfl
  rw [h0, List.length_nil, Nat.add_zero]
  change (((conH ri cf).edges.zip (List.range (conH ri cf).edges.length)).filter _).length = _
  rw [length_filter_zip _ _ (0, 0) 0 _ (by simp)]
  unfold cntInc
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  have e : (List.range (conH ri cf).edges.length).getD i 0 = i := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_range]
  rw [Nat.zero_add, selL_getD σ hi', e]

theorem evenSel_con (σ : ℕ → Bool) : (conNet ri cf).EvenSel σ ↔
    ∀ x ∈ (conH ri cf).verts, Even (cntInc (conH ri cf).edges (selL ri cf σ) 0 x) := by
  rw [Net.evenSel_iff_atNames]
  simp only [countP_atNames_con]
  rfl

theorem cntInc_drop (E : List (ℕ × ℕ)) (l : List Bool) (off v : ℕ) :
    cntInc E (l.drop off) 0 v = cntInc E l off v := by
  unfold cntInc
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.zero_add, show (l.drop off).getD i false = l.getD (off + i) false by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]]

/-- The selection of the network of the variable group `t`. -/
def grpSel (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) (t : ℕ) : ℕ → Bool :=
  selOf (cf.vars.getD t gdflt).net ((selL ri cf σ).drop (goff ri cf t))

/-- An even selection of the connector network is even on every group network. -/
theorem grp_evenSel (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ)
    {t : ℕ} (ht : t < cf.vars.length) :
    (cf.vars.getD t gdflt).net.EvenSel (grpSel ri cf σ t) := by
  have hg := getD_mem' gdflt ht
  have hN := h.wf hg
  refine evenSel_of_even hN (grpGraph_closeAt hN) fun v hv ↦ ?_
  rw [degOf_bits, cntInc_drop, ← cnt_grp h ht hv]
  exact (evenSel_con σ).1 hσ v (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, hg, hv⟩))

theorem goff_add_le {t : ℕ} (ht : t < cf.vars.length) :
    goff ri cf t + (blk ri (cf.vars.getD t gdflt)).length ≤ (conH ri cf).edges.length := by
  have := length_flatMap_pre cf.vars (blk ri) ht gdflt
  rw [length_conH]
  unfold goff pre
  omega

theorem grpSel_link (h : ConOK Gx ri cf) (σ : ℕ → Bool) {t : ℕ} (ht : t < cf.vars.length)
    {s : ℕ} (hs : s < (cf.vars.getD t gdflt).net.inc.length) :
    grpSel ri cf σ t (extName ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩).edge) =
      σ (goff ri cf t + (cf.vars.getD t gdflt).net.H.edges.length + s) := by
  have hg := getD_mem' gdflt ht
  have hN := h.wf hg
  obtain ⟨-, haux, -, -, -, -, hext, hnd⟩ := hN
  have hes : (cf.vars.getD t gdflt).net.ext.getD s 0 =
      extName ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩).edge := by
    rw [hext, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hs), List.getElem_map,
      List.getD_eq_getElem _ _ hs]
  have hle := goff_add_le (ri := ri) ht
  rw [length_blk (h.wf hg)] at hle
  rw [← hes, grpSel, selOf_ext hnd _ (by rw [hext, List.length_map]; exact hs),
    List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD, haux,
    ← Nat.add_assoc, selL_getD σ (by omega)]

/-! #### The auxiliary graph has no bridge -/

theorem conH_edges (cf : Cfg) : (conH ri cf).edges =
    (List.range ri.k).map (fun i ↦ (kc ri i, kc ri ((i + 1) % ri.k))) ++
      (cf.us ri).map (fun x ↦ (kc ri x, kn ri x)) ++
      cf.bins.map (fun b ↦ (kn ri b.x, kn ri b.y)) ++ cf.vars.flatMap (blk ri) := rfl

theorem getD_circ {i : ℕ} (hi : i < ri.k) :
    (conH ri cf).edges.getD i (0, 0) = (kc ri i, kc ri ((i + 1) % ri.k)) := by
  rw [conH_edges]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append _ _ _ _ (by simp; omega),
    List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem getD_conn {j : ℕ} (hj : j < (cf.us ri).length) :
    (conH ri cf).edges.getD (ri.k + j) (0, 0) =
      (kc ri ((cf.us ri).getD j 0), kn ri ((cf.us ri).getD j 0)) := by
  rw [conH_edges]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

theorem getD_bin {t : ℕ} (ht : t < cf.bins.length) :
    (conH ri cf).edges.getD (ri.k + (cf.us ri).length + t) (0, 0) =
      (kn ri (cf.bins.getD t Bin.dflt).x, kn ri (cf.bins.getD t Bin.dflt).y) := by
  rw [conH_edges]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by simp),
    List.length_append, List.length_map, List.length_range, List.length_map,
    Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
    List.getD_eq_getElem _ _ ht]

theorem getD_grp {t : ℕ} (ht : t < cf.vars.length) {i : ℕ}
    (hi : i < (blk ri (cf.vars.getD t gdflt)).length) :
    (conH ri cf).edges.getD (goff ri cf t + i) (0, 0) =
      (blk ri (cf.vars.getD t gdflt)).getD i (0, 0) := by
  have _hle := goff_add_le (ri := ri) ht
  rw [conH_edges]
  unfold goff pre
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_append, List.length_map, List.length_range]
  rw [show ri.k + (cf.us ri).length + cf.bins.length +
      ((cf.vars.take t).map fun g ↦ (blk ri g).length).sum + i -
      (ri.k + (cf.us ri).length + cf.bins.length) =
      ((cf.vars.take t).map fun g ↦ (blk ri g).length).sum + i by omega]
  exact getD_flatMap _ _ gdflt _ ht hi

theorem linked_idx {S : (conH ri cf).Edge → Prop} {i : ℕ} (hi : i < (conH ri cf).edges.length)
    (hS : S ⟨i, hi⟩) : (conH ri cf).Linked S ((conH ri cf).edges.getD i (0, 0)).1
      ((conH ri cf).edges.getD i (0, 0)).2 := by
  have := linked_ends (G := conH ri cf) hS
  rwa [ends_eq_getD] at this

/-- Images of linked vertices under a map whose edges link. -/
theorem linked_map {K L : MGraph} {SK : K.Edge → Prop} {SL : L.Edge → Prop} (ψ : ℕ → ℕ)
    (hstep : ∀ e, SK e → L.Linked SL (ψ (K.ends e).1) (ψ (K.ends e).2)) {a b : ℕ}
    (hab : K.Linked SK a b) : L.Linked SL (ψ a) (ψ b) := by
  induction hab with
  | rel a b hr =>
    obtain ⟨e, he, hends⟩ := hr
    have := hstep e he
    rwa [hends] at this
  | refl => exact MGraph.Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem circ_arc (h : ConOK Gx ri cf) (fi : ℕ) {a : ℕ} (ha : a < ri.k) (m : ℕ)
    (hm : ∀ s < m, (a + s) % ri.k ≠ fi) :
    (conH ri cf).Linked (fun e ↦ e.val ≠ fi) (kc ri a) (kc ri ((a + m) % ri.k)) := by
  have hk := k_pos h.ok
  induction m with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt ha]; exact MGraph.Linked.refl _ _
  | succ m ih =>
    refine (ih fun s hs ↦ hm s (by omega)).trans ?_
    have hc : (a + m) % ri.k < ri.k := Nat.mod_lt _ hk
    have hE : (a + m) % ri.k < (conH ri cf).edges.length := by rw [length_conH]; omega
    have := linked_idx (ri := ri) (cf := cf) (S := fun e ↦ e.val ≠ fi) hE (hm m (by omega))
    rw [getD_circ hc, Nat.mod_add_mod, Nat.add_assoc] at this
    exact this

/-- The circle without any one edge is connected. -/
theorem circ_all (h : ConOK Gx ri cf) (fi : ℕ) {a b : ℕ} (ha : a < ri.k) (hb : b < ri.k) :
    (conH ri cf).Linked (fun e ↦ e.val ≠ fi) (kc ri a) (kc ri b) := by
  have hk := k_pos h.ok
  set q := if fi < ri.k then (fi + 1) % ri.k else 0 with hq
  have hql : q < ri.k := by rw [hq]; split_ifs <;> [exact Nat.mod_lt _ hk; exact hk]
  have hne : ∀ s, s + 1 < ri.k → (q + s) % ri.k ≠ fi := by
    intro s hs he
    rw [hq] at he
    split_ifs at he with hf
    · rw [Nat.mod_add_mod] at he
      rcases Nat.lt_or_ge (fi + 1 + s) ri.k with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at he; omega
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at he; omega
    · have := Nat.mod_lt (0 + s) hk; omega
  have key : ∀ c < ri.k, (conH ri cf).Linked (fun e ↦ e.val ≠ fi) (kc ri q) (kc ri c) := by
    intro c hc
    have hm := Nat.mod_lt (c + ri.k - q) hk
    have := circ_arc h fi hql ((c + ri.k - q) % ri.k) fun s hs ↦ hne s (by omega)
    rwa [Nat.add_mod_mod, show q + (c + ri.k - q) = c + ri.k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hc] at this
  exact (key a ha).symm.trans (key b hb)

theorem conn_link {fi x : ℕ} (hx : x ∈ cf.us ri)
    (hfi : ri.k + (cf.us ri).idxOf x ≠ fi) :
    (conH ri cf).Linked (fun e ↦ e.val ≠ fi) (kc ri x) (kn ri x) := by
  have hj := List.idxOf_lt_length_of_mem hx
  have hE : ri.k + (cf.us ri).idxOf x < (conH ri cf).edges.length := by
    rw [length_conH]; omega
  have := linked_idx (ri := ri) (cf := cf) (S := fun e ↦ e.val ≠ fi) hE hfi
  rwa [getD_conn hj, List.getD_eq_getElem _ _ hj, List.getElem_idxOf] at this

/-- Away from the circle and the connectors, all connectors are linked. -/
theorem backbone (h : ConOK Gx ri cf) {fi : ℕ} (hfi : ri.k + (cf.us ri).length ≤ fi) {x z : ℕ}
    (hx : x ∈ cf.us ri) (hz : z ∈ cf.us ri) :
    (conH ri cf).Linked (fun e ↦ e.val ≠ fi) (kn ri x) (kn ri z) := by
  have hjx := List.idxOf_lt_length_of_mem hx
  have hjz := List.idxOf_lt_length_of_mem hz
  exact (conn_link hx (by omega)).symm.trans
    ((circ_all h fi (us_lt hx) (us_lt hz)).trans (conn_link hz (by omega)))

/-- The edges of a group network embed in its block. -/
theorem lift_H (h : ConOK Gx ri cf) {t : ℕ} (ht : t < cf.vars.length) {fi : ℕ}
    (hfi : ∀ i < (cf.vars.getD t gdflt).net.H.edges.length, goff ri cf t + i ≠ fi) {a b : ℕ}
    (hab : (cf.vars.getD t gdflt).net.H.Linked (fun _ ↦ True) a b) :
    (conH ri cf).Linked (fun e ↦ e.val ≠ fi) a b := by
  have hN := h.wf (getD_mem' gdflt ht)
  refine linked_map (L := conH ri cf) (SL := fun e ↦ e.val ≠ fi) id (fun e _ ↦ ?_) hab
  have hi : e.val < (blk ri (cf.vars.getD t gdflt)).length := by
    rw [length_blk hN]; have := e.isLt; omega
  have hE : goff ri cf t + e.val < (conH ri cf).edges.length := by
    have := goff_add_le (ri := ri) ht; omega
  have := linked_idx (ri := ri) (cf := cf) (S := fun e ↦ e.val ≠ fi) hE (hfi e.val e.isLt)
  rw [getD_grp ht hi, blk_getD _ hN hi] at this
  simp only [e.isLt, ↓reduceIte] at this
  rw [ends_eq_getD]
  exact this

/-- Cycles of `closeAt` of a group lift to the connector network, through the connectors where
they pass the root. -/
theorem lift_closeAt (h : ConOK Gx ri cf) {t : ℕ} (ht : t < cf.vars.length)
    (fc : (cf.vars.getD t gdflt).net.closeAt.Edge) (R : ℕ)
    (hR : ∀ s < (cf.vars.getD t gdflt).net.inc.length,
      (conH ri cf).Linked (fun e ↦ e.val ≠ goff ri cf t + fc.val)
        (kn ri (site ri ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩))) R)
    {a b : ℕ} (hab : (cf.vars.getD t gdflt).net.closeAt.Linked (fun e ↦ e ≠ fc) a b) :
    (conH ri cf).Linked (fun e ↦ e.val ≠ goff ri cf t + fc.val)
      (if a = root (cf.vars.getD t gdflt).net then R else a)
      (if b = root (cf.vars.getD t gdflt).net then R else b) := by
  have hg := getD_mem' gdflt ht
  have hN := h.wf hg
  have hatt := hN.aligned.2.2.1
  refine linked_map (fun v ↦ if v = root (cf.vars.getD t gdflt).net then R else v)
    (fun e he ↦ ?_) hab
  have heC : e.val < (cf.vars.getD t gdflt).net.H.edges.length +
      (cf.vars.getD t gdflt).net.inc.length := by
    have hl : (cf.vars.getD t gdflt).net.closeAt.edges.length =
        (cf.vars.getD t gdflt).net.H.edges.length + (cf.vars.getD t gdflt).net.inc.length := by
      rw [closeAt_eq]; simp only [List.length_append, List.length_map, hatt]
    have := e.isLt; omega
  have hi : e.val < (blk ri (cf.vars.getD t gdflt)).length := by rw [length_blk hN]; exact heC
  have hE : goff ri cf t + e.val < (conH ri cf).edges.length := by
    have := goff_add_le (ri := ri) ht; omega
  have hne : goff ri cf t + e.val ≠ goff ri cf t + fc.val := fun h' ↦ he (Fin.ext (by omega))
  have hl := linked_idx (ri := ri) (cf := cf) (S := fun e ↦ e.val ≠ goff ri cf t + fc.val) hE hne
  rw [getD_grp ht hi, blk_getD _ hN hi] at hl
  rw [ends_eq_getD, closeAt_getD hN]
  by_cases h1 : e.val < (cf.vars.getD t gdflt).net.H.edges.length
  · simp only [h1, ↓reduceIte] at hl ⊢
    have hv := hN.1.2 _ (getD_mem' (0, 0) h1)
    have n1 : ((cf.vars.getD t gdflt).net.H.edges.getD e.val (0, 0)).1 ≠
        root (cf.vars.getD t gdflt).net := fun h' ↦ root_not_mem (h' ▸ hv.1)
    have n2 : ((cf.vars.getD t gdflt).net.H.edges.getD e.val (0, 0)).2 ≠
        root (cf.vars.getD t gdflt).net := fun h' ↦ root_not_mem (h' ▸ hv.2.1)
    simp only [n1, n2, ↓reduceIte]
    exact hl
  · simp only [h1, heC, ↓reduceIte] at hl ⊢
    have ha : (cf.vars.getD t gdflt).net.att.getD (e.val -
        (cf.vars.getD t gdflt).net.H.edges.length) 0 ∈ (cf.vars.getD t gdflt).net.H.verts :=
      hN.2.2.2.2.2.1 _ (getD_mem' 0 (by rw [hatt]; omega))
    have n1 : (cf.vars.getD t gdflt).net.att.getD (e.val -
        (cf.vars.getD t gdflt).net.H.edges.length) 0 ≠ root (cf.vars.getD t gdflt).net :=
      fun h' ↦ root_not_mem (h' ▸ ha)
    simp only [n1, ↓reduceIte]
    exact hl.trans (hR _ (by omega))

/-- **The auxiliary graph of the connector network has no bridge** (Lemma 6.11: each
connector lies on a cycle since a group or binary link reaches another site). -/
theorem conH_noBridge (h : ConOK Gx ri cf) : (conH ri cf).NoBridge := by
  intro f
  have hOK := h.ok
  have hk := hOK.four_le
  have hE := length_conH (ri := ri) cf
  have hf := f.isLt
  suffices H : (conH ri cf).Linked (fun e ↦ e.val ≠ f.val) ((conH ri cf).ends f).1
      ((conH ri cf).ends f).2 from H.mono fun e he h' ↦ he (congrArg Fin.val h')
  rw [ends_eq_getD]
  rcases Nat.lt_or_ge f.val ri.k with h1 | h1
  · rw [getD_circ h1]; exact circ_all h _ h1 (Nat.mod_lt _ (by omega))
  rcases Nat.lt_or_ge f.val (ri.k + (cf.us ri).length) with h2 | h2
  · -- a connector
    obtain ⟨j, hj, hjf⟩ : ∃ j < (cf.us ri).length, f.val = ri.k + j :=
      ⟨f.val - ri.k, by omega, by omega⟩
    rw [hjf, getD_conn hj]
    have hx : (cf.us ri).getD j 0 ∈ cf.us ri := getD_mem' 0 hj
    have hxi : (cf.us ri).idxOf ((cf.us ri).getD j 0) = j := by
      rw [List.getD_eq_getElem _ _ hj]; exact (us_nodup cf).idxOf_getElem _ _
    suffices hz : ∃ z ∈ cf.us ri, z ≠ (cf.us ri).getD j 0 ∧
        (conH ri cf).Linked (fun e ↦ e.val ≠ ri.k + j) (kn ri ((cf.us ri).getD j 0))
          (kn ri z) by
      obtain ⟨z, hz, hzx, hl⟩ := hz
      have hjz : (cf.us ri).idxOf z ≠ j := fun he ↦ hzx (by
        rw [← he, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hz),
          List.getElem_idxOf])
      exact (circ_all h _ (us_lt hx) (us_lt hz)).trans
        ((conn_link hz (by omega)).trans hl.symm)
    have hu := (mem_us_iff h.hcf).1 hx
    simp only [Cfg.used, List.mem_dedup, List.mem_append, List.mem_flatMap] at hu
    rcases hu with ⟨b, hb, hxb⟩ | ⟨g, hg, hxg⟩
    · obtain ⟨t, ht, hbt⟩ := List.getElem_of_mem hb
      have hbt' : cf.bins.getD t Bin.dflt = b := by rw [List.getD_eq_getElem _ _ ht]; exact hbt
      have hl := linked_idx (ri := ri) (cf := cf) (S := fun e ↦ e.val ≠ ri.k + j)
        (i := ri.k + (cf.us ri).length + t) (by omega) (by simp only; omega)
      rw [getD_bin ht, hbt'] at hl
      obtain ⟨hbx, hby⟩ := bin_mem_us h.hcf hb
      obtain ⟨-, -, hxy, -⟩ := h.hcf.2.2.2.2.2.1 b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxb
      rcases hxb with hxb | hxb
      · rw [← hxb] at hl
        exact ⟨b.y, hby, fun he ↦ hxy (hxb.symm.trans he.symm), hl⟩
      · rw [← hxb] at hl
        exact ⟨b.x, hbx, fun he ↦ hxy (he.trans hxb), hl.symm⟩
    · obtain ⟨t, ht, hgt⟩ := List.getElem_of_mem hg
      have hgt' : cf.vars.getD t gdflt = g := by rw [List.getD_eq_getElem _ _ ht]; exact hgt
      have hN := h.wf hg
      have hv := h.valid hg
      have hatt := hN.aligned.2.2.1
      simp only [Cfg.sites, List.mem_dedup, List.mem_map] at hxg
      obtain ⟨j₁, hj₁, hs₁⟩ := hxg
      -- another link, to a site `z ≠ x`
      obtain ⟨j₂, hj₂, hs₂⟩ : ∃ j₂ ∈ g.net.inc, site ri j₂ ≠ (cf.us ri).getD j 0 := by
        by_contra hc
        simp only [not_exists, not_and, not_not] at hc
        have hsub : Cfg.sites ri g ⊆ [(cf.us ri).getD j 0] := by
          intro s hs
          simp only [Cfg.sites, List.mem_dedup, List.mem_map] at hs
          obtain ⟨j', hj', rfl⟩ := hs
          exact List.mem_singleton.2 (hc j' hj')
        have h4 : (Cfg.sites ri g).length ≤ [(cf.us ri).getD j 0].length :=
          (List.subperm_of_subset (List.nodup_dedup _) hsub).length_le
        have h3 := (h.var hg).2.2.2
        simp only [List.length_cons, List.length_nil] at h4
        omega
      obtain ⟨s₁, hs₁l, hs₁e⟩ := List.getElem_of_mem hj₁
      obtain ⟨s₂, hs₂l, hs₂e⟩ := List.getElem_of_mem hj₂
      have hlink : ∀ s (hs : s < g.net.inc.length),
          (conH ri cf).Linked (fun e ↦ e.val ≠ ri.k + j) (g.net.att.getD s 0)
            (kn ri (site ri g.net.inc[s])) := by
        intro s hs
        have hi : g.net.H.edges.length + s < (blk ri g).length := by rw [length_blk hN]; omega
        have hle := goff_add_le (ri := ri) ht
        rw [hgt'] at hle
        have hl := linked_idx (ri := ri) (cf := cf) (S := fun e ↦ e.val ≠ ri.k + j)
          (i := goff ri cf t + (g.net.H.edges.length + s)) (by omega)
          (by unfold goff; simp only; omega)
        rw [getD_grp ht (by rw [hgt']; exact hi), hgt', blk_getD _ hN hi] at hl
        simp only [show ¬ g.net.H.edges.length + s < g.net.H.edges.length by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hs] at hl
        exact hl
      have hmid : (conH ri cf).Linked (fun e ↦ e.val ≠ ri.k + j) (g.net.att.getD s₁ 0)
          (g.net.att.getD s₂ 0) := by
        refine lift_H h ht (fun i _ ↦ by unfold goff; omega) ?_
        rw [hgt']
        exact hv.2.2.2.2.2.2.2.2.2.2 _ (hN.2.2.2.2.2.1 _ (getD_mem' 0 (by rw [hatt]; omega))) _
          (hN.2.2.2.2.2.1 _ (getD_mem' 0 (by rw [hatt]; omega)))
      have l1 := hlink s₁ hs₁l
      have l2 := hlink s₂ hs₂l
      rw [hs₁e, show site ri j₁ = _ from hs₁] at l1
      rw [hs₂e] at l2
      exact ⟨site ri j₂, h.site_mem_us hg hj₂, hs₂, l1.symm.trans (hmid.trans l2)⟩
  rcases Nat.lt_or_ge f.val (ri.k + (cf.us ri).length + cf.bins.length) with h3 | h3
  · -- a binary link
    obtain ⟨t, ht, htf⟩ : ∃ t < cf.bins.length, f.val = ri.k + (cf.us ri).length + t :=
      ⟨f.val - (ri.k + (cf.us ri).length), by omega, by omega⟩
    rw [htf, getD_bin ht]
    obtain ⟨hx, hy⟩ := bin_mem_us h.hcf (getD_mem' Bin.dflt ht)
    refine backbone h ?_ hx hy
    omega
  · -- an edge of a group block
    have hm : f.val - (ri.k + (cf.us ri).length + cf.bins.length) <
        (cf.vars.flatMap (blk ri)).length := by omega
    obtain ⟨t, ht, i, hi, he⟩ := exists_block cf.vars (blk ri) gdflt hm
    have hfi : f.val = goff ri cf t + i := by unfold goff pre; omega
    rw [hfi, getD_grp ht hi]
    have hg := getD_mem' gdflt ht
    have hN := h.wf hg
    have hv := h.valid hg
    have hatt := hN.aligned.2.2.1
    have hiC : i < (cf.vars.getD t gdflt).net.closeAt.edges.length := by
      rw [closeAt_eq]; rw [length_blk hN] at hi
      simp only [List.length_append, List.length_map, hatt]; omega
    have hnb := noBridge_of_isBridgeless (closeAt_wf hN) hv.2.2.2.2.2.2.2.2.2.1 ⟨i, hiC⟩
    rw [ends_eq_getD, closeAt_getD hN] at hnb
    rw [blk_getD _ hN hi]
    have hinc : 0 < (cf.vars.getD t gdflt).net.inc.length := List.length_pos_iff.2 hv.2.2.2.2.2.2.1
    have hR : ∀ R ∈ cf.us ri, ∀ s < (cf.vars.getD t gdflt).net.inc.length,
        (conH ri cf).Linked (fun e ↦ e.val ≠ goff ri cf t + i)
          (kn ri (site ri ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩))) (kn ri R) :=
      fun R hR s hs ↦ backbone h (by unfold goff; omega)
        (h.site_mem_us hg (getD_mem' _ hs)) hR
    by_cases hi1 : i < (cf.vars.getD t gdflt).net.H.edges.length
    · simp only [hi1, ↓reduceIte] at hnb ⊢
      have := lift_closeAt h ht ⟨i, hiC⟩ _ (hR _ (h.site_mem_us hg (getD_mem' ⟨0, 0, 0⟩ hinc))) hnb
      have hv2 := hN.1.2 _ (getD_mem' (0, 0) hi1)
      have n1 : ((cf.vars.getD t gdflt).net.H.edges.getD i (0, 0)).1 ≠
          root (cf.vars.getD t gdflt).net := fun h' ↦ root_not_mem (h' ▸ hv2.1)
      have n2 : ((cf.vars.getD t gdflt).net.H.edges.getD i (0, 0)).2 ≠
          root (cf.vars.getD t gdflt).net := fun h' ↦ root_not_mem (h' ▸ hv2.2.1)
      simp only [n1, n2, ↓reduceIte] at this
      exact this
    · have hiC' : i < (cf.vars.getD t gdflt).net.H.edges.length +
          (cf.vars.getD t gdflt).net.inc.length := by rw [length_blk hN] at hi; exact hi
      simp only [hi1, hiC', ↓reduceIte] at hnb ⊢
      have hs : i - (cf.vars.getD t gdflt).net.H.edges.length <
          (cf.vars.getD t gdflt).net.inc.length := by omega
      have := lift_closeAt h ht ⟨i, hiC⟩ _
        (hR _ (h.site_mem_us hg (getD_mem' ⟨0, 0, 0⟩ hs))) hnb
      have ha : (cf.vars.getD t gdflt).net.att.getD (i -
          (cf.vars.getD t gdflt).net.H.edges.length) 0 ∈ (cf.vars.getD t gdflt).net.H.verts :=
        hN.2.2.2.2.2.1 _ (getD_mem' 0 (by rw [hatt]; omega))
      have n1 : (cf.vars.getD t gdflt).net.att.getD (i -
          (cf.vars.getD t gdflt).net.H.edges.length) 0 ≠ root (cf.vars.getD t gdflt).net :=
        fun h' ↦ root_not_mem (h' ▸ ha)
      simp only [n1, ↓reduceIte] at this
      exact this

end edges

/-! #### The closed solution of a selection -/

section real

variable {cf : Cfg}

/-- The index of the connector at the site `x`. -/
def cn (ri : RingIn) (cf : Cfg) (x : ℕ) : ℕ := ri.k + (cf.us ri).idxOf x

/-- The index of the binary link `t`. -/
def bn (ri : RingIn) (cf : Cfg) (t : ℕ) : ℕ := ri.k + (cf.us ri).length + t

/-- The index of the link `s` of the variable group `t`. -/
def lnk (ri : RingIn) (cf : Cfg) (t s : ℕ) : ℕ :=
  goff ri cf t + (cf.vars.getD t gdflt).net.H.edges.length + s

/-- The binary links with the indices of their edges. -/
def cbins (ri : RingIn) (cf : Cfg) : List (Bin × ℕ) :=
  (List.range cf.bins.length).map fun t ↦ (cf.bins.getD t Bin.dflt, bn ri cf t)

/-- The circle edge before `x` is selected. -/
def Cfg.se (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : Bool := σ (ri.pv (cf.sx ri))

/-- The connector at `y` is selected. -/
def Cfg.sy1 (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : Bool := σ (cn ri cf (cf.sy ri))

/-- Some selected link of the variable group `t` satisfies `P`. -/
def selAt (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) (t : ℕ) (P : Inc → Bool) : Bool :=
  (List.range (cf.vars.getD t gdflt).net.inc.length).any fun s ↦
    P ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩) && σ (lnk ri cf t s)

/-- The variable group `t` has a selected link at `x`. -/
def atX (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) (t : ℕ) : Bool :=
  selAt ri cf σ t fun j ↦ site ri j == cf.sx ri

/-- A selected binary link at `x`. -/
def Cfg.binX (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : Bool :=
  (List.range cf.bins.length).any fun t ↦ σ (bn ri cf t) &&
    ((cf.bins.getD t Bin.dflt).x == cf.sx ri || (cf.bins.getD t Bin.dflt).y == cf.sx ri)

/-- Case (a) of the proof: a selected binary link at `x`, or a variable group with selected links
at `x` and at a site other than `x` and `y`; either joins `x` to the far side of the circle. -/
def Cfg.caseA (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : Bool :=
  cf.binX ri σ ||
    (List.range cf.vars.length).any fun t ↦ atX ri cf σ t && selAt ri cf σ t (cf.far ri)

/-- The first variable group with a selected link at `x`. -/
def Cfg.tst (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : ℕ :=
  firstIdx (atX ri cf σ) cf.vars.length

/-- Case (b) of the proof: the saving at `y` is paid by the provision of the group `tst`. -/
def Cfg.caseB (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : Bool :=
  cf.sy1 ri σ && !cf.se ri σ && !cf.caseA ri σ

/-- The provision of the variable group `t` is kept. -/
def Cfg.prv (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) (t : ℕ) : Bool :=
  !(cf.caseB ri σ && t == cf.tst ri σ)

/-- The circle edge omitted at `y`. -/
def Cfg.jy (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) : ℕ :=
  if cf.se ri σ then (if σ (cf.sy ri) then ri.pv (cf.sy ri) else cf.sy ri) else cf.sy ri

/-- The circle edges omitted when unselected: the edge before `x`, and the edge `jy`. -/
def Cfg.om (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) (i : ℕ) : Bool :=
  (i == ri.pv (cf.sx ri) && !cf.se ri σ) ||
    (i == cf.jy ri σ && cf.sy1 ri σ && (cf.se ri σ || cf.caseA ri σ))

/-- The circle multiplicities: one on selected edges, otherwise two unless omitted. -/
def Cfg.cc (cf : Cfg) (ri : RingIn) (σ : ℕ → Bool) (i : ℕ) : ℕ :=
  if σ i then 1 else if cf.om ri σ i then 0 else 2

/-- The attached realizations of the variable groups `ts`, added up. -/
def grpsSol (Gx : MGraph) (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) : List ℕ → List ℕ
  | [] => List.replicate Gx.edges.length 0
  | t :: ts => addL Gx.edges.length (grpSol Gx (cf.vars.getD t gdflt) (grpSel ri cf σ t)
      (cf.dsg ri (cf.vars.getD t gdflt)) (cf.prv ri σ t)) (grpsSol Gx ri cf σ ts)

/-- **The closed solution of a selection** (Definition 6.10): the circle with multiplicities
`cc`, the binary links at their selected states, the attached realizations of the variable groups
and the fixed part. -/
def real51 (Gx : MGraph) (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) : List ℕ :=
  addL Gx.edges.length (ri.circSol Gx.edges.length (cf.cc ri σ))
    (addL Gx.edges.length (selBins Gx.edges.length σ (cbins ri cf))
      (addL Gx.edges.length (grpsSol Gx ri cf σ (List.range cf.vars.length)) cf.fixd))

theorem cn_lt {x : ℕ} (hx : x ∈ cf.us ri) : cn ri cf x < (conH ri cf).edges.length := by
  have := List.idxOf_lt_length_of_mem hx
  rw [length_conH]; unfold cn; omega

theorem bn_lt {t : ℕ} (ht : t < cf.bins.length) : bn ri cf t < (conH ri cf).edges.length := by
  rw [length_conH]; unfold bn; omega

theorem lnk_lt (h : ConOK Gx ri cf) {t s : ℕ} (ht : t < cf.vars.length)
    (hs : s < (cf.vars.getD t gdflt).net.inc.length) :
    lnk ri cf t s < (conH ri cf).edges.length := by
  have hle := goff_add_le (ri := ri) ht
  rw [length_blk (h.wf (getD_mem' gdflt ht))] at hle
  unfold lnk; omega

theorem kc_mem {p : ℕ} (hp : p < ri.k) : kc ri p ∈ (conH ri cf).verts :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨p, List.mem_range.2 hp, rfl⟩))

theorem kn_mem {p : ℕ} (hp : p ∈ cf.us ri) : kn ri p ∈ (conH ri cf).verts :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩))

/-- The selected edges at the circle vertex of a position. -/
def atKc (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) (p : ℕ) : ℕ :=
  (if σ p then 1 else 0) + (if σ (ri.pv p) then 1 else 0) +
    if p ∈ cf.us ri then (if σ (cn ri cf p) then 1 else 0) else 0

theorem cnt_kc_sel (h : ConOK Gx ri cf) (σ : ℕ → Bool) {p : ℕ} (hp : p < ri.k) :
    cntInc (conH ri cf).edges (selL ri cf σ) 0 (kc ri p) = atKc ri cf σ p := by
  have hE := length_conH (ri := ri) cf
  rw [cnt_kc h hp, selL_getD σ (by omega), selL_getD σ (by have := pv_lt h.ok p; omega), atKc]
  by_cases hpu : p ∈ cf.us ri
  · simp only [hpu, ↓reduceIte]
    rw [selL_getD σ (i := ri.k + (cf.us ri).idxOf p) (cn_lt hpu)]
    rfl
  · simp only [hpu, ↓reduceIte]

/-- Even selections are even at the circle vertices. -/
theorem even_kc (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) {p : ℕ}
    (hp : p < ri.k) : Even (atKc ri cf σ p) := by
  rw [← cnt_kc_sel h σ hp]
  exact (evenSel_con σ).1 hσ _ (kc_mem hp)

/-- Admissible selections have degree two at the circle vertices of the used sites. -/
theorem two_kc (h : ConOK Gx ri cf) {σ : ℕ → Bool}
    (hσ : (conNet ri cf).SelOK (conNet ri cf).zeroFix (conD ri cf) σ) {x : ℕ}
    (hx : x ∈ cf.us ri) : atKc ri cf σ x = 2 := by
  rw [← cnt_kc_sel h σ (us_lt hx), ← countP_atNames_con]
  exact hσ.2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩)

/-- The selected binary links at a position. -/
def binCnt (ri : RingIn) (cf : Cfg) (σ : ℕ → Bool) (p : ℕ) : ℕ :=
  ∑ t ∈ range cf.bins.length, if ((cf.bins.getD t Bin.dflt).x = p ∨
    (cf.bins.getD t Bin.dflt).y = p) ∧ σ (bn ri cf t) = true then 1 else 0

/-- Even selections are even at the connectors. -/
theorem even_kn (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) {p : ℕ}
    (hp : p ∈ cf.us ri) : Even ((if σ (cn ri cf p) then 1 else 0) + binCnt ri cf σ p +
      ∑ t ∈ range cf.vars.length,
        lkCnt ri (cf.vars.getD t gdflt) (selL ri cf σ) (goff ri cf t) p) := by
  have := (evenSel_con σ).1 hσ _ (kn_mem hp)
  rw [cnt_kn h (us_lt hp)] at this
  simp only [hp, ↓reduceIte] at this
  rw [selL_getD σ (i := ri.k + (cf.us ri).idxOf p) (cn_lt hp)] at this
  have hb : binCnt ri cf σ p = ∑ t ∈ range cf.bins.length, if ((cf.bins.getD t Bin.dflt).x = p ∨
      (cf.bins.getD t Bin.dflt).y = p) ∧
      (selL ri cf σ).getD (ri.k + (cf.us ri).length + t) false = true then 1 else 0 :=
    Finset.sum_congr rfl fun t ht ↦ by
      rw [selL_getD σ (i := ri.k + (cf.us ri).length + t) (bn_lt (Finset.mem_range.1 ht))]
      rfl
  rw [hb]
  exact this

/-! #### Geometry of the segment `xy` -/

/-- A third used site. -/
theorem third_site (h : ConOK Gx ri cf) : ∃ z ∈ cf.us ri, z ≠ cf.sx ri ∧ z ≠ cf.sy ri := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have hsub : cf.us ri ⊆ [cf.sx ri, cf.sy ri] := fun z hz ↦ by
    by_cases h1 : z = cf.sx ri
    · simp [h1]
    · simp [hc z hz h1]
  have := ((List.subperm_of_subset (us_nodup cf) hsub).length_le)
  have h3 := h.three
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem offx_sy_pos (h : ConOK Gx ri cf) : 0 < cf.offx ri (cf.sy ri) := by
  rcases Nat.eq_zero_or_pos (cf.offx ri (cf.sy ri)) with h0 | h0
  · rw [← offx_sx h] at h0
    exact absurd (offx_inj h (sy_lt h) (sx_lt h) h0).symm (sx_ne_sy h)
  · exact h0

/-- Used sites other than `x` and `y` lie beyond `y`. -/
theorem offx_far (h : ConOK Gx ri cf) {z : ℕ} (hz : z ∈ cf.us ri) (h1 : z ≠ cf.sx ri)
    (h2 : z ≠ cf.sy ri) : cf.offx ri (cf.sy ri) < cf.offx ri z := by
  have hzk := us_lt hz
  have n0 : cf.offx ri z ≠ 0 := fun he ↦ h1 (offx_inj h hzk (sx_lt h) (he.trans (offx_sx h).symm))
  have n1 : cf.offx ri z ≠ cf.offx ri (cf.sy ri) := fun he ↦ h2 (offx_inj h hzk (sy_lt h) he)
  by_contra hc
  exact not_used_inside h hzk (by omega) (by omega) hz

theorem offx_sy_lt (h : ConOK Gx ri cf) : cf.offx ri (cf.sy ri) + 1 < ri.k := by
  obtain ⟨z, hz, h1, h2⟩ := third_site h
  have := offx_far h hz h1 h2
  have := offx_lt h z
  omega

theorem pv_sx_eq (h : ConOK Gx ri cf) : ri.pv (cf.sx ri) = (cf.sx ri + (ri.k - 1)) % ri.k := by
  have := k_pos h.ok
  unfold pv; congr 1; omega

theorem offx_pv_sx (h : ConOK Gx ri cf) : cf.offx ri (ri.pv (cf.sx ri)) = ri.k - 1 := by
  rw [pv_sx_eq h, offx_of_add h (by have := k_pos h.ok; omega)]

theorem pv_add_succ (h : ConOK Gx ri cf) (x t : ℕ) :
    ri.pv ((x + (t + 1)) % ri.k) = (x + t) % ri.k := by
  rw [← nx_add_mod, pv_nx (Nat.mod_lt _ (k_pos h.ok))]

/-- **Segment uniformity**: the circle edges of the segment `xy` are all selected or all not. -/
theorem seg_const (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) {t : ℕ}
    (ht : t < cf.offx ri (cf.sy ri)) : σ ((cf.sx ri + t) % ri.k) = σ (cf.sx ri) := by
  have hk := k_pos h.ok
  have hlt := offx_lt h (cf.sy ri)
  induction t with
  | zero => rw [Nat.add_zero, Nat.mod_eq_of_lt (sx_lt h)]
  | succ t ih =>
    rw [← ih (by omega)]
    set p := (cf.sx ri + (t + 1)) % ri.k with hp
    have hpk : p < ri.k := Nat.mod_lt _ hk
    have hoff : cf.offx ri p = t + 1 := offx_of_add h (by omega)
    have hpu : p ∉ cf.us ri := not_used_inside h hpk (by omega) (by omega)
    have he := even_kc h hσ hpk
    rw [atKc, pv_add_succ h] at he
    simp only [hpu, ↓reduceIte, Nat.add_zero] at he
    cases h1 : σ p <;> cases h2 : σ ((cf.sx ri + t) % ri.k) <;> simp_all [Nat.even_iff]

/-- The edge before `y` is selected iff the edge at `x` is. -/
theorem sel_pv_sy (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) :
    σ (ri.pv (cf.sy ri)) = σ (cf.sx ri) := by
  have h0 := offx_sy_pos h
  have e : ri.pv (cf.sy ri) = (cf.sx ri + (cf.offx ri (cf.sy ri) - 1)) % ri.k := by
    conv_lhs => rw [← offx_add h (sy_lt h), show cf.offx ri (cf.sy ri) =
      (cf.offx ri (cf.sy ri) - 1) + 1 by omega]
    exact pv_add_succ h _ _
  rw [e]
  exact seg_const h hσ (by omega)

/-! #### The cases of the proof -/

section cases

variable {σ : ℕ → Bool} (h : ConOK Gx ri cf)
  (hσ : (conNet ri cf).SelOK (conNet ri cf).zeroFix (conD ri cf) σ)
include h hσ

theorem two_sx : (if σ (cf.sx ri) then 1 else 0) + (if σ (ri.pv (cf.sx ri)) then 1 else 0) +
    (if σ (cn ri cf (cf.sx ri)) then 1 else 0) = 2 := by
  have := two_kc h hσ (sx_mem h)
  simpa [atKc, sx_mem h] using this

theorem two_sy : (if σ (cf.sy ri) then 1 else 0) + (if σ (ri.pv (cf.sy ri)) then 1 else 0) +
    (if σ (cn ri cf (cf.sy ri)) then 1 else 0) = 2 := by
  have := two_kc h hσ (sy_mem h)
  simpa [atKc, sy_mem h] using this

/-- Without the edge before `x`, the edge at `x` and the connector at `x` are selected. -/
theorem sel_sx (hse : cf.se ri σ = false) :
    σ (cf.sx ri) = true ∧ σ (cn ri cf (cf.sx ri)) = true := by
  have := two_sx h hσ
  rw [Cfg.se] at hse
  rw [hse] at this
  cases h1 : σ (cf.sx ri) <;> cases h2 : σ (cn ri cf (cf.sx ri)) <;> simp_all

/-- The edge `jy` is an unselected circle edge other than the edge before `x`. -/
theorem jy_spec (hb : cf.sy1 ri σ = true) :
    cf.jy ri σ < ri.k ∧ σ (cf.jy ri σ) = false ∧ cf.jy ri σ ≠ ri.pv (cf.sx ri) := by
  have h2 := two_sy h hσ
  rw [Cfg.sy1] at hb
  rw [hb] at h2
  by_cases hse : cf.se ri σ = true
  · have hpx : σ (ri.pv (cf.sx ri)) = true := hse
    have hj : σ (cf.jy ri σ) = false := by
      unfold Cfg.jy
      simp only [hse, ↓reduceIte]
      split_ifs with h3
      · simp_all
      · simpa using h3
    refine ⟨?_, hj, fun he ↦ by rw [he, hpx] at hj; exact absurd hj (by simp)⟩
    unfold Cfg.jy
    simp only [hse, ↓reduceIte]
    split_ifs
    · exact pv_lt h.ok _
    · exact sy_lt h
  · have hse' : cf.se ri σ = false := by simpa using hse
    have hj : cf.jy ri σ = cf.sy ri := by simp [Cfg.jy, hse']
    obtain ⟨h1, -⟩ := sel_sx h hσ hse'
    have h3 := sel_pv_sy h hσ.1
    rw [h1] at h3
    rw [h3] at h2
    refine ⟨hj ▸ sy_lt h, by rw [hj]; cases h4 : σ (cf.sy ri) <;> simp_all, fun he ↦ ?_⟩
    have e := congrArg (cf.offx ri) (hj.symm.trans he)
    rw [offx_pv_sx h] at e
    have := offx_sy_lt h
    omega

/-- In case (b) the group `tst` has a selected link at `x` and an unselected designated link. -/
theorem tst_spec (hB : cf.caseB ri σ = true) :
    cf.tst ri σ < cf.vars.length ∧ atX ri cf σ (cf.tst ri σ) = true ∧
      σ (lnk ri cf (cf.tst ri σ) (cf.dsg ri (cf.vars.getD (cf.tst ri σ) gdflt))) = false := by
  simp only [Cfg.caseB, Bool.and_eq_true, Bool.not_eq_true'] at hB
  obtain ⟨⟨-, hse⟩, hA⟩ := hB
  obtain ⟨-, hcx⟩ := sel_sx h hσ hse
  simp only [Cfg.caseA, Bool.or_eq_false_iff] at hA
  obtain ⟨hbx, hgx⟩ := hA
  have hev := even_kn h hσ.1 (sx_mem h)
  rw [hcx] at hev
  have hb0 : binCnt ri cf σ (cf.sx ri) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have := List.any_eq_false.1 hbx t (List.mem_range.2 (Finset.mem_range.1 ht))
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and] at this
    split_ifs with h1
    · exact absurd (this h1.2) (not_not.2 h1.1)
    · rfl
  rw [hb0] at hev
  obtain ⟨t, ht, hlk⟩ : ∃ t ∈ range cf.vars.length,
      lkCnt ri (cf.vars.getD t gdflt) (selL ri cf σ) (goff ri cf t) (cf.sx ri) ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    rw [Finset.sum_eq_zero hc] at hev
    simp at hev
  have ht' := Finset.mem_range.1 ht
  obtain ⟨s, hs, hss⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlk
  have hs' := Finset.mem_range.1 hs
  have hss' : site ri ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩) = cf.sx ri ∧
      σ (lnk ri cf t s) = true := by
    split_ifs at hss with h1
    · refine ⟨h1.1, ?_⟩
      rw [← h1.2, ← selL_getD σ (lnk_lt h ht' hs')]
      rfl
    · exact absurd rfl hss
  have hat : atX ri cf σ t = true := by
    unfold atX selAt
    refine List.any_eq_true.2 ⟨s, List.mem_range.2 hs', ?_⟩
    simp only [hss'.1, hss'.2, beq_self_eq_true, Bool.and_self]
  have hlt : cf.tst ri σ < cf.vars.length := firstIdx_lt ht' hat
  have hat' : atX ri cf σ (cf.tst ri σ) = true := firstIdx_true hlt
  refine ⟨hlt, hat', ?_⟩
  have hf := List.any_eq_false.1 hgx _ (List.mem_range.2 hlt)
  rw [hat', Bool.true_and] at hf
  have hf' : selAt ri cf σ (cf.tst ri σ) (cf.far ri) = false := by simpa using hf
  unfold selAt at hf'
  have hg := getD_mem' gdflt hlt
  have hd := dsg_lt h hg
  have := List.any_eq_false.1 hf' _ (List.mem_range.2 hd)
  rw [dsg_far h hg, Bool.true_and] at this
  simpa using this

end cases

/-! #### The cost of a selection -/

/-- The weight of the entries of `w` selected by `σ` at offset `off`. -/
def wsel (w : List ℚ) (σ : ℕ → Bool) (off : ℕ) : ℚ :=
  ∑ i ∈ range w.length, if σ (off + i) then w.getD i 0 else 0

theorem wsel_append (w₁ w₂ : List ℚ) (σ : ℕ → Bool) (off : ℕ) :
    wsel (w₁ ++ w₂) σ off = wsel w₁ σ off + wsel w₂ σ (off + w₁.length) := by
  unfold wsel
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by omega), show w₁.length + i - w₁.length = i by omega,
      Nat.add_assoc]

theorem wsel_flatMap {α : Type*} (L : List α) (f : α → List ℚ) (d : α) (σ : ℕ → Bool)
    (off : ℕ) : wsel (L.flatMap f) σ off = ∑ t ∈ range L.length,
      wsel (f (L.getD t d)) σ (off + ((L.take t).map fun a ↦ (f a).length).sum) := by
  induction L generalizing off with
  | nil => simp [wsel]
  | cons a L ih =>
    rw [List.flatMap_cons, wsel_append, ih, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
      List.getD_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons, Nat.add_assoc]
    ring

theorem wsel_map {α : Type*} (l : List α) (a : α) (f : α → ℚ) (σ : ℕ → Bool) (off : ℕ) :
    wsel (l.map f) σ off = ∑ i ∈ range l.length, if σ (off + i) then f (l.getD i a) else 0 := by
  unfold wsel
  rw [List.length_map]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map,
    List.getD_eq_getElem _ _ hi']

theorem cost_conNet_wsel (h : ConOK Gx ri cf) (σ : ℕ → Bool) :
    (conNet ri cf).cost σ = (conNet ri cf).c0 + wsel (conNet ri cf).cAux σ 0 := by
  have hwf := conNet_wf h
  obtain ⟨-, haux, hcaux, -⟩ := hwf
  unfold Net.cost
  have h0 : (((conNet ri cf).ext.zip (conNet ri cf).cExt).map fun p ↦
      if σ p.1 then p.2 else 0).sum = 0 := rfl
  rw [h0, add_zero, sum_map_zip _ _ 0 0 _ (haux.trans hcaux.symm)]
  unfold wsel
  rw [haux.trans hcaux.symm]
  refine congrArg _ (Finset.sum_congr rfl fun i hi ↦ ?_)
  have hi' := Finset.mem_range.1 hi
  rw [hcaux] at hi'
  have : (conNet ri cf).aux.getD i 0 = i := by
    change (List.range (conH ri cf).edges.length).getD i 0 = i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_range]; exact hi'), List.getElem_range]
  rw [this, Nat.zero_add]

/-- **The cost of a selection of the connector network**, part by part. -/
theorem cost_conNet (h : ConOK Gx ri cf) (σ : ℕ → Bool) : (conNet ri cf).cost σ =
    (conNet ri cf).c0 +
      (∑ i ∈ range ri.k, if σ i then (if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) else 0) +
      (if σ (cn ri cf (cf.sy ri)) then -2 else 0) +
      (∑ t ∈ range cf.bins.length, if σ (bn ri cf t) then
        ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0) +
      ∑ t ∈ range cf.vars.length, wsel (blkW cf ri (cf.vars.getD t gdflt)) σ (goff ri cf t) := by
  rw [cost_conNet_wsel h]
  change _ + wsel (((List.range ri.k).map fun i ↦ if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) ++
    (cf.us ri).map (fun x ↦ if x = cf.sy ri then (-2 : ℚ) else 0) ++
    cf.bins.map (fun b ↦ (b.C1 : ℚ) - b.C0) ++ cf.vars.flatMap (blkW cf ri)) σ 0 = _
  rw [wsel_append, wsel_append, wsel_append, wsel_map _ 0, wsel_map _ 0, wsel_map _ Bin.dflt,
    wsel_flatMap _ _ gdflt]
  simp only [List.length_append, List.length_map, List.length_range, Nat.zero_add]
  have e1 : (∑ i ∈ range ri.k, if σ i then (if (List.range ri.k).getD i 0 = ri.pv (cf.sx ri)
      then (1 : ℚ) else -1) else 0) =
      ∑ i ∈ range ri.k, if σ i then (if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) else 0 :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_range]
  have hy := sy_mem h
  have hyi := List.idxOf_lt_length_of_mem hy
  have e2 : (∑ j ∈ range (cf.us ri).length, if σ (ri.k + j) then
      (if (cf.us ri).getD j 0 = cf.sy ri then (-2 : ℚ) else 0) else 0) =
      if σ (cn ri cf (cf.sy ri)) then -2 else 0 := by
    rw [Finset.sum_eq_single ((cf.us ri).idxOf (cf.sy ri))]
    · rw [List.getD_eq_getElem _ _ hyi, List.getElem_idxOf]
      simp only [↓reduceIte]
      rfl
    · intro j hj hne
      have hj' := Finset.mem_range.1 hj
      have : (cf.us ri).getD j 0 ≠ cf.sy ri := fun he ↦ hne (by
        rw [← he, List.getD_eq_getElem _ _ hj']; exact ((us_nodup cf).idxOf_getElem _ _).symm)
      simp only [this, ↓reduceIte, ite_self]
    · intro hc; exact absurd (Finset.mem_range.2 hyi) hc
  have e4 : ∀ t ∈ range cf.vars.length, wsel (blkW cf ri (cf.vars.getD t gdflt)) σ
      (ri.k + (cf.us ri).length + cf.bins.length +
        ((cf.vars.take t).map fun a ↦ (blkW cf ri a).length).sum) =
      wsel (blkW cf ri (cf.vars.getD t gdflt)) σ (goff ri cf t) := fun t _ ↦ by
    unfold goff pre
    congr 3
    exact List.map_congr_left fun g hg ↦ length_blkW (h.wf (List.mem_of_mem_take hg))
  have e3 : (∑ t ∈ range cf.bins.length, if σ (ri.k + (cf.us ri).length + t) then
      ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0) =
      ∑ t ∈ range cf.bins.length, if σ (bn ri cf t) then
        ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0 := rfl
  rw [e1, e2, e3, Finset.sum_congr rfl e4]
  ring

/-- **The cost of a block**: the constant of the group, the provision `2`, and the weight of the
selected edges of its block are the cost of the group's selection, one per selected link and the
provision when the designated link is unselected. -/
theorem blk_cost (h : ConOK Gx ri cf) (σ : ℕ → Bool) {t : ℕ} (ht : t < cf.vars.length) :
    (cf.vars.getD t gdflt).net.c0 + 2 +
        wsel (blkW cf ri (cf.vars.getD t gdflt)) σ (goff ri cf t) =
      (cf.vars.getD t gdflt).net.cost (grpSel ri cf σ t) +
        ((selLinks (cf.vars.getD t gdflt) (grpSel ri cf σ t)).length : ℚ) +
        (if σ (lnk ri cf t (cf.dsg ri (cf.vars.getD t gdflt))) then 0 else 2) := by
  have hg := getD_mem' gdflt ht
  have hN := h.wf hg
  have hle := goff_add_le (ri := ri) ht
  rw [length_blk hN] at hle
  have hd := dsg_lt h hg
  set g := cf.vars.getD t gdflt with hgdef
  set d := cf.dsg ri g with hddef
  set off := goff ri cf t with hoff
  set l := (selL ri cf σ).drop off with hldef
  have hl : ∀ i < g.net.H.edges.length + g.net.inc.length, l.getD i false = σ (off + i) := by
    intro i hi
    rw [hldef, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      selL_getD σ (by omega)]
  have hN' := hN
  obtain ⟨-, haux, hcaux, -, hcext, -, hext, hnd⟩ := hN'
  have hlenE : g.net.ext.length = g.net.inc.length := by rw [hext, List.length_map]
  have hsel : grpSel ri cf σ t = selOf g.net l := rfl
  have hA : ((g.net.aux.zip g.net.cAux).map fun p ↦
      if grpSel ri cf σ t p.1 then p.2 else 0).sum = wsel g.net.cAux σ off := by
    rw [sum_map_zip _ _ 0 0 _ (haux.trans hcaux.symm), wsel, haux, hcaux]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [hsel, selOf_aux hnd l (by rw [haux]; exact hi'), hl i (by omega)]
  have hE : ((g.net.ext.zip g.net.cExt).map fun p ↦
      if grpSel ri cf σ t p.1 then p.2 else 0).sum = ∑ s ∈ range g.net.inc.length,
        if σ (off + g.net.H.edges.length + s) then g.net.cExt.getD s 0 else 0 := by
    rw [sum_map_zip _ _ 0 0 _ (hlenE.trans hcext.symm), hlenE]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs' := Finset.mem_range.1 hs
    rw [hsel, selOf_ext hnd l (by rw [hlenE]; exact hs'), haux, hl _ (by omega), Nat.add_assoc]
  have hS : ((selLinks g (grpSel ri cf σ t)).length : ℚ) = ∑ s ∈ range g.net.inc.length,
      if σ (off + g.net.H.edges.length + s) then 1 else 0 := by
    rw [selLinks, List.length_map, hsel, count_sel hN l]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [hl _ (by have := Finset.mem_range.1 hs; omega), Nat.add_assoc]
  have hW : wsel (linkWd g.net d) σ (off + g.net.H.edges.length) =
      (∑ s ∈ range g.net.inc.length,
        if σ (off + g.net.H.edges.length + s) then g.net.cExt.getD s 0 else 0) +
      (∑ s ∈ range g.net.inc.length, if σ (off + g.net.H.edges.length + s) then 1 else 0) -
      (if σ (off + g.net.H.edges.length + d) then 2 else 0) := by
    rw [linkWd, wsel_map _ 0]
    simp only [List.length_range]
    have e : ∀ s ∈ range g.net.inc.length, (if σ (off + g.net.H.edges.length + s) then
        g.net.cExt.getD ((List.range g.net.inc.length).getD s 0) 0 + 1 -
          (if (List.range g.net.inc.length).getD s 0 = d then (2 : ℚ) else 0) else 0) =
        (if σ (off + g.net.H.edges.length + s) then g.net.cExt.getD s 0 else 0) +
          (if σ (off + g.net.H.edges.length + s) then 1 else 0) -
          (if s = d then (if σ (off + g.net.H.edges.length + s) then 2 else 0) else 0) := by
      intro s hs
      have e0 : (List.range g.net.inc.length).getD s 0 = s := by
        rw [List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_range]
      rw [e0]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq']
    simp [hd]
  unfold Net.cost
  rw [hA, hE, hS, blkW, wsel_append, hcaux, hW, lnk]
  split_ifs <;> ring

/-! #### The parts of the realization -/

theorem length_grpsSol (σ : ℕ → Bool) (ts : List ℕ) :
    (grpsSol Gx ri cf σ ts).length = Gx.edges.length := by
  cases ts <;> simp [grpsSol, length_addL]

/-- The selected links of a group at a position, counted on the group's selection. -/
theorem filter_far (h : ConOK Gx ri cf) (σ : ℕ → Bool) {t : ℕ} (ht : t < cf.vars.length) {i : ℕ}
    (hi : i < ri.k) : ((cf.vars.getD t gdflt).net.inc.filter fun j ↦
      grpSel ri cf σ t (extName j.edge) && j.far == ri.pos i).length =
      lkCnt ri (cf.vars.getD t gdflt) (selL ri cf σ) (goff ri cf t) i := by
  have hg := getD_mem' gdflt ht
  have hN := h.wf hg
  rw [show grpSel ri cf σ t = selOf _ _ from rfl, count_selP hN _ fun j ↦ j.far == ri.pos i]
  unfold lkCnt
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_range.1 hs
  have hfar := (h.valid hg).2.2.2.2.2.2.2.2.1 _ (getD_mem' ⟨0, 0, 0⟩ hs')
  have e1 : (((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩).far == ri.pos i) =
      decide (site ri ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩) = i) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, eq_comm, pos_eq_iff h.ok hi hfar, site,
      eq_comm]
  have e2 : ((selL ri cf σ).drop (goff ri cf t)).getD
      ((cf.vars.getD t gdflt).net.H.edges.length + s) false = (selL ri cf σ).getD
        (goff ri cf t + (cf.vars.getD t gdflt).net.H.edges.length + s) false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
      Nat.add_assoc]
  rw [e1, e2]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_comm]

/-- The realizations of the variable groups `ts` added up: size, inside the piece, even off the
circle, parity at the circle the selected links, and containing every summand. -/
theorem grpsSol_spec (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ)
    {ts : List ℕ} (hts : ∀ t ∈ ts, t < cf.vars.length) :
    (Gx.size (Gx.mult (grpsSol Gx ri cf σ ts)) : ℚ) ≤ (ts.map fun t ↦
      (cf.vars.getD t gdflt).net.cost (grpSel ri cf σ t) +
      ((selLinks (cf.vars.getD t gdflt) (grpSel ri cf σ t)).length : ℚ) +
      (if provOn (cf.vars.getD t gdflt) (grpSel ri cf σ t) (cf.dsg ri (cf.vars.getD t gdflt))
        (cf.prv ri σ t) then 2 else 0)).sum ∧
    Gx.InsideOn (Gx.mult (grpsSol Gx ri cf σ ts)) ri.W ∧
    (∀ v ∈ ri.W, v ∉ ri.cyc → Even (Gx.degOf (Gx.mult (grpsSol Gx ri cf σ ts)) v)) ∧
    (∀ i < ri.k, Gx.degOf (Gx.mult (grpsSol Gx ri cf σ ts)) (ri.pos i) % 2 =
      (ts.map fun t ↦ lkCnt ri (cf.vars.getD t gdflt) (selL ri cf σ) (goff ri cf t) i).sum % 2) ∧
    ∀ t ∈ ts, ∀ e, 0 < grpReal Gx (cf.vars.getD t gdflt) (grpSel ri cf σ t)
      (cf.dsg ri (cf.vars.getD t gdflt)) (cf.prv ri σ t) e →
      0 < Gx.mult (grpsSol Gx ri cf σ ts) e := by
  induction ts with
  | nil =>
    simp only [grpsSol]
    obtain ⟨hl, -, hin, hev, -⟩ := fixPiece_zero (Gx := Gx) (ri := ri)
    refine ⟨?_, hin, fun v hv _ ↦ hev v hv, fun i hi ↦ ?_, fun t ht ↦ by simp at ht⟩
    · rw [size_mult hl]; simp
    · have := Nat.even_iff.1 (hev _ (List.mem_append_left _ (pos_mem _ hi)))
      simpa using this
  | cons t ts ih =>
    obtain ⟨hs, hin, hev, hpar, hdom⟩ := ih fun t' ht' ↦ hts t' (List.mem_cons_of_mem _ ht')
    have ht := hts t List.mem_cons_self
    have hg := getD_mem' gdflt ht
    obtain ⟨hvar, hv, hUW, -⟩ := h.var hg
    have hσt := grp_evenSel h hσ ht
    have hd := dsg_lt h hg
    have hsubW : (cf.vars.getD t gdflt).U ++ ri.cyc ⊆ ri.W :=
      List.append_subset.2 ⟨hUW, List.subset_append_left _ _⟩
    have hgin := grpReal_insideOn (prov := cf.prv ri σ t) hv hvar hσt hd
    simp only [grpsSol, mult_addL, mult_grpSol]
    refine ⟨?_, insideOn_add (insideOn_mono hgin hsubW) hin, fun v hv' hvc ↦ ?_,
      fun i hi ↦ ?_, ?_⟩
    · rw [MGraph.size_add, List.map_cons, List.sum_cons]
      push_cast
      have := grpReal_size (prov := cf.prv ri σ t) hv hvar hσt hd
      linarith
    · rw [MGraph.degOf_add]
      refine Even.add ?_ (hev v hv' hvc)
      by_cases hvU : v ∈ (cf.vars.getD t gdflt).U
      · exact grpReal_even hv hvar hσt hvU
      · rw [degOf_eq_zero_of_insideOn hgin fun hc ↦ (List.mem_append.1 hc).elim hvU hvc]
        exact ⟨0, rfl⟩
    · rw [MGraph.degOf_add, Nat.add_mod, grpReal_mod_two hv hvar hσt (pos_mem _ hi), hpar i hi,
        filter_far h σ ht hi, List.map_cons, List.sum_cons]
      omega
    · intro t' ht' e he
      simp only [Pi.add_apply]
      rcases List.mem_cons.1 ht' with rfl | ht'
      · omega
      · have := hdom t' ht' e he; omega

theorem selBins_dom {σ : ℕ → Bool} {L : List (Bin × ℕ)} {p : Bin × ℕ} (hp : p ∈ L)
    (e : Gx.Edge) (he : 0 < Gx.mult (p.1.m (σ p.2)) e) :
    0 < Gx.mult (selBins Gx.edges.length σ L) e := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    simp only [selBins, mult_addL, Pi.add_apply]
    rcases List.mem_cons.1 hp with rfl | hp
    · omega
    · have := ih hp; omega

theorem cbins_ok (h : ConOK Gx ri cf) : ∀ p ∈ cbins ri cf, p.1.OK Gx ri := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact h.hcf.2.2.2.2.2.1 _ (getD_mem' Bin.dflt (List.mem_range.1 ht))

/-- The selected binary links at a position, counted on the list of binary links. -/
theorem filter_cbins (σ : ℕ → Bool) (i : ℕ) :
    ((cbins ri cf).filter fun p ↦ σ p.2 && (i == p.1.x || i == p.1.y)).length =
      binCnt ri cf σ i := by
  rw [cbins, List.filter_map, List.length_map, length_filter_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Function.comp_apply, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  exact if_congr ⟨fun ⟨a, b⟩ ↦ ⟨b.imp Eq.symm Eq.symm, a⟩,
    fun ⟨a, b⟩ ↦ ⟨b, a.imp Eq.symm Eq.symm⟩⟩ rfl rfl

/-! #### The size of the realization -/

theorem jy_lt (h : ConOK Gx ri cf) (σ : ℕ → Bool) : cf.jy ri σ < ri.k := by
  unfold Cfg.jy
  split_ifs
  · exact pv_lt h.ok _
  · exact sy_lt h
  · exact sy_lt h

section size

variable {σ : ℕ → Bool} (h : ConOK Gx ri cf)
  (hσ : (conNet ri cf).SelOK (conNet ri cf).zeroFix (conD ri cf) σ)
include h hσ

/-- The circle part: at most `2k - 2` plus the circle weights, less `2` when `jy` is omitted. -/
theorem cc_sum : ((∑ i ∈ range ri.k, cf.cc ri σ i : ℕ) : ℚ) +
    (if cf.sy1 ri σ && (cf.se ri σ || cf.caseA ri σ) then 2 else 0) ≤
    2 * ri.k - 2 + ∑ i ∈ range ri.k,
      (if σ i then (if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) else 0) := by
  set u := cf.sy1 ri σ && (cf.se ri σ || cf.caseA ri σ) with hu
  have hjk := jy_lt h σ
  have hpx := pv_lt h.ok (cf.sx ri)
  have hjy : u = true → σ (cf.jy ri σ) = false ∧ cf.jy ri σ ≠ ri.pv (cf.sx ri) := fun hu' ↦ by
    have hb : cf.sy1 ri σ = true := by
      rw [hu, Bool.and_eq_true] at hu'; exact hu'.1
    obtain ⟨-, hj, hne⟩ := jy_spec h hσ hb
    exact ⟨hj, hne⟩
  have key : ∀ i ∈ range ri.k, (cf.cc ri σ i : ℚ) +
      (if i = cf.jy ri σ then (if u then 2 else 0) else 0) ≤
      2 - (if i = ri.pv (cf.sx ri) then 2 else 0) +
        (if σ i then (if i = ri.pv (cf.sx ri) then (1 : ℚ) else -1) else 0) := by
    intro i _
    have z0 : ¬ (i = cf.jy ri σ ∧ u = true) →
        (if i = cf.jy ri σ then (if u then (2 : ℚ) else 0) else 0) = 0 := fun hn ↦ by
      by_cases h1 : i = cf.jy ri σ
      · have : u = false := by simpa using fun h2 ↦ hn ⟨h1, h2⟩
        simp [h1, this]
      · simp [h1]
    by_cases hsi : σ i = true
    · have hcc : cf.cc ri σ i = 1 := by simp [Cfg.cc, hsi]
      rw [z0 fun hn ↦ by
          have := (hjy hn.2).1; rw [← hn.1, hsi] at this; exact absurd this (by simp),
        hcc, hsi]
      by_cases hix : i = ri.pv (cf.sx ri) <;> norm_num [hix]
    · have hsi' : σ i = false := by simpa using hsi
      by_cases hix : i = ri.pv (cf.sx ri)
      · have hse : cf.se ri σ = false := by rw [Cfg.se, ← hix]; exact hsi'
        have hom : cf.om ri σ i = true := by simp [Cfg.om, hix, hse]
        have hcc : cf.cc ri σ i = 0 := by simp [Cfg.cc, hsi', hom]
        rw [z0 fun hn ↦ (hjy hn.2).2 (hn.1 ▸ hix), hcc, hsi']
        simp [hix]
      · by_cases hij : i = cf.jy ri σ ∧ u = true
        · have hu' := hij.2
          rw [hu, Bool.and_eq_true] at hu'
          have hom : cf.om ri σ i = true := by
            simp only [Cfg.om, hij.1, beq_self_eq_true, Bool.true_and, hu'.1, hu'.2, Bool.or_true]
          have hcc : cf.cc ri σ i = 0 := by simp [Cfg.cc, hsi', hom]
          have hix' : cf.jy ri σ ≠ ri.pv (cf.sx ri) := hij.1 ▸ hix
          rw [hcc, hsi']
          simp [hij.1, hij.2, hix']
        · have hcc : cf.cc ri σ i ≤ 2 := by unfold Cfg.cc; split_ifs <;> omega
          rw [z0 hij, hsi']
          simp only [hix, ↓reduceIte, Bool.false_eq_true, add_zero, sub_zero]
          exact_mod_cast hcc
  have hs := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq'] at hs
  simp only [Finset.mem_range, hjk, hpx, ↓reduceIte, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hs
  push_cast
  linarith

/-- The provision of a group: dropped only for the group `tst` in case (b). -/
theorem prov_le {t : ℕ} (ht : t < cf.vars.length) :
    (if provOn (cf.vars.getD t gdflt) (grpSel ri cf σ t) (cf.dsg ri (cf.vars.getD t gdflt))
      (cf.prv ri σ t) then (2 : ℚ) else 0) +
      (if t = cf.tst ri σ then (if cf.caseB ri σ then 2 else 0) else 0) ≤
    if σ (lnk ri cf t (cf.dsg ri (cf.vars.getD t gdflt))) then 0 else 2 := by
  have hg := getD_mem' gdflt ht
  have hd := dsg_lt h hg
  have hl : grpSel ri cf σ t (extName (dLink (cf.vars.getD t gdflt)
      (cf.dsg ri (cf.vars.getD t gdflt))).edge) =
      σ (lnk ri cf t (cf.dsg ri (cf.vars.getD t gdflt))) := grpSel_link h σ ht hd
  unfold provOn
  rw [hl]
  by_cases hB : cf.caseB ri σ = true ∧ t = cf.tst ri σ
  · have hp : cf.prv ri σ t = false := by simp [Cfg.prv, hB.1, hB.2]
    obtain ⟨-, -, hσd⟩ := tst_spec h hσ hB.1
    rw [← hB.2] at hσd
    rw [hp, hσd]
    simp [hB.1, hB.2]
  · have hp : cf.prv ri σ t = true := by
      simp only [Cfg.prv, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      by_cases h1 : cf.caseB ri σ = true
      · exact Or.inr fun h2 ↦ hB ⟨h1, h2⟩
      · exact Or.inl (by simpa using h1)
    have : (if t = cf.tst ri σ then (if cf.caseB ri σ then (2 : ℚ) else 0) else 0) = 0 := by
      by_cases h1 : t = cf.tst ri σ
      · have : cf.caseB ri σ = false := by simpa using fun h2 ↦ hB ⟨h2, h1⟩
        simp [h1, this]
      · simp [h1]
    rw [hp, this]
    cases σ (lnk ri cf t (cf.dsg ri (cf.vars.getD t gdflt))) <;> simp

/-- **The size of the realization** is at most the cost of the selection. -/
theorem real51_size : (Gx.size (Gx.mult (real51 Gx ri cf σ)) : ℚ) ≤ (conNet ri cf).cost σ := by
  have hOK := h.ok
  have hcf := h.hcf
  obtain ⟨hBs, -⟩ := selBins_spec (σ := σ) (cbins_ok h)
  obtain ⟨hGs, -⟩ := grpsSol_spec h hσ.1 (ts := List.range cf.vars.length)
    fun t ht ↦ List.mem_range.1 ht
  rw [real51, mult_addL, mult_addL, mult_addL, mult_circSol, MGraph.size_add, MGraph.size_add,
    MGraph.size_add, circ_size hOK, size_mult (length_selBins _ _ _), size_mult hcf.1, hBs,
    cost_conNet h σ]
  have hcc := cc_sum h hσ
  have hG : ((List.range cf.vars.length).map fun t ↦
      (cf.vars.getD t gdflt).net.cost (grpSel ri cf σ t) +
      ((selLinks (cf.vars.getD t gdflt) (grpSel ri cf σ t)).length : ℚ) +
      (if provOn (cf.vars.getD t gdflt) (grpSel ri cf σ t) (cf.dsg ri (cf.vars.getD t gdflt))
        (cf.prv ri σ t) then 2 else 0)).sum + (if cf.caseB ri σ then 2 else 0) ≤
      ∑ t ∈ range cf.vars.length, ((cf.vars.getD t gdflt).net.c0 + 2 +
        wsel (blkW cf ri (cf.vars.getD t gdflt)) σ (goff ri cf t)) := by
    rw [Circle.list_sum_range]
    have hB : (if cf.caseB ri σ then (2 : ℚ) else 0) = ∑ t ∈ range cf.vars.length,
        (if t = cf.tst ri σ then (if cf.caseB ri σ then 2 else 0) else 0) := by
      rw [Finset.sum_ite_eq']
      by_cases hb : cf.caseB ri σ = true
      · simp [hb, (tst_spec h hσ hb).1]
      · simp [hb]
    rw [hB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have ht' := Finset.mem_range.1 ht
    rw [blk_cost h σ ht']
    have := prov_le h hσ ht'
    linarith
  have hb : ((((cbins ri cf).map fun p ↦ p.1.C (σ p.2)).sum : ℕ) : ℚ) =
      (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum + ∑ t ∈ range cf.bins.length, if σ (bn ri cf t) then
        ((cf.bins.getD t Bin.dflt).C1 : ℚ) - (cf.bins.getD t Bin.dflt).C0 else 0 := by
    rw [cbins, List.map_map, Circle.list_sum_range, sum_map_getD _ _ Bin.dflt]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [Function.comp_apply]
    cases σ (bn ri cf t) <;> simp [Bin.C, Bin.m, Bin.C0, Bin.C1]
  have hv : (cf.vars.map fun g ↦ g.net.c0 + 2).sum =
      ∑ t ∈ range cf.vars.length, ((cf.vars.getD t gdflt).net.c0 + 2) := sum_map_getD _ _ gdflt
  have hc0 : (conNet ri cf).c0 = (cf.fixd.sum : ℚ) + (cf.bins.map fun b ↦ (b.C0 : ℚ)).sum +
      (cf.vars.map fun g ↦ g.net.c0 + 2).sum + 2 * ri.k - 2 := rfl
  have hu : (if cf.sy1 ri σ && (cf.se ri σ || cf.caseA ri σ) then (2 : ℚ) else 0) +
      (if cf.caseB ri σ then 2 else 0) = -(if σ (cn ri cf (cf.sy ri)) then -2 else 0) := by
    unfold Cfg.caseB Cfg.sy1
    cases σ (cn ri cf (cf.sy ri)) <;> cases cf.se ri σ <;> cases cf.caseA ri σ <;> norm_num
  rw [Finset.sum_add_distrib, ← hv] at hG
  simp only [Nat.cast_add]
  rw [hb]
  linarith

end size

/-! #### Parity, inside the piece -/

theorem mult_real51 (σ : ℕ → Bool) : Gx.mult (real51 Gx ri cf σ) =
    ri.circ Gx (cf.cc ri σ) + (Gx.mult (selBins Gx.edges.length σ (cbins ri cf)) +
      (Gx.mult (grpsSol Gx ri cf σ (List.range cf.vars.length)) + Gx.mult cf.fixd)) := by
  rw [real51, mult_addL, mult_addL, mult_addL, mult_circSol]

theorem cc_mod_two (σ : ℕ → Bool) (i : ℕ) : cf.cc ri σ i % 2 = if σ i then 1 else 0 := by
  unfold Cfg.cc; split_ifs <;> rfl

theorem binCnt_unused (h : ConOK Gx ri cf) (σ : ℕ → Bool) {p : ℕ} (hp : p ∉ cf.us ri) :
    binCnt ri cf σ p = 0 := by
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  obtain ⟨hx, hy⟩ := bin_mem_us h.hcf (getD_mem' Bin.dflt (Finset.mem_range.1 ht))
  have h1 : (cf.bins.getD t Bin.dflt).x ≠ p := fun he ↦ hp (he ▸ hx)
  have h2 : (cf.bins.getD t Bin.dflt).y ≠ p := fun he ↦ hp (he ▸ hy)
  simp only [h1, h2, or_self, false_and, ↓reduceIte]

theorem lkCnt_unused (h : ConOK Gx ri cf) (l : List Bool) {t : ℕ} (ht : t < cf.vars.length)
    {p : ℕ} (hp : p ∉ cf.us ri) : lkCnt ri (cf.vars.getD t gdflt) l (goff ri cf t) p = 0 := by
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hm := h.site_mem_us (getD_mem' gdflt ht) (getD_mem' ⟨0, 0, 0⟩ (Finset.mem_range.1 hs))
  have : site ri ((cf.vars.getD t gdflt).net.inc.getD s ⟨0, 0, 0⟩) ≠ p := fun he ↦ hp (he ▸ hm)
  simp only [this, false_and, ↓reduceIte]

/-- **Parity at a position**: the circle edges, binary links and links selected at a position
are even in number. -/
theorem par_pos (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) {p : ℕ}
    (hp : p < ri.k) : ((if σ p then 1 else 0) + (if σ (ri.pv p) then 1 else 0) +
      binCnt ri cf σ p + ∑ t ∈ range cf.vars.length,
        lkCnt ri (cf.vars.getD t gdflt) (selL ri cf σ) (goff ri cf t) p) % 2 = 0 := by
  have hc := even_kc h hσ hp
  rw [atKc] at hc
  by_cases hpu : p ∈ cf.us ri
  · have hn := even_kn h hσ hpu
    simp only [hpu, ↓reduceIte] at hc
    rw [Nat.even_iff] at hc hn
    omega
  · simp only [hpu, ↓reduceIte, Nat.add_zero] at hc
    rw [binCnt_unused h σ hpu, Finset.sum_eq_zero fun t ht ↦
      lkCnt_unused h _ (Finset.mem_range.1 ht) hpu]
    rw [Nat.even_iff] at hc
    omega

/-- **The realization is even on the piece.** -/
theorem real51_even (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) :
    ∀ v ∈ ri.W, Even (Gx.degOf (Gx.mult (real51 Gx ri cf σ)) v) := by
  have hOK := h.ok
  obtain ⟨-, -, hBev, hBpar, -⟩ := selBins_spec (σ := σ) (cbins_ok h)
  obtain ⟨-, -, hGev, hGpar, -⟩ := grpsSol_spec h hσ (ts := List.range cf.vars.length)
    fun t ht ↦ List.mem_range.1 ht
  have hFev := h.hcf.2.2.2.1
  intro v hv
  rw [mult_real51, MGraph.degOf_add, MGraph.degOf_add, MGraph.degOf_add]
  by_cases hvc : v ∈ ri.cyc
  · obtain ⟨p, hp, rfl⟩ := exists_pos_of_mem hvc
    rw [circ_degOf_pos hOK _ hp, Nat.even_iff]
    have h1 := hBpar p hp
    have h2 := hGpar p hp
    have h3 := Nat.even_iff.1 (hFev _ hv)
    have h4 := par_pos h hσ hp
    have h5 := cc_mod_two (ri := ri) (cf := cf) σ p
    have h6 := cc_mod_two (ri := ri) (cf := cf) σ (ri.pv p)
    rw [filter_cbins] at h1
    rw [Circle.list_sum_range] at h2
    omega
  · rw [circ_degOf_of_not_mem hOK _ hvc, Nat.zero_add]
    exact (hBev v hv hvc).add ((hGev v hv hvc).add (hFev v hv))

/-- **The realization is inside the piece.** -/
theorem real51_inside (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ) :
    Gx.InsideOn (Gx.mult (real51 Gx ri cf σ)) ri.W := by
  obtain ⟨-, hBin, -⟩ := selBins_spec (σ := σ) (cbins_ok h)
  obtain ⟨-, hGin, -⟩ := grpsSol_spec h hσ (ts := List.range cf.vars.length)
    fun t ht ↦ List.mem_range.1 ht
  rw [mult_real51]
  exact insideOn_add (insideOn_mono (circ_insideOn h.ok _) (List.subset_append_left _ _))
    (insideOn_add hBin (insideOn_add hGin h.hcf.2.2.1))

/-! #### Connectivity -/

theorem pos_real_circ {σ : ℕ → Bool} (e : Gx.Edge) (he : 0 < ri.circ Gx (cf.cc ri σ) e) :
    0 < Gx.mult (real51 Gx ri cf σ) e := by
  rw [mult_real51]; simp only [Pi.add_apply]; omega

theorem pos_real_bins {σ : ℕ → Bool} (e : Gx.Edge)
    (he : 0 < Gx.mult (selBins Gx.edges.length σ (cbins ri cf)) e) :
    0 < Gx.mult (real51 Gx ri cf σ) e := by
  rw [mult_real51]; simp only [Pi.add_apply]; omega

theorem pos_real_grps {σ : ℕ → Bool} (e : Gx.Edge)
    (he : 0 < Gx.mult (grpsSol Gx ri cf σ (List.range cf.vars.length)) e) :
    0 < Gx.mult (real51 Gx ri cf σ) e := by
  rw [mult_real51]; simp only [Pi.add_apply]; omega

theorem pos_real_fix {σ : ℕ → Bool} (e : Gx.Edge) (he : 0 < Gx.mult cf.fixd e) :
    0 < Gx.mult (real51 Gx ri cf σ) e := by
  rw [mult_real51]; simp only [Pi.add_apply]; omega

theorem pos_real_grp (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ)
    {t : ℕ} (ht : t < cf.vars.length) (e : Gx.Edge)
    (he : 0 < grpReal Gx (cf.vars.getD t gdflt) (grpSel ri cf σ t)
      (cf.dsg ri (cf.vars.getD t gdflt)) (cf.prv ri σ t) e) :
    0 < Gx.mult (real51 Gx ri cf σ) e := by
  obtain ⟨-, -, -, -, hdom⟩ := grpsSol_spec h hσ (ts := List.range cf.vars.length)
    fun t ht ↦ List.mem_range.1 ht
  exact pos_real_grps e (hdom t (List.mem_range.2 ht) e he)

/-- Every variable group keeps its provision or has a selected link. -/
theorem grp_att (h : ConOK Gx ri cf) {σ : ℕ → Bool}
    (hσ : (conNet ri cf).SelOK (conNet ri cf).zeroFix (conD ri cf) σ) {t : ℕ}
    (ht : t < cf.vars.length) :
    provOn (cf.vars.getD t gdflt) (grpSel ri cf σ t) (cf.dsg ri (cf.vars.getD t gdflt))
      (cf.prv ri σ t) = true ∨
      ∃ j ∈ (cf.vars.getD t gdflt).net.inc, grpSel ri cf σ t (extName j.edge) = true := by
  have hg := getD_mem' gdflt ht
  have hd := dsg_lt h hg
  by_cases hp : cf.prv ri σ t = true
  · by_cases hs : grpSel ri cf σ t (extName (dLink (cf.vars.getD t gdflt)
      (cf.dsg ri (cf.vars.getD t gdflt))).edge) = true
    · exact Or.inr ⟨_, dLink_mem hd, hs⟩
    · left
      simp only [provOn, hp, Bool.true_and]
      simpa using hs
  · have hB : (cf.caseB ri σ && t == cf.tst ri σ) = true := by simpa [Cfg.prv] using hp
    rw [Bool.and_eq_true, beq_iff_eq] at hB
    obtain ⟨-, hat, -⟩ := tst_spec h hσ hB.1
    rw [← hB.2] at hat
    unfold atX selAt at hat
    obtain ⟨s, hs, hss⟩ := List.any_eq_true.1 hat
    have hs' := List.mem_range.1 hs
    rw [Bool.and_eq_true] at hss
    refine Or.inr ⟨_, getD_mem' ⟨0, 0, 0⟩ hs', ?_⟩
    rw [grpSel_link h σ ht hs']
    exact hss.2

/-- In case (a), `x` is joined to a used site beyond `y`. -/
theorem caseA_link (h : ConOK Gx ri cf) {σ : ℕ → Bool} (hσ : (conNet ri cf).EvenSel σ)
    (hA : cf.caseA ri σ = true) : ∃ z ∈ cf.us ri, z ≠ cf.sx ri ∧ z ≠ cf.sy ri ∧
      Gx.Linked (fun e ↦ 0 < Gx.mult (real51 Gx ri cf σ) e) (ri.pos (cf.sx ri)) (ri.pos z) := by
  simp only [Cfg.caseA, Bool.or_eq_true] at hA
  rcases hA with hb | hg
  · unfold Cfg.binX at hb
    obtain ⟨t, ht, hbt⟩ := List.any_eq_true.1 hb
    have ht' := List.mem_range.1 ht
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbt
    have hb' := getD_mem' Bin.dflt ht'
    obtain ⟨-, -, hxy, -, -, -, hβ⟩ := h.hcf.2.2.2.2.2.1 _ hb'
    obtain ⟨hbx, hby⟩ := bin_mem_us h.hcf hb'
    have hlink := (hβ true).2.2.2.2.2 rfl
    have hp : (cf.bins.getD t Bin.dflt, bn ri cf t) ∈ cbins ri cf :=
      List.mem_map.2 ⟨t, ht, rfl⟩
    have hl := hlink.mono fun e he ↦ pos_real_bins e (selBins_dom hp e (by
      change 0 < Gx.mult ((cf.bins.getD t Bin.dflt).m (σ (bn ri cf t))) e
      rw [hbt.1]; exact he))
    have hsp := j0_spans h _ hb'
    simp only [Bin.spans, Bool.or_eq_false_iff, Bool.and_eq_false_imp, beq_iff_eq,
      beq_eq_false_iff_ne] at hsp
    change ((cf.bins.getD t Bin.dflt).x = cf.sx ri → (cf.bins.getD t Bin.dflt).y ≠ cf.sy ri) ∧
      ((cf.bins.getD t Bin.dflt).x = cf.sy ri → (cf.bins.getD t Bin.dflt).y ≠ cf.sx ri) at hsp
    rcases hbt.2 with hx | hy
    · refine ⟨_, hby, fun he ↦ hxy (hx.trans he.symm), hsp.1 hx, ?_⟩
      rw [← hx]; exact hl
    · refine ⟨_, hbx, fun he ↦ hxy (he.trans hy.symm), fun he ↦ hsp.2 he hy, ?_⟩
      rw [← hy]; exact hl.symm
  · obtain ⟨t, ht, htt⟩ := List.any_eq_true.1 hg
    have ht' := List.mem_range.1 ht
    rw [Bool.and_eq_true] at htt
    obtain ⟨hat, hfr⟩ := htt
    unfold atX selAt at hat
    unfold selAt at hfr
    obtain ⟨s₁, hs₁, h₁⟩ := List.any_eq_true.1 hat
    obtain ⟨s₂, hs₂, h₂⟩ := List.any_eq_true.1 hfr
    have hs₁' := List.mem_range.1 hs₁
    have hs₂' := List.mem_range.1 hs₂
    rw [Bool.and_eq_true, beq_iff_eq] at h₁
    rw [Bool.and_eq_true] at h₂
    have hgm := getD_mem' gdflt ht'
    obtain ⟨hvar, hv, -⟩ := h.var hgm
    obtain ⟨-, -, -, -, -, -, -, hinc, hfarc, -⟩ := valid_var hv hvar
    have hσt := grp_evenSel h hσ ht'
    have hj₁ := getD_mem' (⟨0, 0, 0⟩ : Inc) hs₁'
    have hj₂ := getD_mem' (⟨0, 0, 0⟩ : Inc) hs₂'
    have l₁ := grpReal_linked_sel (σ := grpSel ri cf σ t) (d := cf.dsg ri (cf.vars.getD t gdflt))
      (prov := cf.prv ri σ t) hv hvar hj₁ (by rw [grpSel_link h σ ht' hs₁']; exact h₁.2)
    have l₂ := grpReal_linked_sel (σ := grpSel ri cf σ t) (d := cf.dsg ri (cf.vars.getD t gdflt))
      (prov := cf.prv ri σ t) hv hvar hj₂ (by rw [grpSel_link h σ ht' hs₂']; exact h₂.2)
    have hc := grpReal_connOn (d := cf.dsg ri (cf.vars.getD t gdflt)) (prov := cf.prv ri σ t)
      hv hvar hσt _ (hinc.2 _ hj₁).2.1 _ (hinc.2 _ hj₂).2.1
    have hl := (l₁.symm.trans (hc.trans l₂)).mono fun e he ↦ pos_real_grp h hσ ht' e he
    have e₁ := pos_idxOf (hfarc _ hj₁)
    have e₂ := pos_idxOf (hfarc _ hj₂)
    change ri.pos (site ri _) = _ at e₁
    change ri.pos (site ri _) = _ at e₂
    rw [h₁.1] at e₁
    have hfar := h₂.1
    simp only [Cfg.far, Bool.and_eq_true, bne_iff_ne, ne_eq] at hfar
    refine ⟨_, h.site_mem_us hgm hj₂, hfar.1, hfar.2, ?_⟩
    rw [e₁, e₂]
    exact hl

/-- **The realization connects the circle.** -/
theorem real51_connCyc (h : ConOK Gx ri cf) {σ : ℕ → Bool}
    (hσ : (conNet ri cf).SelOK (conNet ri cf).zeroFix (conD ri cf) σ) :
    Gx.ConnOn (Gx.mult (real51 Gx ri cf σ)) ri.cyc := by
  have hOK := h.ok
  have hle : ∀ e, 0 < ri.circ Gx (cf.cc ri σ) e → 0 < Gx.mult (real51 Gx ri cf σ) e :=
    fun e he ↦ pos_real_circ e he
  have hcc0 : ∀ i, cf.cc ri σ i = 0 → cf.om ri σ i = true := by
    intro i hi
    unfold Cfg.cc at hi
    split_ifs at hi with h1 h2
    exact h2
  by_cases hA2 : cf.sy1 ri σ = true ∧ cf.se ri σ = false ∧ cf.caseA ri σ = true
  · obtain ⟨hb, hse, hA⟩ := hA2
    have hjy : cf.jy ri σ = cf.sy ri := by simp [Cfg.jy, hse]
    obtain ⟨z, hz, hzx, hzy, hl⟩ := caseA_link h hσ.1 hA
    have hdy := offx_sy_lt h
    have hfz := offx_far h hz hzx hzy
    have hzk := offx_lt h z
    refine circ_connOn_two hOK (x := cf.sx ri) (a := cf.offx ri (cf.sy ri)) (b := ri.k - 1)
      (by omega) (by omega) (fun t ht h1 h2 ↦ ?_) hle (tp := cf.offx ri z) (tq := ri.k)
      ⟨hfz, by omega⟩ ⟨by omega, by omega⟩ ?_
    · rcases Nat.eq_zero_or_pos (cf.cc ri σ ((cf.sx ri + t) % ri.k)) with hc | hc
      · have hom := hcc0 _ hc
        have hoff : cf.offx ri ((cf.sx ri + t) % ri.k) = t := offx_of_add h ht
        simp only [Cfg.om, hse, hjy, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hom
        rcases hom with ⟨h3, -⟩ | ⟨⟨h3, -⟩, -⟩
        · rw [h3, offx_pv_sx h] at hoff; omega
        · rw [h3] at hoff; omega
      · exact hc
    · rw [offx_add h (us_lt hz), Nat.add_mod_right, Nat.mod_eq_of_lt (sx_lt h)]
      exact hl.symm
  · refine connOn_of_le hle (circ_connOn hOK
      (if cf.se ri σ then cf.jy ri σ else ri.pv (cf.sx ri)) fun i _ hne ↦ ?_)
    rcases Nat.eq_zero_or_pos (cf.cc ri σ i) with hc | hc
    · have hom := hcc0 i hc
      simp only [Cfg.om, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hom
      rcases hom with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact absurd (by simp [h2, h1]) hne
      · by_cases hse : cf.se ri σ = true
        · exact absurd (by simp [hse, h1]) hne
        · have hse' : cf.se ri σ = false := by simpa using hse
          rw [hse'] at h3
          exact absurd ⟨h2, hse', h3.resolve_left (by simp)⟩ hA2
    · exact hc

/-- **The realization connects the piece.** -/
theorem real51_connOn (h : ConOK Gx ri cf) {σ : ℕ → Bool}
    (hσ : (conNet ri cf).SelOK (conNet ri cf).zeroFix (conD ri cf) σ) :
    Gx.ConnOn (Gx.mult (real51 Gx ri cf σ)) ri.W := by
  have hcf := h.hcf
  obtain ⟨-, -, -, -, hBatt⟩ := selBins_spec (σ := σ) (cbins_ok h)
  have hF : AttOn Gx (Gx.mult (real51 Gx ri cf σ)) cf.fixU ri.cyc :=
    hcf.2.2.2.2.1.mono pos_real_fix
  have hB : AttOn Gx (Gx.mult (real51 Gx ri cf σ)) (cf.bins.flatMap Bin.U) ri.cyc := by
    intro u hu
    obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 hu
    obtain ⟨t, ht, hbt⟩ := List.getElem_of_mem hb
    have hp : (b, bn ri cf t) ∈ cbins ri cf :=
      List.mem_map.2 ⟨t, List.mem_range.2 ht, by rw [List.getD_eq_getElem _ _ ht, hbt]⟩
    exact (hBatt.mono pos_real_bins) u (List.mem_flatMap.2 ⟨_, hp, hub⟩)
  have hG : AttOn Gx (Gx.mult (real51 Gx ri cf σ)) (cf.vars.flatMap Group.U) ri.cyc := by
    intro u hu
    obtain ⟨g, hg, hug⟩ := List.mem_flatMap.1 hu
    obtain ⟨t, ht, hgt⟩ := List.getElem_of_mem hg
    have hgt' : cf.vars.getD t gdflt = g := by rw [List.getD_eq_getElem _ _ ht]; exact hgt
    have hg' := getD_mem' gdflt ht
    obtain ⟨hvar, hv, -⟩ := h.var hg'
    have hatt := grpReal_attOn (d := cf.dsg ri (cf.vars.getD t gdflt)) (prov := cf.prv ri σ t)
      hv hvar (grp_evenSel h hσ.1 ht) (dsg_lt h hg') (grp_att h hσ ht)
    exact (hatt.mono (pos_real_grp h hσ.1 ht)) u (by rw [hgt']; exact hug)
  refine connOn_of_subset (connOn_append_of_attOn (real51_connCyc h hσ)
    ((hF.append hB).append hG)) fun v hv ↦ ?_
  have := hcf.2.2.2.2.2.2.2 hv
  simpa only [List.append_assoc] using this

/-- **The closed solution of Lemma 6.11**: the realization of an admissible minimum selection
of the connector network (degree two at the circle vertices of the used sites). -/
def closed51 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg) :
    List ℕ :=
  match (conNet ri cf).minSel A (conNet ri cf).zeroFix (conD ri cf) with
  | some l => real51 Gx ri cf (Net.listSel l)
  | none => List.replicate Gx.edges.length 0

theorem length_real51 (σ : ℕ → Bool) : (real51 Gx ri cf σ).length = Gx.edges.length :=
  length_addL _ _ _

/-- **Lemma 6.11**: with at least three used sites, the connector network has an admissible
selection of cost at most its value `4k/3 + F' - 2`, and its realization is a closed solution on
the piece of at most that size. -/
theorem lemma51 {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (h : ConOK Gx ri cf) :
    (closed51 A Gx ri cf).length = Gx.edges.length ∧
      Gx.InsideOn (Gx.mult (closed51 A Gx ri cf)) ri.W ∧
      Gx.ConnOn (Gx.mult (closed51 A Gx ri cf)) ri.W ∧
      (∀ v ∈ ri.W, Even (Gx.degOf (Gx.mult (closed51 A Gx ri cf)) v)) ∧
      ((closed51 A Gx ri cf).sum : ℚ) ≤ 4 / 3 * ri.k + cf.F - 2 := by
  have hD : ∀ v ∈ conD ri cf, (conNet ri cf).H.deg v = 3 := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    exact deg_kc h hx
  obtain ⟨l, hl, hok, hcost⟩ := Net.minSel_zero_cost_le_value hA hTT (conNet_wf h)
    (conH_noBridge h) hD (fun c hc ↦ by simp [conNet] at hc)
  have he : closed51 A Gx ri cf = real51 Gx ri cf (Net.listSel l) := by
    simp only [closed51, hl]
  rw [he]
  refine ⟨length_real51 _, real51_inside h hok.1, real51_connOn h hok, real51_even h hok.1, ?_⟩
  rw [← size_mult (length_real51 _), ← conNet_value h]
  exact (real51_size h hok).trans hcost

end real

/-! #### The simplified configuration -/

theorem addGroup_vars (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (g : Group) (cf : Cfg) :
    (addGroup A Gx ri g cf).vars = cf.vars ∨ (addGroup A Gx ri g cf).vars = g :: cf.vars := by
  unfold addGroup
  split_ifs <;> simp

theorem cfgOf_vars (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    (cfgOf A Gx ri).vars.Sublist ri.gs := by
  unfold cfgOf
  induction ri.gs with
  | nil => simp [Cfg.init]
  | cons g gs ih =>
    rw [List.foldr_cons]
    rcases addGroup_vars A Gx ri g (gs.foldr (addGroup A Gx ri) (Cfg.init Gx)) with h | h
    · rw [h]; exact ih.cons g
    · rw [h]; exact ih.cons_cons g

theorem binLoop_vars (n : ℕ) (ri : RingIn) (f : ℕ) (cf : Cfg) :
    (binLoop n ri f cf).vars = cf.vars := by
  induction f generalizing cf with
  | zero => rfl
  | succ f ih =>
    simp only [binLoop]
    split_ifs
    · rfl
    · rw [ih]; rfl
    · rfl

/-- The variable groups of the simplified configuration are input groups, without repetition. -/
theorem simplify_vars (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    (simplify A Gx ri).vars.Sublist ri.gs := by
  rw [simplify, binLoop_vars]
  exact cfgOf_vars A Gx ri

/-- The hypotheses of Lemma 6.11 for the simplified configuration with at least three used
sites, the input's variable groups owning their networks. -/
theorem conOK_simplify {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) (hown : ∀ g ∈ ri.gs, g.var = true → g.net.Owned g.U)
    (h3 : 3 ≤ ((simplify A Gx ri).us ri).length) : ConOK Gx ri (simplify A Gx ri) := by
  obtain ⟨hcf, -, hs⟩ := simplify_spec hA hTT hOK
  exact ⟨hOK, hcf, hs, h3, simplify_vars A Gx ri, fun g hg ↦
    hown g ((simplify_vars A Gx ri).subset hg) (hcf.2.2.2.2.2.2.1 g hg).1⟩

/-- **Lemma 6.11 for the simplified configuration**: with at least three used sites, a closed
solution on the piece of size at most `4k/3 + F' - 2`, where `F' ≤ F` is the simplified charge. -/
theorem lemma51_simplify {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) (hown : ∀ g ∈ ri.gs, g.var = true → g.net.Owned g.U)
    (h3 : 3 ≤ ((simplify A Gx ri).us ri).length) :
    (closed51 A Gx ri (simplify A Gx ri)).length = Gx.edges.length ∧
      Gx.InsideOn (Gx.mult (closed51 A Gx ri (simplify A Gx ri))) ri.W ∧
      Gx.ConnOn (Gx.mult (closed51 A Gx ri (simplify A Gx ri))) ri.W ∧
      (∀ v ∈ ri.W, Even (Gx.degOf (Gx.mult (closed51 A Gx ri (simplify A Gx ri))) v)) ∧
      ((closed51 A Gx ri (simplify A Gx ri)).sum : ℚ) ≤
        4 / 3 * ri.k + (simplify A Gx ri).F - 2 ∧
      (simplify A Gx ri).F ≤ ri.F :=
  ⟨lemma51 hA hTT (conOK_simplify hA hTT hOK hown h3) |>.1,
    lemma51 hA hTT (conOK_simplify hA hTT hOK hown h3) |>.2.1,
    lemma51 hA hTT (conOK_simplify hA hTT hOK hown h3) |>.2.2.1,
    lemma51 hA hTT (conOK_simplify hA hTT hOK hown h3) |>.2.2.2.1,
    lemma51 hA hTT (conOK_simplify hA hTT hOK hown h3) |>.2.2.2.2,
    (simplify_spec hA hTT hOK).2.1⟩

end con

/-! ### The generic network (Lemma 6.9(a)) -/

section generic

open Mass

/-- The links of the variable groups, reversed: the port on the cycle, the far end in the group. -/
def revLinks (gs : List Group) : List Inc :=
  (gs.filter (·.var)).flatMap fun g ↦ g.net.inc.map fun j ↦ ⟨j.far, j.port, j.edge⟩

/-- The unit network of the generic candidate: the circle network of `Block` on the cycle, owned
by the cycle, with fresh names of the input's tag, the outer incidences and the reversed links. -/
def genUnit (ri : RingIn) : Net :=
  Circle.ownNet ri.tag 0 ri.cyc ri.ces (ri.inc ++ revLinks ri.gs)

/-- **The generic network** (Lemma 6.9(a)): the circle glued with the variable groups at
their links, plus the fixed groups (`combine`, Definition 7.6). -/
def genNet (ri : RingIn) : Net := combine (genUnit ri) ri.gs

/-- **The generic candidate**: the generic network with the computed closed solution. -/
def genericRes (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Res :=
  closedRes A Gx (genNet ri)

theorem map_edge_revLinks (gs : List Group) : (revLinks gs).map Inc.edge = linkEdges gs := by
  simp only [revLinks, linkEdges, List.map_flatMap, List.map_map]
  rfl

theorem mem_revLinks {gs : List Group} {j : Inc} (hj : j ∈ revLinks gs) :
    ∃ g ∈ gs.filter (·.var), ∃ j' ∈ g.net.inc, j = ⟨j'.far, j'.port, j'.edge⟩ := by
  obtain ⟨g, hg, hj⟩ := List.mem_flatMap.1 hj
  obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
  exact ⟨g, hg, j', hj', rfl⟩

/-- The hypotheses of the generic candidate: a valid input, variable groups owned by their
vertices, whose auxiliary names avoid the groups' link names and the outer incidence names. -/
structure GenOK (Gx : MGraph) (ri : RingIn) : Prop where
  wf : Gx.WF
  ok : ri.OK Gx
  own : ∀ g ∈ ri.gs, g.var = true → g.net.Owned g.U
  a8 : ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
    ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.ext)
  outer : ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
    (ri.inc.map fun j ↦ extName j.edge)

theorem thirds_genericRes (A : JoinQuery → Option (List Bool))
    (hT : ∀ g ∈ ri.gs, g.var = true → g.net.Thirds) : (genericRes A Gx ri).net.Thirds :=
  thirds_combine (Circle.thirds_ownNet _ _ _ _ _) hT

theorem cyc_sub_W : ∀ v ∈ ri.cyc, v ∈ ri.W := fun _ hv ↦ List.mem_append_left _ hv

theorem U_sub_W {g : Group} (hg : g ∈ ri.gs.filter (·.var)) : ∀ v ∈ g.U, v ∈ ri.W :=
  fun _ hv ↦ List.mem_append_right _ (List.mem_flatMap.2 ⟨g, (List.mem_filter.1 hg).1, hv⟩)

namespace GenOK

variable (h : GenOK Gx ri)
include h

theorem var_valid {g : Group} (hg : g ∈ ri.gs.filter (·.var)) :
    g.U.Disjoint ri.cyc ∧ g.net.WF ∧ g.net.Sound Gx g.U ∧ g.net.inc ≠ [] ∧
      IncOK Gx g.U g.net.inc ∧ (∀ j ∈ g.net.inc, j.far ∈ ri.cyc) ∧
      g.net.closeAt.IsBridgeless ∧ g.net.H.IsConnected := by
  obtain ⟨-, -, -, -, -, -, hgs, -⟩ := h.ok
  have hg' := List.mem_filter.1 hg
  exact valid_var' (hgs g hg'.1) (by simpa using hg'.2)

theorem nodup_links : (linkEdges ri.gs).Nodup := by
  obtain ⟨-, -, -, -, -, -, hgs, hW, -⟩ := h.ok
  have hnd : (ri.cyc ++ (ri.gs.filter (·.var)).flatMap Group.U).Nodup :=
    (((List.filter_sublist).flatMap Group.U).append_left ri.cyc).nodup hW
  have hU := (List.nodup_flatMap.1 (List.nodup_append.1 hnd).2.1).2
  refine List.nodup_flatMap.2 ⟨fun g hg ↦ (h.var_valid hg).2.2.2.2.1.1, ?_⟩
  refine hU.imp_of_mem fun {a b} ha hb hab ↦ ?_
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  exact links_disjoint (hgs a ha'.1) (by simpa using ha'.2) (hgs b hb'.1) (by simpa using hb'.2)
    hab

/-- An outer incidence is not a link. -/
theorem outer_not_link {j : Inc} (hj : j ∈ ri.inc) : j.edge ∉ linkEdges ri.gs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hinc, -⟩ := h.ok
  intro he
  obtain ⟨g, hg, he⟩ := List.mem_flatMap.1 he
  obtain ⟨j', hj', hjj⟩ := List.mem_map.1 he
  obtain ⟨-, -, -, -, hI, hfar, -⟩ := h.var_valid hg
  obtain ⟨-, hp', -, he'⟩ := hI.2 j' hj'
  obtain ⟨-, -, hf, he⟩ := hinc.2 j hj
  have hp'W := U_sub_W hg _ hp'
  have hf'W := cyc_sub_W _ (hfar j' hj')
  rw [hjj] at he'
  rcases he with h1 | h1 <;> rcases he' with h2 | h2 <;> rw [h1] at h2 <;>
    simp only [Prod.mk.injEq] at h2
  · exact hf (h2.2 ▸ hf'W)
  · exact hf (h2.2 ▸ hp'W)
  · exact hf (h2.1 ▸ hp'W)
  · exact hf (h2.1 ▸ hf'W)

theorem nodup_edges : ((ri.inc ++ revLinks ri.gs).map Inc.edge).Nodup := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hinc, -⟩ := h.ok
  rw [List.map_append, map_edge_revLinks]
  refine List.nodup_append.2 ⟨hinc.1, h.nodup_links, fun a ha b hb hab ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
  exact h.outer_not_link hj (hab ▸ hb)

theorem circOK : Circle.OK Gx ri.cyc ri.ces (ri.inc ++ revLinks ri.gs) := by
  obtain ⟨hk, -, -, -, -, hstep, -, -, -, -, -, hport, -⟩ := h.ok
  refine ⟨hk, fun i hi ↦ (hstep i hi).1, fun i hi ↦ (hstep i hi).2, fun j hj ↦ ?_,
    h.nodup_edges⟩
  rcases List.mem_append.1 hj with hj | hj
  · exact hport j hj
  · obtain ⟨g, hg, j', hj', rfl⟩ := mem_revLinks hj
    exact (h.var_valid hg).2.2.2.2.2.1 j' hj'

theorem incOK : IncOK Gx ri.cyc (ri.inc ++ revLinks ri.gs) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hinc, -⟩ := h.ok
  refine ⟨h.nodup_edges, fun j hj ↦ ?_⟩
  rcases List.mem_append.1 hj with hj | hj
  · obtain ⟨hl, hp, hf, he⟩ := hinc.2 j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hport, -⟩ := h.ok
    exact ⟨hl, hport j hj, fun hc ↦ hf (cyc_sub_W _ hc), he⟩
  · obtain ⟨g, hg, j', hj', rfl⟩ := mem_revLinks hj
    obtain ⟨hd, -, -, -, hI, hfar, -⟩ := h.var_valid hg
    obtain ⟨hl, hp, -, he⟩ := hI.2 j' hj'
    exact ⟨hl, hfar j' hj', fun hc ↦ hd hp hc, he.symm⟩

/-- The owned circle with all incidences is a valid result for the cycle. -/
theorem valid_unit : (Circle.ownRes ri.tag 0 Gx ri.cyc ri.ces (ri.inc ++ revLinks ri.gs)).Valid
    Gx ri.cyc :=
  h.circOK.valid_ownRes h.wf h.incOK

theorem ext_var : ((ri.gs.filter (·.var)).flatMap fun g ↦ g.net.ext) =
    (linkEdges ri.gs).map extName := by
  rw [linkEdges, List.map_flatMap]
  refine List.flatMap_congr fun g hg ↦ ?_
  rw [(h.var_valid hg).2.1.ext_eq, List.map_map]
  rfl

theorem combOK : CombOK Gx ri.cyc (genUnit ri) ri.gs := by
  obtain ⟨hw, hs, hi, -⟩ := h.valid_unit
  obtain ⟨-, -, -, -, -, -, hgs, hW, hauxN, hfresh, -⟩ := h.ok
  have hext : (genUnit ri).ext = ((ri.inc ++ revLinks ri.gs).map fun j ↦ extName j.edge) := rfl
  have hauxU : ∀ s ∈ (genUnit ri).aux, ∃ i, s = freshName ri.tag i := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
    exact ⟨0 + i, rfl⟩
  have hvar : ∀ s ∈ (ri.gs.filter (·.var)).flatMap (fun g ↦ g.net.aux), ∀ i,
      s ≠ freshName ri.tag i := by
    intro s hs i
    obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hs
    exact hfresh g (List.mem_filter.1 hg).1 (by simpa using (List.mem_filter.1 hg).2) s hs i
  refine ⟨hw, hs, hi, Circle.owned_ownNet _ _ _ _ _, hgs, h.own, hW, fun g hg hv j hj ↦ ?_,
    fun j hj ↦ ?_, ?_, fun s hs ↦ ?_⟩
  · have : j.edge ∈ linkEdges ri.gs := mem_linkEdges (List.mem_filter.2 ⟨hg, by simpa using hv⟩) hj
    rw [← map_edge_revLinks] at this
    exact List.mem_map.2 (by
      obtain ⟨j', hj', he⟩ := List.mem_map.1 this
      exact ⟨j', List.mem_append_right _ hj', he⟩)
  · rcases List.mem_append.1 hj with hj | hj
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, hinc, -⟩ := h.ok
      refine Or.inr fun g hg hf ↦ (hinc.2 j hj).2.2.1 ?_
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hf⟩)
    · left
      rw [← map_edge_revLinks]
      exact List.mem_map_of_mem hj
  · refine List.nodup_append.2 ⟨(List.nodup_append.1 hw.2.2.2.2.2.2.2).1, hauxN,
      fun a ha b hb hab ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hauxU a ha
    exact hvar b hb i hab.symm
  · intro hs'
    rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨i, rfl⟩ := hauxU s hs
      rcases List.mem_append.1 hs' with hs' | hs'
      · exact (List.nodup_append.1 hw.2.2.2.2.2.2.2).2.2 _ hs _ hs' rfl
      · rw [h.ext_var] at hs'
        obtain ⟨e, -, he⟩ := List.mem_map.1 hs'
        exact Circle.freshName_ne_extName _ _ _ he.symm
    · rcases List.mem_append.1 hs' with hs' | hs'
      · rw [hext, List.map_append] at hs'
        rcases List.mem_append.1 hs' with hs' | hs'
        · exact h.outer hs hs'
        · apply h.a8 hs
          rw [h.ext_var, ← map_edge_revLinks, List.map_map]
          exact hs'
      · exact h.a8 hs hs'

theorem bridgeless_unit : (genUnit ri).H.IsBridgeless := by
  obtain ⟨-, -, -, -, hb, -⟩ := h.valid_unit
  exact hb

theorem cExt_unit : ∀ c ∈ (genUnit ri).cExt, 0 ≤ c := by
  obtain ⟨-, -, -, hc, -⟩ := h.valid_unit
  exact hc

/-- **The generic candidate is valid** for the piece `ri.W`. -/
theorem valid_genericRes {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A) :
    (genericRes A Gx ri).Valid Gx ri.W :=
  valid_combRes hA h.combOK h.bridgeless_unit h.cExt_unit

/-- The generic candidate carries exactly the outer incidences. -/
theorem inc_genericRes (A : JoinQuery → Option (List Bool)) :
    (genericRes A Gx ri).net.inc = ri.inc := by
  change (combine (genUnit ri) ri.gs).inc = ri.inc
  rw [h.combOK.inc_combine]
  change (ri.inc ++ revLinks ri.gs).filter _ = ri.inc
  rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
  · intro j hj
    rw [← map_edge_revLinks]
    simpa using List.mem_map_of_mem hj
  · intro j hj
    simpa using h.outer_not_link hj

/-- The auxiliary names of the generic candidate: the groups' names and fresh names of the tag. -/
theorem aux_genericRes (A : JoinQuery → Option (List Bool)) :
    ∀ s ∈ (genericRes A Gx ri).net.aux,
      (∃ g ∈ ri.gs, s ∈ g.net.aux ∨ s ∈ g.net.ext) ∨ ∃ i, s = freshName ri.tag i := by
  intro s hs
  change s ∈ (combine (genUnit ri) ri.gs).aux at hs
  rw [aux_combine, ← h.ext_var] at hs
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
      exact Or.inr ⟨0 + i, rfl⟩
    · obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hs
      exact Or.inl ⟨g, (List.mem_filter.1 hg).1, Or.inl hs⟩
  · obtain ⟨g, hg, hs⟩ := List.mem_flatMap.1 hs
    exact Or.inl ⟨g, (List.mem_filter.1 hg).1, Or.inr hs⟩

theorem value_genUnit : (genUnit ri).value = 4 / 3 * (ri.k : ℚ) - 4 / 3 :=
  Circle.value_ownRes (Gx := Gx) h.circOK.k_pos

/-- **The value of the generic network** (Lemma 6.9(a)): `4k/3 − 4/3 + F`. -/
theorem value_genericRes (A : JoinQuery → Option (List Bool)) :
    (genericRes A Gx ri).net.value = 4 / 3 * ri.k + ri.F - 4 / 3 := by
  change (combine (genUnit ri) ri.gs).value = _
  rw [h.combOK.value_combine, h.value_genUnit, RingIn.F]
  ring

/-- The closed solution of the generic candidate costs at most its value. -/
theorem closed_genericRes {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A) :
    ((genericRes A Gx ri).closed.sum : ℚ) ≤ 4 / 3 * ri.k + ri.F - 4 / 3 := by
  have := closed_combRes_le hA h.combOK h.bridgeless_unit h.cExt_unit
  rw [h.value_genUnit] at this
  change ((closedRes A Gx (combine (genUnit ri) ri.gs)).closed.sum : ℚ) ≤ _
  rw [RingIn.F]
  linarith

theorem owned_genericRes (A : JoinQuery → Option (List Bool)) :
    (genericRes A Gx ri).net.Owned ri.W :=
  owned_combRes h.combOK

end GenOK


/-! ### The candidates with at least three used sites -/

/-- **The candidate of Lemma 6.11**: the generic network with the closed solution of Lemma 6.11
for the simplified configuration. -/
def res51 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Res :=
  { genericRes A Gx ri with closed := closed51 A Gx ri (simplify A Gx ri) }

theorem res51_net (A : JoinQuery → Option (List Bool)) :
    (res51 A Gx ri).net = (genericRes A Gx ri).net := rfl

namespace GenOK

variable (h : GenOK Gx ri)
include h

/-- With at least three used sites, the candidate of Lemma 6.11 is valid for the piece `ri.W`. -/
theorem valid_res51 {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (h3 : 3 ≤ ((simplify A Gx ri).us ri).length) :
    (res51 A Gx ri).Valid Gx ri.W := by
  obtain ⟨hw, hs, hi, hc, hb, -⟩ := h.valid_genericRes hA
  obtain ⟨h1, h2, h3', h4, -⟩ := lemma51_simplify hA hTT h.ok h.own h3
  exact ⟨hw, hs, hi, hc, hb, h1, h2, h3', h4⟩

/-- **The ring outcome with at least three used sites** (Theorem 6.17, case `m ≥ 3`), with
`F' = F`: the generic candidate and the candidate of Lemma 6.11. -/
theorem ringOutcome_three {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (h3 : 3 ≤ ((simplify A Gx ri).us ri).length) :
    RingOutcome Gx ri [genericRes A Gx ri, res51 A Gx ri] := by
  obtain ⟨-, -, -, -, h5, h6⟩ := lemma51_simplify hA hTT h.ok h.own h3
  refine ⟨ri.F, le_rfl, ⟨genericRes A Gx ri, by simp, rfl, (h.value_genericRes A).le⟩,
    Or.inl ⟨res51 A Gx ri, by simp, rfl, ?_⟩⟩
  exact h5.trans (by linarith)

end GenOK

end generic

end Ring

end GraphicTSP
