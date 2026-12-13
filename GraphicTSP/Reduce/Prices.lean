module

public import GraphicTSP.Reduce.Transport

/-!
# The prices `c_W`, `ℓ(W)` and `u(W)` (§3.1)

Facts about the exact costs `MGraph.cW` and the prices `MGraph.ellW`, `MGraph.uW` (defined in
`Found/Spec.lean` and `Reduce/Spec.lean` as `sInf`/`sSup` over ℕ). All results assume a
well-formed graph `G` and a duplicate-free list `W` of its vertices inducing a connected subgraph.

* **Tree joins** (`exists_isConnOdd_le`, `cW_le_two_mul`): for every even `X ⊆ W` some multiset
  inside `W` connects `W`, has odd set `X` and at most `2(|W| − 1)` edges (a spanning tree of
  `G[W]`, its `X`-join once and its other edges twice). So `c_W(X)` is attained
  (`exists_cW_eq`), the set defining `u(W)` is bounded (`bddAbove_uSet`), and
  `ℓ(W) ≤ u(W) ≤ 2(|W| − 1)` (`ellW_le_uW`, `uW_le_two_mul`).
* **The forest bound** (`forest_bound`): if every component of the support of `m` meets `B`, then
  `|W| ≤ |m| + |B|`; for `ℓ(W)`: `|W| ≤ ℓ(W) + |∂W|` (`card_le_ellW_add`).
* **Boundaries inside a small connected set** (`uW_le_ellW_add`, Lemma 3.2(d)): if `∂W ⊆ S`
  for a connected `S ⊆ W`, then `u(W) ≤ ℓ(W) + 2(|S| − 1)` (add a tree join on `S` to a
  minimizer of `ℓ(W)`).
* **One boundary vertex** (`uW_le_ellW_of_bdry_subset`, Lemma 3.2(d)): if `∂W ⊆ {v}`, then
  `u(W) ≤ ℓ(W)`.
* Boundaries (`mem_bdry`, `inside_of_not_mem_bdry`, `bdry_ne_nil`): a vertex of `W` off the
  boundary has all its edges inside `W`; a nonempty proper `W` in a connected graph has a
  boundary vertex.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

variable {G : MGraph} {W X : List ℕ}

/-! ### Boundaries -/

theorem bdry_subset : G.bdry W ⊆ W := fun _ hv ↦ (List.mem_filter.1 hv).1

theorem nodup_bdry (hW : W.Nodup) : (G.bdry W).Nodup := hW.filter _

/-- A vertex of `W` is on the boundary iff some edge joins it to a vertex outside `W`. -/
theorem mem_bdry {v : ℕ} : v ∈ G.bdry W ↔ v ∈ W ∧ ∃ e : G.Edge,
    ((G.ends e).1 = v ∧ (G.ends e).2 ∉ W) ∨ ((G.ends e).2 = v ∧ (G.ends e).1 ∉ W) := by
  have hc : ∀ a : ℕ, W.contains a = false ↔ a ∉ W := fun a ↦ by simp
  unfold bdry
  simp only [List.mem_filter, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', hc]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    exact ⟨⟨i, hi⟩, h⟩
  · rintro ⟨e, h⟩
    exact ⟨G.ends e, G.ends_mem e, h⟩

/-- The first end of an edge leaving `W` is a boundary vertex. -/
theorem fst_mem_bdry {e : G.Edge} (h1 : (G.ends e).1 ∈ W) (h2 : (G.ends e).2 ∉ W) :
    (G.ends e).1 ∈ G.bdry W :=
  mem_bdry.2 ⟨h1, e, Or.inl ⟨rfl, h2⟩⟩

/-- The second end of an edge leaving `W` is a boundary vertex. -/
theorem snd_mem_bdry {e : G.Edge} (h1 : (G.ends e).1 ∉ W) (h2 : (G.ends e).2 ∈ W) :
    (G.ends e).2 ∈ G.bdry W :=
  mem_bdry.2 ⟨h2, e, Or.inr ⟨rfl, h1⟩⟩

/-- The edges at a vertex of `W` off the boundary are inside `W`. -/
theorem inside_of_not_mem_bdry {v : ℕ} (hv : v ∈ W) (hb : v ∉ G.bdry W) {e : G.Edge}
    (he : G.Incident e v) : Inside G W e := by
  rcases he with h | h
  · refine ⟨h ▸ hv, ?_⟩
    by_contra h2
    exact hb (h ▸ fst_mem_bdry (h ▸ hv) h2)
  · refine ⟨?_, h ▸ hv⟩
    by_contra h1
    exact hb (h ▸ snd_mem_bdry h1 (h ▸ hv))

/-- At a vertex of `W` off the boundary, a multiset and its part inside `W` have the same
degree. -/
theorem degOf_eq_of_not_mem_bdry {v : ℕ} (hv : v ∈ W) (hb : v ∉ G.bdry W) (m : G.Edge → ℕ) :
    G.degOf (fun e ↦ if Inside G W e then m e else 0) v = G.degOf m v := by
  unfold degOf
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : G.Incident e v
  · simp [he, inside_of_not_mem_bdry hv hb he]
  · simp [he]

/-- **A nonempty proper subset of a connected graph has a boundary vertex.** -/
theorem bdry_ne_nil (hconn : G.IsConnected) {w v : ℕ} (hw : w ∈ W) (hwV : w ∈ G.verts)
    (hv : v ∈ G.verts) (hvW : v ∉ W) : G.bdry W ≠ [] := by
  intro hnil
  have hpres : ∀ e : G.Edge, True → ((G.ends e).1 ∈ W ↔ (G.ends e).2 ∈ W) := by
    intro e _
    constructor
    · intro h1
      by_contra h2
      have := fst_mem_bdry h1 h2
      rw [hnil] at this
      exact List.not_mem_nil this
    · intro h2
      by_contra h1
      have := snd_mem_bdry h1 h2
      rw [hnil] at this
      exact List.not_mem_nil this
  exact hvW (((hconn w hwV v hv).iff_of_forall hpres).1 hw)

/-! ### Tree joins and exact costs -/

/-- The exact cost is at most the size of any connected multiset inside `W` with odd set `X`. -/
theorem cW_le_size {m : G.Edge → ℕ} (h : G.IsConnOdd m W X) : G.cW W X ≤ G.size m :=
  Nat.sInf_le ⟨m, h, rfl⟩

/-- The exact cost is attained as soon as some solution exists. -/
theorem exists_cW_eq (h : ∃ m, G.IsConnOdd m W X) :
    ∃ m, G.IsConnOdd m W X ∧ G.size m = G.cW W X := by
  obtain ⟨m, hm⟩ := h
  exact Nat.sInf_mem (s := {k | ∃ m, G.IsConnOdd m W X ∧ G.size m = k}) ⟨_, m, hm, rfl⟩

/-- **Tree join**: for a duplicate-free even `X ⊆ W`, some multiset inside `W` connects `W`, has
odd set `X` on `W` and at most `2(|W| − 1)` edges (Lemma 3.2(a)). -/
theorem exists_isConnOdd_le (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W)
    (hX : X.Nodup) (hXW : X ⊆ W) (hev : Even X.length) :
    ∃ m, G.IsConnOdd m W X ∧ G.size m ≤ 2 * (W.length - 1) := by
  set H := G.induce W with hH_def
  have hH : H.WF := wf_induce hG
  have hHc : H.IsConnected := hc.2
  have hmemH : ∀ v ∈ W, v ∈ H.verts := fun v hv ↦ mem_induce_verts.2 ⟨hWV hv, hv⟩
  obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil _ hc.1
  have hne : H.verts ≠ [] := List.ne_nil_of_mem (hmemH w₀ hw₀)
  set q : List Bool := List.replicate H.edges.length true with hq
  have hq_true : ∀ e : H.Edge, H.edgeSet q e := by
    intro e
    simp [edgeSet, hq, e.isLt]
  set D := H.joinTree q with hD
  have hDconn : H.ConnectedBy (H.edgeSet D) := by
    refine (connectedBy_joinTree hH hHc q).mono fun e he ↦ ?_
    rcases he with he | he
    · exact absurd (hq_true e) he
    · exact he
  have hDcard : (Finset.univ.filter fun e : H.Edge ↦ D.getD e.val false = true).card + 1 =
      W.length := by
    have h1 := card_joinTree hH hHc hne q
    have h2 : H.numComponents (fun e ↦ ¬ H.edgeSet q e) = H.numComponents fun _ ↦ False :=
      numComponents_congr fun u v ↦ linked_congr fun e ↦ by simp [hq_true e]
    rw [h2, numComponents_eq_numLabels isLabeling_verts, numLabels_verts hH] at h1
    have h3 : H.verts.length = W.length := card_induce hG.nodup hW hWV
    rw [← h3, ← h1]
  obtain ⟨mJ, hmJ, hpar⟩ := exists_join' (G := H) (S := H.edgeSet D) hev hX
    fun x hx y hy ↦ hDconn x (hmemH x (hXW hx)) y (hmemH y (hXW hy))
  set mH : H.Edge → ℕ := fun j ↦
    if D.getD j.val false = true then (if mJ j % 2 = 1 then 1 else 2) else 0 with hmH
  have hmod : ∀ j, mH j % 2 = mJ j % 2 := by
    intro j
    by_cases hj : D.getD j.val false = true
    · simp only [hmH, hj, ↓reduceIte]
      split_ifs with h <;> omega
    · have : mJ j = 0 := by
        by_contra h0
        exact hj (hmJ j (Nat.pos_of_ne_zero h0))
      simp only [hmH, hj, this, ↓reduceIte, Bool.false_eq_true]
  have hpos : ∀ j, 0 < mH j ↔ H.edgeSet D j := by
    intro j
    change 0 < mH j ↔ D.getD j.val false = true
    by_cases hj : D.getD j.val false = true
    · simp only [hmH, hj, ↓reduceIte, iff_true]
      split_ifs <;> omega
    · simp only [hmH, hj, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false]
  have hsize : H.size mH ≤ 2 * (W.length - 1) := by
    have : H.size mH ≤ ∑ j : H.Edge, if D.getD j.val false = true then 2 else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simp only [hmH]
      split_ifs <;> omega
    refine this.trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    omega
  refine ⟨pushE (indE W) mH, ⟨insideOn_pushE mH, fun u hu v hv ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩
  · refine (linked_pushE_iff mH).2 ((hDconn u (hmemH u hu) v (hmemH v hv)).mono fun j hj ↦ ?_)
    exact (hpos j).2 hj
  · rw [degOf_pushE_indE, degOf_mod_two_congr hmod, hpar]
    split_ifs with h <;> simp [h]
  · rw [size_pushE]
    exact hsize

/-- **`c_W(X) ≤ 2(|W| − 1)`** for even `X ⊆ W` (tree join). -/
theorem cW_le_two_mul (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W)
    (hX : X.Nodup) (hXW : X ⊆ W) (hev : Even X.length) : G.cW W X ≤ 2 * (W.length - 1) := by
  obtain ⟨m, hm, hsize⟩ := exists_isConnOdd_le hG hW hWV hc hX hXW hev
  exact (cW_le_size hm).trans hsize

/-- `c_W(X)` is attained for even `X ⊆ W`. -/
theorem exists_cW_eq_of (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W)
    (hX : X.Nodup) (hXW : X ⊆ W) (hev : Even X.length) :
    ∃ m, G.IsConnOdd m W X ∧ G.size m = G.cW W X := by
  obtain ⟨m, hm, -⟩ := exists_isConnOdd_le hG hW hWV hc hX hXW hev
  exact exists_cW_eq ⟨m, hm⟩

/-! ### `u(W)` -/

/-- The set whose supremum is `u(W)`. -/
def uSet (G : MGraph) (W : List ℕ) : Set ℕ :=
  {k | ∃ X : List ℕ, X.Nodup ∧ X ⊆ G.bdry W ∧ Even X.length ∧ G.cW W X = k}

theorem uW_eq_sSup : G.uW W = sSup (uSet G W) := rfl

/-- The set defining `u(W)` contains `c_W(∅)`. -/
theorem cW_nil_mem_uSet : G.cW W [] ∈ uSet G W :=
  ⟨[], List.nodup_nil, List.nil_subset _, by simp, rfl⟩

/-- The set defining `u(W)` is bounded by `2(|W| − 1)`. -/
theorem bddAbove_uSet (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W) :
    BddAbove (uSet G W) := by
  refine ⟨2 * (W.length - 1), ?_⟩
  rintro _ ⟨X, hX, hXB, hev, rfl⟩
  exact cW_le_two_mul hG hW hWV hc hX (List.Subset.trans hXB bdry_subset) hev

/-- `c_W(X) ≤ u(W)` for every even `X ⊆ ∂W`. -/
theorem cW_le_uW (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W)
    (hX : X.Nodup) (hXB : X ⊆ G.bdry W) (hev : Even X.length) : G.cW W X ≤ G.uW W :=
  le_csSup (bddAbove_uSet hG hW hWV hc) ⟨X, hX, hXB, hev, rfl⟩

/-- `u(W) ≤ k` as soon as `c_W(X) ≤ k` for every even `X ⊆ ∂W`. -/
theorem uW_le {k : ℕ}
    (h : ∀ X : List ℕ, X.Nodup → X ⊆ G.bdry W → Even X.length → G.cW W X ≤ k) :
    G.uW W ≤ k := by
  refine csSup_le ⟨_, cW_nil_mem_uSet⟩ ?_
  rintro _ ⟨X, hX, hXB, hev, rfl⟩
  exact h X hX hXB hev

/-- **`u(W) ≤ 2(|W| − 1)`.** -/
theorem uW_le_two_mul (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W) :
    G.uW W ≤ 2 * (W.length - 1) :=
  uW_le fun _ hX hXB hev ↦ cW_le_two_mul hG hW hWV hc hX (List.Subset.trans hXB bdry_subset) hev

/-! ### `ℓ(W)` -/

/-- The multisets admissible for `ℓ(W)`: inside `W`, odd only on `∂W`, and every vertex of `W`
linked to `∂W`. -/
def EllFeas (G : MGraph) (W : List ℕ) (m : G.Edge → ℕ) : Prop :=
  G.InsideOn m W ∧ (∀ v ∈ W, G.degOf m v % 2 = 1 → v ∈ G.bdry W) ∧
    ∀ v ∈ W, ∃ b ∈ G.bdry W, G.Linked (fun e ↦ 0 < m e) v b

/-- `ℓ(W)` is at most the size of any admissible multiset. -/
theorem ellW_le_size {m : G.Edge → ℕ} (h : EllFeas G W m) : G.ellW W ≤ G.size m :=
  Nat.sInf_le ⟨m, h.1, h.2.1, h.2.2, rfl⟩

/-- `ℓ(W)` is attained as soon as some admissible multiset exists. -/
theorem exists_ellW_eq (h : ∃ m, EllFeas G W m) : ∃ m, EllFeas G W m ∧ G.size m = G.ellW W := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', h1, h2, h3, h4⟩ := Nat.sInf_mem (s := {k | ∃ m : G.Edge → ℕ, G.InsideOn m W ∧
    (∀ v ∈ W, G.degOf m v % 2 = 1 → v ∈ G.bdry W) ∧
    (∀ v ∈ W, ∃ b ∈ G.bdry W, G.Linked (fun e ↦ 0 < m e) v b) ∧ G.size m = k})
    ⟨_, m, hm.1, hm.2.1, hm.2.2, rfl⟩
  exact ⟨m', ⟨h1, h2, h3⟩, h4⟩

/-- A connected even multiset inside `W` is admissible for `ℓ(W)` when `∂W` is nonempty. -/
theorem ellFeas_of_isConnOdd_nil {m : G.Edge → ℕ} (hm : G.IsConnOdd m W [])
    (hb : G.bdry W ≠ []) : EllFeas G W m := by
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hb
  refine ⟨hm.1, fun v hv hodd ↦ ?_, fun v hv ↦ ⟨b, hb, hm.2.1 v hv b (bdry_subset hb)⟩⟩
  have := (hm.2.2 v hv).1 hodd
  simp at this

/-- With a boundary vertex, `ℓ(W)` has an admissible multiset. -/
theorem exists_ellFeas (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W)
    (hb : G.bdry W ≠ []) : ∃ m, EllFeas G W m := by
  obtain ⟨m, hm, -⟩ := exists_isConnOdd_le hG hW hWV hc List.nodup_nil (List.nil_subset _)
    (by simp)
  exact ⟨m, ellFeas_of_isConnOdd_nil hm hb⟩

/-- **`ℓ(W) ≤ u(W)`.** -/
theorem ellW_le_uW (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W) :
    G.ellW W ≤ G.uW W := by
  by_cases hb : G.bdry W = []
  · -- no admissible multiset: `ℓ(W) = sInf ∅ = 0`
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hc.1
    have hempty : {k | ∃ m : G.Edge → ℕ, G.InsideOn m W ∧
        (∀ v ∈ W, G.degOf m v % 2 = 1 → v ∈ G.bdry W) ∧
        (∀ v ∈ W, ∃ b ∈ G.bdry W, G.Linked (fun e ↦ 0 < m e) v b) ∧ G.size m = k} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun k ⟨m, _, _, h, _⟩ ↦ ?_
      obtain ⟨b, hb', -⟩ := h w hw
      rw [hb] at hb'
      exact absurd hb' List.not_mem_nil
    have : G.ellW W = 0 := by
      unfold ellW
      rw [hempty, Nat.sInf_empty]
    rw [this]
    exact Nat.zero_le _
  · obtain ⟨m, hm, hsize⟩ := exists_cW_eq_of hG hW hWV hc List.nodup_nil (List.nil_subset _)
      (by simp)
    calc G.ellW W ≤ G.size m := ellW_le_size (ellFeas_of_isConnOdd_nil hm hb)
      _ = G.cW W [] := hsize
      _ ≤ G.uW W := cW_le_uW hG hW hWV hc List.nodup_nil (List.nil_subset _) (by simp)

/-! ### The forest bound -/

/-- **The forest bound**: if every vertex of `W` is linked by the support of `m` to a vertex of
`B`, then `|W| ≤ |m| + |B|`. -/
theorem forest_bound (hG : G.WF) {m : G.Edge → ℕ} {B : List ℕ} (hW : W.Nodup)
    (hWV : W ⊆ G.verts) (hB : ∀ v ∈ W, ∃ b ∈ B, G.Linked (fun e ↦ 0 < m e) v b) :
    W.length ≤ G.size m + B.length := by
  have h1 := card_le_numComponents_add_size hG m
  have h2 := numComponents_le_of_linked (fun e ↦ 0 < m e) W B hB
  have h3 := length_filter_not_mem hG.nodup hW hWV
  omega

/-- **`|W| ≤ ℓ(W) + |∂W|`** (forest bound for a minimizer of `ℓ(W)`). -/
theorem card_le_ellW_add (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts)
    (hex : ∃ m, EllFeas G W m) : W.length ≤ G.ellW W + (G.bdry W).length := by
  obtain ⟨m, hm, hsize⟩ := exists_ellW_eq hex
  rw [← hsize]
  exact forest_bound hG hW hWV hm.2.2

/-! ### Small boundaries -/

/-- The parity of the number of entries satisfying an exclusive or. -/
theorem length_filter_xor_mod_two (l : List ℕ) (p q : ℕ → Bool) :
    (l.filter fun v ↦ xor (p v) (q v)).length % 2 =
      ((l.filter p).length + (l.filter q).length) % 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

/-- **Tree join on a boundary set** (Lemma 3.2(d)): if `∂W` lies in a connected set `S ⊆ W`,
then `u(W) ≤ ℓ(W) + 2(|S| − 1)`. -/
theorem uW_le_ellW_add (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) {S : List ℕ}
    (hS : S.Nodup) (hSW : S ⊆ W) (hcS : G.ConnSet S) (hbS : G.bdry W ⊆ S)
    (hex : ∃ m, EllFeas G W m) : G.uW W ≤ G.ellW W + 2 * (S.length - 1) := by
  classical
  obtain ⟨mℓ, hmℓ, hsize⟩ := exists_ellW_eq hex
  refine uW_le fun X hX hXB hev ↦ ?_
  have hXS : X ⊆ S := List.Subset.trans hXB hbS
  set odd : ℕ → Bool := fun v ↦ decide (G.degOf mℓ v % 2 = 1) with hodd
  set Y := S.filter fun v ↦ xor (odd v) (decide (v ∈ X)) with hY
  have hYS : Y ⊆ S := fun v hv ↦ (List.mem_filter.1 hv).1
  have hYev : Even Y.length := by
    have h1 := length_filter_xor_mod_two S odd fun v ↦ decide (v ∈ X)
    rw [← hY] at h1
    have h2 : (S.filter odd).length = (W.filter odd).length := by
      refine length_filter_congr hS hW odd fun v hv ↦ ⟨fun h ↦ hSW h, fun h ↦ ?_⟩
      exact hbS (hmℓ.2.1 v h (by simpa [hodd] using hv))
    have h3 : Even (W.filter odd).length :=
      even_length_filter_odd_of_insideOn hG hmℓ.1 hW hWV
    have h4 : (S.filter fun v ↦ decide (v ∈ X)).length = X.length := by
      have := length_filter_congr hS hX (fun v ↦ decide (v ∈ X)) fun v hv ↦
        ⟨fun _ ↦ by simpa using hv, fun h ↦ hXS h⟩
      rw [this, List.filter_eq_self.2 fun v hv ↦ by simpa using hv]
    rw [Nat.even_iff] at h3 hev ⊢
    omega
  obtain ⟨t, ht, htsize⟩ :=
    exists_isConnOdd_le hG hS (List.Subset.trans hSW hWV) hcS (hS.filter _) hYS hYev
  have hmono : ∀ {u v}, G.Linked (fun e ↦ 0 < mℓ e) u v ∨ G.Linked (fun e ↦ 0 < t e) u v →
      G.Linked (fun e ↦ 0 < (mℓ + t) e) u v := by
    rintro u v (h | h)
    · exact h.mono fun e he ↦ by simp only [Pi.add_apply]; omega
    · exact h.mono fun e he ↦ by simp only [Pi.add_apply]; omega
  have hconn : G.IsConnOdd (mℓ + t) W X := by
    refine ⟨fun e he ↦ ?_, fun u hu v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [Pi.add_apply] at he
      rcases Nat.eq_zero_or_pos (mℓ e) with h0 | h0
      · have := ht.1 e (by omega)
        exact ⟨hSW this.1, hSW this.2⟩
      · exact hmℓ.1 e h0
    · obtain ⟨b₁, hb₁, hub₁⟩ := hmℓ.2.2 u hu
      obtain ⟨b₂, hb₂, hvb₂⟩ := hmℓ.2.2 v hv
      exact ((hmono (Or.inl hub₁)).trans (hmono (Or.inr (ht.2.1 b₁ (hbS hb₁) b₂ (hbS hb₂))))).trans
        (hmono (Or.inl hvb₂.symm))
    · rw [degOf_add]
      by_cases hvS : v ∈ S
      · have h1 := ht.2.2 v hvS
        have h2 : v ∈ Y ↔ xor (odd v) (decide (v ∈ X)) = true := by
          simp [hY, hvS]
        rw [h2] at h1
        simp only [hodd] at h1
        by_cases hX' : v ∈ X <;> by_cases hO : G.degOf mℓ v % 2 = 1 <;>
          simp [hX', hO] at h1 ⊢ <;> omega
      · have h0 : G.degOf t v = 0 := degOf_eq_zero_of_insideOn ht.1 hvS
        have hX' : v ∉ X := fun h ↦ hvS (hXS h)
        have hE : ¬ G.degOf mℓ v % 2 = 1 := fun h ↦ hvS (hbS (hmℓ.2.1 v hv h))
        simp only [h0, Nat.add_zero, hX', iff_false]
        exact hE
  calc G.cW W X ≤ G.size (mℓ + t) := cW_le_size hconn
    _ = G.ellW W + G.size t := by rw [size_add, hsize]
    _ ≤ G.ellW W + 2 * (S.length - 1) := by omega

/-- **One boundary vertex** (Lemma 3.2(d)): if `∂W ⊆ {v}` and `ℓ(W)` has an admissible
multiset, then `u(W) ≤ ℓ(W)`. -/
theorem uW_le_ellW_of_bdry_subset (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts) {v : ℕ}
    (hbv : G.bdry W ⊆ [v]) (hex : ∃ m, EllFeas G W m) : G.uW W ≤ G.ellW W := by
  classical
  obtain ⟨m, hm, hsize⟩ := exists_ellW_eq hex
  refine uW_le fun X hX hXB hev ↦ ?_
  have hXnil : X = [] := by
    have hle : X.length ≤ 1 := by
      have := length_le_of_subset hX (List.Subset.trans hXB hbv)
      simpa using this
    rcases X with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · simp at hev
    · simp at hle
  subst hXnil
  -- the odd vertices of `m` are on `∂W ⊆ {v}`, and they are even in number: there are none
  have hnoodd : ∀ x ∈ W, ¬ G.degOf m x % 2 = 1 := by
    intro x hx hodd
    have hev' := even_length_filter_odd_of_insideOn hG hm.1 hW hWV
    have hsub : W.filter (fun v ↦ decide (G.degOf m v % 2 = 1)) ⊆ [v] := by
      intro y hy
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      exact hbv (hm.2.1 y hy.1 hy.2)
    have hle := length_le_of_subset (hW.filter _) hsub
    have hpos : 0 < (W.filter fun v ↦ decide (G.degOf m v % 2 = 1)).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hx, by simpa using hodd⟩)
    rw [Nat.even_iff] at hev'
    simp at hle
    omega
  have hconn : G.IsConnOdd m W [] := by
    refine ⟨hm.1, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨b₁, hb₁, hxb⟩ := hm.2.2 x hx
      obtain ⟨b₂, hb₂, hyb⟩ := hm.2.2 y hy
      have h1 : b₁ = v := by simpa using hbv hb₁
      have h2 : b₂ = v := by simpa using hbv hb₂
      subst h1 h2
      exact hxb.trans hyb.symm
    · simp only [List.not_mem_nil, iff_false]
      exact hnoodd x hx
  rw [← hsize]
  exact cW_le_size hconn

end GraphicTSP.Reduce
