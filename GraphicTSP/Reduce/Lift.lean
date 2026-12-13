module

public import GraphicTSP.Reduce.Contract

/-!
# Lifting a solution of the contraction (Lemma 3.7(c))

`liftC E G W w F'` turns a solution `F'` of `G.contract W w` (a list aligned with its edges)
into a solution of `G`, with the exact solver `E` as a parameter:

1. copy every contracted multiplicity to the edge of `G` it comes from (`cLift`);
2. read the odd set `X` that these copies induce on `∂W` (`liftOdd`);
3. if `|X|` is odd, drop its first vertex `x₀` (`liftTarget`), so that the target `X'` is even;
4. add the solution `E (G, W, X')`, a least connected multiset inside `W` with odd set `X'`.

`lift_contract`: if `F'` is partial on the contraction, `E` satisfies `IsExactConnAlg cap E` and
`W` has at most `cap` inner edges, the lift is partial on `G`, has at most as many odd vertices as
`F'` (inside `W` at most `x₀` stays odd, and only when the contracted vertex `w` was odd), and
its size is at most `|F'| + u(W)`. `length_insideIdx_le` bounds the inner edges of a simple
graph by `|W|(|W| − 1)/2`, so a cap of `(K + 5)(K + 4)/2` covers every `|W| ≤ K + 5`
(`length_insideIdx_le_cap`, `lift_contract_of_le`).

The list functions (`degL`, `addL`, `cLift`, `liftOdd`, `liftTarget`, `liftC`) are plain
structural list programs, for the polynomial-time certification of the reduction.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

/-! ### List-level helpers -/

/-- A sum over `List.range` as a `Finset` sum. -/
theorem sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The degree of `v` in the multiset given by a list aligned with the edges of `G`. -/
def degL (G : MGraph) (l : List ℕ) (v : ℕ) : ℕ :=
  ((List.range G.edges.length).map fun i ↦
    if (G.edges.getD i (0, 0)).1 = v ∨ (G.edges.getD i (0, 0)).2 = v then l.getD i 0 else 0).sum

theorem degL_eq (G : MGraph) (l : List ℕ) (v : ℕ) : degL G l v = G.degOf (G.mult l) v := by
  rw [degL, sum_map_range, ← Fin.sum_univ_eq_sum_range]
  unfold degOf
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [getD_edges_eq]
  by_cases h : G.Incident e v
  · have h' : (G.ends e).1 = v ∨ (G.ends e).2 = v := h
    simp only [h, h', ↓reduceIte, mult]
  · have h' : ¬ ((G.ends e).1 = v ∨ (G.ends e).2 = v) := h
    simp only [h, h', ↓reduceIte]

/-- The entrywise sum of two lists, aligned with the edges of `G`. -/
def addL (G : MGraph) (a b : List ℕ) : List ℕ :=
  (List.range G.edges.length).map fun i ↦ a.getD i 0 + b.getD i 0

@[simp] theorem length_addL (G : MGraph) (a b : List ℕ) : (addL G a b).length = G.edges.length := by
  simp [addL]

theorem mult_addL (G : MGraph) (a b : List ℕ) : G.mult (addL G a b) = G.mult a + G.mult b := by
  funext e
  simp [mult, addL, List.getD_eq_getElem?_getD, e.isLt]

/-! ### The lift -/

/-- Copy the multiplicities of a solution of `G.contract W w` to the edges of `G` they come
from (zero on the other edges). -/
def cLift (G : MGraph) (W : List ℕ) (w : ℕ) (F' : List ℕ) : List ℕ :=
  (List.range G.edges.length).map fun i ↦
    if i ∈ G.contractIdx W w then F'.getD ((G.contractIdx W w).idxOf i) 0 else 0

@[simp] theorem length_cLift (G : MGraph) (W : List ℕ) (w : ℕ) (F' : List ℕ) :
    (cLift G W w F').length = G.edges.length := by
  simp [cLift]

/-- The odd vertices on `∂W` of a solution of `G`. -/
def liftOdd (G : MGraph) (W l : List ℕ) : List ℕ :=
  (G.bdry W).filter fun v ↦ degL G l v % 2 == 1

/-- The target odd set: `X` without its first vertex if `|X|` is odd. -/
def liftTarget (X : List ℕ) : List ℕ := if X.length % 2 = 1 then X.tail else X

/-- **The lift of a solution `F'` of the contraction** (Lemma 3.7(c)): the copies of `F'` plus
an exact solution inside `W` fixing the parities on `∂W`. -/
def liftC (E : MGraph × List ℕ × List ℕ → Option (List ℕ)) (G : MGraph) (W : List ℕ) (w : ℕ)
    (F' : List ℕ) : List ℕ :=
  addL G (cLift G W w F') ((E (G, W, liftTarget (liftOdd G W (cLift G W w F')))).getD [])

@[simp] theorem length_liftC (E : MGraph × List ℕ × List ℕ → Option (List ℕ)) (G : MGraph)
    (W : List ℕ) (w : ℕ) (F' : List ℕ) : (liftC E G W w F').length = G.edges.length :=
  length_addL _ _ _

variable {G : MGraph} {W : List ℕ} {w : ℕ}

/-- The copies are the pushforward along the provenance of the contracted edges. -/
theorem mult_cLift (F' : List ℕ) :
    G.mult (cLift G W w F') = pushE corig ((G.contract W w).mult F') := by
  funext e
  have hget : G.mult (cLift G W w F') e = if e.val ∈ G.contractIdx W w then
      F'.getD ((G.contractIdx W w).idxOf e.val) 0 else 0 := by
    simp [mult, cLift, List.getD_eq_getElem?_getD, e.isLt]
  rw [hget]
  by_cases he : ∃ j, corig (W := W) (w := w) j = e
  · obtain ⟨j, rfl⟩ := he
    rw [pushE_apply corig_injective]
    have hmem : (corig (W := W) (w := w) j).val ∈ G.contractIdx W w := List.getElem_mem _
    have : (G.contractIdx W w).idxOf (corig (W := W) (w := w) j).val = j.val :=
      nodup_contractIdx.idxOf_getElem _ _
    simp only [hmem, ↓reduceIte]
    rw [this]
    rfl
  · simp only [not_exists] at he
    rw [pushE_apply_of_not_mem _ he]
    have hnot : e.val ∉ G.contractIdx W w := by
      intro hmem
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
      exact he ⟨i, by simpa using hi⟩ (Fin.ext hie)
    simp [hnot]

theorem mem_liftOdd {l : List ℕ} {v : ℕ} :
    v ∈ liftOdd G W l ↔ v ∈ G.bdry W ∧ G.degOf (G.mult l) v % 2 = 1 := by
  simp [liftOdd, degL_eq]

theorem nodup_liftTarget {X : List ℕ} (h : X.Nodup) : (liftTarget X).Nodup := by
  unfold liftTarget
  split_ifs
  · exact h.sublist (List.tail_sublist X)
  · exact h

theorem liftTarget_subset (X : List ℕ) : liftTarget X ⊆ X := by
  unfold liftTarget
  split_ifs
  · exact (List.tail_sublist X).subset
  · exact List.Subset.refl X

theorem even_liftTarget (X : List ℕ) : Even (liftTarget X).length := by
  unfold liftTarget
  split_ifs with h
  · rw [List.length_tail, Nat.even_iff]; omega
  · rw [Nat.even_iff]; omega

/-- Membership in `X` and in its target differ at most at the first vertex, and only when
`|X|` is odd. -/
theorem mem_liftTarget_iff {X : List ℕ} (hX : X.Nodup) {v : ℕ}
    (h : ¬ (v ∈ X ↔ v ∈ liftTarget X)) : X.length % 2 = 1 ∧ X.head? = some v := by
  unfold liftTarget at h
  split_ifs at h with hodd
  · refine ⟨hodd, ?_⟩
    rcases X with _ | ⟨x, t⟩
    · simp at hodd
    · simp only [List.tail_cons, List.mem_cons] at h
      have hx : x ∉ t := (List.nodup_cons.1 hX).1
      by_cases hv : v = x
      · simp [hv]
      · simp [hv] at h
  · exact absurd Iff.rfl h

/-- The edges carrying the copies are not inside `W`. -/
theorem not_inside_of_pos_cLift (hG : G.WF) (hw : w ∈ W) {F' : List ℕ} {e : G.Edge}
    (he : 0 < G.mult (cLift G W w F') e) : ¬ Inside G W e := by
  rw [mult_cLift, pos_pushE_iff corig_injective] at he
  obtain ⟨j, rfl, -⟩ := he
  rw [← ckey_isDiag_iff hG hw]
  exact not_isDiag_ckey_corig j

/-- Off `W`, the copies have the degrees of the contracted solution. -/
theorem degOf_cLift_of_not_mem (hw : w ∈ W) (F' : List ℕ) {v : ℕ} (hv : v ∉ W) :
    G.degOf (G.mult (cLift G W w F')) v = (G.contract W w).degOf ((G.contract W w).mult F') v := by
  rw [mult_cLift, degOf_pushE, degOf_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : G.Incident (corig j) v ↔ (G.contract W w).Incident j v := by
    rw [incident_iff, incident_iff, contract_ends]
    simp only
    rw [cmap_eq_iff_of_not_mem hw hv, cmap_eq_iff_of_not_mem hw hv]
  simp only [this]

/-- Inside `W` off the boundary, the copies have degree `0`. -/
theorem degOf_cLift_of_not_mem_bdry (hG : G.WF) (hw : w ∈ W) (F' : List ℕ) {v : ℕ}
    (hv : v ∈ W) (hb : v ∉ G.bdry W) : G.degOf (G.mult (cLift G W w F')) v = 0 := by
  refine degOf_eq_zero_iff.2 fun e he ↦ ?_
  by_contra hne
  exact not_inside_of_pos_cLift hG hw (Nat.pos_of_ne_zero hne) (inside_of_not_mem_bdry hv hb he)

/-! ### Counting on the contraction -/

/-- The vertices of the contraction in `W`: only `w`. -/
theorem length_filter_contract_mem (hG : G.verts.Nodup) (hwV : w ∈ G.verts) (p : ℕ → Bool) :
    ((G.contract W w).verts.filter fun v ↦ p v && decide (v ∈ W)).length ≤
      if p w then 1 else 0 := by
  have hsub : ((G.contract W w).verts.filter fun v ↦ p v && decide (v ∈ W)) ⊆
      (if p w then [w] else []) := by
    intro v hv
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hvw : v = w := by
      rcases (mem_contract_verts.1 hv.1).2 with h | h
      · exact absurd hv.2.2 h
      · exact h
    subst hvw
    simp [hv.2.1]
  have := length_le_of_subset ((hG.filter _).filter _) hsub
  split_ifs at this ⊢ <;> exact this

/-- If `w` satisfies `p`, it is counted. -/
theorem le_length_filter_contract_mem (hwV : w ∈ G.verts) (hw : w ∈ W) (p : ℕ → Bool) :
    (if p w then 1 else 0) ≤
      ((G.contract W w).verts.filter fun v ↦ p v && decide (v ∈ W)).length := by
  split_ifs with h
  · exact List.length_pos_of_mem (List.mem_filter.2 ⟨mem_contract_verts.2 ⟨hwV, Or.inr rfl⟩,
      by simp [h, hw]⟩)
  · exact Nat.zero_le _

/-- Off `W`, the vertices of `G` and of the contraction agree. -/
theorem length_filter_contract_not_mem (hG : G.verts.Nodup) (p : ℕ → Bool) :
    ((G.contract W w).verts.filter fun v ↦ p v && !decide (v ∈ W)).length =
      (G.verts.filter fun v ↦ p v && !decide (v ∈ W)).length := by
  refine length_filter_congr (hG.filter _) hG _ fun v hv ↦ ?_
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
  have := mem_contract_verts (G := G) (W := W) (w := w) (v := v)
  exact this.trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl hv.2⟩⟩

/-! ### Correctness of the lift -/

/-- The bound on the inner edges of a simple graph: at most `|W|(|W| − 1)/2`. -/
theorem length_insideIdx_le (hG : G.IsSimple) {U : List ℕ} (hU : U.Nodup) :
    (G.insideIdx U).length ≤ U.length.choose 2 := by
  classical
  have hkey : ∀ i ∈ G.insideIdx U, ∀ i' ∈ G.insideIdx U,
      s((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2) =
        s((G.edges.getD i' (0, 0)).1, (G.edges.getD i' (0, 0)).2) → i = i' := by
    intro i hi i' hi' h
    have hi1 := lt_of_mem_insideIdx hi
    have hi1' := lt_of_mem_insideIdx hi'
    have hnd := hG.2
    rw [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi1'] at h
    exact (List.Nodup.getElem_inj_iff hnd (i := i) (j := i') (hi := by simpa using hi1)
      (hj := by simpa using hi1')).1 (by simpa using h)
  set f : ℕ → Sym2 ℕ := fun i ↦ s((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2)
  have hcard : (G.insideIdx U).length = ((G.insideIdx U).toFinset.image f).card := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup nodup_insideIdx]
    intro i hi i' hi' h
    exact hkey i (List.mem_toFinset.1 hi) i' (List.mem_toFinset.1 hi') h
  rw [hcard, ← List.toFinset_card_of_nodup hU, ← Sym2.card_image_offDiag]
  refine Finset.card_le_card fun z hz ↦ ?_
  simp only [Finset.mem_image, List.mem_toFinset] at hz
  obtain ⟨i, hi, rfl⟩ := hz
  have hi' := mem_insideIdx.1 hi
  have hne : (G.edges.getD i (0, 0)).1 ≠ (G.edges.getD i (0, 0)).2 := by
    have := hG.1.fst_ne_snd ⟨i, hi'.1⟩
    rwa [← getD_edges_eq] at this
  refine Finset.mem_image.2 ⟨((G.edges.getD i (0, 0)).1, (G.edges.getD i (0, 0)).2), ?_, rfl⟩
  simp only [Finset.mem_offDiag, List.mem_toFinset]
  exact ⟨hi'.2.1, hi'.2.2, hne⟩

/-- **The lift of a partial solution of the contraction** (Lemma 3.7(c)): it is partial on `G`,
it has at most as many odd vertices, and its size exceeds that of `F'` by at most `u(W)`. -/
theorem lift_contract {cap : ℕ} {E : MGraph × List ℕ × List ℕ → Option (List ℕ)}
    (hE : IsExactConnAlg cap E) (hG : G.WF) (hW : W.Nodup) (hWV : W ⊆ G.verts)
    (hc : G.ConnSet W) (hw : w ∈ W) (hcap : (G.insideIdx W).length ≤ cap) {F' : List ℕ}
    (hF' : (G.contract W w).IsPartial ((G.contract W w).mult F')) :
    G.IsPartial (G.mult (liftC E G W w F')) ∧
      G.oddCount (G.mult (liftC E G W w F')) ≤
        (G.contract W w).oddCount ((G.contract W w).mult F') ∧
      G.size (G.mult (liftC E G W w F')) ≤
        (G.contract W w).size ((G.contract W w).mult F') + G.uW W := by
  classical
  have hwV : w ∈ G.verts := hWV hw
  set H := G.contract W w with hH_def
  have hH : H.WF := wf_contract hG hwV
  set m' := H.mult F' with hm'
  set F₀ := G.mult (cLift G W w F') with hF₀
  set X := liftOdd G W (cLift G W w F') with hX_def
  set X' := liftTarget X with hX'_def
  have hXnd : X.Nodup := (nodup_bdry hW).filter _
  have hXB : X ⊆ G.bdry W := fun v hv ↦ (mem_liftOdd.1 hv).1
  have hX'B : X' ⊆ G.bdry W := List.Subset.trans (liftTarget_subset X) hXB
  have hX'W : X' ⊆ W := List.Subset.trans hX'B bdry_subset
  -- the exact solver answers
  obtain ⟨l, hEl, hconnl, hminl⟩ : ∃ l, E (G, W, X') = some l ∧ G.IsConnOdd (G.mult l) W X' ∧
      ∀ m, G.IsConnOdd m W X' → G.size (G.mult l) ≤ G.size m := by
    have hspec := hE.2 G W X' hG hW hWV hcap
    obtain ⟨m₀, hm₀, -⟩ := exists_isConnOdd_le hG hW hWV hc (nodup_liftTarget hXnd) hX'W
      (even_liftTarget X)
    cases hEq : E (G, W, X') with
    | none =>
      rw [hEq] at hspec
      exact absurd hm₀ (hspec m₀)
    | some l =>
      rw [hEq] at hspec
      exact ⟨l, rfl, hspec.2.2.1, hspec.2.2.2⟩
  set mE := G.mult l with hmE
  have hlift : G.mult (liftC E G W w F') = F₀ + mE := by
    simp only [liftC, ← hX_def, ← hX'_def, hEl, Option.getD_some, mult_addL, hF₀, hmE]
  rw [hlift]
  -- size
  have hsizeE : G.size mE ≤ G.uW W := by
    obtain ⟨m₁, hm₁, hsize₁⟩ := exists_cW_eq_of hG hW hWV hc (nodup_liftTarget hXnd) hX'W
      (even_liftTarget X)
    calc G.size mE ≤ G.size m₁ := hminl m₁ hm₁
      _ = G.cW W X' := hsize₁
      _ ≤ G.uW W := cW_le_uW hG hW hWV hc (nodup_liftTarget hXnd) hX'B (even_liftTarget X)
  have hsize₀ : G.size F₀ = H.size m' := by
    rw [hF₀, mult_cLift, size_pushE]
  have hsize : G.size (F₀ + mE) ≤ H.size m' + G.uW W := by
    rw [size_add, hsize₀]
    omega
  -- partial
  have hmono₀ : ∀ e, 0 < F₀ e → 0 < (F₀ + mE) e := fun e he ↦ by
    simp only [Pi.add_apply]; omega
  have hmonoE : ∀ e, 0 < mE e → 0 < (F₀ + mE) e := fun e he ↦ by
    simp only [Pi.add_apply]; omega
  have hcm : ∀ x, x ∈ G.verts → G.Linked (fun e ↦ 0 < (F₀ + mE) e) x (cmap W w x) := by
    intro x hx
    by_cases hxW : x ∈ W
    · rw [cmap_of_mem hxW]
      exact (hconnl.2.1 x hxW w hw).mono hmonoE
    · rw [cmap_of_not_mem hxW]
      exact Linked.refl _ _
  have hpartial : G.IsPartial (F₀ + mE) := by
    intro u hu v hv
    have hH' : H.Linked (fun j ↦ 0 < m' j) (cmap W w u) (cmap W w v) :=
      hF' _ (cmap_mem_contract_verts hwV hu) _ (cmap_mem_contract_verts hwV hv)
    have hG' : G.Linked (fun e ↦ 0 < (F₀ + mE) e) (cmap W w u) (cmap W w v) := by
      refine linked_transfer (fun j hj ↦ ?_) hH'
      rw [contract_ends]
      have hpos : 0 < F₀ (corig j) := by
        rw [hF₀, mult_cLift, pushE_apply corig_injective]
        exact hj
      exact ((hcm _ (hG.fst_mem _)).symm.trans (linked_ends (hmono₀ _ hpos))).trans
        (hcm _ (hG.snd_mem _))
    exact ((hcm u hu).trans hG').trans (hcm v hv).symm
  refine ⟨hpartial, ?_, hsize⟩
  -- odd count
  have hdegE_off : ∀ v, v ∉ W → G.degOf mE v = 0 := fun v hv ↦
    degOf_eq_zero_of_insideOn hconnl.1 hv
  have hoddF₀ : ∀ v ∈ W, (G.degOf F₀ v % 2 = 1 ↔ v ∈ X) := by
    intro v hv
    rw [hX_def, mem_liftOdd, ← hF₀]
    constructor
    · intro h
      refine ⟨?_, h⟩
      by_contra hb
      rw [hF₀, degOf_cLift_of_not_mem_bdry hG hw F' hv hb] at h
      simp at h
    · exact fun h ↦ h.2
  have hdeg_off : ∀ v, v ∉ W → G.degOf (F₀ + mE) v = H.degOf m' v := by
    intro v hv
    rw [degOf_add, hdegE_off v hv, Nat.add_zero, hF₀, degOf_cLift_of_not_mem hw F' hv]
  -- odd vertices of the lift inside `W`
  have hodd_in : ∀ v ∈ W, G.degOf (F₀ + mE) v % 2 = 1 → X.length % 2 = 1 ∧ X.head? = some v := by
    intro v hv hodd
    refine mem_liftTarget_iff hXnd fun hiff ↦ ?_
    have h1 := hoddF₀ v hv
    have h2 := hconnl.2.2 v hv
    rw [degOf_add] at hodd
    by_cases hx : v ∈ X
    · have := hiff.1 hx
      have a1 := h1.2 hx
      have a2 := h2.2 this
      omega
    · have hx' : v ∉ X' := fun h ↦ hx (hiff.2 h)
      have a1 : ¬ G.degOf F₀ v % 2 = 1 := fun h ↦ hx (h1.1 h)
      have a2 : ¬ G.degOf mE v % 2 = 1 := fun h ↦ hx' (h2.1 h)
      omega
  -- parity of `|X|` and of the contracted vertex
  have hparity : X.length % 2 = 1 → H.degOf m' w % 2 = 1 := by
    intro hXodd
    set oddF₀ : ℕ → Bool := fun v ↦ decide (G.degOf F₀ v % 2 = 1)
    set oddH : ℕ → Bool := fun v ↦ decide (H.degOf m' v % 2 = 1)
    have e1 : Even (G.verts.filter oddF₀).length := even_length_filter_odd hG F₀
    have e2 : Even (H.verts.filter oddH).length := even_length_filter_odd hH m'
    rw [length_filter_split _ _ fun v ↦ decide (v ∈ W)] at e1 e2
    have hin : (G.verts.filter fun v ↦ oddF₀ v && decide (v ∈ W)).length = X.length := by
      have h1 : (G.verts.filter fun v ↦ oddF₀ v && decide (v ∈ W)).length =
          (W.filter oddF₀).length := by
        refine ((List.perm_ext_iff_of_nodup (hG.nodup.filter _) (hW.filter _)).2
          fun v ↦ ?_).length_eq
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hWV h.1, h.2, h.1⟩⟩
      have h2 : (W.filter oddF₀).length = ((G.bdry W).filter oddF₀).length := by
        refine length_filter_congr hW (nodup_bdry hW) _ fun v hv ↦
          ⟨fun hvW ↦ ?_, fun hvB ↦ bdry_subset hvB⟩
        have := (hoddF₀ v hvW).1 (by simpa [oddF₀] using hv)
        exact hXB this
      have h3 : ((G.bdry W).filter oddF₀) = X := by
        rw [hX_def, liftOdd]
        refine List.filter_congr fun v _ ↦ ?_
        simp only [oddF₀, degL_eq, hF₀]
        by_cases h : G.degOf (G.mult (cLift G W w F')) v % 2 = 1 <;> simp [h]
      rw [h1, h2, h3]
    have hoff : (G.verts.filter fun v ↦ oddF₀ v && !decide (v ∈ W)).length =
        (H.verts.filter fun v ↦ oddH v && !decide (v ∈ W)).length := by
      rw [length_filter_contract_not_mem hG.nodup]
      congr 1
      refine List.filter_congr fun v _ ↦ ?_
      by_cases hv : v ∈ W
      · simp [hv]
      · simp only [hv, decide_false, Bool.not_false, Bool.and_true, oddF₀, oddH, hF₀,
          degOf_cLift_of_not_mem hw F' hv]
        rfl
    have hw1 := length_filter_contract_mem (W := W) hG.nodup hwV oddH
    rw [hin, hoff] at e1
    rw [Nat.even_iff] at e1 e2
    by_contra hno
    have : oddH w = false := by simpa [oddH] using hno
    rw [this] at hw1
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.le_zero] at hw1
    rw [← hH_def] at hw1
    omega
  -- the count
  set oddF : ℕ → Bool := fun v ↦ decide (G.degOf (F₀ + mE) v % 2 = 1)
  set oddH : ℕ → Bool := fun v ↦ decide (H.degOf m' v % 2 = 1)
  have hF : G.oddCount (F₀ + mE) = (G.verts.filter fun v ↦ oddF v && decide (v ∈ W)).length +
      (G.verts.filter fun v ↦ oddF v && !decide (v ∈ W)).length :=
    length_filter_split _ _ _
  have hHc : H.oddCount m' = (H.verts.filter fun v ↦ oddH v && decide (v ∈ W)).length +
      (H.verts.filter fun v ↦ oddH v && !decide (v ∈ W)).length :=
    length_filter_split _ _ _
  have hoff : (G.verts.filter fun v ↦ oddF v && !decide (v ∈ W)).length =
      (H.verts.filter fun v ↦ oddH v && !decide (v ∈ W)).length := by
    rw [length_filter_contract_not_mem hG.nodup]
    congr 1
    refine List.filter_congr fun v _ ↦ ?_
    by_cases hv : v ∈ W
    · simp [hv]
    · simp only [hv, decide_false, Bool.not_false, Bool.and_true, oddF, oddH, hdeg_off v hv]
  have hinF : (G.verts.filter fun v ↦ oddF v && decide (v ∈ W)).length ≤
      if X.length % 2 = 1 then 1 else 0 := by
    split_ifs with hXodd
    · obtain ⟨x₀, hx₀⟩ : ∃ x₀, X.head? = some x₀ := by
        rcases X with _ | ⟨x, t⟩
        · simp at hXodd
        · exact ⟨x, rfl⟩
      have hsub : (G.verts.filter fun v ↦ oddF v && decide (v ∈ W)) ⊆ [x₀] := by
        intro v hv
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, oddF] at hv
        have := (hodd_in v hv.2.2 hv.2.1).2
        rw [hx₀] at this
        simp [Option.some_inj.1 this]
      simpa using length_le_of_subset (hG.nodup.filter _) hsub
    · refine Nat.le_zero.2 (List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun v _ hv ↦ ?_))
      simp only [Bool.and_eq_true, decide_eq_true_eq, oddF] at hv
      exact hXodd (hodd_in v hv.2 hv.1).1
  have hinH := le_length_filter_contract_mem (W := W) hwV hw oddH
  rw [← hH_def] at hinH
  rw [hF, hHc, hoff]
  have : (if X.length % 2 = 1 then 1 else 0) ≤ (if oddH w then 1 else 0) := by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by simpa [oddH] using hparity h1) h2
    · exact Nat.zero_le _
    · exact le_rfl
  omega

/-- An exact solver with cap `(K + 5)(K + 4)/2` covers every `W` of at most `K + 5` vertices of a
simple graph. -/
theorem length_insideIdx_le_cap (hG : G.IsSimple) (hW : W.Nodup) {K cap : ℕ}
    (hWK : W.length ≤ K + 5) (hcap : (K + 5) * (K + 4) / 2 ≤ cap) :
    (G.insideIdx W).length ≤ cap := by
  refine (length_insideIdx_le hG hW).trans ((Nat.choose_le_choose 2 hWK).trans ?_)
  rw [Nat.choose_two_right]
  simpa using hcap

/-- `lift_contract` for a simple graph, a set `W` of at most `K + 5` vertices, and an exact solver
with cap at least `(K + 5)(K + 4)/2`, the cap of the contraction step (§3.6). -/
theorem lift_contract_of_le {K cap : ℕ} {E : MGraph × List ℕ × List ℕ → Option (List ℕ)}
    (hE : IsExactConnAlg cap E) (hcap : (K + 5) * (K + 4) / 2 ≤ cap) (hG : G.IsSimple)
    (hW : W.Nodup) (hWV : W ⊆ G.verts) (hc : G.ConnSet W) (hw : w ∈ W) (hWK : W.length ≤ K + 5)
    {F' : List ℕ} (hF' : (G.contract W w).IsPartial ((G.contract W w).mult F')) :
    G.IsPartial (G.mult (liftC E G W w F')) ∧
      G.oddCount (G.mult (liftC E G W w F')) ≤
        (G.contract W w).oddCount ((G.contract W w).mult F') ∧
      G.size (G.mult (liftC E G W w F')) ≤
        (G.contract W w).size ((G.contract W w).mult F') + G.uW W :=
  lift_contract hE hG.1 hW hWV hc hw (length_insideIdx_le_cap hG hW hWK hcap) hF'

end GraphicTSP.Reduce
