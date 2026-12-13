module

public import GraphicTSP.Parity.Complete.Parts

/-!
# The completion: the costs of the parts (Lemmas 9.15 and 9.16)

For a part `p`, a multiset `m` on the part edges is **feasible** (`PFeas`, §9.2) when every interior
vertex has even degree and is linked by the support to a boundary vertex of the part; its **bit**
(`bitOf`) is the parity of its degree sum on `Bm`.

* `feasL_iff`, `bitL_eq`: the list tests of `Defs.lean` decide these notions.
* `mem_vecs`, `mult_spread`, `argminSum_*`: the enumeration of `{0,1,2}^{partEdges}`.
* `bestPart_spec`: a returned witness is feasible, with the requested bit, multiplicities at most
  two, on the part edges; `bestPart_le` (Lemma 9.16): if the part has at most `cap` edges, every
  feasible multiset with multiplicities at most two and the requested bit costs at least the
  witness.
* `length_partEdges_le`: on a simple graph a part with `c` vertices has at most `c²` edges.
* `pfeas_resPE` (Lemma 9.15): the restriction of a tour to the edges of a part is feasible.
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### Feasibility and bits -/

variable (G) in
/-- A **feasible** multiset on the part `p`: on the part edges, even at every
interior vertex, and linking every interior vertex to a boundary vertex of `p`. -/
def PFeas (p : Part) (m : G.Edge → ℕ) : Prop :=
  (∀ e, 0 < m e → IsPartE G p e) ∧ (∀ v ∈ interior p, Even (G.degOf m v)) ∧
    ∀ v ∈ interior p, ∃ w, (w ∈ p.Bm ∨ w ∈ p.Bp) ∧ G.Linked (fun e ↦ 0 < m e) v w

variable (G) in
/-- The **bit** of a multiset on the part `p`: the parity of its degree sum over `Bm`. -/
def bitOf (p : Part) (m : G.Edge → ℕ) : Bool :=
  ((p.I.filter (· ∈ p.Bm)).map (G.degOf m)).sum % 2 == 1

theorem bitL_eq (p : Part) (l : List ℕ) : bitL G p l = bitOf G p (G.mult l) := by
  unfold bitL bitOf
  rw [show degL G l = G.degOf (G.mult l) from funext (degL_eq G l)]

theorem feasL_iff (hG : G.WF) {p : Part} (hI : p.I ⊆ G.verts) (hBm : p.Bm ⊆ p.I)
    (hBp : p.Bp ⊆ p.I) (l : List ℕ) :
    feasL G p l = true ↔ (∀ v ∈ interior p, Even (G.degOf (G.mult l) v)) ∧
      ∀ v ∈ interior p, ∃ w, (w ∈ p.Bm ∨ w ∈ p.Bp) ∧ G.Linked (fun e ↦ 0 < G.mult l e) v w := by
  unfold feasL
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, degL_eq,
    List.mem_append]
  refine and_congr (forall₂_congr fun v _ ↦ by rw [Nat.even_iff]) (forall₂_congr fun v hv ↦ ?_)
  have hvV : v ∈ G.verts := hI (mem_interior.1 hv).1
  refine exists_congr fun w ↦ and_congr_right fun hw ↦ ?_
  have hwV : w ∈ G.verts := hI (hw.elim (fun h ↦ hBm h) fun h ↦ hBp h)
  exact compSt_iff hG l hvV hwV

/-! ### The enumeration -/

theorem mem_vecs {k : ℕ} {x : List ℕ} : x ∈ vecs k ↔ x.length = k ∧ ∀ a ∈ x, a ≤ 2 := by
  induction k generalizing x with
  | zero =>
    simp only [vecs, List.mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.eq_nil_of_length_eq_zero h
  | succ k ih =>
    simp only [vecs, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨v, hv, h | h | h⟩ <;> subst h <;>
        exact ⟨by simp [(ih.1 hv).1], fun a ha ↦ by
          rcases List.mem_cons.1 ha with rfl | ha
          · norm_num
          · exact (ih.1 hv).2 a ha⟩
    · intro ⟨hlen, hx⟩
      match x, hlen with
      | a :: v, hlen =>
        have hv : v ∈ vecs k := ih.2 ⟨by simpa using hlen, fun b hb ↦ hx b (by simp [hb])⟩
        have ha : a ≤ 2 := hx a (by simp)
        refine ⟨v, hv, ?_⟩
        interval_cases a <;> simp

@[simp] theorem length_spread (n : ℕ) (pe x : List ℕ) : (spread n pe x).length = n := by
  simp [spread]

theorem mult_spread (pe x : List ℕ) (e : G.Edge) :
    G.mult (spread G.edges.length pe x) e =
      if e.val ∈ pe then x.getD (pe.idxOf e.val) 0 else 0 := by
  unfold spread
  rw [mult_range_map]

/-- Every multiset on the edges `pe` is spread from the list of its values on `pe`. -/
theorem mult_spread_values {pe : List ℕ} {f : G.Edge → ℕ}
    (hf : ∀ e, 0 < f e → e.val ∈ pe) :
    G.mult (spread G.edges.length pe (pe.map fun i ↦ (List.ofFn f).getD i 0)) = f := by
  funext e
  rw [mult_spread]
  split_ifs with he
  · have hi : pe.idxOf e.val < pe.length := List.idxOf_lt_length_of_mem he
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getElem_idxOf hi]
    simp [List.getD_eq_getElem?_getD, e.isLt]
  · by_contra hne
    exact he (hf e (Nat.pos_of_ne_zero (Ne.symm hne)))

theorem argminSum_eq_none {l : List (List ℕ)} : argminSum l = none ↔ l = [] := by
  cases l with
  | nil => simp [argminSum]
  | cons y l =>
    simp only [argminSum, reduceCtorEq, iff_false]
    split
    · simp
    · split_ifs <;> simp

/-- `argminSum` returns an entry of least sum. -/
theorem argminSum_spec {l : List (List ℕ)} {x : List ℕ} (h : argminSum l = some x) :
    x ∈ l ∧ ∀ y ∈ l, x.sum ≤ y.sum := by
  induction l generalizing x with
  | nil => simp [argminSum] at h
  | cons y l ih =>
    simp only [argminSum] at h
    rcases hl : argminSum l with _ | z
    · rw [hl] at h
      cases h
      rw [argminSum_eq_none] at hl
      subst hl
      simp
    · rw [hl] at h
      obtain ⟨hz, hzle⟩ := ih hl
      dsimp only at h
      split_ifs at h with hyz
      · cases h
        refine ⟨List.mem_cons_self, fun w hw ↦ ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact le_rfl
        · exact hyz.trans (hzle w hw)
      · cases h
        refine ⟨List.mem_cons_of_mem _ hz, fun w hw ↦ ?_⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · omega
        · exact hzle w hw

theorem getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    (List.ofFn f).getD i 0 = if h : i < n then f ⟨i, h⟩ else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  split_ifs <;> simp

/-! ### The best witnesses -/

/-- **A returned witness** has the length of the edge list, multiplicities at most two, is
feasible, and has the requested bit. -/
theorem bestPart_spec (hG : G.WF) {p : Part} (hI : p.I ⊆ G.verts) (hBm : p.Bm ⊆ p.I)
    (hBp : p.Bp ⊆ p.I) {cap : ℕ} {β : Bool} {m : List ℕ} (h : bestPart G cap p β = some m) :
    m.length = G.edges.length ∧ (∀ e, G.mult m e ≤ 2) ∧ PFeas G p (G.mult m) ∧
      bitOf G p (G.mult m) = β := by
  unfold bestPart at h
  split_ifs at h with hcap
  obtain ⟨hmem, -⟩ := argminSum_spec h
  rw [List.mem_filter, List.mem_map] at hmem
  obtain ⟨⟨x, hx, rfl⟩, hfb⟩ := hmem
  rw [Bool.and_eq_true, beq_iff_eq] at hfb
  rw [mem_vecs] at hx
  refine ⟨length_spread _ _ _, fun e ↦ ?_,
    ⟨fun e he ↦ ?_, (feasL_iff hG hI hBm hBp _).1 hfb.1⟩, ?_⟩
  · rw [mult_spread]
    split_ifs
    · by_cases hlt : (partEdges G p).idxOf e.val < x.length
      · rw [List.getD_eq_getElem _ _ hlt]; exact hx.2 _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; omega
    · omega
  · rw [mult_spread] at he
    split_ifs at he with hpe
    · exact (mem_partEdges e).1 hpe
    · omega
  · rw [← bitL_eq]; exact hfb.2

/-- **Lemma 9.16**: when the part has at most `cap` edges, the witness costs at most any feasible
multiset with multiplicities at most two and the requested bit. -/
theorem bestPart_le (hG : G.WF) {p : Part} (hI : p.I ⊆ G.verts) (hBm : p.Bm ⊆ p.I)
    (hBp : p.Bp ⊆ p.I) {cap : ℕ} (hcap : (partEdges G p).length ≤ cap) {f : G.Edge → ℕ}
    (hf2 : ∀ e, f e ≤ 2) (hf : PFeas G p f) {β : Bool} (hb : bitOf G p f = β) :
    ∃ m, bestPart G cap p β = some m ∧ m.sum ≤ G.size f := by
  set x := (partEdges G p).map fun i ↦ (List.ofFn f).getD i 0 with hxdef
  have hx : x ∈ vecs (partEdges G p).length := by
    rw [mem_vecs]
    refine ⟨by simp [x], fun a ha ↦ ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    rw [getD_ofFn]
    split_ifs
    · exact hf2 _
    · omega
  have hsp : G.mult (spread G.edges.length (partEdges G p) x) = f :=
    mult_spread_values fun e he ↦ (mem_partEdges e).2 (hf.1 e he)
  have hin : spread G.edges.length (partEdges G p) x ∈
      ((vecs (partEdges G p).length).map (spread G.edges.length (partEdges G p))).filter
        fun m ↦ feasL G p m && bitL G p m == β := by
    rw [List.mem_filter, List.mem_map, Bool.and_eq_true, beq_iff_eq, bitL_eq, hsp,
      feasL_iff hG hI hBm hBp, hsp]
    exact ⟨⟨x, hx, rfl⟩, ⟨hf.2.1, hf.2.2⟩, hb⟩
  unfold bestPart
  simp only [hcap, ↓reduceIte]
  rcases hm : argminSum (((vecs (partEdges G p).length).map
      (spread G.edges.length (partEdges G p))).filter fun m ↦ feasL G p m && bitL G p m == β)
    with _ | m
  · rw [argminSum_eq_none] at hm
    rw [hm] at hin
    simp at hin
  · refine ⟨m, rfl, ?_⟩
    have := (argminSum_spec hm).2 _ hin
    rwa [← size_mult_eq_sum G (length_spread _ _ _), hsp] at this

/-- On a simple graph, a part whose edges stay inside `p.I` has at most `|p.I|²` edges. -/
theorem length_partEdges_le (hG : G.IsSimple) {p : Part}
    (hin : ∀ e, IsPartE G p e → (G.ends e).1 ∈ p.I ∧ (G.ends e).2 ∈ p.I) :
    (partEdges G p).length ≤ p.I.length * p.I.length := by
  classical
  have hnd : G.edges.Nodup := List.Nodup.of_map _ hG.2
  rw [← List.toFinset_card_of_nodup (nodup_partEdges p)]
  have hinj : Set.InjOn (fun i ↦ G.edges.getD i (0, 0)) ((partEdges G p).toFinset : Set ℕ) := by
    intro i hi j hj hij
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hi hj
    have hi' := lt_of_mem_partEdges hi
    have hj' := lt_of_mem_partEdges hj
    simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    exact (hnd.getElem_inj_iff).1 hij
  calc (partEdges G p).toFinset.card
      = ((partEdges G p).toFinset.image fun i ↦ G.edges.getD i (0, 0)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (p.I.toFinset ×ˢ p.I.toFinset).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
        have hi' := lt_of_mem_partEdges (List.mem_toFinset.1 hi)
        have := hin ⟨i, hi'⟩ ((mem_partEdges ⟨i, hi'⟩).1 (List.mem_toFinset.1 hi))
        rw [ends_eq_getD] at this
        exact Finset.mem_product.2 ⟨List.mem_toFinset.2 this.1, List.mem_toFinset.2 this.2⟩
    _ = p.I.toFinset.card * p.I.toFinset.card := Finset.card_product _ _
    _ ≤ p.I.length * p.I.length :=
        Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _)

/-- The table entries are the best witnesses of the parts. -/
theorem entry_partTable {cap j : ℕ} (hj : j < P.parts.length) (β : Bool) :
    entry (partTable G P cap) j β = bestPart G cap (pt P j) β := by
  unfold entry partTable
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, ← pt_eq hj]
  cases β <;> rfl

/-! ### Restrictions of tours (Lemma 9.15) -/

/-- **Lemma 9.15**: the restriction of a tour to the edges of a part is feasible. -/
theorem pfeas_resPE (hP : P.Valid G q C) {j : ℕ} (hj : j < P.parts.length)
    {E : G.Edge → ℕ} (hE : G.IsTour E) : PFeas G (pt P j) (resPE G (pt P j) E) := by
  refine ⟨fun e he ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · unfold resPE at he
    split_ifs at he with h
    · exact h
    · omega
  · have : G.degOf (resPE G (pt P j) E) v = G.degOf E v := by
      unfold degOf
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs with hinc
      · simp [resPE, isPartE_of_incident hv hinc]
      · rfl
    rw [this]
    exact hE.1 v (mem_verts_of_mem_interior hP hj hv)
  · by_contra hno
    push Not at hno
    obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil _ (part_props hP hj).2.2.2.2.2.2.1
    have hvV := mem_verts_of_mem_interior hP hj hv
    have hw₀V := mem_verts_of_mem_I hP hj (mem_I_of_mem_Bm hP hj hw₀)
    have hinI : ∀ x, G.Linked (fun e ↦ 0 < resPE G (pt P j) E e) v x → x ∈ (pt P j).I := by
      intro x hx
      refine (hx.iff_of_forall (P := (· ∈ (pt P j).I)) fun e he ↦ ?_).1 (mem_interior.1 hv).1
      have hpe : IsPartE G (pt P j) e := by
        unfold resPE at he
        split_ifs at he with h
        · exact h
        · omega
      have := hpe.ends_mem_I hP hj
      exact ⟨fun _ ↦ this.2, fun _ ↦ this.1⟩
    refine hno w₀ (Or.inl hw₀) (linked_of_closed (fun e he x hx hvx ↦ ?_) (hE.2 v hvV w₀ hw₀V))
    have hxint : x ∈ interior (pt P j) :=
      mem_interior.2 ⟨hinI x hvx, fun h ↦ hno x (Or.inl h) hvx, fun h ↦ hno x (Or.inr h) hvx⟩
    have hinc : G.Incident e x := by
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp [resPE, isPartE_of_incident hxint hinc, he]

end GraphicTSP.Parity
