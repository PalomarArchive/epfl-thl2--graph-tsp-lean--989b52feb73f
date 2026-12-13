module

public import GraphicTSP.Parity.Complete.PartCost

/-!
# The completion: nodes and their parity (Lemma 9.17)

The **nodes** are the classes of the skeleton components (keys `DV`), merged along the targets of
the core edges (`nodeSt`, union–find). A core edge has its two ends at one node
(`node_eq_of_isCoreE`), and each boundary side of a part sits at one node (`node_eq_nodeM`,
`node_eq_nodeP`), by `PDec.Valid.bdry`.

**Node parity** (Lemma 9.17, `node_parity`): for a multiset `Fc + Σⱼ Fⱼ` with `Fc` on the core edges
and each `Fⱼ` on the edges of part `j` with even interior degrees, the number of odd vertices of `R`
at a node `x` has the parity of the number of part ends at `x` among the parts of bit one
(`endCount`). The proof sums the degrees over the vertices of `R` at `x`: core edges contribute
evenly, and part `j` contributes its degree sums on the sides at `x`, both of the parity of its bit
(handshake inside the part).
-/

@[expose] public section

namespace GraphicTSP.Parity

open MGraph Tools

variable {G : MGraph} {P : PDec} {q : ℚ} {C : ℕ}

/-! ### `dedupL` -/

theorem mem_dedupL {l : List ℕ} {a : ℕ} : a ∈ dedupL l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupL]
  | cons b l ih =>
    unfold dedupL
    split_ifs with h
    · rw [ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h')
        · exact List.contains_iff_mem.1 h
        · exact h'
    · rw [List.mem_cons, ih, List.mem_cons]

theorem nodup_dedupL (l : List ℕ) : (dedupL l).Nodup := by
  induction l with
  | nil => simp [dedupL]
  | cons b l ih =>
    unfold dedupL
    split_ifs with h
    · exact ih
    · refine List.nodup_cons.2 ⟨fun hb ↦ h ?_, ih⟩
      exact List.contains_iff_mem.2 (mem_dedupL.1 hb)

/-! ### Sums of multisets -/

theorem degOf_sum {ι : Type*} (s : Finset ι) (f : ι → G.Edge → ℕ) (v : ℕ) :
    G.degOf (∑ i ∈ s, f i) v = ∑ i ∈ s, G.degOf (f i) v := by
  unfold degOf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_apply]
  split_ifs <;> simp

theorem size_sum {ι : Type*} (s : Finset ι) (f : ι → G.Edge → ℕ) :
    G.size (∑ i ∈ s, f i) = ∑ i ∈ s, G.size (f i) := by
  unfold size
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_apply _ _ _

/-- **Degree sums by sides**: if every end `y` of a used edge has `[y ∈ X] = a [y ∈ Y] + b [y ∈ Z]`,
the degree sum over `X` is `a` times that over `Y` plus `b` times that over `Z`. -/
theorem sum_degOf_sides (hG : G.WF) (m : G.Edge → ℕ) (X Y Z : Finset ℕ) (a b : ℕ)
    (h : ∀ e, 0 < m e → ∀ y, (y = (G.ends e).1 ∨ y = (G.ends e).2) →
      (if y ∈ X then 1 else 0) = a * (if y ∈ Y then 1 else 0) + b * (if y ∈ Z then 1 else 0)) :
    ∑ v ∈ X, G.degOf m v = a * ∑ v ∈ Y, G.degOf m v + b * ∑ v ∈ Z, G.degOf m v := by
  rw [sum_degOf_eq hG, sum_degOf_eq hG, sum_degOf_eq hG, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : m e = 0
  · simp [he]
  · have h1 := h e (Nat.pos_of_ne_zero he) _ (Or.inl rfl)
    have h2 := h e (Nat.pos_of_ne_zero he) _ (Or.inr rfl)
    rw [h1, h2]
    ring

/-! ### Nodes -/

/-- The pairs merged by the node union–find have their ends among the keys `DV`. -/
theorem nodePairs_mem (hP : P.Valid G q C) :
    ∀ p ∈ (P.skel G).edges ++ corePairs G P, p.1 ∈ P.DV ∧ p.2 ∈ P.DV := by
  intro p hp
  rcases List.mem_append.1 hp with hp | hp
  · simp only [PDec.skel, MGraph.sub, List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact ⟨(hP.D_on i hi).2.1, (hP.D_on i hi).2.2⟩
  · simp only [corePairs, List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    have hlt := lt_of_mem_coreIdx hi
    have hc := (mem_coreIdx (G := G) (P := P) ⟨i, hlt⟩).1 hi
    rw [IsCoreE, ends_eq_getD] at hc
    exact ⟨(hP.walks _ hc.1).1, (hP.walks _ hc.2).1⟩

/-- **A core edge has its two ends at one node.** -/
theorem node_eq_of_isCoreE (hP : P.Valid G q C) {e : G.Edge} (he : IsCoreE G P e) :
    node G P (G.ends e).1 = node G P (G.ends e).2 := by
  unfold node nodeSt
  refine label_eq_of_eqvGen (nodePairs_mem hP) (Relation.EqvGen.rel _ _ ?_)
  refine List.mem_append_right _ (List.mem_map.2 ⟨e.val, (mem_coreIdx e).2 he, ?_⟩)
  rw [ends_eq_getD]

/-- Targets in one skeleton component are at one node. -/
theorem node_eq_of_sameComp (hP : P.Valid G q C) {u v : ℕ} (h : P.SameComp G u v) :
    node G P u = node G P v := by
  unfold node nodeSt
  refine label_eq_of_eqvGen (nodePairs_mem hP) ?_
  refine Relation.EqvGen.mono (fun a b hab ↦ ?_) _ _ h
  obtain ⟨e, -, he⟩ := hab
  refine List.mem_append_left _ ?_
  rw [← he]
  exact List.get_mem _ _

theorem node_eq_nodeM (hP : P.Valid G q C) {j : ℕ} (hj : j < P.parts.length) {v : ℕ}
    (hv : v ∈ (pt P j).Bm) : node G P v = nodeM G P (pt P j) := by
  have hne := (part_props hP hj).2.2.2.2.2.2.1
  have hhead : (pt P j).Bm.headD 0 ∈ (pt P j).Bm := by
    cases h : (pt P j).Bm with
    | nil => exact absurd h hne
    | cons a l => simp
  exact node_eq_of_sameComp hP ((hP.bdry _ (pt_mem hj)).1 v hv _ hhead)

theorem node_eq_nodeP (hP : P.Valid G q C) {j : ℕ} (hj : j < P.parts.length) {v : ℕ}
    (hv : v ∈ (pt P j).Bp) : node G P v = nodeP G P (pt P j) := by
  have hne := (part_props hP hj).2.2.2.2.2.2.2
  have hhead : (pt P j).Bp.headD 0 ∈ (pt P j).Bp := by
    cases h : (pt P j).Bp with
    | nil => exact absurd h hne
    | cons a l => simp
  exact node_eq_of_sameComp hP ((hP.bdry _ (pt_mem hj)).2 v hv _ hhead)

/-! ### Node parity (Lemma 9.17) -/

/-- `endCount` as a sum over `Finset.range`. -/
theorem endCount_eq (bits : ℕ → Bool) (x : ℕ) :
    endCount G P bits x = ∑ j ∈ Finset.range P.parts.length,
      if bits j then (if nodeM G P (pt P j) = x then 1 else 0) +
        (if nodeP G P (pt P j) = x then 1 else 0) else 0 := by
  unfold endCount
  rw [sum_range_map]

/-- The degree sum of a part multiset over the vertices of `R` at the node `x`. -/
theorem sum_degOf_part_node (hG : G.WF) (hP : P.Valid G q C) {j : ℕ} (hj : j < P.parts.length)
    {F : G.Edge → ℕ} (hF : ∀ e, 0 < F e → IsPartE G (pt P j) e) (x : ℕ) :
    ∑ v ∈ (P.R G).toFinset.filter (fun v ↦ node G P v = x), G.degOf F v =
      (if nodeM G P (pt P j) = x then 1 else 0) *
          ∑ v ∈ ((pt P j).I.filter (· ∈ (pt P j).Bm)).toFinset, G.degOf F v +
        (if nodeP G P (pt P j) = x then 1 else 0) *
          ∑ v ∈ ((pt P j).I.filter (· ∈ (pt P j).Bp)).toFinset, G.degOf F v := by
  refine sum_degOf_sides hG F _ _ _ _ _ fun e he y hy ↦ ?_
  have hyI : y ∈ (pt P j).I := by
    have := (hF e he).ends_mem_I hP hj
    rcases hy with rfl | rfl
    · exact this.1
    · exact this.2
  have hdisj := (part_props hP hj).2.2.2.2.2.1
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hyI,
    true_and]
  by_cases hBm : y ∈ (pt P j).Bm
  · have hBp : y ∉ (pt P j).Bp := fun h ↦ List.disjoint_left.1 hdisj hBm h
    have hR : y ∈ P.R G := mem_R_of_mem_B hP (mem_B.2 ⟨j, hj, Or.inl hBm⟩)
    simp [hBm, hBp, hR, node_eq_nodeM hP hj hBm]
  · by_cases hBp : y ∈ (pt P j).Bp
    · have hR : y ∈ P.R G := mem_R_of_mem_B hP (mem_B.2 ⟨j, hj, Or.inr hBp⟩)
      simp [hBm, hBp, hR, node_eq_nodeP hP hj hBp]
    · have hR : y ∉ P.R G := fun h ↦ (mem_R.1 h).2
        (mem_J0.2 ⟨j, hj, mem_interior.2 ⟨hyI, hBm, hBp⟩⟩)
      simp [hBm, hBp, hR]

/-- The degree sums of a part multiset on its two sides have the same parity when the interior
degrees are even (handshake inside the part), and the first is the bit. -/
theorem sides_mod_two (hG : G.WF) (hP : P.Valid G q C) {j : ℕ} (hj : j < P.parts.length)
    {F : G.Edge → ℕ} (hF : ∀ e, 0 < F e → IsPartE G (pt P j) e)
    (hev : ∀ v ∈ interior (pt P j), Even (G.degOf F v)) :
    (∑ v ∈ ((pt P j).I.filter (· ∈ (pt P j).Bp)).toFinset, G.degOf F v) % 2 =
        (∑ v ∈ ((pt P j).I.filter (· ∈ (pt P j).Bm)).toFinset, G.degOf F v) % 2 ∧
      ((∑ v ∈ ((pt P j).I.filter (· ∈ (pt P j).Bm)).toFinset, G.degOf F v) % 2 == 1) =
        bitOf G (pt P j) F := by
  classical
  have hnd := (part_props hP hj).1
  have hdisj := (part_props hP hj).2.2.2.2.2.1
  refine ⟨?_, ?_⟩
  · have hall := sum_degOf_of_inside hG F (pt P j).I.toFinset fun e he ↦ by
      have := (hF e he).ends_mem_I hP hj
      exact ⟨List.mem_toFinset.2 this.1, List.mem_toFinset.2 this.2⟩
    have hsplit : (pt P j).I.toFinset = (interior (pt P j)).toFinset ∪
        (((pt P j).I.filter (· ∈ (pt P j).Bm)).toFinset ∪
          ((pt P j).I.filter (· ∈ (pt P j).Bp)).toFinset) := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_union, List.mem_filter, decide_eq_true_eq,
        mem_interior]
      tauto
    have hd1 : Disjoint ((pt P j).I.filter (· ∈ (pt P j).Bm)).toFinset
        ((pt P j).I.filter (· ∈ (pt P j).Bp)).toFinset := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at h1 h2
      exact List.disjoint_left.1 hdisj h1.2 h2.2
    have hd2 : Disjoint (interior (pt P j)).toFinset
        (((pt P j).I.filter (· ∈ (pt P j).Bm)).toFinset ∪
          ((pt P j).I.filter (· ∈ (pt P j).Bp)).toFinset) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [List.mem_toFinset, mem_interior, Finset.mem_union, List.mem_filter,
        decide_eq_true_eq] at h1 h2
      tauto
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1] at hall
    have hint : Even (∑ v ∈ (interior (pt P j)).toFinset, G.degOf F v) :=
      Finset.even_sum _ fun v hv ↦ hev v (List.mem_toFinset.1 hv)
    rw [Nat.even_iff] at hint
    omega
  · unfold bitOf
    rw [List.sum_toFinset _ (hnd.filter _)]

theorem parity_arith (cM cP a b : ℕ) (hM : cM ≤ 1) (hP : cP ≤ 1) (h : b % 2 = a % 2) :
    (cM * a + cP * b) % 2 = (if (a % 2 == 1) = true then cM + cP else 0) % 2 := by
  interval_cases cM <;> interval_cases cP <;> rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    simp [ha] <;> omega

/-- **Node parity** (Lemma 9.17). -/
theorem node_parity (hG : G.WF) (hP : P.Valid G q C) (Fc : G.Edge → ℕ)
    (hFc : ∀ e, 0 < Fc e → IsCoreE G P e) (Fp : ℕ → G.Edge → ℕ)
    (hFp : ∀ j < P.parts.length, ∀ e, 0 < Fp j e → IsPartE G (pt P j) e)
    (hev : ∀ j < P.parts.length, ∀ v ∈ interior (pt P j), Even (G.degOf (Fp j) v)) (x : ℕ) :
    ((P.R G).toFinset.filter fun v ↦
        G.degOf (Fc + ∑ j ∈ Finset.range P.parts.length, Fp j) v % 2 = 1 ∧
          node G P v = x).card % 2 =
      endCount G P (fun j ↦ bitOf G (pt P j) (Fp j)) x % 2 := by
  classical
  set Vx := (P.R G).toFinset.filter fun v ↦ node G P v = x
  have hcard : ((P.R G).toFinset.filter fun v ↦
      G.degOf (Fc + ∑ j ∈ Finset.range P.parts.length, Fp j) v % 2 = 1 ∧
        node G P v = x) = Vx.filter fun v ↦
          G.degOf (Fc + ∑ j ∈ Finset.range P.parts.length, Fp j) v % 2 = 1 := by
    ext v
    simp only [Vx, Finset.mem_filter]
    tauto
  rw [hcard, ← sum_mod_two]
  simp only [degOf_add, degOf_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hcore : Even (∑ v ∈ Vx, G.degOf Fc v) := by
    refine even_sum_degOf_of_closed hG Fc Vx fun e he ↦ ?_
    have hc := hFc e he
    simp only [Vx, Finset.mem_filter, List.mem_toFinset, hc.1, hc.2, true_and,
      node_eq_of_isCoreE hP hc]
  rw [Nat.even_iff] at hcore
  rw [Nat.add_mod, hcore, zero_add, Nat.mod_mod, endCount_eq, Finset.sum_nat_mod,
    Finset.sum_nat_mod _ _ (fun j ↦ if bitOf G (pt P j) (Fp j) = true then _ else 0)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' := Finset.mem_range.1 hj
  rw [sum_degOf_part_node hG hP hj' (hFp j hj') x]
  obtain ⟨h1, h2⟩ := sides_mod_two hG hP hj' (hFp j hj') (hev j hj')
  rw [← h2]
  exact parity_arith _ _ _ _ (by split_ifs <;> simp) (by split_ifs <;> simp) h1

end GraphicTSP.Parity
