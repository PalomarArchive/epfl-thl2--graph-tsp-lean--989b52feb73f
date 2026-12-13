module

public import GraphicTSP.Mass.CombinePolyTime

/-!
# The size of `combine`

The measure of a network is its encoded length plus twice its attachment weight:
`netSize M = |encNet M| + 2 · M.attW`. Closing incidences moves their attachment numbers into
the graph field (one level deeper in the framing); the potential `2 · attW` pays for that.

* `netSize_close_le`: closing the host edges `gl` (distinct) of an aligned network whose constant
  and incidence coefficients are thirds costs at most the new data: the closing constant, the
  names of the glued edges, a constant plus the extra coefficient per glued edge, and the new
  rules. The new auxiliary edges and their coefficients are paid by the removed incidences
  (`tupW`, the measure of one incidence).
* `netSize_sum_le`, `netSize_glue_le`, `netSize_withFixed_le`.
* **`netSize_combine_le`**: for a unit network and variable groups that are thirds and aligned,
  with distinct links,
  `netSize (combine N gs) ≤ netSize N + Σ_{g var} netSize g.net + combineExtra gs`,
  where `combineExtra gs` is the encoded new data (links, designated links, fixed groups). Its
  polynomial bound in the links and the fixed multisets is in `Mass/CombineExtra.lean`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open Turing.MultiTapeTM PolyTime

/-- **The measure** of a network: its encoded length plus twice its attachment weight. -/
def netSize (M : Net) : ℕ := (encNet M).length + 2 * M.attW

/-! ### The measure, field by field -/

section Fields

/-- The measure of one incidence (incidence, attachment twice, name, coefficient). -/
def tupW (t : Inc × ℕ × ℕ × ℚ) : ℕ :=
  2 * (2 * (encInc t.1).length + 1) + 4 * (2 * t.2.1 + 1) + 2 * (2 * t.2.2.1 + 1) +
    2 * (2 * (encRat t.2.2.2).length + 1)

/-- The measure of a network without its incidence data. -/
def baseW (M : Net) : ℕ :=
  2 * ((encMGraph M.H).length + (encUnaryList M.aux).length + (encRat M.c0).length +
    (encList encRat M.cAux).length) + (encList encRule M.rules).length + 8

/-- The measure of the incidence data of a network. -/
def incW (M : Net) : ℕ :=
  2 * ((encList encInc M.inc).length + (encUnaryList M.att).length +
    (encUnaryList M.ext).length + (encList encRat M.cExt).length) + 2 * M.attW

theorem netSize_eq (M : Net) : netSize M = baseW M + incW M := by
  unfold netSize baseW incW
  rw [Net.length_encNet]
  ring

theorem dataW_eq (D : List (Inc × ℕ × ℕ × ℚ)) :
    2 * ((encList encInc (D.map (·.1))).length + (encUnaryList (D.map (·.2.1))).length +
      (encUnaryList (D.map (·.2.2.1))).length + (encList encRat (D.map (·.2.2.2))).length) +
      2 * (encUnaryList (D.map (·.2.1))).length = (D.map tupW).sum := by
  induction D with
  | nil => simp [encUnaryList_eq]
  | cons t D ih =>
    simp only [List.map_cons, List.sum_cons, encUnaryList_eq, encList_cons, List.length_append,
      length_frame, length_encUnary] at ih ⊢
    unfold tupW at ih ⊢
    omega

theorem incW_of_data (M : Net) (D : List (Inc × ℕ × ℕ × ℚ)) (h1 : M.inc = D.map (·.1))
    (h2 : M.att = D.map (·.2.1)) (h3 : M.ext = D.map (·.2.2.1)) (h4 : M.cExt = D.map (·.2.2.2)) :
    incW M = (D.map tupW).sum := by
  rw [← dataW_eq]
  unfold incW Net.attW
  rw [h1, h2, h3, h4]

theorem incData_map_cExt {M : Net} (hA : M.Aligned) : M.incData.map (·.2.2.2) = M.cExt := by
  have := congrArg (List.map Prod.snd) (Net.incData_map_ext_cExt hA)
  rw [List.map_map, List.map_snd_zip (by obtain ⟨-, -, h3, h4, h5⟩ := hA; omega)] at this
  exact this

theorem incW_eq {M : Net} (hA : M.Aligned) : incW M = (M.incData.map tupW).sum :=
  incW_of_data M _ (Net.incData_map_inc hA).symm (Net.incData_map_att hA).symm
    (Net.incData_map_ext hA).symm (incData_map_cExt hA).symm

theorem two_le_length_encInc (j : Inc) : 2 ≤ (encInc j).length := by
  simp [encInc_apply]
  omega

theorem tupW_ge (t : Inc × ℕ × ℕ × ℚ) :
    8 * t.2.1 + 4 * ((encRat t.2.2.2).length + 3) + 6 ≤ tupW t := by
  have := two_le_length_encInc t.1
  unfold tupW
  omega

end Fields

/-! ### Closing -/

section Close

variable {M : Net} {gl : List (ℕ × ℚ)} {c : ℚ} {rs : List Rule}

theorem sum_filter_split {β : Type*} (D : List β) (p : β → Bool) (f : β → ℕ) :
    (D.map f).sum = ((D.filter fun t ↦ !p t).map f).sum + ((D.filter p).map f).sum := by
  induction D with
  | nil => simp
  | cons t D ih =>
    cases h : p t <;> simp [h, ih] <;> omega

theorem sum_ite_eq_of_nodup {K : List ℕ} (hK : K.Nodup) (x v : ℕ) :
    (K.map fun k ↦ if x == k then v else 0).sum = if K.contains x then v else 0 := by
  induction K with
  | nil => simp
  | cons k K ih =>
    rw [List.map_cons, List.sum_cons, ih (List.nodup_cons.1 hK).2]
    by_cases hx : x = k
    · subst hx
      have : ¬ x ∈ K := (List.nodup_cons.1 hK).1
      simp [this]
    · simp [hx]

/-- Regrouping the removed incidences by glued name. -/
theorem sum_regroup (D : List (Inc × ℕ × ℕ × ℚ)) {K : List ℕ} (hK : K.Nodup)
    (f : Inc × ℕ × ℕ × ℚ → ℕ) :
    (K.map fun k ↦ ((D.filter fun t ↦ t.2.2.1 == k).map f).sum).sum =
      ((D.filter fun t ↦ K.contains t.2.2.1).map f).sum := by
  induction D with
  | nil => simp
  | cons t D ih =>
    have e : (K.map fun k ↦ (((t :: D).filter fun t ↦ t.2.2.1 == k).map f).sum) =
        K.map fun k ↦ (if t.2.2.1 == k then f t else 0) +
          ((D.filter fun t ↦ t.2.2.1 == k).map f).sum := by
      refine List.map_congr_left fun k _ ↦ ?_
      by_cases h : t.2.2.1 = k <;> simp [h]
    rw [e, List.sum_map_add, ih, sum_ite_eq_of_nodup hK]
    by_cases h : t.2.2.1 ∈ K <;> simp [h]

theorem getD_zero_add_getD_one_le (l : List ℕ) : l.getD 0 0 + l.getD 1 0 ≤ l.sum := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: l =>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
    omega

theorem tupW_sum_ge (T : List (Inc × ℕ × ℕ × ℚ)) :
    8 * (T.map (·.2.1)).sum + 4 * (T.map fun t ↦ (encRat t.2.2.2).length + 3).sum ≤
      (T.map tupW).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons]
    have := tupW_ge t
    omega

/-- The attachments of the incidences named `s`, through the incidence data. -/
theorem attsOf_eq (hA : M.Aligned) (s : ℕ) :
    M.attsOf s = (M.incData.filter fun t ↦ t.2.2.1 == s).map (·.2.1) := by
  unfold Net.attsOf
  rw [← Net.incData_map_att_ext hA, List.filter_map, List.map_map]
  rfl

theorem cExtOf_eq (hA : M.Aligned) (s : ℕ) :
    M.cExtOf s = ((M.incData.filter fun t ↦ t.2.2.1 == s).map (·.2.2.2)).sum := by
  unfold Net.cExtOf
  rw [← Net.incData_map_ext_cExt hA, List.filter_map, List.map_map]
  rfl

/-- One glued edge: its new auxiliary edge and coefficient are paid by the incidences named after
it, up to its extra coefficient and a constant. -/
theorem glued_le (hA : M.Aligned) (hq : ∀ q ∈ M.cExt, (3 * q).den = 1) (g : ℕ × ℚ)
    (hg : (3 * g.2).den = 1) :
    2 * (2 * (encDart (M.glueEdge g.1)).length + 1) +
        2 * (2 * (encRat (g.2 + M.cExtOf (extName g.1))).length + 1) ≤
      (((M.incData.filter fun t ↦ t.2.2.1 == extName g.1)).map tupW).sum +
        4 * (encRat g.2).length + 36 := by
  set T := M.incData.filter fun t ↦ t.2.2.1 == extName g.1
  have hT : ∀ t ∈ T, (3 * t.2.2.2).den = 1 := by
    intro t ht
    refine hq _ ?_
    rw [← incData_map_cExt hA]
    exact List.mem_map_of_mem (List.mem_of_mem_filter ht)
  have hC : M.cExtOf (extName g.1) = (T.map (·.2.2.2)).sum := cExtOf_eq hA _
  have hCt : (3 * M.cExtOf (extName g.1)).den = 1 := by
    rw [hC]
    exact Net.third_sum fun q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      exact hT t ht
  have h1 := Net.length_encRat_add_third hg hCt
  have h2 : (encRat (M.cExtOf (extName g.1))).length ≤
      (T.map fun t ↦ (encRat t.2.2.2).length + 3).sum + 4 := by
    rw [hC]
    have := Net.length_encRat_sum_third (l := T.map (·.2.2.2)) fun q hq ↦ by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
      exact hT t ht
    rwa [List.map_map] at this
  have h3 : (M.glueEdge g.1).1 + (M.glueEdge g.1).2 ≤ (T.map (·.2.1)).sum := by
    unfold Net.glueEdge
    rw [attsOf_eq hA]
    exact getD_zero_add_getD_one_le _
  have h4 := tupW_sum_ge T
  rw [length_encDart]
  omega

theorem darts_newco_eq (M : Net) (gl : List (ℕ × ℚ)) :
    2 * (encList encDart (gl.map fun g ↦ M.glueEdge g.1)).length +
      2 * (encList encRat (gl.map fun g ↦ g.2 + M.cExtOf (extName g.1))).length =
    (gl.map fun g ↦ 2 * (2 * (encDart (M.glueEdge g.1)).length + 1) +
      2 * (2 * (encRat (g.2 + M.cExtOf (extName g.1))).length + 1)).sum := by
  induction gl with
  | nil => simp
  | cons g gl ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append,
      length_frame] at ih ⊢
    omega

/-- **Closing is paid by the removed incidences**: the measure grows by at most the new data:
the closing constant, the names of the glued edges, a constant plus the extra coefficient per glued
edge, and the new rules. -/
theorem netSize_close_le (hA : M.Aligned) (h0 : (3 * M.c0).den = 1)
    (hq : ∀ q ∈ M.cExt, (3 * q).den = 1) (hgl : (gl.map Prod.fst).Nodup)
    (hg2 : ∀ g ∈ gl, (3 * g.2).den = 1) (hc : (3 * c).den = 1) :
    netSize (M.close gl c rs) ≤ netSize M + 2 * (encRat c).length + 6 +
      2 * (encUnaryList (Net.glueNames gl)).length +
      (gl.map fun g ↦ 4 * (encRat g.2).length + 36).sum + (encList encRule rs).length := by
  have hK : (Net.glueNames gl).Nodup := by
    have : Net.glueNames gl = (gl.map Prod.fst).map extName := by
      simp [Net.glueNames, List.map_map]
    rw [this]
    exact hgl.map (fun a b h ↦ by simpa [extName] using h)
  -- the incidence data
  have hinc : incW (M.close gl c rs) =
      ((M.incData.filter fun t ↦ !(Net.glueNames gl).contains t.2.2.1).map tupW).sum :=
    incW_of_data _ _ rfl rfl rfl rfl
  have hsplit := sum_filter_split M.incData (fun t ↦ (Net.glueNames gl).contains t.2.2.1) tupW
  have hincM : incW M = (M.incData.map tupW).sum := incW_eq hA
  -- the rest
  have hbase : baseW (M.close gl c rs) + 2 * (encRat M.c0).length ≤ baseW M +
      2 * (encList encDart (gl.map fun g ↦ M.glueEdge g.1)).length +
      2 * (encUnaryList (Net.glueNames gl)).length +
      2 * ((encRat M.c0).length + (encRat c).length + 3) +
      2 * (encList encRat (gl.map fun g ↦ g.2 + M.cExtOf (extName g.1))).length +
      (encList encRule rs).length := by
    have h5 := Net.length_encRat_add_third h0 hc
    simp only [baseW, Net.close, Net.length_encMGraph, encUnaryList_eq, encList_append,
      List.length_append] at h5 ⊢
    omega
  -- the glued edges
  have hglued : 2 * (encList encDart (gl.map fun g ↦ M.glueEdge g.1)).length +
      2 * (encList encRat (gl.map fun g ↦ g.2 + M.cExtOf (extName g.1))).length ≤
      ((M.incData.filter fun t ↦ (Net.glueNames gl).contains t.2.2.1).map tupW).sum +
        (gl.map fun g ↦ 4 * (encRat g.2).length + 36).sum := by
    have e2 := sum_regroup M.incData hK tupW
    have e3 : ((Net.glueNames gl).map fun k ↦
        ((M.incData.filter fun t ↦ t.2.2.1 == k).map tupW).sum) =
        gl.map fun g ↦ ((M.incData.filter fun t ↦ t.2.2.1 == extName g.1).map tupW).sum := by
      simp only [Net.glueNames, List.map_map]
      rfl
    rw [darts_newco_eq, ← e2, e3, ← List.sum_map_add]
    exact List.sum_le_sum fun g hg ↦ glued_le hA hq g (hg2 g hg)
  rw [netSize_eq, netSize_eq, hinc, hincM]
  omega

end Close

/-! ### Concatenation, gluing, fixed groups -/

section Glue

theorem attW_add (N M : Net) : (Net.add N M).attW = N.attW + M.attW := by
  simp [Net.attW, Net.add, encUnaryList_eq, encList_append]

theorem attW_sum (Ns : List Net) : (Net.sum Ns).attW = (Ns.map Net.attW).sum := by
  induction Ns with
  | nil => simp [Net.attW, Net.zero, encUnaryList_eq]
  | cons N Ns ih => rw [Net.sum_cons, attW_add, ih, List.map_cons, List.sum_cons]

theorem netSize_sum_le {Ns : List Net} (h : ∀ N ∈ Ns, (3 * N.c0).den = 1) :
    netSize (Net.sum Ns) ≤ (Ns.map netSize).sum + 18 := by
  have h1 := Net.length_encNet_sum_le h
  have h2 := attW_sum Ns
  have e : (Ns.map netSize).sum = (Ns.map fun N ↦ (encNet N).length).sum +
      2 * (Ns.map Net.attW).sum := by
    unfold netSize
    rw [List.sum_map_add, List.sum_map_mul_left]
  have e0 : netSize (Net.sum Ns) = (encNet (Net.sum Ns)).length + 2 * (Net.sum Ns).attW := rfl
  omega

/-- **Gluing** aligned networks whose constants and incidence coefficients are thirds, along
distinct host edges with coefficients in thirds. -/
theorem netSize_glue_le {Ns : List Net} (hA : ∀ N ∈ Ns, N.Aligned) (hT : ∀ N ∈ Ns, N.Thirds)
    {gl : List (ℕ × ℚ)} (hgl : (gl.map Prod.fst).Nodup) (hg2 : ∀ g ∈ gl, (3 * g.2).den = 1)
    {c : ℚ} (hc : (3 * c).den = 1) (rs : List Rule) :
    netSize (Net.glue Ns gl c rs) ≤ (Ns.map netSize).sum + 24 + 2 * (encRat c).length +
      2 * (encUnaryList (Net.glueNames gl)).length +
      (gl.map fun g ↦ 4 * (encRat g.2).length + 36).sum + (encList encRule rs).length := by
  have hS := (thirds_glue (gl := []) (c := 0) (rs := []) hT (thirdQ_of_eq 0 (by simp))).1
  have h0 : (3 * (Net.sum Ns).c0).den = 1 := Net.third_c0_sum fun N hN ↦ (hT N hN).1
  have hq : ∀ q ∈ (Net.sum Ns).cExt, (3 * q).den = 1 := by
    intro q hq
    rw [sum_cExt] at hq
    obtain ⟨N, hN, hqN⟩ := List.mem_flatMap.1 hq
    exact (hT N hN).2 q hqN
  have h1 := netSize_close_le (rs := rs) (Net.aligned_sum hA) h0 hq hgl hg2 hc
  have h2 := netSize_sum_le fun N hN ↦ (hT N hN).1
  clear hS
  unfold Net.glue
  omega

theorem netSize_withFixed_le {M : Net} (h0 : (3 * M.c0).den = 1) (fs : List Group) :
    netSize (withFixed M fs) ≤ netSize M + 2 * (encRat ((fs.flatMap Group.fix).sum : ℚ)).length +
      6 + (encList encRule (fs.map fun g ↦ Rule.const (fixDelta g.fix))).length := by
  have h1 := Net.length_encRat_add_third h0 (Net.third_natCast (fs.flatMap Group.fix).sum)
  rw [withFixed_eq]
  simp only [netSize, Net.length_encNet, Net.attW, addNatQ, encList_append,
    List.length_append] at h1 ⊢
  omega

end Glue

/-! ### `combine` -/

section Combine

variable {N : Net} {gs : List Group}

/-- The new data of `combine` in the measure: the gluing constant, the names and coefficients of
the links, the standard rules, the fixed groups. -/
def combineExtra (gs : List Group) : ℕ :=
  24 + 2 * (encRat (2 * ((desLinks gs).length : ℚ))).length +
    2 * (encUnaryList (Net.glueNames (Net.onceGlue (linkEdges gs) (desLinks gs)))).length +
    ((Net.onceGlue (linkEdges gs) (desLinks gs)).map fun g ↦ 4 * (encRat g.2).length + 36).sum +
    (encList encRule (Net.onceRules (linkEdges gs) (desLinks gs))).length +
    2 * (encRat (((gs.filter fun g ↦ !g.var).flatMap Group.fix).sum : ℚ)).length + 6 +
    (encList encRule ((gs.filter fun g ↦ !g.var).map fun g ↦ Rule.const (fixDelta g.fix))).length

/-- **The size of `combine`**: for a unit network and variable groups whose constants and
incidence coefficients are thirds and whose lists are aligned, with distinct links, the measure of
`combine N gs` is at most the measures of the parts plus the new data. -/
theorem netSize_combine_le (hN : N.Thirds) (hNa : N.Aligned)
    (hg : ∀ g ∈ gs, g.var = true → g.net.Thirds ∧ g.net.Aligned) (hL : (linkEdges gs).Nodup) :
    netSize (combine N gs) ≤
      netSize N + ((gs.filter (·.var)).map fun g ↦ netSize g.net).sum + combineExtra gs := by
  have hvar : ∀ M ∈ N :: (gs.filter (·.var)).map Group.net, M.Thirds ∧ M.Aligned := by
    intro M hM
    rcases List.mem_cons.1 hM with rfl | hM
    · exact ⟨hN, hNa⟩
    · obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hM
      exact hg g (List.mem_filter.1 hg').1 (by simpa using (List.mem_filter.1 hg').2)
  have hgl : ((Net.onceGlue (linkEdges gs) (desLinks gs)).map Prod.fst).Nodup := by
    rw [Net.onceGlue_fst]
    exact hL
  have hg2 : ∀ g ∈ Net.onceGlue (linkEdges gs) (desLinks gs), (3 * g.2).den = 1 := by
    intro g hg
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
    split_ifs
    · exact thirdQ_of_eq (-1) (by norm_num)
    · exact thirdQ_of_eq 1 (by norm_num)
  have hc : (3 * (2 * ((desLinks gs).length : ℚ))).den = 1 :=
    thirdQ_of_eq (2 * (desLinks gs).length) (by push_cast; ring)
  have h1 := netSize_glue_le (fun M hM ↦ (hvar M hM).2) (fun M hM ↦ (hvar M hM).1) hgl hg2 hc
    (Net.onceRules (linkEdges gs) (desLinks gs))
  have hT : (Net.glue (N :: (gs.filter (·.var)).map Group.net)
      (Net.onceGlue (linkEdges gs) (desLinks gs)) (2 * (desLinks gs).length)
      (Net.onceRules (linkEdges gs) (desLinks gs))).Thirds :=
    thirds_glue (fun M hM ↦ (hvar M hM).1) hc
  have h2 := netSize_withFixed_le hT.1 (gs.filter fun g ↦ !g.var)
  rw [List.map_cons, List.sum_cons, List.map_map] at h1
  unfold combine combineExtra
  simp only [Function.comp_def] at h1
  omega

end Combine

end GraphicTSP.Mass
