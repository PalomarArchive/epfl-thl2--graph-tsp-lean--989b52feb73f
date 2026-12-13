module

public import GraphicTSP.Block.GrowthPart

/-!
# Growth of one block (Lemma 5.12)

The additive-growth clause of `IsRoundBlockAlg` for `blockAlg`.

* `groups_growth`: for **every** reached list `R` and every input passing `safeIn` whose kids'
  networks are in thirds, the groups `Round.groups Gx bi R`, measured as a list with the
  attachment weights (`16 · attW`), are at most the kids' results, measured the same way, plus
  `2000 (blockSkel + 2)^3`. Every kid is used once: a reached kid's network goes into its part
  network (`netSize_partNet_le_gr`), glued with the others (`netSize_glue_le` of `Mass`, the new
  data are the glued and reserved block edges, polynomial in the skeleton); an unreached kid's
  closed solution goes into exactly one fixed multiset (of a part or of a fixed group), whose
  binary (part) or unary (fixed group) encoding is paid by the kid's closed solution in unary. The
  bookkeeping is `GR.sum_filter_key_le`: each unreached kid hangs from one anchor.
* `blockAlg_growth`: the second component of `IsRoundBlockAlg (blockAlg P J)`.
-/

@[expose] public section

namespace GraphicTSP.Block

open Turing.MultiTapeTM PolyTime Round Ears Mass

namespace GR

/-! ### Budgets -/

/-- The measure of a kid's result in the input (list item and attachment weight). -/
def kidB (k : Kid) : ℕ := 2 * (encRes k.res).length + 1 + 16 * k.res.net.attW

/-- The measure of a group in the output (list item and attachment weight). -/
def outB (g : Group) : ℕ := 2 * (encGroup g).length + 1 + 16 * g.net.attW

theorem input_eq (ks : List Kid) :
    (encList encRes (ks.map Kid.res)).length + 16 * (ks.map fun k ↦ k.res.net.attW).sum =
      (ks.map kidB).sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.sum_cons]
      at ih ⊢
    have : kidB k = 2 * (encRes k.res).length + 1 + 16 * k.res.net.attW := rfl
    omega

theorem output_eq (gs : List Group) :
    (encList encGroup gs).length + 16 * (gs.map fun g ↦ g.net.attW).sum = (gs.map outB).sum := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.sum_cons]
      at ih ⊢
    have : outB g = 2 * (encGroup g).length + 1 + 16 * g.net.attW := rfl
    omega

theorem kidB_ge (k : Kid) :
    4 * netSize k.res.net + 8 * k.res.net.attW + 8 * k.res.closed.sum ≤ kidB k := by
  unfold kidB netSize
  rw [length_encRes_gr, length_encSol_gr k.res.closed]
  omega

theorem attW_zero : Net.zero.attW = 0 := by
  simp [Net.attW, Net.zero, encUnaryList_eq]

theorem attW_close_le (N : Net) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) :
    (N.close gl c rs).attW ≤ N.attW := by
  unfold Net.attW
  simp only [Net.close, encUnaryList_eq]
  exact Net.length_encList_le_of_sublist _ (Net.keptData_att_sublist gl)

/-- Filtered positions of a list, read back, form a sublist. -/
theorem filter_range_getD_sublist (l : List ℕ) (p : ℕ → Bool) :
    (((List.range l.length).filter p).map fun k ↦ l.getD k 0).Sublist l := by
  have := (List.filter_sublist (l := List.range l.length) (p := p)).map (fun k ↦ l.getD k 0)
  rwa [map_range_getD] at this

theorem length_grow_le (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) :
    ∀ f T, (grow ne en Ek X f T).length ≤ f
  | 0, _ => by simp [grow]
  | f + 1, T => by
    unfold grow
    cases growStep ne en Ek X T with
    | none => simp
    | some t =>
      simp only [List.length_cons]
      have := length_grow_le ne en Ek X f (T ++ [t.2.2])
      omega

section Groups

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

/-- The safety facts of a kid used by the growth bound. -/
theorem kid_facts (hs : safeIn (Gx, bi) = true) (hT : ∀ k ∈ bi.kids, k.res.net.Thirds)
    {i : ℕ} (hi : i < bi.kids.length) :
    (kd bi i).res.net.Aligned ∧ (kd bi i).res.net.Thirds ∧ (kd bi i).res.net.ext.Nodup := by
  have hs' := of_decide_eq_true hs
  have hm := kd_mem hi
  exact ⟨(hs'.2 _ hm).1, hT _ hm, (hs'.2 _ hm).2⟩

theorem glueE_nodup_gr (hs : safeIn (Gx, bi) = true) : (glueE Gx bi R).Nodup := by
  have hs' := of_decide_eq_true hs
  exact (filter_range_getD_sublist bi.edges _).nodup hs'.1

theorem glueE_sublist_gr : (glueE Gx bi R).Sublist bi.edges :=
  filter_range_getD_sublist bi.edges _

theorem length_resE_le_gr : (resE Gx bi R).length ≤ bi.kids.length + 2 := by
  unfold resE spanT
  rw [List.length_map]
  refine (length_grow_le _ _ _ _ _ _).trans ?_
  simp [BlockIn.quot]

theorem mem_resE_le_gr {e : ℕ} (he : e ∈ resE Gx bi R) :
    e ≤ (encUnaryList bi.edges).length := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  exact getD_le (fun z hz ↦ le_length_of_mem_encList hz) _

/-- The new data of the gluing (`netSize_glue_le` of `Mass`). -/
def glueExtra (Gx : MGraph) (bi : BlockIn) (R : List ℕ) : ℕ :=
  24 + 2 * (encRat (2 * ((resE Gx bi R).length : ℚ))).length +
    2 * (encUnaryList (Net.glueNames (Net.onceGlue (glueE Gx bi R) (resE Gx bi R)))).length +
    ((Net.onceGlue (glueE Gx bi R) (resE Gx bi R)).map fun g ↦ 4 * (encRat g.2).length + 36).sum +
    (encList encRule (Net.onceRules (glueE Gx bi R) (resE Gx bi R))).length

theorem glueExtra_le :
    glueExtra Gx bi R ≤ 245 * (encUnaryList bi.edges).length +
      81 * ((bi.kids.length + 2) * (2 * (encUnaryList bi.edges).length + 1)) +
      8 * bi.kids.length + 48 := by
  set Eb := (encUnaryList bi.edges).length
  have h1 := length_encRat_natCast_le (2 * (resE Gx bi R).length)
  have h1' : (2 * ((resE Gx bi R).length : ℚ)) = ((2 * (resE Gx bi R).length : ℕ) : ℚ) := by
    push_cast; ring
  have h2 := length_glueNames_onceGlue (glueE Gx bi R) (resE Gx bi R)
  have h3 := sum_onceGlue_coeff (glueE Gx bi R) (resE Gx bi R)
  have h4 := length_onceRules_le (glueE Gx bi R) (resE Gx bi R)
  have hG : (encUnaryList (glueE Gx bi R)).length ≤ Eb := by
    simp only [Eb, encUnaryList_eq]
    exact Net.length_encList_le_of_sublist _ glueE_sublist_gr
  have hG' := length_le_length_encUnaryList (glueE Gx bi R)
  have hR := length_resE_le_gr (Gx := Gx) (bi := bi) (R := R)
  have hRE : (encUnaryList (resE Gx bi R)).length ≤
      (bi.kids.length + 2) * (2 * Eb + 1) := by
    rw [encUnaryList_eq]
    exact length_encList_unary_le _ (fun v hv ↦ mem_resE_le_gr hv) hR
  unfold glueExtra
  rw [h1']
  omega

/-- The fixed multiset of the part of the reached kid `i`. -/
abbrev partF (Gx : MGraph) (bi : BlockIn) (R : List ℕ) (i : ℕ) : List ℕ :=
  fixOf Gx.edges.length ((attached Gx bi R i).map (item Gx bi R))

/-- The weight of the piece of kid `u` (in the output's vertex lists). -/
def wK (bi : BlockIn) (u : ℕ) : ℕ := (encUnaryList (kd bi u).W).length

/-- The unary weight of the closed solution of kid `u`, plus `2` (its forest edge twice). -/
def YK (bi : BlockIn) (u : ℕ) : ℕ := (kd bi u).res.closed.sum + 2

/-- The measure of the network of kid `u`. -/
def XK (bi : BlockIn) (u : ℕ) : ℕ :=
  4 * netSize (kd bi u).res.net + 8 * (kd bi u).res.net.attW

theorem sum_partF_le (i : ℕ) :
    (partF Gx bi R i).sum ≤ ((attached Gx bi R i).map (YK bi)).sum := by
  refine (sum_fixOf_le_gr _ _).trans (le_of_eq ?_)
  rw [List.map_map]
  rfl

theorem sum_fixGroup_le (t : ℕ) :
    (fixGroup Gx bi R t).fix.sum ≤ ((under Gx bi R t).map (YK bi)).sum := by
  refine (sum_fixOf_le_gr _ _).trans (le_of_eq ?_)
  rw [List.map_map]
  rfl

/-- The polynomial cost of one part. -/
abbrev partPoly (m : ℕ) : ℕ := 8 * m * (4 * m + 5) + 256 * m + 512

/-- **One part** in the output measure. -/
theorem part_le (hs : safeIn (Gx, bi) = true) (hT : ∀ k ∈ bi.kids, k.res.net.Thirds) {i : ℕ}
    (hi : i ∈ Kr bi R) :
    4 * netSize (part Gx bi R i).1 + 8 * (part Gx bi R i).1.attW ≤
      XK bi i + 2 * ((attached Gx bi R i).map (YK bi)).sum + partPoly Gx.edges.length := by
  obtain ⟨hA, hTi, hnd⟩ := kid_facts hs hT (mem_Kr.1 hi).1
  have h1 := netSize_partNet_le_gr hA hTi hnd (keepE bi R) (mkOf Gx bi R i) (partF Gx bi R i)
  have h2 := attW_partNet_le_gr (N := (kd bi i).res.net) (E := keepE bi R)
    (mk := mkOf Gx bi R i) (F := partF Gx bi R i)
  have h3 := part_extra_le_gr (partF Gx bi R i)
  have h4 := sum_partF_le (Gx := Gx) (bi := bi) (R := R) i
  have hl : (partF Gx bi R i).length = Gx.edges.length := length_fixOf _ _
  rw [hl] at h3
  change 4 * netSize (partNet (kd bi i).res.net (keepE bi R) (mkOf Gx bi R i)
      (partF Gx bi R i)) + 8 * (partNet (kd bi i).res.net (keepE bi R) (mkOf Gx bi R i)
      (partF Gx bi R i)).attW ≤ _
  unfold partPoly XK
  omega

/-- **The variable network** in the output measure. -/
theorem var_le (hs : safeIn (Gx, bi) = true) (hT : ∀ k ∈ bi.kids, k.res.net.Thirds) :
    4 * netSize (varNet Gx bi R) + 8 * (varNet Gx bi R).attW ≤
      ((Kr bi R).map fun i ↦ XK bi i + 2 * ((attached Gx bi R i).map (YK bi)).sum +
          partPoly Gx.edges.length).sum + 4 * glueExtra Gx bi R := by
  set Ns := (parts Gx bi R).map Prod.fst
  have hNs : Ns = (Kr bi R).map fun i ↦ (part Gx bi R i).1 := by
    simp only [Ns, parts, List.map_map]
    rfl
  have hA : ∀ N ∈ Ns, N.Aligned := by
    intro N hN
    rw [hNs] at hN
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hN
    exact aligned_partNet_gr (kid_facts hs hT (mem_Kr.1 hi).1).1
  have hTN : ∀ N ∈ Ns, N.Thirds := by
    intro N hN
    rw [hNs] at hN
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hN
    have := kid_facts hs hT (mem_Kr.1 hi).1
    exact thirds_partNet_gr this.1 this.2.1
  have hgl : ((Net.onceGlue (glueE Gx bi R) (resE Gx bi R)).map Prod.fst).Nodup := by
    rw [Net.onceGlue_fst]
    exact glueE_nodup_gr hs
  have hg2 : ∀ g ∈ Net.onceGlue (glueE Gx bi R) (resE Gx bi R), (3 * g.2).den = 1 := by
    intro g hg
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
    split_ifs <;> norm_num
  have hc : (3 * (2 * ((resE Gx bi R).length : ℚ))).den = 1 := by
    have e : (3 * (2 * ((resE Gx bi R).length : ℚ))) = ((6 * (resE Gx bi R).length : ℕ) : ℚ) := by
      push_cast; ring
    rw [e]
    exact Rat.den_natCast _
  have h1 := netSize_glue_le hA hTN hgl hg2 hc (Net.onceRules (glueE Gx bi R) (resE Gx bi R))
  have e1 : varNet Gx bi R = Net.glue Ns (Net.onceGlue (glueE Gx bi R) (resE Gx bi R))
      (2 * ((resE Gx bi R).length : ℚ)) (Net.onceRules (glueE Gx bi R) (resE Gx bi R)) := rfl
  have h2 : (varNet Gx bi R).attW ≤ (Ns.map Net.attW).sum := by
    rw [e1, Net.glue, ← attW_sum]
    exact attW_close_le _ _ _ _
  have h3 : (Ns.map fun N ↦ 4 * netSize N + 8 * N.attW).sum ≤
      ((Kr bi R).map fun i ↦ XK bi i + 2 * ((attached Gx bi R i).map (YK bi)).sum +
          partPoly Gx.edges.length).sum := by
    rw [hNs, List.map_map]
    exact List.sum_le_sum fun i hi ↦ part_le hs hT hi
  have e2 : (Ns.map fun N ↦ 4 * netSize N + 8 * N.attW).sum =
      4 * (Ns.map netSize).sum + 8 * (Ns.map Net.attW).sum := by
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  rw [← e1] at h1
  unfold glueExtra
  omega

/-! ### The groups -/

theorem outB_var_le :
    outB (varGroup Gx bi R) ≤ 4 * (encUnaryList (varGroup Gx bi R).U).length +
      4 * netSize (varNet Gx bi R) + 8 * (varNet Gx bi R).attW + 11 := by
  unfold outB netSize
  rw [length_encGroup_gr]
  simp only [varGroup, length_encBool, encUnaryList_eq, encList_nil, List.length_nil]
  omega

theorem outB_fix_eq (t : ℕ) :
    outB (fixGroup Gx bi R t) = 4 * (encUnaryList (fixGroup Gx bi R t).U).length +
      4 * (fixGroup Gx bi R t).fix.sum + 2 * Gx.edges.length + 83 := by
  unfold outB
  rw [length_encGroup_gr, length_encSol_gr (fixGroup Gx bi R t).fix, fixGroup_fix_length,
    fixGroup_net, Net.length_encNet_zero, attW_zero]
  simp only [length_encBool]
  omega

theorem varU_eq : (encUnaryList (varGroup Gx bi R).U).length =
    ((Kr bi R).map (wK bi)).sum +
      ((Kr bi R).map fun i ↦ ((attached Gx bi R i).map (wK bi)).sum).sum := by
  change (encUnaryList ((parts Gx bi R).flatMap Prod.snd)).length = _
  rw [length_encUnaryList_flatMap_gr, parts, List.map_map, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
  change (encUnaryList ((kd bi i).W ++ piece bi (attached Gx bi R i))).length = _
  rw [encUnaryList_eq, encList_append, List.length_append, ← encUnaryList_eq, piece,
    length_encUnaryList_flatMap_gr]
  rfl

theorem fixU_eq (t : ℕ) : (encUnaryList (fixGroup Gx bi R t).U).length =
    ((under Gx bi R t).map (wK bi)).sum := by
  change (encUnaryList (piece bi (under Gx bi R t))).length = _
  rw [piece, length_encUnaryList_flatMap_gr]
  rfl

theorem Kr_nodup_gr : (Kr bi R).Nodup := List.nodup_range.filter _

theorem tops_nodup_gr : (tops Gx bi R).Nodup := List.nodup_range.filter _

theorem sum_Kr_le (f : ℕ → ℕ) :
    ((Kr bi R).map f).sum ≤ ((List.range bi.kids.length).map f).sum :=
  sum_le_of_sublist List.filter_sublist f

theorem sum_attached_le (h : ℕ → ℕ) :
    ((Kr bi R).map fun i ↦ ((attached Gx bi R i).map h).sum).sum ≤
      ((List.range bi.kids.length).map h).sum :=
  sum_filter_key_le (List.range bi.kids.length) Kr_nodup_gr
    (fun u i ↦ decide (2 * (u + 1) ∉ R ∧ (anc Gx bi R u).1 = i + 1))
    (fun u i j hi hj ↦ by
      simp only [decide_eq_true_eq] at hi hj
      omega) h

theorem sum_under_le (h : ℕ → ℕ) :
    ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map h).sum).sum ≤
      ((List.range bi.kids.length).map h).sum :=
  sum_filter_key_le (List.range bi.kids.length) tops_nodup_gr
    (fun u t ↦ decide (2 * (u + 1) ∉ R ∧ anc Gx bi R u = (0, t + 1)))
    (fun u i j hi hj ↦ by
      simp only [decide_eq_true_eq] at hi hj
      have := hi.2.symm.trans hj.2
      simp only [Prod.mk.injEq, true_and] at this
      omega) h

/-- **The variable group** in the output measure. -/
theorem var_group_le (hs : safeIn (Gx, bi) = true) (hT : ∀ k ∈ bi.kids, k.res.net.Thirds) :
    ((if Kr bi R = [] then [] else [varGroup Gx bi R]).map outB).sum ≤
      4 * ((Kr bi R).map (wK bi)).sum +
      4 * ((Kr bi R).map fun i ↦ ((attached Gx bi R i).map (wK bi)).sum).sum +
      ((Kr bi R).map (XK bi)).sum +
      2 * ((Kr bi R).map fun i ↦ ((attached Gx bi R i).map (YK bi)).sum).sum +
      (Kr bi R).length * partPoly Gx.edges.length + 4 * glueExtra Gx bi R + 11 := by
  have h1 := outB_var_le (Gx := Gx) (bi := bi) (R := R)
  have h2 := var_le (R := R) hs hT
  have h3 := varU_eq (Gx := Gx) (bi := bi) (R := R)
  have e2 : ((Kr bi R).map fun i ↦ XK bi i + 2 * ((attached Gx bi R i).map (YK bi)).sum +
      partPoly Gx.edges.length).sum = ((Kr bi R).map (XK bi)).sum +
      2 * ((Kr bi R).map fun i ↦ ((attached Gx bi R i).map (YK bi)).sum).sum +
        (Kr bi R).length * partPoly Gx.edges.length := by
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.map_const',
      List.sum_replicate, smul_eq_mul]
  split_ifs
  · simp
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **The fixed groups** in the output measure. -/
theorem fix_groups_le :
    ((tops Gx bi R).map fun t ↦ outB (fixGroup Gx bi R t)).sum ≤
      4 * ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map (wK bi)).sum).sum +
      4 * ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map (YK bi)).sum).sum +
      (tops Gx bi R).length * (2 * Gx.edges.length + 83) := by
  have e : ((tops Gx bi R).map fun t ↦ 4 * ((under Gx bi R t).map (wK bi)).sum +
      4 * ((under Gx bi R t).map (YK bi)).sum + (2 * Gx.edges.length + 83)).sum =
      4 * ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map (wK bi)).sum).sum +
      4 * ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map (YK bi)).sum).sum +
      (tops Gx bi R).length * (2 * Gx.edges.length + 83) := by
    rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left,
      List.map_const', List.sum_replicate, smul_eq_mul]
  rw [← e]
  refine List.sum_le_sum fun t _ ↦ ?_
  rw [outB_fix_eq, fixU_eq]
  have := sum_fixGroup_le (Gx := Gx) (bi := bi) (R := R) t
  omega

theorem XY_le (bi : BlockIn) :
    ((List.range bi.kids.length).map (XK bi)).sum +
        6 * ((List.range bi.kids.length).map (YK bi)).sum ≤
      (bi.kids.map kidB).sum + 12 * bi.kids.length := by
  have e : bi.kids.map kidB = (List.range bi.kids.length).map fun u ↦ kidB (kd bi u) :=
    (map_range_kd bi kidB).symm
  rw [e]
  have h : ((List.range bi.kids.length).map fun u ↦ XK bi u + 6 * YK bi u).sum ≤
      ((List.range bi.kids.length).map fun u ↦ kidB (kd bi u) + 12).sum :=
    List.sum_le_sum fun u _ ↦ by
      have := kidB_ge (kd bi u)
      unfold XK YK
      omega
  have e1 : ((List.range bi.kids.length).map fun u ↦ XK bi u + 6 * YK bi u).sum =
      ((List.range bi.kids.length).map (XK bi)).sum +
        6 * ((List.range bi.kids.length).map (YK bi)).sum := by
    rw [List.sum_map_add, List.sum_map_mul_left]
  have e2 : ((List.range bi.kids.length).map fun u ↦ kidB (kd bi u) + 12).sum =
      ((List.range bi.kids.length).map fun u ↦ kidB (kd bi u)).sum + 12 * bi.kids.length := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, List.length_range,
      mul_comm]
  omega

theorem W_le (bi : BlockIn) : ((List.range bi.kids.length).map (wK bi)).sum =
    (bi.kids.map fun k ↦ (encUnaryList k.W).length).sum := by
  rw [← map_range_kd bi fun k ↦ (encUnaryList k.W).length]
  rfl

end Groups

/-! ### The skeleton -/

theorem skel_bounds (Gx : MGraph) (bi : BlockIn) :
    Gx.edges.length ≤ blockSkel (Gx, bi) ∧ (encUnaryList bi.edges).length ≤ blockSkel (Gx, bi) ∧
      bi.kids.length + (bi.kids.map fun k ↦ (encUnaryList k.W).length).sum ≤
        blockSkel (Gx, bi) := by
  have h1 := length_edges_le Gx
  have h2 : (encUnaryList bi.edges).length ≤ (encBlockIn { bi with kids := [] }).length := by
    simp only [encBlockIn_apply, length_encPair]
    omega
  have h3 : bi.kids.length + (bi.kids.map fun k ↦ (encUnaryList k.W).length).sum ≤
      (encList (encPair encUnaryList encUnaryList) (bi.kids.map fun k ↦ (k.V, k.W))).length := by
    rw [Net.length_encList_eq, List.map_map]
    clear h1 h2
    induction bi.kids with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply,
        length_encPair] at ih ⊢
      omega
  unfold blockSkel
  dsimp only
  omega

theorem poly_gr {S m K Kr tp Eb : ℕ} (hm : m ≤ S) (hK : K ≤ S) (hKr : Kr ≤ K) (htp : tp ≤ K)
    (hE : Eb ≤ S) :
    Kr * partPoly m + 4 * (245 * Eb + 81 * ((K + 2) * (2 * Eb + 1)) + 8 * K + 48) +
      tp * (2 * m + 83) + 12 * K + 12 * S + 11 ≤ 2000 * (S + 2) ^ 3 := by
  have h0 : m * m ≤ S * S := Nat.mul_le_mul hm hm
  have h1 : partPoly m ≤ 32 * (S * S) + 296 * S + 512 := by
    unfold partPoly
    have e : 8 * m * (4 * m + 5) = 32 * (m * m) + 40 * m := by ring
    omega
  have h2 : Kr * partPoly m ≤ S * (32 * (S * S) + 296 * S + 512) :=
    Nat.mul_le_mul (hKr.trans hK) h1
  have h3 : (K + 2) * (2 * Eb + 1) ≤ (S + 2) * (2 * S + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : tp * (2 * m + 83) ≤ S * (2 * S + 83) := Nat.mul_le_mul (by omega) (by omega)
  have e2 : S * (32 * (S * S) + 296 * S + 512) = 32 * (S * S * S) + 296 * (S * S) + 512 * S := by
    ring
  have e3 : (S + 2) * (2 * S + 1) = 2 * (S * S) + 5 * S + 2 := by ring
  have e4 : S * (2 * S + 83) = 2 * (S * S) + 83 * S := by ring
  have e5 : (S + 2) ^ 3 = S * S * S + 6 * (S * S) + 12 * S + 8 := by ring
  rw [e5]
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  generalize Kr * partPoly m = A at h2 ⊢
  generalize tp * (2 * m + 83) = B at h4 ⊢
  generalize (K + 2) * (2 * Eb + 1) = C at h3 ⊢
  generalize S * S * S = D at h2 ⊢
  generalize S * S = E at h2 h3 h4 ⊢
  omega

end GR

open GR

/-! ### The growth clause -/

/-- **Growth of the groups** of a block, for every reached list. -/
theorem groups_growth : ∃ c d : ℕ, ∀ (Gx : MGraph) (bi : BlockIn) (R : List ℕ),
    safeIn (Gx, bi) = true → (∀ k ∈ bi.kids, k.res.net.Thirds) →
    (encList encGroup (Round.groups Gx bi R)).length +
        16 * ((Round.groups Gx bi R).map fun g ↦ g.net.attW).sum ≤
      (encList encRes (bi.kids.map Kid.res)).length +
        16 * (bi.kids.map fun k ↦ k.res.net.attW).sum + c * (blockSkel (Gx, bi) + 2) ^ d := by
  refine ⟨2000, 3, fun Gx bi R hs hT ↦ ?_⟩
  rw [output_eq, input_eq]
  have hgroups : (groups Gx bi R).map outB =
      (if Kr bi R = [] then [] else [varGroup Gx bi R]).map outB ++
        (tops Gx bi R).map fun t ↦ outB (fixGroup Gx bi R t) := by
    rw [groups, List.map_append, List.map_map]
    rfl
  rw [hgroups, List.sum_append]
  have hV := var_group_le (R := R) hs hT
  have hF := fix_groups_le (Gx := Gx) (bi := bi) (R := R)
  have s1 := sum_Kr_le (bi := bi) (R := R) (wK bi)
  have s2 := sum_attached_le (Gx := Gx) (bi := bi) (R := R) (wK bi)
  have s3 := sum_Kr_le (bi := bi) (R := R) (XK bi)
  have s4 := sum_attached_le (Gx := Gx) (bi := bi) (R := R) (YK bi)
  have s5 := sum_under_le (Gx := Gx) (bi := bi) (R := R) (wK bi)
  have s6 := sum_under_le (Gx := Gx) (bi := bi) (R := R) (YK bi)
  have hXY := XY_le bi
  have hW := W_le bi
  have hKr : (Kr bi R).length ≤ bi.kids.length := (List.length_filter_le _ _).trans (by simp)
  have htops : (tops Gx bi R).length ≤ bi.kids.length :=
    (List.length_filter_le _ _).trans (by simp)
  obtain ⟨sk1, sk2, sk3⟩ := skel_bounds Gx bi
  have hGE := glueExtra_le (Gx := Gx) (bi := bi) (R := R)
  have hP := poly_gr (S := blockSkel (Gx, bi)) sk1 (by omega) hKr htops sk2
  omega

/-- **The additive-growth clause** of `IsRoundBlockAlg` for `blockAlg`. -/
theorem blockAlg_growth (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (J : JoinQuery → Option (List Bool)) : ∃ c d : ℕ, ∀ x : MGraph × BlockIn,
      (∀ k ∈ x.2.kids, k.res.net.Thirds ∧ k.res.net.Owned k.W) →
      (encList encGroup (blockAlg P J x)).length +
          16 * ((blockAlg P J x).map fun g ↦ g.net.attW).sum ≤
        (encList encRes (x.2.kids.map Kid.res)).length +
          16 * (x.2.kids.map fun k ↦ k.res.net.attW).sum + c * (blockSkel x + 2) ^ d := by
  obtain ⟨c, d, h⟩ := groups_growth
  refine ⟨c, d, fun x hx ↦ ?_⟩
  unfold blockAlg
  split_ifs with hs
  · exact h x.1 x.2 _ hs fun k hk ↦ (hx k hk).1
  · simp

/-- `blockAlg_growth` is exactly the growth component of `IsRoundBlockAlg`. -/
example (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (J : JoinQuery → Option (List Bool)) (h : IsRoundBlockAlg (blockAlg P J)) :
    IsRoundBlockAlg (blockAlg P J) :=
  ⟨h.1, blockAlg_growth P J, h.2.2⟩

end GraphicTSP.Block
