module

public import GraphicTSP.Mass.PendCOut
public import GraphicTSP.Mass.PendCPT
public import GraphicTSP.Mass.PendantSize
public import GraphicTSP.Mass.SizeUnit

/-!
# The doubled pendant edge, case (c): the size of the candidates

**`sizeShape_X`**: given a ring algorithm `R`, the candidates `X J R` of case (c) have the
size shape `PendU.SizeShape`: on valid inputs with normalized fixed groups, every candidate
costs at most the groups (`grpMu`) plus a polynomial in the rest of the input (`skelU`).

The accounting (`resMu_xCands_le`), against the growth clause of the ring algorithm on the
auxiliary host:

* the skeleton of the ring input is polynomial: the auxiliary host is quadratic in the host
  (`length_encMGraph_auxHost_le`), and the ring input without groups is part of the group-free
  data `skD` of the unit, computed in polynomial time (`skD_polytime`, `poly_skS`);
* the ring groups are among the groups (`grpMu_filter_le`), and their networks are in thirds and
  owned (`UIn`), so each ring candidate costs at most the groups plus a polynomial;
* a translated candidate (`resMu_trRes_le`) adds the moved ports, the outside multiset (entries at
  most `2 + 2 |gs|`, `sum_zL_le`), the constant in thirds (`length_encRat_add_nat`) and the added
  rules (polynomial through `xRules_polytime`);
* a split result (`resMu_spRes_le`) costs the split result of the empty multiset (part of `skD`)
  plus twice its multiset, the binary lengths being paid by a fraction of the multiset
  (`sixteen_size_le`, `length_encRule_fixDelta_le`); the multiset of the ring candidate is paid by
  its measure (`eight_sum_closed_le`);
* the mixtures and normalizations (`resMu_mix_le`) add at most `20 |E(Gx)|`.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets Turing.MultiTapeTM PolyTime

/-! ### Encoded lengths -/

section Lengths

/-- A binary length against a fraction of the number: `size m ≤ m / 2^k + k`. -/
theorem size_le_div (m k : ℕ) : m.size ≤ m / 2 ^ k + k := by
  rw [Nat.size_le]
  have h1 : m < 2 ^ k * (m / 2 ^ k + 1) := Nat.lt_mul_div_succ m (by positivity)
  have h2 : m / 2 ^ k + 1 ≤ 2 ^ (m / 2 ^ k) := Nat.lt_two_pow_self
  calc m < 2 ^ k * (m / 2 ^ k + 1) := h1
    _ ≤ 2 ^ k * 2 ^ (m / 2 ^ k) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (m / 2 ^ k + k) := by rw [← pow_add, add_comm]

theorem sixteen_size_le (m : ℕ) : 16 * m.size ≤ m + 64 := by
  have h := size_le_div m 4
  have h2 : 2 ^ 4 * (m / 2 ^ 4) ≤ m := Nat.mul_div_le m _
  norm_num at h h2
  omega

theorem length_encDart (p : ℕ × ℕ) : (encDart p).length = 2 * p.1 + 1 + p.2 := by
  simp [encDart, encUnary_apply]

theorem sum_range_getD_le : ∀ (n : ℕ) (a : List ℕ),
    ((List.range n).map fun i ↦ a.getD i 0).sum ≤ a.sum
  | 0, _ => by simp
  | n + 1, [] => by simp
  | n + 1, b :: a => by
    have := sum_range_getD_le n a
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons]
    simp only [List.getD_cons_zero, List.sum_cons]
    have e : ((List.range n).map ((fun i ↦ (b :: a).getD i 0) ∘ Nat.succ)) =
        (List.range n).map fun i ↦ a.getD i 0 := by
      simp [Function.comp_def]
    rw [e]
    omega

theorem sum_addN_le (n : ℕ) (a b : List ℕ) : (addN n a b).sum ≤ a.sum + b.sum := by
  unfold addN
  rw [List.sum_map_add]
  have := sum_range_getD_le n a
  have := sum_range_getD_le n b
  omega

theorem sum_twoAt_le (n e : ℕ) : (twoAt n e).sum ≤ 2 := by
  unfold twoAt
  rw [sum_map_range_ite]
  split_ifs <;> omega

theorem length_encSol (l : List ℕ) : (encSol l).length = 2 * l.sum + l.length :=
  PendU.length_encSol_eq l

/-- The encoded length of a rational in thirds plus a natural number. -/
theorem length_encRat_add_nat {q : ℚ} (hq : (3 * q).den = 1) (m : ℕ) :
    (encRat (q + m)).length ≤ (encRat q).length + 2 * m + 7 := by
  have hm : (3 * (m : ℚ)).den = 1 := by
    rw [show (3 : ℚ) * m = ((3 * m : ℕ) : ℚ) by push_cast; ring]
    exact Rat.den_natCast _
  have := Net.length_encRat_add_third hq hm
  have := length_encRat_natCast_le m
  omega

theorem length_encList_map_unp (z : ℕ) (zE : List ℕ) :
    ∀ l : List Inc, (encList encInc (l.map (unp z zE))).length ≤
      (encList encInc l).length + 4 * (z * l.length)
  | [] => by simp
  | j :: l => by
    have ih := length_encList_map_unp z zE l
    have h1 := Mass.sz_length_encInc j
    have h2 := Mass.sz_length_encInc (unp z zE j)
    have h3 : (unp z zE j).far = j.far ∧ (unp z zE j).edge = j.edge ∧
        (unp z zE j).port ≤ j.port + z := by
      unfold unp
      split_ifs <;> simp
    simp only [List.map_cons, Net.length_encList_eq, List.sum_cons, List.length_cons] at ih ⊢
    nlinarith

theorem resMu_le_encRes (r : Res) : resMu r ≤ 18 * (encRes r).length + 1 := by
  have h1 := PendU.attW_le_length_encNet r.net
  have h2 : (encNet r.net).length ≤ (encRes r).length := by
    simp only [encRes_apply, length_encPair]
    omega
  simp only [resMu, encList_cons, encList_nil, List.append_nil, length_frame]
  omega

theorem eight_sum_closed_le (r : Res) : 8 * r.closed.sum ≤ resMu r := by
  rw [Mass.sz_resMu_eq, length_encSol]
  omega

end Lengths

/-! ### The auxiliary host -/

section Aux

theorem length_encDart_auxE (W Zs : List ℕ) (x z ν : ℕ) (p : ℕ × ℕ) :
    (encDart (auxE W Zs x z ν p)).length ≤ 3 * (encDart p).length + 3 * (x + z + ν) := by
  rw [length_encDart, length_encDart]
  unfold auxE swp
  split_ifs <;> (try dsimp only) <;> omega

theorem length_encList_map_auxE (W Zs : List ℕ) (x z ν : ℕ) : ∀ l : List (ℕ × ℕ),
    (encList encDart (l.map (auxE W Zs x z ν))).length ≤
      3 * (encList encDart l).length + 6 * (x + z + ν) * l.length
  | [] => by simp
  | p :: l => by
    have ih := length_encList_map_auxE W Zs x z ν l
    have := length_encDart_auxE W Zs x z ν p
    simp only [List.map_cons, Net.length_encList_eq, List.sum_cons, List.length_cons] at ih ⊢
    nlinarith

/-- **The auxiliary host is quadratic** in the host when `x` and `z` are. -/
theorem length_encMGraph_auxHost_le {Gx : MGraph} {W Zs : List ℕ} {x z M : ℕ}
    (hM : (encMGraph Gx).length ≤ M) (hx : x ≤ M) (hz : z ≤ M) :
    (encMGraph (auxHost Gx W Zs x z)).length ≤ 30 * (M + 1) ^ 2 := by
  have hG := Net.length_encMGraph Gx
  rw [Net.length_encMGraph]
  have hν : freshV Gx ≤ M + 1 := by
    have := sum_le_length_encUnaryList Gx.verts
    unfold freshV
    omega
  have hE := Mass.sz_length_edges_le Gx
  have he := length_encList_map_auxE W Zs x z (freshV Gx) Gx.edges
  have hv : (encUnaryList (Gx.verts ++ [freshV Gx])).length =
      (encUnaryList Gx.verts).length + 2 * freshV Gx + 1 := by
    simp [length_encUnaryList]
    omega
  simp only [auxHost, hv]
  have h1 : 6 * (x + z + freshV Gx) * Gx.edges.length ≤ 6 * (3 * M + 1) * M :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end Aux

/-! ### The candidates against the ring candidates -/

section Cands

/-- **A translated candidate** costs the ring candidate plus the moved ports, the outside groups and
the added rules. -/
theorem resMu_trRes_le (n z e : ℕ) (inc : List Inc) (zl : List ℕ) (r : Res)
    (hth : (3 * r.net.c0).den = 1) :
    resMu (trRes n z e inc zl r) ≤ resMu r + 32 * (z * r.net.inc.length) + 24 * zl.sum +
      4 * (encList encRule (xRules zl ((zEdges z inc).map extName) e)).length + 4 * n + 120 := by
  rw [Mass.sz_resMu_eq, Mass.sz_resMu_eq]
  have hN : (encNet (trNet r.net z inc zl e)).length ≤ (encNet r.net).length +
      8 * (z * r.net.inc.length) + 4 * zl.sum + 22 +
      (encList encRule (xRules zl ((zEdges z inc).map extName) e)).length := by
    rw [Net.length_encNet, Net.length_encNet]
    have h1 := length_encList_map_unp z (zEdges z inc) r.net.inc
    have h2 : r.net.c0 + (zl.sum : ℚ) + 2 = r.net.c0 + ((zl.sum + 2 : ℕ) : ℚ) := by
      push_cast; ring
    have h3 := length_encRat_add_nat hth (zl.sum + 2)
    have h4 : ∀ a b : List Rule, (encList encRule (a ++ b)).length =
        (encList encRule a).length + (encList encRule b).length := by
      intro a b
      simp [Net.length_encList_eq]
    simp only [trNet, h2, h4]
    omega
  have hC : (encSol (addN n r.closed (addN n zl (twoAt n e)))).length ≤
      (encSol r.closed).length + 2 * zl.sum + 4 + n := by
    rw [length_encSol, length_encSol, length_addN]
    have := sum_addN_le n r.closed (addN n zl (twoAt n e))
    have := sum_addN_le n zl (twoAt n e)
    have := sum_twoAt_le n e
    omega
  have hA : (trNet r.net z inc zl e).attW = r.net.attW := rfl
  simp only [trRes, hA]
  omega

theorem length_encRule_fixDelta_le (m : List ℕ) :
    16 * (encRule (Rule.const (fixDelta m))).length ≤
      2 * m.sum + m.length * (64 * m.length + 208) + 16 := by
  rw [length_encRule_const, Net.length_encList_eq, fixDelta, List.map_map]
  have key : ∀ i ∈ List.range m.length,
      16 * (((fun a ↦ 2 * (encPair encUnary encIntBin a).length + 1) ∘
        fun i ↦ (i, (m.getD i 0 : ℤ))) i) ≤ (64 * m.length + 208) + 2 * m.getD i 0 := by
    intro i hi
    have hi' := List.mem_range.1 hi
    have := sixteen_size_le (m.getD i 0)
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      length_encIntBin, Int.natAbs_natCast]
    omega
  have hs := List.sum_le_sum key
  rw [List.sum_map_mul_left, List.sum_map_add, List.sum_map_mul_left,
    map_range_getD rfl] at hs
  simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul] at hs
  nlinarith

/-- **A split result** costs the split result of the empty multiset plus twice its multiset. -/
theorem resMu_spRes_le (n z x e t : ℕ) (inc : List Inc) (zl : List ℕ) (r : Res) :
    resMu (spRes n z x e t inc zl r) ≤ resMu (spRes n z x e t inc [] res0) +
      2 * (addN n r.closed zl).sum + 40 * (n * n) + 200 * n + 200 := by
  rw [Mass.sz_resMu_eq, Mass.sz_resMu_eq]
  set cl := addN n r.closed zl
  have hR := length_encRule_fixDelta_le cl
  have hcl : cl.length = n := length_addN _ _ _
  have hQ : (encRat ((cl.sum : ℚ) + 2)).length ≤ 2 * (cl.sum + 2).size + 4 := by
    rw [show (cl.sum : ℚ) + 2 = ((cl.sum + 2 : ℕ) : ℚ) by push_cast; ring, length_encRat]
    simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, Nat.size_one]
    omega
  have hsz := sixteen_size_le (cl.sum + 2)
  have hN : (encNet (spNet x z e (freshName t 0) inc cl)).length ≤
      (encNet (spNet x z e (freshName t 0) inc (addN n res0.closed []))).length +
        2 * (encRat ((cl.sum : ℚ) + 2)).length +
        2 * (encRule (Rule.const (fixDelta cl))).length := by
    rw [Net.length_encNet, Net.length_encNet]
    simp only [spNet, Net.length_encList_eq, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have hA : (spNet x z e (freshName t 0) inc cl).attW =
      (spNet x z e (freshName t 0) inc (addN n res0.closed [])).attW := rfl
  simp only [spRes]
  rw [hcl] at hR
  nlinarith

end Cands

/-! ### The outside groups -/

section Outside

theorem getD_zRes_le (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (z : ℕ) (gs : List Group)
    (t i : ℕ) : (zRes J Gx z gs t).closed.getD i 0 ≤ 2 := by
  unfold zRes Pend.unitRes
  rw [closedResN_eq]
  simp only [normSol]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (Net.realizeList (combine (Pend.unitNet [z] [] (gs.filter (zG z)) [] t)
    (gs.filter (zG z))).rules (closedNames J (combine (Pend.unitNet [z] [] (gs.filter (zG z)) []
      t) (gs.filter (zG z)))) Gx.edges.length)[i]? with
  | none => simp
  | some a => simpa using Mass.sz_normM_le_two a

theorem getD_fix_le {gs : List Group} (hfix : ∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2)
    {g : Group} (hg : g ∈ gs.filter fun g ↦ !g.var) (i : ℕ) : g.fix.getD i 0 ≤ 2 := by
  obtain ⟨hg, hv⟩ := List.mem_filter.1 hg
  rw [List.getD_eq_getElem?_getD]
  cases h : g.fix[i]? with
  | none => simp
  | some a => exact hfix g hg (by simpa using hv) a (List.mem_of_getElem? h)

/-- **The outside multiset is small**: entries at most `2 + 2 |gs|` on the host edges. -/
theorem sum_zL_le (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (z : ℕ) {gs : List Group}
    (t : ℕ) (hfix : ∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) :
    (zL J Gx z gs t).sum ≤ Gx.edges.length * (2 + 2 * gs.length) := by
  have key : ∀ a ∈ zL J Gx z gs t, a ≤ 2 + 2 * gs.length := by
    intro a ha
    unfold zL addN at ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [getD_fixSum (List.mem_range.1 hi)]
    have h1 := getD_zRes_le J Gx z gs t i
    have h2 := List.sum_le_length_nsmul (((gs.filter fun g ↦ !g.var)).map fun g ↦ g.fix.getD i 0) 2
      (by
        intro b hb
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
        exact getD_fix_le hfix hg i)
    have h3 : (gs.filter fun g ↦ !g.var).length ≤ gs.length := List.length_filter_le _ _
    simp only [List.length_map, smul_eq_mul] at h2
    omega
  have := List.sum_le_length_nsmul _ _ key
  simp only [zL, length_addN, smul_eq_mul] at this ⊢
  exact this

theorem grpMu_filter_le (q : Group → Bool) : ∀ gs : List Group, grpMu (gs.filter q) ≤ grpMu gs
  | [] => le_rfl
  | g :: gs => by
    have ih := grpMu_filter_le q gs
    rw [List.filter_cons, Mass.sz_grpMu_cons]
    split_ifs
    · rw [Mass.sz_grpMu_cons]
      omega
    · omega

end Outside

/-! ### The data of case (c) without the groups -/

section Skel

variable {α : Type} {input : α ↪ List Bool}

/-- The data of case (c) that do not depend on the groups, from the walk `p`, its host edges
`es`, the outer incidences `inc`, the number `n` of host edges and the tag `t`: the ring
input without groups, the split result of the empty multiset, the names of the incidences at `z`,
the doubled edge, and `inc`. -/
def skData (p es : List ℕ) (inc : List Inc) (n t : ℕ) : RingIn × Res × List ℕ × ℕ × List Inc :=
  (ringInC (pendPair p es).2 (xOf (pendPair p es).1 (pendPair p es).2)
      (Pend.zOf (pendPair p es).1 (pendPair p es).2) [] inc t,
    spRes n (Pend.zOf (pendPair p es).1 (pendPair p es).2)
      (xOf (pendPair p es).1 (pendPair p es).2) ((pendPair p es).1.2.getD 0 0) t inc [] res0,
    (zEdges (Pend.zOf (pendPair p es).1 (pendPair p es).2) inc).map extName,
    (pendPair p es).1.2.getD 0 0, inc)

/-- Encoding of the data without the groups. -/
abbrev encSk : RingIn × Res × List ℕ × ℕ × List Inc ↪ List Bool :=
  encPair encRingIn (encPair encRes (encPair encUnaryList (encPair encUnary (encList encInc))))

@[fun_prop] theorem skData' {p es : α → List ℕ} {inc : α → List Inc} {n t : α → ℕ}
    (hp : ComputableInPolyTime p input encUnaryList)
    (he : ComputableInPolyTime es input encUnaryList)
    (hi : ComputableInPolyTime inc input (encList encInc))
    (hn : ComputableInPolyTime n input encUnary) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun a ↦ skData (p a) (es a) (inc a) (n a) (t a)) input encSk := by
  have hP := PendU.pendPair' hp he
  have hc := ComputableInPolyTime.fst' hP
  have hC := ComputableInPolyTime.snd' hP
  have hz := Pend.zOf' hc hC
  have hx := xOf' hc hC
  have he' : ComputableInPolyTime (fun a ↦ (pendPair (p a) (es a)).1.2.getD 0 0) input
      encUnary := by
    simp only [getD_eq_getDN]
    polytime
  unfold skData
  polytime

/-- The data without the groups at the unit `w`. -/
def skD (x : (MGraph × Cover × BTree) × ℕ) : RingIn × Res × List ℕ × ℕ × List Inc :=
  skData (PendU.pData x.1.1 x.1.2.1 x.1.2.2 x.2).2.2.1
    (PendU.pData x.1.1 x.1.2.1 x.1.2.2 x.2).2.2.2.1 (PendU.pData x.1.1 x.1.2.1 x.1.2.2 x.2).2.2.2.2
    (PendU.pData x.1.1 x.1.2.1 x.1.2.2 x.2).1.edges.length (2 * x.2)

theorem skD_polytime : ComputableInPolyTime skD PendU.encGCTw encSk := by
  have hdat := PendU.pData_polytime4
  have hG := ComputableInPolyTime.fst' hdat
  have hn : ComputableInPolyTime (fun x : (MGraph × Cover × BTree) × ℕ ↦
      (PendU.pData x.1.1 x.1.2.1 x.1.2.2 x.2).1.edges.length) PendU.encGCTw encUnary := by
    polytime
  unfold skD
  exact skData' (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
    hdat))) (ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd' hdat)))) (ComputableInPolyTime.snd' (ComputableInPolyTime.snd'
        (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hdat)))) hn (by polytime)

/-- The size of the data without the groups. -/
def skS (x : UArg) : ℕ := (encSk (skD (x.1, x.2.1))).length

theorem poly_skS {P : UArg → Prop} : PolyOn P szSk skS :=
  PolyOn.of_polytime skD_polytime (fun x ↦ (x.1, x.2.1))
    (PolyOn.of_le_lin (a := 4) (b := 5) fun x _ ↦ by
      have := PendU.length_encGCTw_le (x.1, x.2.1)
      simpa [szSk] using this)
    (fun _ _ ↦ le_rfl)

theorem skS_ge (x : UArg) : (encRingIn (skD (x.1, x.2.1)).1).length ≤ skS x ∧
    (encRes (skD (x.1, x.2.1)).2.1).length ≤ skS x ∧
    (encUnaryList (skD (x.1, x.2.1)).2.2.1).length ≤ skS x ∧ (skD (x.1, x.2.1)).2.2.2.1 ≤ skS x ∧
    (encList encInc (skD (x.1, x.2.1)).2.2.2.2).length ≤ skS x := by
  simp only [skS, encSk, length_encPair, encUnary_apply, List.length_replicate]
  omega

end Skel


/-! ### The candidates -/

section Bound

/-- The polynomial part of the bound, in the size `H` of the host, the size `S` of the data
without the groups and a bound `K` on the number of groups. -/
def bnd (cR dR cX dX H S K : ℕ) : ℕ :=
  cR * (30 * ((H + 1) * (H + 1)) + S + 2) ^ dR +
    4 * (cX * (4 * (2 * (H * (2 + 2 * K)) + H) + 3 * S + 3 + 1) ^ dX) + 32 * (H * S) +
    26 * (H * (2 + 2 * K)) + 40 * (H * H) + 270 * H + 18 * S + 400

theorem resMu_mix_le {cands : List Res} {M n : ℕ}
    (h : ∀ r ∈ cands, resMu r ≤ M ∧ r.closed.length ≤ n) :
    ∀ r ∈ (mixMenu cands).map normRes, resMu r ≤ M + 20 * n := by
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  unfold mixMenu at hr'
  rcases List.mem_append.1 hr' with h1 | h2
  · have := Mass.sz_resMu_normRes_le r'
    have := (h r' h1).1
    omega
  · obtain ⟨r₁, hr₁, hmix⟩ := List.mem_flatMap.1 h2
    obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.1 hmix
    have := Mass.sz_resMu_normRes_mixA_le r₁ r₂
    have := (h r₁ (List.mem_filter.1 hr₁).1).1
    have := (h r₂ (List.mem_filter.1 hr₂).1).2
    omega

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}
  {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ}

/-- **The candidates of case (c) fit the budget**: each costs at most the groups plus `bnd`, and
its closed solution has at most `|E(Gx)|` entries. -/
theorem resMu_xCands_le (hR : IsRingAlg R) {cR dR cX dX : ℕ}
    (hRg : ∀ x : MGraph × RingIn, (∀ g ∈ x.2.gs, g.var = true → g.net.Thirds ∧ g.net.Owned g.U) →
      ∀ r ∈ R x, resMu r ≤ grpMu x.2.gs + cR * (ringSkel x + 2) ^ dR)
    (hX : ∀ a : (List ℕ × List ℕ) × ℕ, (encList encRule (xRules a.1.1 a.1.2 a.2)).length ≤
      cX * ((encPair (encPair encUnaryList encUnaryList) encUnary a).length + 1) ^ dX)
    (h : Ctx Gx V p gs inc t c C)
    (hth : ∀ g ∈ gs, g.var = true → g.net.Thirds ∧ g.net.Owned g.U)
    (hfix : ∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) {H S K : ℕ}
    (hH : (encMGraph Gx).length ≤ H)
    (hS1 : (encRingIn (ringInC C (xOf c C) (Pend.zOf c C) [] inc t)).length ≤ S)
    (hS2 : (encRes (spRes Gx.edges.length (Pend.zOf c C) (xOf c C) (c.2.getD 0 0) t inc []
      res0)).length ≤ S)
    (hS3 : (encUnaryList ((zEdges (Pend.zOf c C) inc).map extName)).length ≤ S)
    (hS4 : c.2.getD 0 0 ≤ S) (hS5 : (encList encInc inc).length ≤ S) (hK : gs.length ≤ K) :
    ∀ r ∈ xCands J R Gx V c C gs inc t,
      resMu r ≤ grpMu gs + bnd cR dR cX dX H S K ∧ r.closed.length ≤ Gx.edges.length := by
  intro r hr
  unfold xCands candsOf at hr
  set z := Pend.zOf c C with hz_def
  set xv := xOf c C with hxv_def
  set exz := c.2.getD 0 0 with hexz_def
  set n := Gx.edges.length with hn_def
  set zl := zL J Gx z gs t with hzl_def
  obtain ⟨hcand, -, hthR, -⟩ := h.ring_facts hR
  have hthR' := hthR fun g hg hv ↦ (hth g hg hv).1
  have hz : z ≤ H := (Mass.sz_mem_verts_le (h.V_sub_verts _ h.z_mem_V)).trans hH
  have hxv : xv ≤ H := (Mass.sz_mem_verts_le (h.V_sub_verts _ h.x_mem_V)).trans hH
  have hn : n ≤ H := (Mass.sz_length_edges_le Gx).trans hH
  have hzl : zl.sum ≤ H * (2 + 2 * K) :=
    (sum_zL_le J Gx z t hfix).trans (Nat.mul_le_mul hn (by omega))
  have hinc : inc.length ≤ S := (Mass.sz_length_le_encList encInc inc).trans hS5
  -- the ring candidates
  have hAux := length_encMGraph_auxHost_le (W := V ++ gs.flatMap Group.U) (Zs := zsOf z gs)
    hH hxv hz
  have hgrow : ∀ r ∈ R (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf z gs) xv z,
      ringInC C xv z gs inc t),
        resMu r ≤ grpMu gs + cR * (30 * ((H + 1) * (H + 1)) + S + 2) ^ dR := by
    intro r hr
    have h1 := hRg (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf z gs) xv z,
      ringInC C xv z gs inc t) (fun g hg hv ↦ hth g (List.mem_filter.1 hg).1 hv) r hr
    have h2 : ringSkel (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf z gs) xv z,
        ringInC C xv z gs inc t) = (encMGraph (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf z gs)
          xv z)).length + (encRingIn (ringInC C xv z [] inc t)).length := rfl
    have h3 := grpMu_filter_le (ringG z) gs
    have h4 : ringSkel (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf z gs) xv z,
        ringInC C xv z gs inc t) + 2 ≤ 30 * ((H + 1) * (H + 1)) + S + 2 := by
      rw [h2]
      nlinarith
    have h5 := Nat.mul_le_mul_left cR (Nat.pow_le_pow_left h4 dR)
    change resMu r ≤ grpMu (gs.filter (ringG z)) + _ at h1
    omega
  -- the added rules
  have hxr : (encList encRule (xRules zl ((zEdges z inc).map extName) exz)).length ≤
      cX * (4 * (2 * (H * (2 + 2 * K)) + H) + 3 * S + 3 + 1) ^ dX := by
    refine (hX ((zl, (zEdges z inc).map extName), exz)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have e1 : (encUnaryList zl).length = 2 * zl.sum + zl.length := length_encSol zl
    have e2 : zl.length = n := length_addN _ _ _
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
    have h1 := resMu_trRes_le n z exz inc zl r0 (hthR' r0 hr0).1
    have h2 : z * r0.net.inc.length ≤ H * S := by
      rw [(hcand r0 hr0).2.1.length_eq, List.length_map]
      exact Nat.mul_le_mul hz hinc
    have h3 := hgrow r0 hr0
    refine ⟨?_, by simp only [trRes, length_addN, le_refl]⟩
    unfold bnd
    omega
  · split_ifs at hr
    · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
      have hr0' := (List.mem_filter.1 hr0).1
      have h1 := resMu_spRes_le n z xv exz t inc zl r0
      have h2 := resMu_le_encRes (spRes n z xv exz t inc [] res0)
      have h3 := sum_addN_le n r0.closed zl
      have h4 := eight_sum_closed_le r0
      have h5 := hgrow r0 hr0'
      have h6 : n * n ≤ H * H := Nat.mul_le_mul hn hn
      refine ⟨?_, by simp only [spRes, List.length_nil, Nat.zero_le]⟩
      unfold bnd
      omega
    · simp at hr

end Bound

/-! ### The size shape -/

section Main

/-- The size of the host of a unit input. -/
def hostSz (x : UArg) : ℕ := (encMGraph (hostOf x.1.1 x.1.2.1)).length

theorem poly_bnd (cR dR cX dX : ℕ) : PolyOn SzIn szSk fun x ↦
    bnd cR dR cX dX (hostSz x) (skS x) (szSk x) + 20 * hostSz x := by
  have hH : PolyOn SzIn szSk hostSz := sz_poly_host
  have hS : PolyOn SzIn szSk skS := poly_skS
  have hK : PolyOn SzIn szSk szSk := PolyOn.self
  have h1 : PolyOn SzIn szSk fun x ↦
      cR * (30 * ((hostSz x + 1) * (hostSz x + 1)) + skS x + 2) ^ dR :=
    PolyOn.comp (g := fun x ↦ 30 * ((hostSz x + 1) * (hostSz x + 1)) + skS x + 1)
      ((((PolyOn.const 30).mul ((hH.add (PolyOn.const 1)).mul (hH.add (PolyOn.const 1)))).add
        hS).add (PolyOn.const 1)) fun _ _ ↦ le_rfl
  have h2 : PolyOn SzIn szSk fun x ↦
      cX * (4 * (2 * (hostSz x * (2 + 2 * szSk x)) + hostSz x) + 3 * skS x + 3 + 1) ^ dX :=
    PolyOn.comp (g := fun x ↦ 4 * (2 * (hostSz x * (2 + 2 * szSk x)) + hostSz x) + 3 * skS x + 3)
      ((((PolyOn.const 4).mul (((PolyOn.const 2).mul (hH.mul ((PolyOn.const 2).add
        ((PolyOn.const 2).mul hK)))).add hH)).add ((PolyOn.const 3).mul hS)).add
          (PolyOn.const 3)) fun _ _ ↦ le_rfl
  have h3 : PolyOn SzIn szSk fun x ↦ 32 * (hostSz x * skS x) +
      26 * (hostSz x * (2 + 2 * szSk x)) + 40 * (hostSz x * hostSz x) + 270 * hostSz x +
        18 * skS x + 400 + 20 * hostSz x :=
    ((((((((PolyOn.const 32).mul (hH.mul hS)).add ((PolyOn.const 26).mul (hH.mul
      ((PolyOn.const 2).add ((PolyOn.const 2).mul hK))))).add ((PolyOn.const 40).mul
        (hH.mul hH))).add ((PolyOn.const 270).mul hH)).add ((PolyOn.const 18).mul hS)).add
          (PolyOn.const 400)).add ((PolyOn.const 20).mul hH))
  refine ((h1.add ((PolyOn.const 4).mul h2)).add h3).of_le fun x _ ↦ ?_
  unfold bnd
  omega

variable {J : JoinQuery → Option (List Bool)} {R : MGraph × RingIn → List Res}

/-- **The size shape of the candidates of case (c)** (`PendU.SizeShape`), given a ring
algorithm: each candidate costs at most the groups plus a polynomial in the rest of the input. -/
theorem sizeShape_X (hR : IsRingAlg R) : PendU.SizeShape (X J R) := by
  obtain ⟨cR, dR, hRg⟩ := hR.2.1
  obtain ⟨cX, dX, hX⟩ := Mass.sz_length_le_of_polytime xRules_polytime
  obtain ⟨c, d, hcd⟩ := poly_bnd cR dR cX dX
  refine ⟨c, d, fun G C T hG hC hT w hw gs hin hfix r hr ↦ ?_⟩
  have hb := hcd ((G, C, T), w, gs) ⟨hG, hC, hT, hw, hin, hfix⟩
  simp only [szSk, hostSz] at hb
  unfold X xCore at hr
  split_ifs at hr with hg
  · have h := ctx_of_guard hG hC hT hw hin hg
    have hsk := skS_ge ((G, C, T), w, gs)
    have h1 := resMu_mix_le (resMu_xCands_le (J := J) hR (fun x hx ↦ (hRg x hx).2) hX h
      hin.thirds hfix le_rfl hsk.1 hsk.2.1 hsk.2.2.1 hsk.2.2.2.1 hsk.2.2.2.2
      (PendU.length_groups_le hin)) r hr
    have h2 := Mass.sz_length_edges_le (hostOf G C)
    omega
  · simp at hr

end Main

end GraphicTSP.Mass.PendC
