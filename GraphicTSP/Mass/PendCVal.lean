module

public import GraphicTSP.Mass.PendCTr

/-!
# The doubled pendant edge, case (c): validity of the translated and split results

In the setting `TrOK` of the translation:

* `valid_trRes`: **a valid ring candidate translated back is valid** on the piece, for all three
  types (the incidences returned to `z`, the outside multiset and the doubled edge added);
* `valid_spRes`: **the split result** of a closed ring candidate is valid of type (S) when all
  ports are `x` and `z` and both occur.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets

theorem wf_trNet {N : Net} (hwf : N.WF) (z : ℕ) (inc : List Inc) (zl : List ℕ) (exz : ℕ) :
    (trNet N z inc zl exz).WF := by
  have h := hwf
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8⟩ := h
  exact ⟨a1, a2, a3, by simpa [trNet] using a4, by simpa [trNet] using a5, a6,
    ext_trNet hwf z inc zl exz, a8⟩

/-- The ports of the ring incidences are the returned ports with `z` replaced by `x`. -/
theorem port_eq_swp {x z : ℕ} {inc l : List Inc} (hnd : (inc.map Inc.edge).Nodup)
    (hp : l.Perm (inc.map (incX x z))) {j : Inc} (hj : j ∈ l) :
    j.port = swp x z (unp z (zEdges z inc) j).port := by
  obtain ⟨j₀, hj₀, rfl⟩ := List.mem_map.1 (hp.subset hj)
  rw [unp_incX hnd hj₀, port_incX]

namespace TrOK

variable {Gx Gx' : MGraph} {W W' : List ℕ} {x z exz : ℕ} {inc : List Inc} {zl : List ℕ}
  (hT : TrOK Gx Gx' W W' x z exz inc zl)
include hT

/-- A closed solution of the ring piece with the outside multiset and the doubled edge twice is a
closed solution of the piece. -/
theorem closed_tr {cl : List ℕ}
    (h2 : Gx'.InsideOn (Gx'.mult cl) W') (h3 : Gx'.ConnOn (Gx'.mult cl) W')
    (h4 : ∀ v ∈ W', Even (Gx'.degOf (Gx'.mult cl) v)) :
    (addN Gx.edges.length cl (addN Gx.edges.length zl (twoAt Gx.edges.length exz))).length =
      Gx.edges.length ∧
    Gx.InsideOn (Gx.mult (addN Gx.edges.length cl
      (addN Gx.edges.length zl (twoAt Gx.edges.length exz)))) W ∧
    Gx.ConnOn (Gx.mult (addN Gx.edges.length cl
      (addN Gx.edges.length zl (twoAt Gx.edges.length exz)))) W ∧
    ∀ v ∈ W, Even (Gx.degOf (Gx.mult (addN Gx.edges.length cl
      (addN Gx.edges.length zl (twoAt Gx.edges.length exz)))) v) := by
  have hm : Gx.mult (addN Gx.edges.length cl
      (addN Gx.edges.length zl (twoAt Gx.edges.length exz))) =
      fun e ↦ cl.getD e.val 0 + zl.getD e.val 0 + if e.val = exz then 2 else 0 := by
    funext e
    change (addN _ _ _).getD e.val 0 = _
    rw [getD_addN e.isLt, getD_addN e.isLt, getD_twoAt e.isLt, add_assoc]
  obtain ⟨c1, c2, c3, -⟩ := hT.core (m := fun i ↦ cl.getD i 0) h2 h3 (k := 2) (by omega)
  refine ⟨length_addN _ _ _, by rw [hm]; exact c1, by rw [hm]; exact c2, fun v _ ↦ ?_⟩
  rw [hm, c3 v]
  have e1 : Even (Gx'.degOf (fun e ↦ cl.getD e.val 0) v) := by
    by_cases hv : v ∈ W'
    · exact h4 v hv
    · change Even (Gx'.degOf (Gx'.mult cl) v)
      rw [degOf_eq_zero_of_insideOn h2 hv]
      exact ⟨0, rfl⟩
  have e2 := hT.zl_even v
  have e3 : Even (if v = x ∨ v = z then 2 else 0) := by
    split_ifs
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  exact (e1.add e2).add e3

/-- **A valid ring candidate translated back is valid** on the piece (Lemma 8.8(iii)). -/
theorem valid_trRes {r : Res} (hv : r.Valid Gx' W') (hp : r.net.inc.Perm (inc.map (incX x z))) :
    (trRes Gx.edges.length z exz inc zl r).Valid Gx W := by
  obtain ⟨ty, N, cl, side, compat⟩ := r
  obtain ⟨hwf, hS, -, hc, hty⟩ := hv
  refine ⟨wf_trNet hwf z inc zl exz, hT.sound_trNet hwf hS hp,
    incOK_perm (map_unp_perm hT.incOK.1 hp) hT.incOK, hc, ?_⟩
  cases ty with
  | A =>
    obtain ⟨b1, -, b3, b4, b5⟩ := hty
    exact ⟨b1, hT.closed_tr b3 b4 b5⟩
  | S =>
    change (trNet N z inc zl exz).IsSplit side
    obtain ⟨a, b, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hty
    exact ⟨a, b, s1, s2, s3, s4, s5, by simpa [trNet] using s6, s7, s8, s9⟩
  | P =>
    change (trNet N z inc zl exz).IsPair Gx compat
    obtain ⟨a, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hty
    have hlen : (trNet N z inc zl exz).inc.length = N.inc.length := by simp
    refine ⟨a, p1, p2, p3, p4, hlen ▸ p5, fun q hq ↦ ?_, hlen ▸ p7, fun q hq σ hσ ↦ ?_⟩
    · obtain ⟨q1, q2, q3⟩ := p6 q hq
      refine ⟨hlen ▸ q1, hlen ▸ q2, fun he ↦ q3 ?_⟩
      simp only [inc_trNet, List.map_map] at he
      rw [List.getD_eq_getElem _ _ (by simpa using q1),
        List.getD_eq_getElem _ _ (by simpa using q2)] at he ⊢
      simp only [List.getElem_map, Function.comp_apply] at he ⊢
      rw [port_eq_swp hT.incOK.1 hp (List.getElem_mem _),
        port_eq_swp hT.incOK.1 hp (List.getElem_mem _), he]
    · have h8 := p8 q hq σ (fun j hj ↦ hσ j (hlen ▸ hj))
      have := hT.size_trNet_le (N := N) σ
      change (Gx.size ((trNet N z inc zl exz).realizeOn Gx σ) : ℚ) ≤ N.c0 + zl.sum + 2 - 1
      linarith

end TrOK

/-! ### The split result -/

theorem length_filter_zip_map {α β γ : Type*} (l : List α) (f : α → β) (g : α → γ)
    (P : β × γ → Bool) :
    (((l.map f).zip (l.map g)).filter P).length = (l.filter fun a ↦ P (f a, g a)).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.filter_cons]
    split_ifs <;> simp [ih]

theorem realize_spNet (x z exz s : ℕ) (inc : List Inc) (cl : List ℕ) (σ : ℕ → Bool) (i : ℕ) :
    (spNet x z exz s inc cl).realize σ i =
      (cl.getD i 0 : ℤ) + ((if i = exz then (if σ s then 1 else 2) else 0 : ℕ) : ℤ) := by
  change evalRules ([Rule.const (fixDelta cl)] ++ [Rule.when s true [(exz, 1)]] ++
    [Rule.when s false [(exz, 2)]]) σ i = _
  rw [evalRules_append, evalRules_append, evalRules_const, evalRules_when, evalRules_when,
    deltaAt_fixDelta, deltaAt_single, deltaAt_single]
  cases hs : σ s <;> by_cases hi : i = exz <;> simp [hi]

/-- The parities of an even selection of the split network: at each side, the auxiliary bit and
the selected incidences of that side. -/
theorem evenSel_spNet {x z exz s : ℕ} {inc : List Inc} {cl : List ℕ} (hxz : x ≠ z)
    (hport : ∀ j ∈ inc, j.port = x ∨ j.port = z) {σ : ℕ → Bool}
    (h : (spNet x z exz s inc cl).EvenSel σ) :
    ((if σ s then 1 else 0) + cntP inc σ x) % 2 = 0 ∧
      ((if σ s then 1 else 0) + cntP inc σ z) % 2 = 0 := by
  have hab : Nat.pair x 0 ≠ Nat.pair z 0 := fun h ↦ hxz (Nat.pair_eq_pair.1 h).1
  have ha := Nat.even_iff.1 (h (Nat.pair x 0) (by simp [spNet]))
  have hb := Nat.even_iff.1 (h (Nat.pair z 0) (by simp [spNet]))
  simp only [spNet] at ha hb
  rw [length_filter_zip_map] at ha hb
  have hca : (inc.filter fun j ↦ (if j.port = z then Nat.pair z 0 else Nat.pair x 0) ==
      Nat.pair x 0 && σ (extName j.edge)).length = cntP inc σ x := by
    unfold cntP
    congr 1
    refine List.filter_congr fun j hj ↦ ?_
    rcases hport j hj with h | h
    · simp [h, hxz]
    · simp [h, Ne.symm hab, Ne.symm hxz]
  have hcb : (inc.filter fun j ↦ (if j.port = z then Nat.pair z 0 else Nat.pair x 0) ==
      Nat.pair z 0 && σ (extName j.edge)).length = cntP inc σ z := by
    unfold cntP
    congr 1
    refine List.filter_congr fun j hj ↦ ?_
    rcases hport j hj with h | h
    · simp [h, hxz, hab]
    · simp [h]
  rw [hca] at ha
  rw [hcb] at hb
  cases hs : σ s <;> simp [hs] at ha hb <;> simp <;> omega

theorem wf_spNet {x z : ℕ} (hxz : x ≠ z) (exz t : ℕ) {inc : List Inc}
    (hnd : (inc.map Inc.edge).Nodup) (cl : List ℕ) : (spNet x z exz (freshName t 0) inc cl).WF := by
  have hab : Nat.pair x 0 ≠ Nat.pair z 0 := fun h ↦ hxz (Nat.pair_eq_pair.1 h).1
  refine ⟨⟨by simp [spNet, hab], fun p hp ↦ ?_⟩, rfl, rfl, by simp [spNet], by simp [spNet], ?_,
    rfl, ?_⟩
  · simp only [spNet, List.mem_singleton] at hp
    subst hp
    simp [spNet, hab]
  · intro a ha
    simp only [spNet, List.mem_map] at ha
    obtain ⟨j, -, rfl⟩ := ha
    split_ifs <;> simp [spNet]
  · refine List.nodup_cons.2 ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨j, -, hj⟩ := List.mem_map.1 h
      exact freshName_ne_extName t 0 j.edge hj.symm
    · change (inc.map fun j ↦ extName j.edge).Nodup
      have : (inc.map fun j ↦ extName j.edge) = (inc.map Inc.edge).map extName := by
        rw [List.map_map]
        rfl
      rw [this]
      exact List.Nodup.map (fun a b h ↦ extName_inj h) hnd

namespace TrOK

variable {Gx Gx' : MGraph} {W W' : List ℕ} {x z exz : ℕ} {inc : List Inc} {zl : List ℕ}
  (hT : TrOK Gx Gx' W W' x z exz inc zl)
include hT

/-- **The split network is sound** on the piece. -/
theorem sound_spNet {clR : List ℕ} (h1 : clR.length = Gx'.edges.length)
    (h2 : Gx'.InsideOn (Gx'.mult clR) W') (h3 : Gx'.ConnOn (Gx'.mult clR) W')
    (h4 : ∀ v ∈ W', Even (Gx'.degOf (Gx'.mult clR) v))
    (hport : ∀ j ∈ inc, j.port = x ∨ j.port = z) (s : ℕ) :
    (spNet x z exz s inc (addN Gx.edges.length clR zl)).Sound Gx W := by
  intro σ hσ
  obtain ⟨e1, e2⟩ := evenSel_spNet hT.x_ne_z hport hσ
  set k : ℕ := if σ s then 1 else 2 with hk
  have hk0 : 0 < k := by
    rw [hk]
    split_ifs <;> omega
  have hreal : ∀ i, (spNet x z exz s inc (addN Gx.edges.length clR zl)).realize σ i =
      ((addN Gx.edges.length clR zl).getD i 0 : ℤ) + ((if i = exz then k else 0 : ℕ) : ℤ) :=
    fun i ↦ realize_spNet x z exz s inc _ σ i
  have hon : (spNet x z exz s inc (addN Gx.edges.length clR zl)).realizeOn Gx σ = fun e ↦
      clR.getD e.val 0 + zl.getD e.val 0 + if e.val = exz then k else 0 := by
    funext e
    simp only [Net.realizeOn]
    rw [hreal, getD_addN e.isLt]
    split_ifs <;> omega
  obtain ⟨c1, c2, c3, c4⟩ := hT.core (m := fun i ↦ clR.getD i 0) h2 h3 hk0
  have hdR : ∀ v, Even (Gx'.degOf (fun e ↦ clR.getD e.val 0) v) := fun v ↦ by
    by_cases hv : v ∈ W'
    · exact h4 v hv
    · change Even (Gx'.degOf (Gx'.mult clR) v)
      rw [degOf_eq_zero_of_insideOn h2 hv]
      exact ⟨0, rfl⟩
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, by rw [hon]; exact c1, by rw [hon]; exact c2,
    fun v hv ↦ ?_, ?_⟩
  · rw [hreal]
    positivity
  · rw [hreal, List.getD_eq_default _ _ (by simpa using hi)]
    have : i ≠ exz := by have := hT.exz_lt; omega
    simp [this]
  · rw [hon, c3 v, oddAt_iff_cnt rfl]
    have hd := Nat.even_iff.1 (hdR v)
    have hzl := Nat.even_iff.1 (hT.zl_even v)
    change _ ↔ cntP inc σ v % 2 = 1
    set b : ℕ := if σ s then 1 else 0 with hb
    have hkb : k = 2 - b ∧ b ≤ 1 := by
      rw [hk, hb]
      split_ifs <;> omega
    by_cases hvx : v = x
    · simp only [hvx, true_or, ↓reduceIte]
      rw [hvx] at hd hzl
      omega
    by_cases hvz : v = z
    · simp only [hvz, or_true, ↓reduceIte]
      rw [hvz] at hd hzl
      omega
    simp only [hvx, hvz, or_self, ↓reduceIte, Nat.add_zero]
    rw [cntP_eq_zero fun j hj hjv ↦ (hport j hj).elim (fun h ↦ hvx (hjv.symm.trans h))
      fun h ↦ hvz (hjv.symm.trans h)]
    omega
  · rw [hon, c4]
    have hR : Gx'.size (fun e ↦ clR.getD e.val 0) = clR.sum := Exact.size_mult_eq_sum h1
    have hsum := sum_addN (n := Gx.edges.length) (h1.trans hT.len) hT.zl_len
    have hc : (spNet x z exz s inc (addN Gx.edges.length clR zl)).cost σ =
        ((addN Gx.edges.length clR zl).sum : ℚ) + 2 - if σ s then 1 else 0 := by
      have h0 : (((inc.map fun j ↦ extName j.edge).zip (inc.map fun _ ↦ (0 : ℚ))).map
          fun p ↦ if σ p.1 then p.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun q hq ↦ ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
        have := (List.of_mem_zip hp).2
        obtain ⟨j, -, hj⟩ := List.mem_map.1 this
        rw [← hj]
        simp
      simp only [Net.cost, spNet, h0]
      cases hs : σ s
      · simp [hs]
      · simp [hs]
        ring
    rw [hc, hR, hsum, hk]
    cases σ s
    · simp
    · simp
      linarith

/-- **The split result is valid** of type (S) when all ports are `x` and `z` and both occur. -/
theorem valid_spRes {r : Res} (hv : r.Valid Gx' W') (hA : r.ty = .A) (hsp : spB x z inc = true)
    (t : ℕ) : (spRes Gx.edges.length z x exz t inc zl r).Valid Gx W := by
  have hsp' := hsp
  simp only [spB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at hsp'
  obtain ⟨⟨hall, ⟨jx, hjx, hpx⟩⟩, ⟨jz, hjz, hpz⟩⟩ := hsp'
  obtain ⟨-, -, -, -, hty⟩ := hv
  rw [hA] at hty
  obtain ⟨-, h1, h2, h3, h4⟩ := hty
  have hxz := hT.x_ne_z
  refine ⟨wf_spNet hxz exz t hT.incOK.1 _, hT.sound_spNet h1 h2 h3 h4 hall _, hT.incOK, ?_, ?_⟩
  · change ∀ c ∈ (spNet x z exz (freshName t 0) inc (addN Gx.edges.length r.closed zl)).cExt,
      0 ≤ c
    simp [spNet]
  · change (spNet x z exz (freshName t 0) inc (addN Gx.edges.length r.closed zl)).IsSplit
      (inc.map fun j ↦ decide (j.port = z))
    have hab : Nat.pair x 0 ≠ Nat.pair z 0 := fun h ↦ hxz (Nat.pair_eq_pair.1 h).1
    refine ⟨Nat.pair x 0, Nat.pair z 0, hab, rfl, rfl, rfl, by simp [spNet], by simp [spNet],
      by simp [spNet], ?_, ?_⟩
    · exact List.mem_map.2 ⟨jz, hjz, by simp [hpz]⟩
    · exact List.mem_map.2 ⟨jx, hjx, by simp [hpx, hxz]⟩

end TrOK

theorem thirdQ_two : ThirdQ (2 : ℚ) := thirdQ_of_eq 2 (by norm_num)

theorem thirds_trNet {N : Net} (h : N.Thirds) (z : ℕ) (inc : List Inc) (zl : List ℕ)
    (exz : ℕ) : (trNet N z inc zl exz).Thirds :=
  ⟨thirdQ_add (thirdQ_add h.1 (thirdQ_natCast _)) thirdQ_two, h.2⟩

theorem thirds_spNet (x z exz s : ℕ) (inc : List Inc) (cl : List ℕ) :
    (spNet x z exz s inc cl).Thirds := by
  refine ⟨thirdQ_add (thirdQ_natCast _) thirdQ_two, fun q hq ↦ ?_⟩
  simp only [spNet, List.mem_map] at hq
  obtain ⟨-, -, rfl⟩ := hq
  exact thirdQ_of_eq 0 (by norm_num)

theorem owned_spNet {W : List ℕ} {x z : ℕ} (hx : x ∈ W) (hz : z ∈ W) (exz s : ℕ) (inc : List Inc)
    (cl : List ℕ) : (spNet x z exz s inc cl).Owned W := by
  intro v hv
  simp only [spNet, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> simpa

end GraphicTSP.Mass.PendC
