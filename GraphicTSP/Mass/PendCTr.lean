module

public import GraphicTSP.Mass.PendCRing

/-!
# The doubled pendant edge, case (c): translating the ring candidates back to the unit

The setting `TrOK`: the host `Gx` with the piece `W`, the auxiliary host `Gx'` with the ring piece
`W' ⊆ W` (agreeing with `Gx` on the edges inside `W'`), the doubled edge `exz` from `x ∈ W'` to
`z ∈ W \ W'`, the outer incidences `inc` (ports in `W'` or at `z`) and the outside multiset `zl`
(inside `W`, even, attaching `W \ W'` to `W'` or `z`).

* `TrOK.core`: a multiset inside and connected on `W'` in `Gx'`, plus `zl`, plus `exz` `k > 0`
  times, is inside and connected on `W` in `Gx`; its degrees add up.
* `sound_trNet`: **a sound ring network translated back is sound** on `W`.
* `valid_trRes`: **a valid ring candidate translated back is valid** on `W`, of all three types.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets

/-! ### Counting incidence bits -/

/-- The number of incidences of `l` at `v` whose bit is selected by `σ`. -/
def cntP (l : List Inc) (σ : ℕ → Bool) (v : ℕ) : ℕ :=
  (l.filter fun j ↦ decide (j.port = v) && σ (extName j.edge)).length

theorem cntP_cons (j : Inc) (l : List Inc) (σ : ℕ → Bool) (v : ℕ) :
    cntP (j :: l) σ v = cntP l σ v + if j.port = v ∧ σ (extName j.edge) = true then 1 else 0 := by
  unfold cntP
  rcases Decidable.em (j.port = v) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (σ (extName j.edge)) with h2 | h2 <;>
    simp [h1, h2]

@[simp] theorem cntP_nil (σ : ℕ → Bool) (v : ℕ) : cntP [] σ v = 0 := rfl

theorem cntP_perm {l₁ l₂ : List Inc} (h : l₁.Perm l₂) (σ : ℕ → Bool) (v : ℕ) :
    cntP l₁ σ v = cntP l₂ σ v :=
  (h.filter _).length_eq

theorem oddAt_iff_cnt {N : Net} (hext : N.ext = N.inc.map fun j ↦ extName j.edge)
    (σ : ℕ → Bool) (v : ℕ) : N.OddAt σ v ↔ cntP N.inc σ v % 2 = 1 := by
  unfold Net.OddAt
  rw [hext]
  suffices h : ∀ l : List Inc, ((l.zip (l.map fun j ↦ extName j.edge)).filter
      fun p ↦ p.1.port == v && σ p.2).length = cntP l σ v by rw [h]
  intro l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [cntP_cons, ← ih]
    simp only [List.map_cons, List.zip_cons_cons]
    rcases Decidable.em (j.port = v) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (σ (extName j.edge)) with h2 | h2 <;>
      simp [h1, h2]

theorem cntP_eq_zero {l : List Inc} {σ : ℕ → Bool} {v : ℕ} (h : ∀ j ∈ l, j.port ≠ v) :
    cntP l σ v = 0 := by
  unfold cntP
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  simp [h j hj]

theorem cntP_incX_of_ne {x z v : ℕ} (hx : v ≠ x) (hz : v ≠ z) (l : List Inc) (σ : ℕ → Bool) :
    cntP (l.map (incX x z)) σ v = cntP l σ v := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, cntP_cons, cntP_cons, ih, edge_incX, port_incX]
    unfold swp
    split_ifs <;> first | rfl | (exfalso; omega)

theorem cntP_incX_x {x z : ℕ} (hxz : x ≠ z) (l : List Inc) (σ : ℕ → Bool) :
    cntP (l.map (incX x z)) σ x = cntP l σ x + cntP l σ z := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, cntP_cons, cntP_cons, cntP_cons, ih, edge_incX, port_incX]
    unfold swp
    by_cases hz : j.port = z
    · by_cases hs : σ (extName j.edge) = true <;> simp [hz, hs, Ne.symm hxz]
      omega
    · simp only [hz, ↓reduceIte, false_and, Nat.add_zero]
      omega

theorem length_filter_zEdges (z : ℕ) (inc : List Inc) (σ : ℕ → Bool) :
    (((zEdges z inc).map extName).filter σ).length = cntP inc σ z := by
  induction inc with
  | nil => rfl
  | cons j l ih =>
    rw [cntP_cons, ← ih]
    unfold zEdges
    rcases Decidable.em (j.port = z) with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (σ (extName j.edge)) with h2 | h2 <;>
      simp [h1, h2]

theorem xor_zEdges (z : ℕ) (inc : List Inc) (σ : ℕ → Bool) :
    xorList σ ((zEdges z inc).map extName) = decide (cntP inc σ z % 2 = 1) := by
  rw [xorList_eq_decide, length_filter_zEdges]

/-! ### Incidences moved and returned -/

theorem mem_zEdges {z : ℕ} {inc : List Inc} {e : ℕ} :
    e ∈ zEdges z inc ↔ ∃ j ∈ inc, j.port = z ∧ j.edge = e := by
  simp [zEdges, and_assoc]

@[simp] theorem edge_unp (z : ℕ) (zE : List ℕ) (j : Inc) : (unp z zE j).edge = j.edge := by
  unfold unp; split_ifs <;> rfl

@[simp] theorem far_unp (z : ℕ) (zE : List ℕ) (j : Inc) : (unp z zE j).far = j.far := by
  unfold unp; split_ifs <;> rfl

theorem unp_incX {x z : ℕ} {inc : List Inc} (hnd : (inc.map Inc.edge).Nodup) {j : Inc}
    (hj : j ∈ inc) : unp z (zEdges z inc) (incX x z j) = j := by
  unfold incX unp
  split_ifs with hp he he
  · cases j
    simp_all
  · exact absurd (mem_zEdges.2 ⟨j, hj, hp, rfl⟩) he
  · obtain ⟨j', hj', hp', he'⟩ := mem_zEdges.1 he
    have := List.inj_on_of_nodup_map hnd hj' hj he'
    exact absurd (this ▸ hp') hp
  · rfl

theorem map_unp_perm {x z : ℕ} {inc l : List Inc} (hnd : (inc.map Inc.edge).Nodup)
    (hp : l.Perm (inc.map (incX x z))) : (l.map (unp z (zEdges z inc))).Perm inc := by
  have : inc.map (unp z (zEdges z inc) ∘ incX x z) = inc := by
    conv_rhs => rw [← List.map_id inc]
    exact List.map_congr_left fun j hj ↦ unp_incX hnd hj
  refine (hp.map _).trans ?_
  rw [List.map_map, this]

theorem incOK_perm {Gx : MGraph} {W : List ℕ} {l l' : List Inc} (hp : l.Perm l')
    (h : IncOK Gx W l') : IncOK Gx W l :=
  ⟨(hp.map Inc.edge).nodup_iff.2 h.1, fun j hj ↦ h.2 j (hp.subset hj)⟩

/-! ### The realizations -/

theorem deltaAt_single (e : ℕ) (d : ℤ) (i : ℕ) : deltaAt [(e, d)] i = if i = e then d else 0 := by
  unfold deltaAt
  by_cases h : i = e
  · subst h
    simp
  · have : (e == i) = false := by simp [Ne.symm h]
    simp [this, h]

theorem realize_trNet (N : Net) (z : ℕ) (inc : List Inc) (zl : List ℕ) (exz : ℕ)
    (σ : ℕ → Bool) (i : ℕ) :
    (trNet N z inc zl exz).realize σ i = N.realize σ i + (zl.getD i 0 : ℤ) +
      ((if i = exz then (if xorList σ ((zEdges z inc).map extName) then 1 else 2) else 0 : ℕ) :
        ℤ) := by
  simp only [Net.realize, trNet, evalRules_append, xRules, evalRules_cons, evalRules_nil,
    Rule.fires, Rule.const, List.all_cons, List.all_nil, Clause.holds_xorOf, deltaAt_fixDelta,
    deltaAt_single]
  by_cases hx : xorList σ ((zEdges z inc).map extName) = true <;>
    by_cases hi : i = exz <;> simp [hx, hi] <;> ring

/-! ### Multisets on the host edges -/

theorem getD_addN {n i : ℕ} (hi : i < n) (a b : List ℕ) :
    (addN n a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  simp [addN, List.getD_eq_getElem?_getD, hi]

theorem getD_twoAt {n i : ℕ} (hi : i < n) (e : ℕ) :
    (twoAt n e).getD i 0 = if i = e then 2 else 0 := by
  simp [twoAt, List.getD_eq_getElem?_getD, hi]

@[simp] theorem length_addN (n : ℕ) (a b : List ℕ) : (addN n a b).length = n := by
  simp [addN]

@[simp] theorem length_twoAt (n e : ℕ) : (twoAt n e).length = n := by
  simp [twoAt]

theorem map_range_getD {n : ℕ} {l : List ℕ} (hl : l.length = n) :
    ((List.range n).map fun i ↦ l.getD i 0) = l := by
  subst hl
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [List.getElem?_eq_getElem h₂]

theorem sum_addN {n : ℕ} {a b : List ℕ} (ha : a.length = n) (hb : b.length = n) :
    (addN n a b).sum = a.sum + b.sum := by
  unfold addN
  rw [List.sum_map_add, map_range_getD ha, map_range_getD hb]

theorem sum_map_range_ite (n e c : ℕ) :
    ((List.range n).map fun i ↦ if i = e then c else 0).sum = if e < n then c else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    split_ifs <;> omega

theorem sum_twoAt {n e : ℕ} (he : e < n) : (twoAt n e).sum = 2 := by
  unfold twoAt
  simp [sum_map_range_ite, he]

theorem mult_addN {Gx : MGraph} (a b : List ℕ) :
    Gx.mult (addN Gx.edges.length a b) = fun e ↦ a.getD e.val 0 + b.getD e.val 0 := by
  funext e
  exact getD_addN e.isLt a b

/-! ### The setting of the translation -/

/-- **The setting of the translation**: the host `Gx` with the piece `W`; the auxiliary host
`Gx'` with the ring piece `W' ⊆ W`, agreeing with `Gx` on the edges inside `W'`; the doubled edge
`exz` from `x ∈ W'` to `z ∈ W \ W'`; the outer incidences `inc` of `W`, with ports in `W'` or at
`z`; the outside multiset `zl`, inside `W`, even, attaching every vertex of `W` outside `W'` to
`W'` or `z`. -/
structure TrOK (Gx Gx' : MGraph) (W W' : List ℕ) (x z exz : ℕ) (inc : List Inc) (zl : List ℕ) :
    Prop where
  len : Gx'.edges.length = Gx.edges.length
  agree : ∀ i < Gx.edges.length, (Gx'.edges.getD i (0, 0)).1 ∈ W' →
    (Gx'.edges.getD i (0, 0)).2 ∈ W' → Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0)
  sub : ∀ v ∈ W', v ∈ W
  x_mem : x ∈ W'
  z_mem : z ∈ W
  z_not : z ∉ W'
  exz_lt : exz < Gx.edges.length
  exz_ends : Gx.edges.getD exz (0, 0) = (x, z) ∨ Gx.edges.getD exz (0, 0) = (z, x)
  zl_len : zl.length = Gx.edges.length
  zl_in : Gx.InsideOn (Gx.mult zl) W
  zl_even : ∀ v, Even (Gx.degOf (Gx.mult zl) v)
  att : ∀ v ∈ W, v ∈ W' ∨ ∃ u, (u ∈ W' ∨ u = z) ∧ Gx.Linked (fun e ↦ 0 < Gx.mult zl e) v u
  incOK : IncOK Gx W inc
  port : ∀ j ∈ inc, j.port ∈ W' ∨ j.port = z

namespace TrOK

variable {Gx Gx' : MGraph} {W W' : List ℕ} {x z exz : ℕ} {inc : List Inc} {zl : List ℕ}
  (hT : TrOK Gx Gx' W W' x z exz inc zl)
include hT

theorem x_ne_z : x ≠ z := fun h ↦ hT.z_not (h ▸ hT.x_mem)

/-- A multiset inside `W'` in `Gx'` lives on edges where the hosts agree. -/
theorem agree_of_inside {m : ℕ → ℕ} (hin : Gx'.InsideOn (fun e ↦ m e.val) W') :
    ∀ i < Gx.edges.length, 0 < m i → Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0) := by
  intro i hi hm
  have := hin ⟨i, hT.len ▸ hi⟩ hm
  rw [ends_eq_getD] at this
  exact hT.agree i hi this.1 this.2

/-- The degrees of the doubled edge taken `k` times. -/
theorem degOf_exz (k v : ℕ) :
    Gx.degOf (fun e ↦ if e.val = exz then k else 0) v = if v = x ∨ v = z then k else 0 := by
  rw [degOf_eq_range (m := fun i ↦ if i = exz then k else 0)]
  rw [Finset.sum_eq_single exz (fun b _ hb ↦ by simp [hb])
    (fun h ↦ absurd (Finset.mem_range.2 hT.exz_lt) h)]
  rcases hT.exz_ends with he | he <;> rw [he] <;> split_ifs <;> omega

/-- The size of the doubled edge taken `k` times. -/
theorem size_exz (k : ℕ) : Gx.size (fun e ↦ if e.val = exz then k else 0) = k := by
  rw [size_eq_range (m := fun i ↦ if i = exz then k else 0)]
  rw [Finset.sum_ite_eq' (Finset.range Gx.edges.length) exz (fun _ ↦ k)]
  simp [hT.exz_lt]

/-- **The core of the translation**: a multiset `m` inside and connected on `W'` in `Gx'`, plus
the outside multiset, plus the doubled edge `k > 0` times, is inside and connected on `W` in
`Gx`; degrees and sizes add up. -/
theorem core {m : ℕ → ℕ} (hin : Gx'.InsideOn (fun e ↦ m e.val) W')
    (hcon : Gx'.ConnOn (fun e ↦ m e.val) W') {k : ℕ} (hk : 0 < k) :
    Gx.InsideOn (fun e ↦ m e.val + zl.getD e.val 0 + if e.val = exz then k else 0) W ∧
    Gx.ConnOn (fun e ↦ m e.val + zl.getD e.val 0 + if e.val = exz then k else 0) W ∧
    (∀ v, Gx.degOf (fun e ↦ m e.val + zl.getD e.val 0 + if e.val = exz then k else 0) v =
      Gx'.degOf (fun e ↦ m e.val) v + Gx.degOf (Gx.mult zl) v +
        if v = x ∨ v = z then k else 0) ∧
    Gx.size (fun e ↦ m e.val + zl.getD e.val 0 + if e.val = exz then k else 0) =
      Gx'.size (fun e ↦ m e.val) + zl.sum + k := by
  obtain ⟨t1, t2, t3, t4⟩ := transfer hT.len (hT.agree_of_inside hin) W'
  have hin' := t1.1 hin
  have hcon' := t2.1 hcon
  set M : Gx.Edge → ℕ := fun e ↦ m e.val + zl.getD e.val 0 + if e.val = exz then k else 0
    with hM
  have hsplit : M = (fun e ↦ m e.val) + Gx.mult zl + (fun e ↦ if e.val = exz then k else 0) :=
    rfl
  refine ⟨fun e he ↦ ?_, ?_, fun v ↦ ?_, ?_⟩
  · simp only [hM] at he
    by_cases h1 : 0 < m e.val
    · have := hin' e h1
      exact ⟨hT.sub _ this.1, hT.sub _ this.2⟩
    by_cases h2 : 0 < zl.getD e.val 0
    · exact hT.zl_in e h2
    have h3 : e.val = exz := by
      by_contra h
      simp only [h, ↓reduceIte] at he
      omega
    rw [ends_eq_getD, h3]
    have hx := hT.sub _ hT.x_mem
    rcases hT.exz_ends with h | h <;> rw [h]
    · exact ⟨hx, hT.z_mem⟩
    · exact ⟨hT.z_mem, hx⟩
  · have hS1 : ∀ e : Gx.Edge, 0 < m e.val → 0 < M e := fun e h ↦ by
      simp only [hM]
      omega
    have hS2 : ∀ e : Gx.Edge, 0 < Gx.mult zl e → 0 < M e := fun e h ↦ by
      change 0 < zl.getD e.val 0 at h
      simp only [hM]
      omega
    have hxz : Gx.Linked (fun e ↦ 0 < M e) x z := by
      have hpos : 0 < M ⟨exz, hT.exz_lt⟩ := by
        simp only [hM, ↓reduceIte]
        omega
      have := linked_ends (G := Gx) (S := fun e ↦ 0 < M e) hpos
      rw [ends_eq_getD] at this
      rcases hT.exz_ends with h | h <;> rw [h] at this
      · exact this
      · exact this.symm
    refine connOn_of_forall_linked (x := x) fun v hv ↦ ?_
    rcases hT.att v hv with hv' | ⟨u, hu, hl⟩
    · exact (hcon' x hT.x_mem v hv').mono hS1
    · have hl' := (hl.mono hS2).symm
      rcases hu with hu | rfl
      · exact ((hcon' x hT.x_mem u hu).mono hS1).trans hl'
      · exact hxz.trans hl'
  · rw [hsplit, degOf_add, degOf_add, hT.degOf_exz, ← t3 v]
  · rw [hsplit, size_add, size_add, hT.size_exz, ← t4, Exact.size_mult_eq_sum hT.zl_len]

end TrOK

/-! ### Soundness of the translated networks -/

theorem ext_trNet {N : Net} (hwf : N.WF) (z : ℕ) (inc : List Inc) (zl : List ℕ) (exz : ℕ) :
    (trNet N z inc zl exz).ext = (trNet N z inc zl exz).inc.map fun j ↦ extName j.edge := by
  change N.ext = (N.inc.map (unp z (zEdges z inc))).map fun j ↦ extName j.edge
  rw [hwf.ext_eq, List.map_map]
  exact List.map_congr_left fun j _ ↦ by simp

@[simp] theorem inc_trNet (N : Net) (z : ℕ) (inc : List Inc) (zl : List ℕ) (exz : ℕ) :
    (trNet N z inc zl exz).inc = N.inc.map (unp z (zEdges z inc)) := rfl

namespace TrOK

variable {Gx Gx' : MGraph} {W W' : List ℕ} {x z exz : ℕ} {inc : List Inc} {zl : List ℕ}
  (hT : TrOK Gx Gx' W W' x z exz inc zl)
include hT

/-- The parity of the translated realization at `v ∈ W`, for an incidence count `cnt` of the
ring network (at its ports, `z` moved to `x`). -/
theorem parity_tr {σ : ℕ → Bool} {cnt : ℕ → ℕ} {dN : ℕ → ℕ} {k : ℕ}
    (hk : k = if cntP inc σ z % 2 = 1 then 1 else 2)
    (hcnt : ∀ v, cnt v = cntP (inc.map (incX x z)) σ v)
    (hdN : ∀ v ∈ W', dN v % 2 = 1 ↔ cnt v % 2 = 1) (hdN0 : ∀ v, v ∉ W' → dN v = 0)
    {v : ℕ} (_ : v ∈ W) :
    (dN v + Gx.degOf (Gx.mult zl) v + if v = x ∨ v = z then k else 0) % 2 = 1 ↔
      cntP inc σ v % 2 = 1 := by
  have hzl := Nat.even_iff.1 (hT.zl_even v)
  have hxz := hT.x_ne_z
  have hkz : k % 2 = 1 ↔ cntP inc σ z % 2 = 1 := by
    rw [hk]
    split_ifs with h <;> simp [h]
  by_cases hvx : v = x
  · subst hvx
    have h1 := hdN v hT.x_mem
    rw [hcnt, cntP_incX_x hxz] at h1
    simp only [true_or, ↓reduceIte]
    omega
  by_cases hvz : v = z
  · subst hvz
    rw [hdN0 v hT.z_not]
    simp only [or_true, ↓reduceIte]
    omega
  simp only [hvx, hvz, or_self, ↓reduceIte, Nat.add_zero]
  by_cases hv' : v ∈ W'
  · have h1 := hdN v hv'
    rw [hcnt, cntP_incX_of_ne hvx hvz] at h1
    omega
  · rw [hdN0 v hv', cntP_eq_zero fun j hj hjv ↦ ?_]
    · omega
    · rcases hT.port j hj with h | h
      · exact hv' (hjv ▸ h)
      · exact hvz (hjv ▸ h)

/-- **A sound ring network translated back is sound** on the piece. -/
theorem sound_trNet {N : Net} (hwf : N.WF) (hS : N.Sound Gx' W')
    (hp : N.inc.Perm (inc.map (incX x z))) : (trNet N z inc zl exz).Sound Gx W := by
  intro σ hσ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS σ hσ
  set k : ℕ := if xorList σ ((zEdges z inc).map extName) then 1 else 2 with hk
  have hk0 : 0 < k := by
    rw [hk]
    split_ifs <;> omega
  have hk2 : k ≤ 2 := by
    rw [hk]
    split_ifs <;> omega
  have hreal : ∀ i, (trNet N z inc zl exz).realize σ i =
      N.realize σ i + (zl.getD i 0 : ℤ) + ((if i = exz then k else 0 : ℕ) : ℤ) :=
    fun i ↦ realize_trNet N z inc zl exz σ i
  have hon : (trNet N z inc zl exz).realizeOn Gx σ = fun e ↦
      (N.realize σ e.val).toNat + zl.getD e.val 0 + if e.val = exz then k else 0 := by
    funext e
    simp only [Net.realizeOn]
    rw [hreal]
    have := h1 e.val
    split_ifs <;> omega
  obtain ⟨c1, c2, c3, c4⟩ := hT.core (m := fun i ↦ (N.realize σ i).toNat) h3 h4 hk0
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [hreal]
    have := h1 i
    positivity
  · rw [hreal, h2 i (by rw [hT.len]; exact hi),
      List.getD_eq_default _ _ (by rw [hT.zl_len]; exact hi)]
    have : i ≠ exz := by have := hT.exz_lt; omega
    simp [this]
  · rw [hon]
    exact c1
  · rw [hon]
    exact c2
  · rw [hon, c3 v, oddAt_iff_cnt (ext_trNet hwf z inc zl exz), inc_trNet,
      cntP_perm (map_unp_perm hT.incOK.1 hp)]
    refine hT.parity_tr (cnt := fun v ↦ cntP N.inc σ v) ?_ (fun v ↦ cntP_perm hp σ v)
      (fun v hv ↦ (h5 v hv).trans (oddAt_iff_cnt hwf.ext_eq σ v))
      (fun v hv ↦ degOf_eq_zero_of_insideOn h3 hv) hv
    rw [hk, xor_zEdges]
    by_cases h : cntP inc σ z % 2 = 1 <;> simp [h]
  · rw [hon, c4]
    have hc : (trNet N z inc zl exz).cost σ = N.cost σ + (zl.sum : ℚ) + 2 := by
      simp only [Net.cost, trNet]
      ring
    rw [hc]
    push_cast
    have : (k : ℚ) ≤ 2 := by exact_mod_cast hk2
    have h6' : (Gx'.size (fun e ↦ (N.realize σ e.val).toNat) : ℚ) ≤ N.cost σ := h6
    linarith

/-- The size of a translated realization under any selection. -/
theorem size_trNet_le {N : Net} (σ : ℕ → Bool) :
    (Gx.size ((trNet N z inc zl exz).realizeOn Gx σ) : ℚ) ≤
      Gx'.size (N.realizeOn Gx' σ) + zl.sum + 2 := by
  have key : Gx.size ((trNet N z inc zl exz).realizeOn Gx σ) ≤
      Gx.size (fun e ↦ (N.realize σ e.val).toNat + zl.getD e.val 0 +
        if e.val = exz then 2 else 0) := by
    unfold MGraph.size
    refine Finset.sum_le_sum fun e _ ↦ ?_
    simp only [Net.realizeOn]
    rw [realize_trNet]
    split_ifs <;> omega
  have hsplit : (fun e : Gx.Edge ↦ (N.realize σ e.val).toNat + zl.getD e.val 0 +
      if e.val = exz then 2 else 0) = (fun e ↦ (N.realize σ e.val).toNat) + Gx.mult zl +
        (fun e ↦ if e.val = exz then 2 else 0) := rfl
  rw [hsplit, size_add, size_add, hT.size_exz, Exact.size_mult_eq_sum hT.zl_len] at key
  have ht : Gx.size (fun e ↦ (N.realize σ e.val).toNat) = Gx'.size (N.realizeOn Gx' σ) := by
    change _ = Gx'.size (fun e ↦ (N.realize σ e.val).toNat)
    rw [size_eq_range (m := fun i ↦ (N.realize σ i).toNat),
      size_eq_range (m := fun i ↦ (N.realize σ i).toNat), hT.len]
  rw [ht] at key
  exact_mod_cast key

end TrOK

end GraphicTSP.Mass.PendC
