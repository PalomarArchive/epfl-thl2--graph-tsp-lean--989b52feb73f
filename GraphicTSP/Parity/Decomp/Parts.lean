module

public import GraphicTSP.Parity.Decomp.Blocks

/-!
# The McShane coordinate, the levels and the parts (Lemma 9.13; (P1)–(P3) of Lemma 9.4)

The third part of the validity proof of the decomposition (Lemma 9.4), for the selected blocks of
the final round.

* **The extension `f_P`** (`fC`, Lemma 9.13): `min(L, min_x g_P(x) + 2 d(x, ·))` is `2`-Lipschitz on
  `G` (`fC_lip`) and equal to `g_P` on `V(S)` (`fC_eq`), since `g_P` is `2`-Lipschitz there.
* **The levels** (for (P3)): `a ∈ [s, 2s]`, `b' ∈ [L - 2s, L - s]` (`aLev_mem`, `bLev_mem`); each
  eligible vertex is counted in at most two of the `s + 1` windows, so the chosen windows hold at
  most `2|elig|/(s + 1)` vertices each (`averaging_a`, `averaging_b`), and
  `(s + 1)(|B⁻| + |B⁺|) ≤ 4|elig|` (`length_B_le`).
* **The parts** ((P1)–(P3)): the boundary sets are disjoint and nonempty (they hold the block
  vertices at positions `a` and `b'`), the part has at most `K L ≤ C` vertices (`part_valid`); an
  interior vertex has all its neighbors in the part (`sealed_valid`, the main structural claim:
  neighbors are ordinary by the `Y` rule, project into the strict interior of the same block, and
  move `f_P` by at most two); parts of different blocks are disjoint (`parts_disj`); and `r b ≤ q n`
  (`rb_valid`).
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Membership -/

section Mem

variable {q : ℚ} {G : MGraph} {R : Round} {P : List ℕ}

theorem mem_elig {v : ℕ} :
    v ∈ elig G R P ↔ v ∈ G.verts ∧ ordinary G R v = true ∧ zOf G R v ∈ interior P := by
  simp [elig]

theorem mem_partI {v : ℕ} :
    v ∈ partI G R q P ↔
      v ∈ elig G R P ∧ aLev G R q P ≤ fC G R q P v ∧ fC G R q P v ≤ bLev G R q P := by
  simp [partI]

theorem partOf_I : (partOf G R q P).I = partI G R q P := rfl

theorem mem_Bm {v : ℕ} :
    v ∈ (partOf G R q P).Bm ↔ v ∈ partI G R q P ∧
      (fC G R q P v = aLev G R q P ∨ fC G R q P v = aLev G R q P + 1) := by
  simp [partOf]

theorem mem_Bp {v : ℕ} :
    v ∈ (partOf G R q P).Bp ↔ v ∈ partI G R q P ∧
      (fC G R q P v + 1 = bLev G R q P ∨ fC G R q P v = bLev G R q P) := by
  simp [partOf]

theorem nearYM_eq_true_iff :
    nearYM G R P = true ↔
      ∃ w ∈ Yset G R ++ markedRoots G R, ∃ u ∈ P, gdist G w u ≤ 5 * R.r := by
  simp [nearYM, or_and_right, exists_or]

theorem mem_selected :
    P ∈ selected G R q ↔ P ∈ innerBlocks G R q ∧ nearYM G R P = false ∧
      (elig G R P).length ≤ cK q * cL R q := by
  simp [selected]

theorem elig_nodup (hGn : G.verts.Nodup) : (elig G R P).Nodup := hGn.filter _

end Mem

/-! ### The McShane extension `f_P` (Lemma 9.13) -/

section McShane

variable {q : ℚ} {G : MGraph} {R : Round} {P : List ℕ}

theorem le_fC_iff {m v : ℕ} :
    m ≤ fC G R q P v ↔ m ≤ cL R q ∧ ∀ x ∈ R.S.V, m ≤ gC G R q P x + 2 * gdist G x v := by
  unfold fC
  rw [le_foldl_min_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

theorem fC_le_L (v : ℕ) : fC G R q P v ≤ cL R q := (le_fC_iff.1 le_rfl).1

theorem fC_le {v x : ℕ} (hx : x ∈ R.S.V) : fC G R q P v ≤ gC G R q P x + 2 * gdist G x v :=
  (le_fC_iff.1 le_rfl).2 x hx

/-- **`f_P` is `2`-Lipschitz** for the distance of `G`. -/
theorem fC_lip (u v : ℕ) : fC G R q P u ≤ fC G R q P v + 2 * gdist G v u := by
  have key : fC G R q P u - 2 * gdist G v u ≤ fC G R q P v := by
    refine le_fC_iff.2 ⟨(Nat.sub_le _ _).trans (fC_le_L u), fun x hx ↦ ?_⟩
    have h1 := fC_le (G := G) (R := R) (q := q) (P := P) (v := u) hx
    have h2 := gdist_triangle G x v u
    omega
  omega

/-- **On `V(S)`, `f_P = g_P`** (the McShane extension of a `2`-Lipschitz function). -/
theorem fC_eq (hS : SInv G R.Z R.S) (hrun : RunFree G R.Z R.S) (hU : UPath G R P)
    (hP : P.length = cL R q + 1) {x : ℕ} (hx : x ∈ R.S.V) : fC G R q P x = gC G R q P x := by
  have hxG := hS.tree.sub x hx
  refine le_antisymm ?_ (le_fC_iff.2 ⟨?_, fun y hy ↦ ?_⟩)
  · have := fC_le (G := G) (R := R) (q := q) (P := P) (v := x) hx
    rw [gdist_self hxG] at this
    omega
  · rw [gC_eq hP]
    have := crd_le (G := G) (R := R) (P := P) x
    omega
  · rw [gC_eq hP, gC_eq hP]
    have := crd_lip hS hrun hU hx hy
    rw [gdist_comm] at this
    omega

end McShane

/-! ### The levels and the averaging -/

section Levels

variable {q : ℚ} {G : MGraph} {R : Round} {P : List ℕ}

theorem aLev_mem : ∃ k ≤ cs R q, aLev G R q P = cs R q + k := by
  have hne : (List.range (cs R q + 1)).map (cs R q + ·) ≠ [] := by simp
  obtain ⟨k, hk, he⟩ := List.mem_map.1
    (argminBy_mem (fun t ↦ lvlCount G R q P t + lvlCount G R q P (t + 1)) hne)
  exact ⟨k, by rw [List.mem_range] at hk; omega, he.symm⟩

theorem bLev_mem : ∃ k ≤ cs R q, bLev G R q P = cL R q - 2 * cs R q + k := by
  have hne : (List.range (cs R q + 1)).map (cL R q - 2 * cs R q + ·) ≠ [] := by simp
  obtain ⟨k, hk, he⟩ := List.mem_map.1
    (argminBy_mem (fun t ↦ lvlCount G R q P (t - 1) + lvlCount G R q P t) hne)
  exact ⟨k, by rw [List.mem_range] at hk; omega, he.symm⟩

/-- The levels: `s ≤ a ≤ 2s`, `L - 2s ≤ b' ≤ L - s`, with `10⁴ ≤ s` and `1000 s ≤ L` (so the four
boundary levels are distinct and strictly inside the block). -/
theorem levels (hq : 0 < q) (hq' : q < 1 / 10) (hr : 1 ≤ R.r) :
    cs R q ≤ aLev G R q P ∧ aLev G R q P ≤ 2 * cs R q ∧
      cL R q - 2 * cs R q ≤ bLev G R q P ∧ bLev G R q P ≤ cL R q - cs R q ∧
      10000 ≤ cs R q ∧ 1000 * cs R q ≤ cL R q := by
  obtain ⟨k, hk, ha⟩ := aLev_mem (G := G) (R := R) (q := q) (P := P)
  obtain ⟨k', hk', hb⟩ := bLev_mem (G := G) (R := R) (q := q) (P := P)
  have h1 := cs_ge (R := R) hq hq'
  have h2 := cL_ge (R := R) hq hq'
  refine ⟨by omega, by omega, by omega, by omega, by nlinarith, h2⟩

/-- Distinct levels: the counts add up to at most the number of eligible vertices. -/
theorem sum_lvlCount_le (hGn : G.verts.Nodup) {T : List ℕ} (hT : T.Nodup) :
    (T.map (lvlCount G R q P)).sum ≤ (elig G R P).length := by
  have h := sum_length_le_of_disjoint
    (L := T.map fun t ↦ (elig G R P).filter fun v ↦ fC G R q P v == t) (l := elig G R P)
    (fun x hx ↦ by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact (elig_nodup hGn).filter _)
    (List.pairwise_map.2 (hT.imp fun {a b} hab v h1 h2 ↦ by
      simp only [List.mem_filter, beq_iff_eq] at h1 h2
      exact hab (h1.2.symm.trans h2.2)))
    (fun x hx v hv ↦ by
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact (List.mem_filter.1 hv).1)
  rw [List.map_map] at h
  exact h

theorem sum_map_add_nat (l : List ℕ) (f g : ℕ → ℕ) :
    (l.map fun t ↦ f t + g t).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **Averaging for `a`**: `(s + 1)` times the count at `{a, a + 1}` is at most twice the number of
eligible vertices. -/
theorem averaging_a (hGn : G.verts.Nodup) :
    (cs R q + 1) * (lvlCount G R q P (aLev G R q P) + lvlCount G R q P (aLev G R q P + 1)) ≤
      2 * (elig G R P).length := by
  have hn1 : ((List.range (cs R q + 1)).map (cs R q + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have hn2 : (((List.range (cs R q + 1)).map (cs R q + ·)).map (· + 1)).Nodup :=
    hn1.map fun a b h ↦ by simpa using h
  have h1 := mul_le_sum_map (l := (List.range (cs R q + 1)).map (cs R q + ·))
    (c := lvlCount G R q P (aLev G R q P) + lvlCount G R q P (aLev G R q P + 1))
    (f := fun t ↦ lvlCount G R q P t + lvlCount G R q P (t + 1))
    fun t ht ↦ argminBy_le (fun t ↦ lvlCount G R q P t + lvlCount G R q P (t + 1)) ht
  rw [sum_map_add_nat] at h1
  have h3 := sum_lvlCount_le (G := G) (R := R) (q := q) (P := P) hGn hn1
  have h4 : (((List.range (cs R q + 1)).map (cs R q + ·)).map
      fun t ↦ lvlCount G R q P (t + 1)).sum ≤ (elig G R P).length := by
    have := sum_lvlCount_le (G := G) (R := R) (q := q) (P := P) hGn hn2
    rwa [List.map_map] at this
  simp only [List.length_map, List.length_range] at h1
  omega

/-- **Averaging for `b'`**. -/
theorem averaging_b (hq : 0 < q) (hq' : q < 1 / 10) (hr : 1 ≤ R.r) (hGn : G.verts.Nodup) :
    (cs R q + 1) * (lvlCount G R q P (bLev G R q P - 1) + lvlCount G R q P (bLev G R q P)) ≤
      2 * (elig G R P).length := by
  have hlv := levels (G := G) (P := P) hq hq' hr
  have hn1 : ((List.range (cs R q + 1)).map (cL R q - 2 * cs R q + ·)).Nodup :=
    List.nodup_range.map fun a b h ↦ by simpa using h
  have hn2 : (((List.range (cs R q + 1)).map (cL R q - 2 * cs R q + ·)).map (· - 1)).Nodup := by
    refine List.Nodup.map_on (fun a ha b hb h ↦ ?_) hn1
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k', -, rfl⟩ := List.mem_map.1 hb
    have h' : cL R q - 2 * cs R q + k - 1 = cL R q - 2 * cs R q + k' - 1 := h
    omega
  have h1 := mul_le_sum_map (l := (List.range (cs R q + 1)).map (cL R q - 2 * cs R q + ·))
    (c := lvlCount G R q P (bLev G R q P - 1) + lvlCount G R q P (bLev G R q P))
    (f := fun t ↦ lvlCount G R q P (t - 1) + lvlCount G R q P t)
    fun t ht ↦ argminBy_le (fun t ↦ lvlCount G R q P (t - 1) + lvlCount G R q P t) ht
  rw [sum_map_add_nat] at h1
  have h3 := sum_lvlCount_le (G := G) (R := R) (q := q) (P := P) hGn hn1
  have h4 : (((List.range (cs R q + 1)).map (cL R q - 2 * cs R q + ·)).map
      fun t ↦ lvlCount G R q P (t - 1)).sum ≤ (elig G R P).length := by
    have := sum_lvlCount_le (G := G) (R := R) (q := q) (P := P) hGn hn2
    rwa [List.map_map] at this
  simp only [List.length_map, List.length_range] at h1
  omega

/-- A filter by a predicate implying one of two others. -/
theorem length_filter_le_add {α : Type*} {l : List α} {p a b : α → Bool}
    (h : ∀ v ∈ l, p v = true → a v = true ∨ b v = true) :
    (l.filter p).length ≤ (l.filter a).length + (l.filter b).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ih' := ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)
    have hx := h x List.mem_cons_self
    simp only [List.filter_cons]
    by_cases hp : p x = true <;> by_cases ha : a x = true <;> by_cases hb : b x = true <;>
      simp only [hp, ha, hb, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;>
      simp_all <;> omega

theorem length_Bm_le :
    (partOf G R q P).Bm.length ≤
      lvlCount G R q P (aLev G R q P) + lvlCount G R q P (aLev G R q P + 1) := by
  refine ((List.filter_sublist.filter _).length_le).trans (length_filter_le_add fun v _ h ↦ ?_)
  simpa [Bool.or_eq_true] using h

theorem length_Bp_le :
    (partOf G R q P).Bp.length ≤
      lvlCount G R q P (bLev G R q P - 1) + lvlCount G R q P (bLev G R q P) := by
  refine ((List.filter_sublist.filter _).length_le).trans (length_filter_le_add fun v _ h ↦ ?_)
  simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
  omega

/-- **The boundary of a part**: `(s + 1)(|B⁻| + |B⁺|) ≤ 4 |elig|`. -/
theorem length_B_le (hq : 0 < q) (hq' : q < 1 / 10) (hr : 1 ≤ R.r) (hGn : G.verts.Nodup) :
    (cs R q + 1) * ((partOf G R q P).Bm.length + (partOf G R q P).Bp.length) ≤
      4 * (elig G R P).length := by
  have h1 := averaging_a (G := G) (R := R) (q := q) (P := P) hGn
  have h2 := averaging_b (G := G) (R := R) (q := q) (P := P) hq hq' hr hGn
  have h3 := length_Bm_le (G := G) (R := R) (q := q) (P := P)
  have h4 := length_Bp_le (G := G) (R := R) (q := q) (P := P)
  have h5 := Nat.mul_le_mul_left (cs R q + 1) h3
  have h6 := Nat.mul_le_mul_left (cs R q + 1) h4
  rw [Nat.mul_add]
  omega

end Levels

/-! ### The parts -/

section PartsSec

variable {q : ℚ} {G : MGraph} {R : Round} {P : List ℕ}

theorem cL_pos (hq : 0 < q) (hq' : q < 1 / 10) (hr : 1 ≤ R.r) : 0 < cL R q := by
  have h1 := cs_ge (R := R) hq hq'
  have h2 := cL_ge (R := R) hq hq'
  omega

/-- A selected block: an unmarked path of `L + 1` vertices, not near `Y ∪ M`, not heavy. -/
theorem sel_block (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    (hP : P ∈ selected G R q) :
    UPath G R P ∧ P.length = cL R q + 1 ∧ nearYM G R P = false ∧
      (elig G R P).length ≤ cK q * cL R q := by
  obtain ⟨hin, hn, hh⟩ := mem_selected.1 hP
  obtain ⟨σ, hσ, i, hi0, hi1, rfl⟩ := mem_innerBlocks.1 hin
  have hL := cL_pos (R := R) hq hq' hF.r_pos
  exact ⟨upath_blockAt hL (upath_of_seg hF.inv hGn hσ) (by omega), length_blockAt hL (by omega),
    hn, hh⟩

/-- A vertex of a block lies on `S`, and `f_P` is its position. -/
theorem block_vertex (hF : FinalSpec q G R) (hU : UPath G R P) (hP : P.length = cL R q + 1)
    {t x : ℕ} (hx : P[t]? = some x) : x ∈ R.S.V ∧ x ∈ G.verts ∧ fC G R q P x = t := by
  have hxS := hU.sub x (List.mem_iff_getElem?.2 ⟨t, hx⟩)
  refine ⟨hxS, hF.inv.tree.sub x hxS, ?_⟩
  rw [fC_eq hF.inv hF.runFree hU hP hxS, gC_eq hP, crd_of_getElem? hU.nodup hx]

/-- The block vertices at positions `a ≤ t ≤ b'` are in the part. -/
theorem block_mem_partI (hq : 0 < q) (hq' : q < 1 / 10) (hF : FinalSpec q G R)
    (hU : UPath G R P) (hP : P.length = cL R q + 1) {t x : ℕ} (hx : P[t]? = some x)
    (h1 : aLev G R q P ≤ t) (h2 : t ≤ bLev G R q P) :
    x ∈ partI G R q P ∧ fC G R q P x = t := by
  obtain ⟨hxS, hxG, hf⟩ := block_vertex hF hU hP hx
  have hlv := levels (G := G) (P := P) hq hq' hF.r_pos
  refine ⟨mem_partI.2 ⟨mem_elig.2 ⟨hxG, ordinary_of_mem hxS hxG, ?_⟩, by omega, by omega⟩, hf⟩
  rw [zOf_self hxS hxG]
  exact mem_interior.2 ⟨t, by omega, by omega, hx⟩

/-- **The part of a selected block** (P1): the fields `part` of the validity. -/
theorem part_valid (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    (hsel : P ∈ selected G R q) :
    (partOf G R q P).I.Nodup ∧ (partOf G R q P).I ⊆ G.verts ∧
      (partOf G R q P).I.length ≤ decompC q ∧ (partOf G R q P).Bm ⊆ (partOf G R q P).I ∧
      (partOf G R q P).Bp ⊆ (partOf G R q P).I ∧
      (partOf G R q P).Bm.Disjoint (partOf G R q P).Bp ∧ (partOf G R q P).Bm ≠ [] ∧
      (partOf G R q P).Bp ≠ [] := by
  obtain ⟨hU, hP, -, hh⟩ := sel_block hq hq' hGn hF hsel
  have hlv := levels (G := G) (P := P) hq hq' hF.r_pos
  have hIe : (partI G R q P).Sublist (elig G R P) := List.filter_sublist
  refine ⟨(elig_nodup hGn).sublist hIe, fun v hv ↦ (mem_elig.1 (hIe.subset hv)).1, ?_,
    List.filter_sublist.subset, List.filter_sublist.subset, ?_, ?_, ?_⟩
  · have h2 : cL R q ≤ cD0 q * (cH q + 1) ^ cR q := Nat.mul_le_mul_left _ hF.r_le
    calc (partOf G R q P).I.length ≤ cK q * cL R q := hIe.length_le.trans hh
      _ ≤ cK q * (cD0 q * (cH q + 1) ^ cR q) := Nat.mul_le_mul_left _ h2
      _ = decompC q := by rw [decompC, Nat.mul_assoc]
  · intro v h1 h2
    have := (mem_Bm.1 h1).2
    have := (mem_Bp.1 h2).2
    omega
  · obtain ⟨x, hx⟩ : ∃ x, P[aLev G R q P]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hxI, hf⟩ := block_mem_partI hq hq' hF hU hP hx le_rfl (by omega)
    exact List.ne_nil_of_mem (mem_Bm.2 ⟨hxI, Or.inl hf⟩)
  · obtain ⟨x, hx⟩ : ∃ x, P[bLev G R q P]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨hxI, hf⟩ := block_mem_partI hq hq' hF hU hP hx (by omega) le_rfl
    exact List.ne_nil_of_mem (mem_Bp.2 ⟨hxI, Or.inr hf⟩)

/-- **The parts are sealed** (P2): a vertex of the part off its boundary has all its neighbors in
the part. The neighbor `w` is ordinary (else `P` would be near `Y`), `f_P(w) ∈ [a, b']` since
`f_P` is `2`-Lipschitz, so `g_P(z(w)) = f_P(z(w)) ∈ [a - 4r, b' + 4r] ⊆ [1, L - 1]`. -/
theorem sealed_valid (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.WF) (hF : FinalSpec q G R)
    (hsel : P ∈ selected G R q) {v : ℕ} (hv : v ∈ (partOf G R q P).I)
    (hm : v ∉ (partOf G R q P).Bm) (hp : v ∉ (partOf G R q P).Bp) {w : ℕ} (hadj : G.Adj v w) :
    w ∈ (partOf G R q P).I := by
  obtain ⟨hU, hP, hn, -⟩ := sel_block hq hq' hG.1 hF hsel
  have hlv := levels (G := G) (P := P) hq hq' hF.r_pos
  have hcs := cs_ge (R := R) hq hq'
  have hr := hF.r_pos
  have hSne := hF.inv.tree.ne
  obtain ⟨hve, hav, hvb⟩ := mem_partI.1 hv
  obtain ⟨-, hvo, hzv⟩ := mem_elig.1 hve
  have hm' : ¬(fC G R q P v = aLev G R q P ∨ fC G R q P v = aLev G R q P + 1) :=
    fun h ↦ hm (mem_Bm.2 ⟨hv, h⟩)
  have hp' : ¬(fC G R q P v + 1 = bLev G R q P ∨ fC G R q P v = bLev G R q P) :=
    fun h ↦ hp (mem_Bp.2 ⟨hv, h⟩)
  have hw := hadj.mem_right hG
  have hd := gdist_le_one hG hadj
  have hc := gdist_comm G v w
  have l1 := fC_lip (G := G) (R := R) (q := q) (P := P) w v
  have l2 := fC_lip (G := G) (R := R) (q := q) (P := P) v w
  have hzP : zOf G R v ∈ P := List.mem_of_mem_tail (List.mem_of_mem_dropLast hzv)
  have hwo : ordinary G R w = true := by
    cases hwo : ordinary G R w
    · obtain ⟨y, hy, hyd⟩ := near_Y_of_nonordinary_nbr hG hF hvo hw hwo hadj
      have h := nearYM_eq_true_iff.2 ⟨y, List.mem_append_left _ hy, zOf G R v, hzP, hyd⟩
      rw [hn] at h
      exact absurd h Bool.false_ne_true
    · rfl
  have hzw := zOf_mem (G := G) hSne w
  have hdz := gdist_zOf_of_ordinary hSne hwo
  have hcz := gdist_comm G (zOf G R w) w
  have l3 := fC_lip (G := G) (R := R) (q := q) (P := P) (zOf G R w) w
  have l4 := fC_lip (G := G) (R := R) (q := q) (P := P) w (zOf G R w)
  have he : fC G R q P (zOf G R w) = crd G R P (zOf G R w) := by
    rw [fC_eq hF.inv hF.runFree hU hP hzw, gC_eq hP]
  exact mem_partI.2 ⟨mem_elig.2 ⟨hw, hwo, mem_interior_of_crd (G := G) (R := R) hU.nodup
    (by omega) (by omega)⟩,
    by omega, by omega⟩

/-- The eligible sets of the selected blocks are pairwise disjoint (their projections lie in the
disjoint strict interiors). -/
theorem elig_pairwise (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    (selected G R q).Pairwise fun P P' ↦ (elig G R P).Disjoint (elig G R P') :=
  ((innerBlocks_pairwise hF.inv hGn (cL_pos hq hq' hF.r_pos)).sublist List.filter_sublist).imp
    fun h ↦ by
      intro x h1 h2
      exact h (mem_elig.1 h1).2.2 (mem_elig.1 h2).2.2

/-- **The parts are pairwise disjoint** (P1). -/
theorem parts_disj (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    ((selected G R q).map (partOf G R q)).Pairwise fun p p' ↦ p.I.Disjoint p'.I :=
  List.pairwise_map.2 ((elig_pairwise hq hq' hGn hF).imp
    fun h ↦ by
      intro x h1 h2
      exact h (List.mem_filter.1 h1).1 (List.mem_filter.1 h2).1)

/-- The eligible sets of the selected blocks have at most `n` vertices in all. -/
theorem sum_elig_le (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup)
    (hF : FinalSpec q G R) :
    ((selected G R q).map fun P ↦ (elig G R P).length).sum ≤ G.card := by
  have h := sum_length_le_of_disjoint (L := (selected G R q).map (elig G R)) (l := G.verts)
    (fun x hx ↦ by
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
      exact elig_nodup hGn)
    (List.pairwise_map.2 (elig_pairwise hq hq' hGn hF))
    (fun x hx v hv ↦ by
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
      exact (mem_elig.1 hv).1)
  rw [List.map_map] at h
  exact h

theorem length_flatMap_B (l : List (List ℕ)) :
    ((l.map (partOf G R q)).flatMap fun p ↦ p.Bm ++ p.Bp).length =
      (l.map fun P ↦ (partOf G R q P).Bm.length + (partOf G R q P).Bp.length).sum := by
  induction l with
  | nil => simp
  | cons P l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.length_append, List.sum_cons, ih]

theorem rb_aux (hq : 0 < q) (hq' : q < 1 / 10) (hr : 1 ≤ R.r) (hGn : G.verts.Nodup)
    (l : List (List ℕ)) :
    (cs R q + 1) * (l.map fun P ↦ (partOf G R q P).Bm.length + (partOf G R q P).Bp.length).sum ≤
      4 * (l.map fun P ↦ (elig G R P).length).sum := by
  induction l with
  | nil => simp
  | cons P l ih =>
    have := length_B_le (G := G) (R := R) (q := q) (P := P) hq hq' hr hGn
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- The boundaries, counted: `(s + 1) |B| ≤ 4 n`. -/
theorem rb_nat (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    (cs R q + 1) * (((selected G R q).map (partOf G R q)).flatMap fun p ↦ p.Bm ++ p.Bp).length ≤
      4 * G.card := by
  rw [length_flatMap_B]
  exact (rb_aux hq hq' hF.r_pos hGn _).trans
    (Nat.mul_le_mul_left _ (sum_elig_le hq hq' hGn hF))

/-- `q (s + 1) > 1000 r`: from `D₀ r = L < (s + 1) K` and `D₀ ≥ 1000 K/q`. -/
theorem cs_succ_gt (hq : 0 < q) (hq' : q < 1 / 10) : 1000 * (R.r : ℚ) < q * (cs R q + 1) := by
  have hK := cK_ge hq hq'
  have h1 : cL R q < (cs R q + 1) * cK q := by
    have := Nat.lt_div_mul_add (a := cL R q) (b := cK q) (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    exact this
  have h1' : (cD0 q : ℚ) * R.r < (cs R q + 1) * cK q := by exact_mod_cast h1
  have h2 : 1000 * (cK q : ℚ) / q ≤ cD0 q := Nat.le_ceil _
  have hKq : (0 : ℚ) < cK q := by exact_mod_cast (show 0 < cK q by omega)
  have hr : (0 : ℚ) ≤ R.r := Nat.cast_nonneg _
  have h3 : 1000 * (cK q : ℚ) ≤ cD0 q * q := (div_le_iff₀ hq).1 h2
  have h4 : 1000 * (cK q : ℚ) * R.r ≤ q * cD0 q * R.r := by nlinarith
  have h5 : q * (cD0 q * R.r) < q * ((cs R q + 1) * cK q) := mul_lt_mul_of_pos_left h1' hq
  refine lt_of_mul_lt_mul_right (a := (cK q : ℚ)) ?_ hKq.le
  nlinarith

theorem rb_of {r s b n : ℕ} {q : ℚ} (hq : 0 < q) (h : 1000 * (r : ℚ) < q * (s + 1))
    (hb : (s + 1) * b ≤ 4 * n) : (r : ℚ) * b ≤ q * n := by
  have hb' : ((s : ℚ) + 1) * b ≤ 4 * n := by exact_mod_cast hb
  have h0 : (0 : ℚ) ≤ b := Nat.cast_nonneg _
  have h1 : (0 : ℚ) ≤ r * b := mul_nonneg (Nat.cast_nonneg _) h0
  nlinarith [mul_le_mul_of_nonneg_right h.le h0, mul_le_mul_of_nonneg_left hb' hq.le]

/-- **`r b ≤ q n`** (P3). -/
theorem rb_valid (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R) :
    (R.r : ℚ) * (((selected G R q).map (partOf G R q)).flatMap fun p ↦ p.Bm ++ p.Bp).length ≤
      q * G.card :=
  rb_of hq (cs_succ_gt hq hq') (rb_nat hq hq' hGn hF)

end PartsSec

end GraphicTSP.Decomp
