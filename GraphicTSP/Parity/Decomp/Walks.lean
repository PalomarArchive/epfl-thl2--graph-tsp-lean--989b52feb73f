module

public import GraphicTSP.Parity.Decomp.Skel

/-!
# The walks of the decomposition ((P5) and (P6) of Lemma 9.4)

The fifth part of the validity proof of the decomposition (Lemma 9.4): the walk of a vertex outside
the part interiors to its target in `DV`.

* A **non-ordinary** vertex walks to `y(v)` (at most `r` steps), which lies on a marked tree of
  `J` (`marked_of_far`).
* An **ordinary** vertex walks to `z(v)` (at most `2r` steps), and when `v` is a boundary vertex of
  a part or `z(v)` was deleted, on along the block `P` to `P[a]` or `P[b']`: `f_P` moves by at most
  `4r` between `v` and `z(v)`, so this is at most `4r + 1` more steps (`walkOf_valid`); `v` cannot
  have its projection deleted with `a ≤ f_P(v) ≤ b'` and be off the part interiors.
* The boundary vertices of a part all walk to the same vertex: `P[a]` for `B⁻`, `P[b']` for `B⁺`
  (`tgt_Bm`, `tgt_Bp`), since the part of `P` is the only one containing them.
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### Generic facts -/

theorem findSome?_eq_of_unique {α β : Type*} {f : α → Option β} {l : List α} {a : α} {b : β}
    (ha : a ∈ l) (hb : f a = some b) (h : ∀ x ∈ l, x ≠ a → f x = none) :
    l.findSome? f = some b := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    by_cases hx : x = a
    · subst hx
      simp only [List.findSome?_cons, hb]
    · simp only [List.findSome?_cons, h x List.mem_cons_self hx]
      exact ih ((List.mem_cons.1 ha).resolve_left (Ne.symm hx))
        fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

theorem seg_cons {l : List ℕ} {i j z : ℕ} (hz : l[i]? = some z) (hij : i < j) :
    seg l i j = z :: seg l (i + 1) j := by
  obtain ⟨hi, hz'⟩ := List.getElem?_eq_some_iff.1 hz
  unfold seg
  rw [List.drop_eq_getElem_cons hi, hz', show j - i + 1 = (j - (i + 1) + 1) + 1 by omega,
    List.take_succ_cons]

/-- The walk along a block: a chain from position `i`, ending at position `t`, of `|t - i|`
steps. -/
theorem blockWalk_spec {P : List ℕ} {Γ : ℕ → ℕ → Prop} (hsym : ∀ a b, Γ a b → Γ b a)
    (hc : P.IsChain Γ) {i t z : ℕ} (hz : P[i]? = some z) (ht : t < P.length) :
    (z :: blockWalk P i t).IsChain Γ ∧ (z :: blockWalk P i t).getLast? = P[t]? ∧
      (blockWalk P i t).length = (t - i) + (i - t) := by
  have hi : i < P.length := (List.getElem?_eq_some_iff.1 hz).1
  unfold blockWalk
  split_ifs with hit
  · rw [← seg_cons hz hit]
    refine ⟨seg_isChain hc i t, seg_getLast? hit.le ht, ?_⟩
    rw [length_seg (by omega) ht]
    omega
  · have hz' : P[i] = z := (List.getElem?_eq_some_iff.1 hz).2
    have e1 : (P.take (i + 1)).drop t = (P.take i).drop t ++ [z] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, hz', Option.toList_some,
        List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    have e2 : (P.take (i + 1)).drop t = seg P t i := by
      rw [List.drop_take, seg, show i + 1 - t = i - t + 1 by omega]
    have e3 : z :: ((P.take i).drop t).reverse = (seg P t i).reverse := by
      rw [← e2, e1, List.reverse_append]
      rfl
    rw [e3, List.isChain_reverse, List.getLast?_reverse, seg_head?]
    refine ⟨(seg_isChain hc t i).imp fun a b h ↦ hsym a b h, rfl, ?_⟩
    rw [List.length_reverse, List.length_drop, List.length_take]
    omega

/-- A shortest path of `G` to `z`, followed by a chain from `z`. -/
theorem walk_append {G : MGraph} (hG : G.WF) (hc : G.IsConnected) {Γ : ℕ → ℕ → Prop}
    (hΓ : ∀ a b, Γ a b → G.Adj a b) {v z : ℕ} {l : List ℕ} (hv : v ∈ G.verts)
    (hz : z ∈ G.verts) (hl : (z :: l).IsChain Γ) :
    G.IsWalkFrom (gpath G v z ++ l) v ∧
      (gpath G v z ++ l).length = gdist G v z + 1 + l.length ∧
      (gpath G v z ++ l).getLast? = (z :: l).getLast? := by
  obtain ⟨g1, g2, g3, g4, -, -⟩ := gpath_spec hG hc hv hz
  obtain ⟨hl1, hl2⟩ := List.isChain_cons.1 hl
  refine ⟨⟨by simp [g1], List.isChain_append.2 ⟨g3.imp fun _ _ h ↦ (toGraph_adj_iff hG).1 h,
    hl2.imp fun a b h ↦ hΓ a b h, fun x hx y hy ↦ ?_⟩⟩, by rw [List.length_append, g4], ?_⟩
  · rw [g2, Option.mem_some_iff] at hx
    subst hx
    exact hΓ _ _ (hl1 y hy)
  · cases l with
    | nil => simp [g2]
    | cons y l => simp [List.getLast?_cons]

/-! ### The walks -/

section Walks

variable {q : ℚ} {G : MGraph} {R : Round}

theorem mem_jInt {v : ℕ} :
    v ∈ jInt G R q ↔ ∃ P ∈ selected G R q, v ∈ (partOf G R q P).I ∧
      v ∉ (partOf G R q P).Bm ∧ v ∉ (partOf G R q P).Bp := by
  simp [jInt]

/-- The ends of the walk along a selected block are in `DV`. -/
theorem target_mem (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    {P : List ℕ} (hP : P ∈ selected G R q) {t x : ℕ} (ht : t = aLev G R q P ∨ t = bLev G R q P)
    (hx : P[t]? = some x) : x ∈ dVerts G R q := by
  have hB := selBlock hq hq' hGn hF hP
  obtain ⟨hxS, hxG, -⟩ := block_vertex hF hB.upath hB.len hx
  have hab := hB.a_lt_b
  have hb := hB.b_lt
  have := hB.a1; have := hB.b2; have := hB.s1; have := hB.r1
  have hxI : x ∈ interior P := hB.mem_interior_of hx (by omega) (by omega)
  refine mem_dVerts.2 ⟨hxG, Or.inl ⟨hxS, fun P' hP' hd ↦ ?_⟩⟩
  have hPP := sel_eq hq hq' hGn hF hP hP' hxI ((selBlock hq hq' hGn hF hP').delV_sub hd)
  subst hPP
  obtain ⟨t', h1, h2, ht'⟩ := hB.mem_delV.1 hd
  have := eq_of_getElem?_eq hB.upath.nodup hx ht'
  omega

/-- The walk of an ordinary vertex through its projection on the selected block `P`, on to
position `t ∈ {a, b'}`. -/
theorem walk_side (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.IsSimpleConn) (hF : FinalSpec q G R)
    {P : List ℕ} (hP : P ∈ selected G R q) {v t : ℕ} (hv : v ∈ G.verts)
    (hvo : ordinary G R v = true) (hzI : zOf G R v ∈ interior P)
    (ht : t = aLev G R q P ∨ t = bLev G R q P)
    (hlen : (fC G R q P (zOf G R v) - t) + (t - fC G R q P (zOf G R v)) ≤ 4 * R.r + 1) :
    (gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) t).getLastD v ∈ dVerts G R q ∧
      G.IsWalkFrom (gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) t) v ∧
      (gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) t).length ≤ 10 * R.r + 1 := by
  have hWF := hG.1.1
  have hB := selBlock hq hq' hWF.1 hF hP
  have hSne := hF.inv.tree.ne
  obtain ⟨i, -, -, hi⟩ := mem_interior.1 hzI
  have hidx := idxOf_eq_of_getElem? hB.upath.nodup hi
  obtain ⟨hzS, hzG, hfz⟩ := block_vertex hF hB.upath hB.len hi
  have hb := hB.b_lt
  have := hB.a2; have := hB.b2; have := hB.s2; have := hB.len
  obtain ⟨tx, htx⟩ : ∃ x, P[t]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c1, c2, c3⟩ := blockWalk_spec (fun _ _ h ↦ h.symm) hB.upath.chain hi
    (t := t) (by omega)
  obtain ⟨w1, w2, w3⟩ := walk_append hWF hG.2.1
    (fun a b h ↦ (toGraph_adj_iff hWF).1 (toGraph_le_of hF.inv.tree.gadj h)) hv hzG c1
  rw [hidx]
  refine ⟨?_, w1, ?_⟩
  · rw [List.getLastD_eq_getLast?, w3, c2, htx]
    exact target_mem hq hq' hWF.1 hF hP ht htx
  · have hd := gdist_zOf_of_ordinary hSne hvo
    rw [w2, c3, gdist_comm]
    have := hF.r_pos
    omega

/-- **`walks`**: the walk of a vertex off the part interiors ends in `DV`, is a walk of `G`, and
has at most `10 r + 1` vertices. -/
theorem walkOf_valid (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.IsSimpleConn) (hF : FinalSpec q G R)
    {v : ℕ} (hv : v ∈ G.verts) (hj : v ∉ jInt G R q) :
    (walkOf G R q v).getLastD v ∈ dVerts G R q ∧ G.IsWalkFrom (walkOf G R q v) v ∧
      (walkOf G R q v).length ≤ 10 * R.r + 1 := by
  have hWF := hG.1.1
  have hc := hG.2.1
  have hj' : (jInt G R q).contains v = false := by simpa using hj
  have hSne := hF.inv.tree.ne
  have hr := hF.r_pos
  unfold walkOf
  rw [hj']
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ho : ordinary G R v
  · simp only [Bool.not_false, ↓reduceIte]
    have hyT := yOf_mem (G := G) hF.tree.ne v
    have hyG := hF.tree.sub _ hyT
    obtain ⟨g1, g2, g3, g4, -, -⟩ := gpath_spec hWF hc hv hyG
    have hd := gdist_yOf hF hv
    obtain ⟨-, -, hJ⟩ := marked_of_far hF hyT (gdistS_yOf hF hv ho)
    refine ⟨?_, ⟨g1, g3.imp fun _ _ h ↦ (toGraph_adj_iff hWF).1 h⟩, ?_⟩
    · rw [List.getLastD_eq_getLast?, g2]
      exact mem_dVerts.2 ⟨hyG, Or.inr ⟨_, hJ, Or.inr rfl⟩⟩
    · rw [g4, gdist_comm]
      omega
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hzS := zOf_mem (G := G) hSne v
    have hzG := hF.inv.tree.sub _ hzS
    have hd := gdist_zOf_of_ordinary hSne ho
    rcases hs : sideOf G R q v with _ | ⟨Q, t⟩
    · obtain ⟨g1, g2, g3, g4, -, -⟩ := gpath_spec hWF hc hv hzG
      refine ⟨?_, ⟨g1, g3.imp fun _ _ h ↦ (toGraph_adj_iff hWF).1 h⟩, ?_⟩
      · rw [List.getLastD_eq_getLast?, g2]
        refine mem_dVerts.2 ⟨hzG, Or.inl ⟨hzS, fun P hP hzd ↦ ?_⟩⟩
        have hfP := List.findSome?_eq_none_iff.1 hs P hP
        split_ifs at hfP with h1 h2 h3
        exact h3 (List.contains_iff_mem.2 hzd)
      · rw [g4, gdist_comm]
        omega
    · obtain ⟨P, hP, hf⟩ := List.exists_of_findSome?_eq_some hs
      have hB := selBlock hq hq' hWF.1 hF hP
      have l1 := fC_lip (G := G) (R := R) (q := q) (P := P) (zOf G R v) v
      have l2 := fC_lip (G := G) (R := R) (q := q) (P := P) v (zOf G R v)
      have hdc := gdist_comm G (zOf G R v) v
      have hdel : ∀ {x : ℕ}, (delV G R q P).contains (zOf G R v) = true →
          (partOf G R q P).Bm.contains v = false → (partOf G R q P).Bp.contains v = false →
          (x = aLev G R q P ∧ fC G R q P v < aLev G R q P ∨
            x = bLev G R q P ∧ ¬fC G R q P v < aLev G R q P) →
          (gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) x).getLastD v ∈
            dVerts G R q ∧
          G.IsWalkFrom (gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) x) v ∧
          (gpath G v (zOf G R v) ++ blockWalk P (P.idxOf (zOf G R v)) x).length ≤
            10 * R.r + 1 := by
        intro x h3 h1 h2 hx
        have hzd := List.contains_iff_mem.1 h3
        have hzI := hB.delV_sub hzd
        obtain ⟨i, hai, hib, hi⟩ := hB.mem_delV.1 hzd
        obtain ⟨-, -, hfz⟩ := block_vertex hF hB.upath hB.len hi
        have hve : v ∈ elig G R P := mem_elig.2 ⟨hv, ho, hzI⟩
        have hnI : ¬(aLev G R q P ≤ fC G R q P v ∧ fC G R q P v ≤ bLev G R q P) := by
          rintro ⟨ha, hb⟩
          refine hj (mem_jInt.2 ⟨P, hP, mem_partI.2 ⟨hve, ha, hb⟩, fun h ↦ ?_, fun h ↦ ?_⟩)
          · rw [List.contains_iff_mem.2 h] at h1
            simp at h1
          · rw [List.contains_iff_mem.2 h] at h2
            simp at h2
        rcases hx with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
        · exact walk_side hq hq' hG hF hP hv ho hzI (Or.inl rfl) (by omega)
        · exact walk_side hq hq' hG hF hP hv ho hzI (Or.inr rfl) (by omega)
      split_ifs at hf with h1 h2 h3 hlt
      · obtain ⟨hQ, ht⟩ := Prod.mk.inj (Option.some.inj hf)
        subst hQ ht
        obtain ⟨hvI, hva⟩ := mem_Bm.1 (List.contains_iff_mem.1 h1)
        refine walk_side hq hq' hG hF hP hv ho (mem_elig.1 (mem_partI.1 hvI).1).2.2
          (Or.inl rfl) ?_
        omega
      · obtain ⟨hQ, ht⟩ := Prod.mk.inj (Option.some.inj hf)
        subst hQ ht
        obtain ⟨hvI, hvb⟩ := mem_Bp.1 (List.contains_iff_mem.1 h2)
        refine walk_side hq hq' hG hF hP hv ho (mem_elig.1 (mem_partI.1 hvI).1).2.2
          (Or.inr rfl) ?_
        omega
      · obtain ⟨hQ, ht⟩ := Prod.mk.inj (Option.some.inj hf)
        subst hQ ht
        exact hdel h3 (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2) (Or.inl ⟨rfl, hlt⟩)
      · obtain ⟨hQ, ht⟩ := Prod.mk.inj (Option.some.inj hf)
        subst hQ ht
        exact hdel h3 (Bool.eq_false_iff.2 h1) (Bool.eq_false_iff.2 h2) (Or.inr ⟨rfl, hlt⟩)

/-- Only the part of `P` contains a vertex of `elig P`. -/
theorem side_other (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    {P P' : List ℕ} (hP : P ∈ selected G R q) (hP' : P' ∈ selected G R q) (hne : P' ≠ P)
    {v : ℕ} (hve : v ∈ elig G R P) :
    (if (partOf G R q P').Bm.contains v then some (P', aLev G R q P')
      else if (partOf G R q P').Bp.contains v then some (P', bLev G R q P')
      else if (delV G R q P').contains (zOf G R v) then
        some (P', if fC G R q P' v < aLev G R q P' then aLev G R q P' else bLev G R q P')
      else none) = none := by
  have hzI := (mem_elig.1 hve).2.2
  have hnot : ∀ x ∈ elig G R P', x = v → False := fun x hx hxv ↦ by
    subst hxv
    exact hne (sel_eq hq hq' hGn hF hP' hP (mem_elig.1 hx).2.2 hzI)
  have hBm : (partOf G R q P').Bm.contains v = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hnot v (mem_partI.1 (mem_Bm.1 (List.contains_iff_mem.1 h)).1).1 rfl
  have hBp : (partOf G R q P').Bp.contains v = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hnot v (mem_partI.1 (mem_Bp.1 (List.contains_iff_mem.1 h)).1).1 rfl
  have hdV : (delV G R q P').contains (zOf G R v) = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hne (sel_eq hq hq' hGn hF hP' hP
      ((selBlock hq hq' hGn hF hP').delV_sub (List.contains_iff_mem.1 h)) hzI)
  simp only [hBm, hBp, hdV, Bool.false_eq_true, ↓reduceIte]

/-- A vertex of the part of `P` is not in `jInt` unless it is in `I(P) \ (B⁻ ∪ B⁺)`. -/
theorem not_jInt (hq : 0 < q) (hq' : q < 1 / 10) (hGn : G.verts.Nodup) (hF : FinalSpec q G R)
    {P : List ℕ} (hP : P ∈ selected G R q) {v : ℕ} (hve : v ∈ elig G R P)
    (hB : v ∈ (partOf G R q P).Bm ∨ v ∈ (partOf G R q P).Bp) : v ∉ jInt G R q := by
  intro h
  obtain ⟨P', hP', hvI, hm, hp⟩ := mem_jInt.1 h
  have hPP := sel_eq hq hq' hGn hF hP' hP
    (mem_elig.1 (mem_partI.1 hvI).1).2.2 (mem_elig.1 hve).2.2
  subst hPP
  rcases hB with h | h
  · exact hm h
  · exact hp h

/-- **The target of a vertex of `B⁻`** is `P[a]`. -/
theorem tgt_Bm (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.IsSimpleConn) (hF : FinalSpec q G R)
    {P : List ℕ} (hP : P ∈ selected G R q) {v : ℕ} (hv : v ∈ (partOf G R q P).Bm) :
    (walkOf G R q v).getLastD v = P.getD (aLev G R q P) 0 := by
  have hWF := hG.1.1
  have hB := selBlock hq hq' hWF.1 hF hP
  have hvI := (mem_Bm.1 hv).1
  have hve := (mem_partI.1 hvI).1
  obtain ⟨hvG, hvo, hzI⟩ := mem_elig.1 hve
  have hj := not_jInt hq hq' hWF.1 hF hP hve (Or.inl hv)
  have hs : sideOf G R q v = some (P, aLev G R q P) := by
    refine findSome?_eq_of_unique hP ?_ fun P' hP' hne ↦ side_other hq hq' hWF.1 hF hP hP' hne hve
    simp only [List.contains_iff_mem.2 hv, ↓reduceIte]
  have hj' : (jInt G R q).contains v = false := by simpa using hj
  unfold walkOf
  rw [hj', hvo, hs]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  obtain ⟨i, -, -, hi⟩ := mem_interior.1 hzI
  have hb := hB.b_lt
  have := hB.a2; have := hB.b2; have := hB.s2; have := hB.len
  obtain ⟨c1, c2, -⟩ := blockWalk_spec (fun _ _ h ↦ h.symm) hB.upath.chain hi
    (t := aLev G R q P) (by omega)
  have hzG := hF.inv.tree.sub _ (zOf_mem (G := G) hF.inv.tree.ne v)
  obtain ⟨-, -, w3⟩ := walk_append hWF hG.2.1
    (fun a b h ↦ (toGraph_adj_iff hWF).1 (toGraph_le_of hF.inv.tree.gadj h)) hvG hzG c1
  rw [idxOf_eq_of_getElem? hB.upath.nodup hi, List.getLastD_eq_getLast?, w3, c2,
    List.getElem?_eq_getElem (by omega : aLev G R q P < P.length), List.getD_eq_getElem]
  rfl

/-- **The target of a vertex of `B⁺`** is `P[b']`. -/
theorem tgt_Bp (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.IsSimpleConn) (hF : FinalSpec q G R)
    {P : List ℕ} (hP : P ∈ selected G R q) {v : ℕ} (hv : v ∈ (partOf G R q P).Bp) :
    (walkOf G R q v).getLastD v = P.getD (bLev G R q P) 0 := by
  have hWF := hG.1.1
  have hB := selBlock hq hq' hWF.1 hF hP
  have hvI := (mem_Bp.1 hv).1
  have hve := (mem_partI.1 hvI).1
  obtain ⟨hvG, hvo, hzI⟩ := mem_elig.1 hve
  have hj := not_jInt hq hq' hWF.1 hF hP hve (Or.inr hv)
  have hnm : v ∉ (partOf G R q P).Bm := fun h ↦ by
    have := (mem_Bm.1 h).2
    have := (mem_Bp.1 hv).2
    have := hB.a_lt_b
    omega
  have hs : sideOf G R q v = some (P, bLev G R q P) := by
    refine findSome?_eq_of_unique hP ?_ fun P' hP' hne ↦ side_other hq hq' hWF.1 hF hP hP' hne hve
    have h1 : (partOf G R q P).Bm.contains v = false := by
      rw [Bool.eq_false_iff]
      exact fun h ↦ hnm (List.contains_iff_mem.1 h)
    simp only [h1, List.contains_iff_mem.2 hv, Bool.false_eq_true, ↓reduceIte]
  have hj' : (jInt G R q).contains v = false := by simpa using hj
  unfold walkOf
  rw [hj', hvo, hs]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  obtain ⟨i, -, -, hi⟩ := mem_interior.1 hzI
  have hb := hB.b_lt
  obtain ⟨c1, c2, -⟩ := blockWalk_spec (fun _ _ h ↦ h.symm) hB.upath.chain hi
    (t := bLev G R q P) (by omega)
  have hzG := hF.inv.tree.sub _ (zOf_mem (G := G) hF.inv.tree.ne v)
  obtain ⟨-, -, w3⟩ := walk_append hWF hG.2.1
    (fun a b h ↦ (toGraph_adj_iff hWF).1 (toGraph_le_of hF.inv.tree.gadj h)) hvG hzG c1
  rw [idxOf_eq_of_getElem? hB.upath.nodup hi, List.getLastD_eq_getLast?, w3, c2,
    List.getElem?_eq_getElem (by omega : bLev G R q P < P.length), List.getD_eq_getElem]
  rfl

end Walks

end GraphicTSP.Decomp
