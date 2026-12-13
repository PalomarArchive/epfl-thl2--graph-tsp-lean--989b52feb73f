module

public import GraphicTSP.Block.Stages
public import GraphicTSP.Block.NetAlg

/-!
# Rounding one block: the realization (§§5.7–5.8)

The groups of a block built from the reached set of `Block/Stages.lean`.

* **Part networks** (`partNet`): the network of a reached piece, restricted to the incidences of
  the reached edges (the rules ignore the others, `dropRule`, `selD`), with one incidence made one
  cheaper for a pair piece that keeps exactly a compatible pair (`mk`), and a fixed multiset added
  (the trees of unreached pieces hanging from it, `fixRule`). `partNet_sound`: soundness from the
  piece's soundness.
* **Lifting** (`lift_lk`): linkage in the subdivision of the quotient lifts to any picture of
  the block in which every member is linked and the ends of every edge meet.
* **The block** (`OKF.*`): bookkeeping from `BlockIn.OK`; the data of the two stages (`Sd`, `Pd`,
  `sok`, `pdok`, `conn_quot`).
* **The groups** (`groups`, `roundBlock`): the reached kids glued along the reached edges between
  kids, with the spanning tree `spanT` reserved (`varGroup`), the unreached kids (all of type (A))
  hanging as fixed trees from a reached kid (`attached`, into its part) or from the parent
  (`fixGroup`, one per tree). No relabeling and no fresh names.
* **Correctness** (`RF.*`, facts on the reached list from `reach_spec`): validity of the variable
  group (soundness `var_sound` with the marked pair `pair_cost`, bridgelessness
  `var_bridgeless`, connectivity `var_H_conn`) and of the fixed groups (`fix_valid`); the pieces
  (`groups_U`); names (`groups_aux_nodup`, `groups_aux_ext`, `groups_names`); thirds
  (`var_thirds`); the charge (`kid_bound`, `count_edges`, `count_res`, `count_even`,
  `slack_sum`, `groups_charge`); no variable group for (A) kids only (`roundBlock_allA`).
  Everything is collected in `roundBlock_correct`.
-/

@[expose] public section

namespace GraphicTSP

namespace Round

open MGraph Ears Net

/-! ### Part networks -/

section Part

/-- A rule that ignores the signals in `D`. -/
def dropRule (D : List ℕ) (r : Rule) : Rule :=
  ⟨r.guard.map fun c ↦
    { c with
      sigs := c.sigs.filter (fun s ↦ !D.contains s)
      terms := c.terms.map (fun t ↦ (t.1.filter (fun s ↦ !D.contains s), t.2)) }, r.delta⟩

/-- The constant rule adding the multiset `F` (a list aligned with the host edges). -/
def fixRule (F : List ℕ) : Rule :=
  Rule.const ((List.range F.length).map fun e ↦ (e, (F.getD e 0 : ℤ)))

/-- The incidence data whose host edge is in `E`. -/
def kept (N : Net) (E : List ℕ) : List (Inc × ℕ × ℕ × ℚ) :=
  N.incData.filter fun t ↦ E.contains t.1.edge

/-- The names of the incidences whose host edge is not in `E`. -/
def dropped (N : Net) (E : List ℕ) : List ℕ :=
  (N.incData.filter fun t ↦ !E.contains t.1.edge).map (·.2.2.1)

/-- **The part network** of a piece in its block: only the incidences of the host edges `E`
kept (the rules ignore the others), the incidence named `mk` one cheaper, and the fixed multiset
`F` added (constant and rule). -/
def partNet (N : Net) (E : List ℕ) (mk : Option ℕ) (F : List ℕ) : Net where
  H := N.H
  aux := N.aux
  inc := (kept N E).map (·.1)
  att := (kept N E).map (·.2.1)
  ext := (kept N E).map (·.2.2.1)
  c0 := N.c0 + (F.sum : ℚ)
  cAux := N.cAux
  cExt := (kept N E).map fun t ↦ if mk = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2
  rules := N.rules.map (dropRule (dropped N E)) ++ [fixRule F]

/-- The selection seen by the original network: the names in `D` are off. -/
def selD (D : List ℕ) (σ : ℕ → Bool) : ℕ → Bool := fun s ↦ σ s && !D.contains s

theorem xor_drop (D : List ℕ) (σ : ℕ → Bool) (l : List ℕ) :
    (l.filter fun s ↦ !D.contains s).foldl (fun b s ↦ Bool.xor b (σ s)) false =
      l.foldl (fun b s ↦ Bool.xor b (selD D σ s)) false := by
  have hf : (l.filter fun s ↦ !D.contains s).filter σ = l.filter (selD D σ) := by
    rw [List.filter_filter]
    exact List.filter_congr fun s _ ↦ by simp [selD]
  have h1 := xorList_eq_decide σ (l.filter fun s ↦ !D.contains s)
  have h2 := xorList_eq_decide (selD D σ) l
  unfold xorList at h1 h2
  rw [h1, h2, hf]

theorem holds_drop (D : List ℕ) (σ : ℕ → Bool) (c : Clause) :
    ({ c with
        sigs := c.sigs.filter (fun s ↦ !D.contains s)
        terms := c.terms.map (fun t ↦ (t.1.filter (fun s ↦ !D.contains s), t.2)) } :
          Clause).holds σ =
      c.holds (selD D σ) := by
  have hf : (c.sigs.filter fun s ↦ !D.contains s).filter σ = c.sigs.filter (selD D σ) := by
    rw [List.filter_filter]
    exact List.filter_congr fun s _ ↦ by simp [selD]
  have ht : ((c.terms.map fun t ↦ (t.1.filter fun s ↦ !D.contains s, t.2)).filter fun t ↦
      (t.1.foldl (fun b s ↦ Bool.xor b (σ s)) false) == t.2).length =
      (c.terms.filter fun t ↦
        (t.1.foldl (fun b s ↦ Bool.xor b (selD D σ s)) false) == t.2).length := by
    rw [List.filter_map, List.length_map]
    congr 1
    exact List.filter_congr fun t _ ↦ by simp only [Function.comp_def, xor_drop]
  unfold Clause.holds
  dsimp only
  split_ifs with h
  · rw [xor_drop]
  · rw [hf, ht]

theorem fires_dropRule (D : List ℕ) (σ : ℕ → Bool) (r : Rule) :
    (dropRule D r).fires σ = r.fires (selD D σ) := by
  unfold Rule.fires dropRule
  rw [List.all_map]
  congr 1
  funext c
  exact holds_drop D σ c

theorem evalRules_dropRule (D : List ℕ) (rs : List Rule) (σ : ℕ → Bool) (i : ℕ) :
    evalRules (rs.map (dropRule D)) σ i = evalRules rs (selD D σ) i := by
  rw [evalRules_eq_sum, evalRules_eq_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  simp only [Function.comp_apply, fires_dropRule]
  rfl

theorem deltaAt_map_pair (l : List ℕ) (g : ℕ → ℤ) (i : ℕ) :
    deltaAt (l.map fun e ↦ (e, g e)) i = (l.map fun e ↦ if i = e then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, deltaAt_cons, ih, List.map_cons, List.sum_cons]
    by_cases h : a = i
    · subst h; simp
    · simp [h, Ne.symm h]

theorem evalRules_fixRule (F : List ℕ) (σ : ℕ → Bool) (i : ℕ) :
    evalRules [fixRule F] σ i = (F.getD i 0 : ℤ) := by
  rw [evalRules_singleton]
  have hf : (fixRule F).fires σ = true := by simp [fixRule, Rule.const, Rule.fires]
  simp only [hf, ↓reduceIte]
  simp only [fixRule, Rule.const]
  rw [deltaAt_map_pair, sum_map_ite_eq List.nodup_range]
  by_cases hi : i < F.length
  · simp [hi]
  · simp [hi]

variable {N : Net} {E : List ℕ} {mk : Option ℕ} {F : List ℕ}

theorem partNet_realize (σ : ℕ → Bool) (i : ℕ) :
    (partNet N E mk F).realize σ i =
      N.realize (selD (dropped N E) σ) i + (F.getD i 0 : ℤ) := by
  simp only [realize, partNet, evalRules_append, evalRules_dropRule, evalRules_fixRule]

/-- Pointwise: the selection seen by the original network is the kept part of `σ`. -/
theorem selD_name (hnd : (N.incData.map (·.2.2.1)).Nodup) (σ : ℕ → Bool) {t : Inc × ℕ × ℕ × ℚ}
    (ht : t ∈ N.incData) :
    selD (dropped N E) σ t.2.2.1 = (E.contains t.1.edge && σ t.2.2.1) := by
  unfold selD
  by_cases hk : E.contains t.1.edge = true
  · have hk' : t.1.edge ∈ E := by simpa using hk
    have : t.2.2.1 ∉ dropped N E := by
      intro h
      obtain ⟨t', ht', heq⟩ := List.mem_map.1 h
      rw [List.mem_filter] at ht'
      have := List.inj_on_of_nodup_map hnd ht'.1 ht heq
      subst this
      simp [hk'] at ht'
    simp [hk', this]
  · have hk' : t.1.edge ∉ E := by simpa using hk
    have : t.2.2.1 ∈ dropped N E :=
      List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using hk⟩, rfl⟩
    simp [hk', this]

theorem selD_of_not_mem {D : List ℕ} (σ : ℕ → Bool) {s : ℕ} (hs : s ∉ D) : selD D σ s = σ s := by
  simp [selD, hs]

theorem dropped_sub (hA : N.Aligned) {s : ℕ} (hs : s ∈ dropped N E) : s ∈ N.ext := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
  rw [← incData_map_ext hA]
  exact List.mem_map_of_mem (List.mem_filter.1 ht).1

theorem countP_kept (hnd : (N.incData.map (·.2.2.1)).Nodup) (σ : ℕ → Bool)
    (q : Inc × ℕ × ℕ × ℚ → Bool) :
    N.incData.countP (fun t ↦ q t && selD (dropped N E) σ t.2.2.1) =
      (kept N E).countP fun t ↦ q t && σ t.2.2.1 := by
  rw [kept, List.countP_filter]
  exact List.countP_congr fun t ht ↦ by
    rw [selD_name hnd σ ht]
    cases E.contains t.1.edge <;> simp [Bool.and_comm]

theorem sum_kept {M : Type*} [AddCommMonoid M] (hnd : (N.incData.map (·.2.2.1)).Nodup)
    (σ : ℕ → Bool) (g : Inc × ℕ × ℕ × ℚ → M) :
    (N.incData.map fun t ↦ if selD (dropped N E) σ t.2.2.1 then g t else 0).sum =
      ((kept N E).map fun t ↦ if σ t.2.2.1 then g t else 0).sum := by
  have : ∀ l : List (Inc × ℕ × ℕ × ℚ), (∀ t ∈ l, t ∈ N.incData) →
      (l.map fun t ↦ if selD (dropped N E) σ t.2.2.1 then g t else 0).sum =
        ((l.filter fun t ↦ E.contains t.1.edge).map fun t ↦ if σ t.2.2.1 then g t else 0).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      have ih' := ih fun t ht ↦ hl t (List.mem_cons_of_mem _ ht)
      rw [List.map_cons, List.sum_cons, ih', selD_name hnd σ (hl a List.mem_cons_self)]
      by_cases hk : a.1.edge ∈ E
      · simp [hk]
      · simp [hk]
  exact this _ fun _ h ↦ h

theorem names_nodup (hN : N.WF) : (N.incData.map (·.2.2.1)).Nodup := by
  rw [incData_map_ext hN.aligned]
  exact hN.nodup_ext

theorem not_mem_dropped_of_aux (hN : N.WF) {s : ℕ} (hs : s ∈ N.aux) : s ∉ dropped N E := by
  intro h
  have := dropped_sub hN.aligned h
  exact (List.nodup_append.1 hN.2.2.2.2.2.2.2).2.2 s hs s this rfl

theorem partNet_evenSel (hN : N.WF) (σ : ℕ → Bool) :
    (partNet N E mk F).EvenSel σ ↔ N.EvenSel (selD (dropped N E) σ) := by
  have hA := hN.aligned
  have hnd := names_nodup hN
  have key : ∀ y, (((partNet N E mk F).H.edges.zip (partNet N E mk F).aux).filter
        fun p ↦ (p.1.1 == y || p.1.2 == y) && σ p.2).length +
      (((partNet N E mk F).att.zip (partNet N E mk F).ext).filter
        fun p ↦ p.1 == y && σ p.2).length =
      ((N.H.edges.zip N.aux).filter
        fun p ↦ (p.1.1 == y || p.1.2 == y) && selD (dropped N E) σ p.2).length +
      ((N.att.zip N.ext).filter fun p ↦ p.1 == y && selD (dropped N E) σ p.2).length := by
    intro y
    congr 1
    · simp only [partNet]
      congr 1
      refine List.filter_congr fun p hp ↦ ?_
      rw [selD_of_not_mem σ (not_mem_dropped_of_aux hN (List.of_mem_zip hp).2)]
    · simp only [partNet]
      rw [List.zip_map', ← incData_map_att_ext hA, List.filter_map, List.filter_map,
        List.length_map, List.length_map, ← List.countP_eq_length_filter,
        ← List.countP_eq_length_filter]
      have := countP_kept (E := E) hnd σ (fun t ↦ t.2.1 == y)
      simp only [Function.comp_def]
      rw [this]
  unfold EvenSel
  exact forall₂_congr fun y _ ↦ by rw [key]

theorem partNet_oddAt (hN : N.WF) (σ : ℕ → Bool) (v : ℕ) :
    (partNet N E mk F).OddAt σ v ↔ N.OddAt (selD (dropped N E) σ) v := by
  have hnd := names_nodup hN
  unfold OddAt
  simp only [partNet]
  rw [List.zip_map', ← incData_map_inc_ext hN.aligned, List.filter_map, List.filter_map,
    List.length_map, List.length_map, ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter]
  have := countP_kept (E := E) hnd σ (fun t ↦ t.1.port == v)
  simp only [Function.comp_def]
  rw [this]

theorem sum_map_sub' {α : Type*} (l : List α) (f g : α → ℚ) :
    (l.map fun t ↦ f t - g t).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The correction of the marked incidence. -/
def corr (N : Net) (E : List ℕ) (mk : Option ℕ) (σ : ℕ → Bool) : ℚ :=
  ((kept N E).map fun t ↦ if σ t.2.2.1 then (if mk = some t.2.2.1 then 1 else 0) else 0).sum

theorem partNet_cost (hN : N.WF) (σ : ℕ → Bool) :
    (partNet N E mk F).cost σ =
      N.cost (selD (dropped N E) σ) + (F.sum : ℚ) - corr N E mk σ := by
  have hA := hN.aligned
  have hnd := names_nodup hN
  unfold cost corr
  simp only [partNet]
  have e1 : ((N.aux.zip N.cAux).map fun p ↦ if σ p.1 then p.2 else 0) =
      ((N.aux.zip N.cAux).map fun p ↦ if selD (dropped N E) σ p.1 then p.2 else 0) :=
    List.map_congr_left fun p hp ↦ by
      rw [selD_of_not_mem σ (not_mem_dropped_of_aux hN (List.of_mem_zip hp).1)]
  have e2 : ((N.ext.zip N.cExt).map fun p ↦ if selD (dropped N E) σ p.1 then p.2 else 0).sum =
      ((kept N E).map fun t ↦ if σ t.2.2.1 then t.2.2.2 else 0).sum := by
    rw [← incData_map_ext_cExt hA, List.map_map]
    exact sum_kept hnd σ (fun t ↦ t.2.2.2)
  have e3 : (((kept N E).map (·.2.2.1)).zip ((kept N E).map fun t ↦
      if mk = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2)).map
        (fun p ↦ if σ p.1 then p.2 else 0) =
      (kept N E).map fun t ↦ (if σ t.2.2.1 then t.2.2.2 else 0) -
        (if σ t.2.2.1 then (if mk = some t.2.2.1 then 1 else 0) else 0) := by
    rw [List.zip_map', List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs <;> ring
  rw [e1, e2, e3, sum_map_sub']
  ring

theorem partNet_value :
    (partNet N E mk F).value = N.c0 + (F.sum : ℚ) + 2 / 3 * (N.cAux.sum +
      ((kept N E).map fun t ↦ if mk = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2).sum) := rfl

theorem mem_incData_of_kept {t : Inc × ℕ × ℕ × ℚ} (ht : t ∈ kept N E) : t ∈ N.incData :=
  (List.mem_filter.1 ht).1

theorem partNet_wf (hN : N.WF) : (partNet N E mk F).WF := by
  have hA := hN.aligned
  have he := hN.ext_eq
  obtain ⟨hH, h1, h2, -, -, h6, -, h8⟩ := hN
  refine ⟨hH, h1, h2, by simp [partNet], by simp [partNet], fun a ha ↦ ?_, ?_, ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    have : t.2.1 ∈ N.att := by
      rw [← incData_map_att hA]
      exact List.mem_map_of_mem (mem_incData_of_kept ht)
    exact h6 _ this
  · simp only [partNet, List.map_map]
    exact List.map_congr_left fun t ht ↦ incData_ext hA he t (mem_incData_of_kept ht)
  · simp only [partNet]
    refine List.Sublist.nodup ?_ h8
    refine List.Sublist.append_left ?_ _
    rw [← incData_map_ext hA]
    exact List.filter_sublist.map _

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun i ↦ l.getD i 0) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp [List.getElem?_eq_getElem h2]

theorem size_mult {G : MGraph} {l : List ℕ} (hl : l.length = G.edges.length) :
    G.size (G.mult l) = l.sum := by
  unfold MGraph.size MGraph.mult
  rw [sum_fin_eq (L := List.range G.edges.length) List.nodup_range
    (fun i hi ↦ List.mem_range.1 hi) (fun i ↦ l.getD i 0) fun i hi ↦ by
      rw [List.mem_range, not_lt, ← hl] at hi
      exact List.getD_eq_default _ _ hi, ← hl, map_getD_range]

/-- **Soundness of a part network**: from the soundness of the piece, a bound for the marked
incidence, and a fixed multiset that is even, lies inside the piece and the extra vertices `Wf`,
and links every extra vertex to the piece. -/
theorem partNet_sound {Gx : MGraph} {W Wf : List ℕ} (hN : N.WF) (hS : N.Sound Gx W)
    (hinc : IncOK Gx W N.inc)
    (hcost : ∀ σ, N.EvenSel (selD (dropped N E) σ) →
      (Gx.size (N.realizeOn Gx (selD (dropped N E) σ)) : ℚ) ≤
        N.cost (selD (dropped N E) σ) - corr N E mk σ)
    (hFlen : F.length = Gx.edges.length)
    (hFeven : ∀ v, Even (Gx.degOf (Gx.mult F) v))
    (hFin : ∀ e, 0 < Gx.mult F e → (Gx.ends e).1 ∈ W ++ Wf ∧ (Gx.ends e).2 ∈ W ++ Wf)
    (hFconn : ∀ v ∈ Wf, ∃ w ∈ W, Gx.Linked (fun e ↦ 0 < Gx.mult F e) v w)
    (hdisj : ∀ v ∈ Wf, v ∉ W) :
    (partNet N E mk F).Sound Gx (W ++ Wf) := by
  intro σ hσ
  have hστ := (partNet_evenSel hN σ).1 hσ
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hS _ hστ
  have hR := partNet_realize (N := N) (E := E) (mk := mk) (F := F) σ
  have hon : (partNet N E mk F).realizeOn Gx σ =
      N.realizeOn Gx (selD (dropped N E) σ) + Gx.mult F := by
    funext e
    simp only [realizeOn, hR, Pi.add_apply, MGraph.mult]
    rw [Int.toNat_add (h1 _) (by positivity)]
    simp
  have hsub : ∀ e, 0 < Gx.mult F e →
      0 < (N.realizeOn Gx (selD (dropped N E) σ) + Gx.mult F) e := fun e he ↦ by
    simp only [Pi.add_apply]; omega
  have hsub' : ∀ e, 0 < N.realizeOn Gx (selD (dropped N E) σ) e →
      0 < (N.realizeOn Gx (selD (dropped N E) σ) + Gx.mult F) e := fun e he ↦ by
    simp only [Pi.add_apply]; omega
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun e he ↦ ?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [hR]; have := h1 i; positivity
  · rw [hR, h2 i hi, List.getD_eq_default _ _ (by omega)]; simp
  · rw [hon, Pi.add_apply] at he
    by_cases h : 0 < N.realizeOn Gx (selD (dropped N E) σ) e
    · obtain ⟨a, b⟩ := h3 e h
      exact ⟨List.mem_append_left _ a, List.mem_append_left _ b⟩
    · exact hFin e (by omega)
  · rw [hon]
    have hW : ∀ u ∈ W ++ Wf, ∃ w ∈ W, Gx.Linked (fun e ↦
        0 < (N.realizeOn Gx (selD (dropped N E) σ) + Gx.mult F) e) u w := by
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact ⟨u, hu, Linked.refl _ _⟩
      · obtain ⟨w, hw, hl⟩ := hFconn u hu
        exact ⟨w, hw, hl.mono hsub⟩
    intro u hu v hv
    obtain ⟨a, ha, hua⟩ := hW u hu
    obtain ⟨b, hb, hvb⟩ := hW v hv
    exact hua.trans (((h4 a ha b hb).mono hsub').trans hvb.symm)
  · rw [hon, MGraph.degOf_add, partNet_oddAt hN]
    obtain ⟨k, hk⟩ := hFeven v
    rcases List.mem_append.1 hv with hv | hv
    · rw [← h5 v hv]; omega
    · have hz : Gx.degOf (N.realizeOn Gx (selD (dropped N E) σ)) v = 0 :=
        degOf_eq_zero_iff.2 fun e hie ↦ by
          by_contra hpos
          obtain ⟨a, b⟩ := h3 e (Nat.pos_of_ne_zero hpos)
          rcases hie with h | h
          · exact hdisj v hv (h ▸ a)
          · exact hdisj v hv (h ▸ b)
      have hodd : ¬ N.OddAt (selD (dropped N E) σ) v := by
        unfold OddAt
        rw [List.filter_eq_nil_iff.2 fun p hp ↦ ?_]
        · simp
        · have := (hinc.2 p.1 (List.of_mem_zip hp).1).2.1
          have hne : p.1.port ≠ v := fun h ↦ hdisj v hv (h ▸ this)
          simp [hne]
      rw [hz]
      constructor
      · intro h; omega
      · intro h; exact absurd h hodd
  · rw [hon, MGraph.size_add, size_mult hFlen, partNet_cost hN]
    have := hcost σ hστ
    push_cast
    linarith

end Part

/-! ### Small graph lemmas -/

section GraphHelp

variable {K : MGraph}

theorem linked_edge {T : ℕ → Prop} {i : ℕ} (hi : i < K.edges.length) (hT : T i) :
    K.Linked (fun e ↦ T e.val) K.edges[i].1 K.edges[i].2 :=
  Relation.EqvGen.rel _ _ ⟨⟨i, hi⟩, hT, rfl⟩

theorem linked_of_mem {P : ℕ × ℕ → Prop} {x y : ℕ} (h : (x, y) ∈ K.edges) (hP : P (x, y)) :
    K.Linked (fun e ↦ P (K.ends e)) x y := by
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
  have := linked_edge (K := K) (T := fun i ↦ P (K.edges.getD i (0, 0))) hi
    (by rw [List.getD_eq_getElem _ _ hi, he]; exact hP)
  rw [he] at this
  refine this.mono fun e he' ↦ ?_
  rwa [getD_edges_val] at he'

/-- Linkage in a graph whose edges are a prefix of the edges of another. -/
theorem linked_prefix {G : MGraph} {L : List (ℕ × ℕ)} (hK : K.edges = G.edges ++ L)
    {T : ℕ → Prop} {x y : ℕ} (h : G.Linked (fun e ↦ T e.val) x y) :
    K.Linked (fun e ↦ T e.val) x y := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, hends⟩ := hab
    have hlt : e.val < K.edges.length := by rw [hK, List.length_append]; omega
    refine Relation.EqvGen.rel _ _ ⟨⟨e.val, hlt⟩, he, ?_⟩
    rw [← hends, ← getD_edges_val, ← getD_edges_val]
    simp only [hK]
    rw [List.getD_append _ _ _ _ e.isLt]
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem linked_val {G : MGraph} {f : G.Edge} {x y : ℕ} (h : G.Linked (fun e ↦ e ≠ f) x y) :
    G.Linked (fun e ↦ e.val ≠ f.val) x y :=
  h.mono fun _ he h' ↦ he (Fin.ext h')

theorem linked_true {G : MGraph} {S : G.Edge → Prop} {x y : ℕ} (h : G.Linked S x y) :
    G.Linked (fun e ↦ (fun _ ↦ True) e.val) x y :=
  h.mono fun _ _ ↦ trivial

theorem two_le_length {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  have : [a, b].Subperm l :=
    (by simp [hab] : [a, b].Nodup).subperm fun x hx ↦ by
      rcases List.mem_pair.1 hx with rfl | rfl <;> assumption
  simpa using this.length_le

/-- **The closure of a network without bridges**: connected auxiliary graph, at least two
incidences, and every auxiliary edge either not a bridge or with both ends attached. -/
theorem closeAt_noBridge' {M : Net} (hW : M.WF) (hc : M.H.IsConnected) (h2 : 2 ≤ M.att.length)
    (hf : ∀ f : M.H.Edge, M.H.Linked (fun e ↦ e ≠ f) (M.H.ends f).1 (M.H.ends f).2 ∨
      ((M.H.ends f).1 ∈ M.att ∧ (M.H.ends f).2 ∈ M.att)) :
    M.closeAt.NoBridge := by
  have hK : M.closeAt.edges = M.H.edges ++ M.att.map fun a ↦ (a, M.root) := rfl
  have hroot : ∀ j (hj : j < M.att.length) (T : ℕ → Prop), T (M.H.edges.length + j) →
      M.closeAt.Linked (fun e ↦ T e.val) M.att[j] M.root := by
    intro j hj T hT
    have hlt : M.H.edges.length + j < M.closeAt.edges.length := by
      rw [hK, List.length_append, List.length_map]; omega
    have := linked_edge (K := M.closeAt) (T := T) hlt hT
    have he : M.closeAt.edges[M.H.edges.length + j] = (M.att[j], M.root) := by
      simp only [hK]
      rw [List.getElem_append_right (by omega)]
      simp
    rwa [he] at this
  intro f
  suffices h : M.closeAt.Linked (fun e ↦ (fun i ↦ i ≠ f.val) e.val)
      (M.closeAt.ends f).1 (M.closeAt.ends f).2 from
    h.mono fun e h h' ↦ h (by rw [h'])
  have hK' : ∀ i, M.closeAt.edges.getD i (0, 0) =
      (M.H.edges ++ M.att.map fun a ↦ (a, M.root)).getD i (0, 0) := fun i ↦ by rw [hK]
  by_cases hf' : f.val < M.H.edges.length
  · have hends : M.closeAt.ends f = M.H.ends ⟨f.val, hf'⟩ := by
      rw [← getD_edges_val, hK', List.getD_append _ _ _ _ hf']
      exact getD_edges_val (G := M.H) ⟨f.val, hf'⟩
    rw [hends]
    rcases hf ⟨f.val, hf'⟩ with h | ⟨h1, h2'⟩
    · exact linked_prefix hK (T := fun i ↦ i ≠ f.val) (linked_val h)
    · obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.1 h1
      obtain ⟨j', hj2, hj2'⟩ := List.mem_iff_getElem.1 h2'
      rw [← hj', ← hj2']
      exact (hroot j hj (fun i ↦ i ≠ f.val) (by omega)).trans
        (hroot j' hj2 (fun i ↦ i ≠ f.val) (by omega)).symm
  · have hj : f.val - M.H.edges.length < M.att.length := by
      have := f.isLt
      have hlen : M.closeAt.edges.length = M.H.edges.length + M.att.length := by
        rw [hK, List.length_append, List.length_map]
      omega
    have hends : M.closeAt.ends f = (M.att[f.val - M.H.edges.length], M.root) := by
      rw [← getD_edges_val, hK', List.getD_append_right _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    rw [hends]
    obtain ⟨j', hj', hjj⟩ : ∃ j' < M.att.length, j' ≠ f.val - M.H.edges.length :=
      ⟨if f.val - M.H.edges.length = 0 then 1 else 0, by split_ifs <;> omega,
        by split_ifs <;> omega⟩
    have hv : M.att[f.val - M.H.edges.length] ∈ M.H.verts :=
      hW.2.2.2.2.2.1 _ (List.getElem_mem _)
    have hv' : M.att[j'] ∈ M.H.verts := hW.2.2.2.2.2.1 _ (List.getElem_mem _)
    have hl := linked_prefix hK (T := fun i ↦ i < M.H.edges.length)
      ((hc _ hv _ hv').mono fun e _ ↦ e.isLt)
    exact (hl.mono fun e h ↦ by omega).trans (hroot j' hj' (fun i ↦ i ≠ f.val) (by omega))

end GraphHelp


/-! ### Lifting linkage from the subdivision -/

section Lift

variable {Q : MGraph}

/-- **Lifting linkage** from the subdivision of `Q` to any equivalence `L` on the vertices of a
picture, where member `w` is pictured by the vertices `vOf w`: if each picture is linked and the
pictures of the two ends of every edge node meet `L`, linked members have linked pictures. -/
theorem lift_lk {X : ℕ → Prop} {L : ℕ → ℕ → Prop} (hL : Equivalence L) (vOf : ℕ → ℕ → Prop)
    (hin : ∀ w, X (2 * w) → ∀ x x', vOf w x → vOf w x' → L x x')
    (hedge : ∀ k v v', X (2 * k + 1) → X (2 * v) → X (2 * v') → IsEnd Q v k → IsEnd Q v' k →
      v ≠ v' → ∃ x x', vOf v x ∧ vOf v' x' ∧ L x x')
    {a b : ℕ} (hab : Lk Q X (2 * a) (2 * b)) (ha : X (2 * a)) :
    ∀ x y, vOf a x → vOf b y → L x y := by
  have key : ∀ n, Lk Q X n (2 * b) → X n →
      (∀ w, n = 2 * w → ∀ x y, vOf w x → vOf b y → L x y) ∧
      (∀ k, n = 2 * k + 1 → ∀ w, IsEnd Q w k → X (2 * w) → ∀ x y, vOf w x → vOf b y → L x y) := by
    intro n hn
    induction hn using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hXn
      refine ⟨fun w hw x y hx hy ↦ ?_, fun k hk ↦ absurd hk (by omega)⟩
      have : w = b := by omega
      subst this
      exact hin w hXn x y hx hy
    | head hnm _ ih =>
      intro hXn
      obtain ⟨-, hXm, hsa⟩ := hnm
      have ih' := ih hXm
      obtain ⟨e, w, hew, hc⟩ := sa_iff.1 hsa
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨fun w' hw' x y hx hy ↦ ?_, fun k hk ↦ absurd hk (by omega)⟩
        have : w' = w := by omega
        subst this
        exact ih'.2 e rfl w' hew hXn x y hx hy
      · refine ⟨fun w' hw' ↦ absurd hw' (by omega), fun k hk w' hw'k hXw' x y hx hy ↦ ?_⟩
        have : k = e := by omega
        subst this
        by_cases hww : w' = w
        · subst hww; exact ih'.1 w' rfl x y hx hy
        · obtain ⟨x₀, x₁, hx₀, hx₁, hL01⟩ := hedge k w' w hXn hXw' hXm hw'k hew hww
          exact hL.trans (hin w' hXw' x x₀ hx hx₀) (hL.trans hL01 (ih'.1 w rfl x₁ y hx₁ hy))
  exact (key _ hab ha).1 a rfl

theorem nbr_edge {v x : ℕ} (h : SA Q (2 * v) x) :
    ∃ k, x = 2 * k + 1 ∧ IsEnd Q v k := by
  obtain ⟨e, w, hew, hc⟩ := sa_iff.1 h
  rcases hc with ⟨h1, rfl⟩ | ⟨h1, -⟩
  · obtain rfl : w = v := by omega
    exact ⟨e, rfl, hew⟩
  · omega

/-- A reached vertex other than the root has two reached edges. -/
theorem two_edges {ρ : ℕ} {R : List ℕ} (hR : RInv Q ρ R) {v : ℕ} (hv : 2 * v ∈ R) (hvρ : v ≠ ρ) :
    ∃ k k', k ≠ k' ∧ IsEnd Q v k ∧ IsEnd Q v k' ∧ 2 * k + 1 ∈ R ∧ 2 * k' + 1 ∈ R := by
  obtain ⟨x, hx, hxR⟩ := (hR.conn2.1 _ _ hv hR.root).exists_nbr hv (by omega)
  obtain ⟨k, rfl, hk⟩ := nbr_edge hx
  have hl := hR.conn2.2 (2 * k + 1) _ _ (show 2 * v ∈ R ∧ 2 * v ≠ 2 * k + 1 from ⟨hv, by omega⟩)
    (show 2 * ρ ∈ R ∧ 2 * ρ ≠ 2 * k + 1 from ⟨hR.root, by omega⟩)
  obtain ⟨y, hy, hyR, hyne⟩ := hl.exists_nbr ⟨hv, by omega⟩ (by omega)
  obtain ⟨k', rfl, hk'⟩ := nbr_edge hy
  exact ⟨k, k', fun h ↦ hyne (by rw [h]), hk, hk', hxR, hyR⟩

end Lift

/-! ### Tops of the forest -/

section Tops

variable {T0 : List ℕ} {F : List (ℕ × ℕ × ℕ)}

/-- Every vertex of the forest has a top: a step from `T0` with the same anchor. -/
theorem anchor_top (hnd : (F.map (·.2.2)).Nodup)
    (hpar : ∀ i (hi : i < F.length), F[i].2.1 ∈ T0 ∨ F[i].2.1 ∈ (F.take i).map (·.2.2)) :
    ∀ i (hi : i < F.length), ∃ j, ∃ hj : j < F.length, F[j].2.1 ∈ T0 ∧
      anchor T0 F F[j].2.2 = (F[j].2.1, F[j].2.2) ∧
      anchor T0 F F[i].2.2 = (F[j].2.1, F[j].2.2) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases anchor_spec hnd hpar hi with ⟨h, h'⟩ | ⟨-, j, hj, -, h'⟩
    · exact ⟨i, hi, h, h', h'⟩
    · obtain ⟨j', hj', h1, h2, h3⟩ := ih j hj (by omega)
      exact ⟨j', hj', h1, h2, h'.symm.trans h3⟩

end Tops

/-! ### The block -/

section Block

variable {Gx : MGraph} {bi : BlockIn}

/-- A default kid. -/
def dKid : Kid := ⟨[], [], ⟨.A, Net.zero, [], [], []⟩⟩

/-- The kid with index `u`. -/
def kd (bi : BlockIn) (u : ℕ) : Kid := bi.kids.getD u dKid

/-- The host edge of the quotient edge `k`. -/
def he (bi : BlockIn) (k : ℕ) : ℕ := bi.edges.getD k 0

/-- The vertices of the member `a` of the block (`0` the parent, `u + 1` kid `u`). -/
def memV (bi : BlockIn) (a : ℕ) : List ℕ := if a = 0 then bi.par else (kd bi (a - 1)).V

theorem kd_eq {u : ℕ} (hu : u < bi.kids.length) : kd bi u = bi.kids[u] :=
  List.getD_eq_getElem _ _ hu

theorem kd_mem {u : ℕ} (hu : u < bi.kids.length) : kd bi u ∈ bi.kids := by
  rw [kd_eq hu]; exact List.getElem_mem _

theorem he_mem {k : ℕ} (hk : k < bi.edges.length) : he bi k ∈ bi.edges := by
  rw [he, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

namespace OKF

variable (h : bi.OK Gx)
include h

theorem kid {u : ℕ} (hu : u < bi.kids.length) :
    (kd bi u).V ≠ [] ∧ (kd bi u).V ⊆ (kd bi u).W ∧ (kd bi u).W ⊆ Gx.verts ∧
      (kd bi u).res.Valid Gx (kd bi u).W ∧
      ((kd bi u).res.net.inc.map Inc.edge).Perm (bi.edges.filter fun i ↦
        decide ((Gx.edges.getD i (0, 0)).1 ∈ (kd bi u).V ∨
          (Gx.edges.getD i (0, 0)).2 ∈ (kd bi u).V)) ∧
      ∀ e : Gx.Edge, ((Gx.ends e).1 ∈ (kd bi u).W ↔ (Gx.ends e).2 ∉ (kd bi u).W) →
        e.val ∈ bi.edges :=
  h.2.2.2.2.1 _ (kd_mem hu)

theorem edge {i : ℕ} (hi : i ∈ bi.edges) :
    i < Gx.edges.length ∧ (Gx.edges.getD i (0, 0)).1 ∈ bi.par ++ bi.kids.flatMap Kid.V ∧
      (Gx.edges.getD i (0, 0)).2 ∈ bi.par ++ bi.kids.flatMap Kid.V ∧
      bi.memberOf (Gx.edges.getD i (0, 0)).1 ≠ bi.memberOf (Gx.edges.getD i (0, 0)).2 :=
  h.2.2.2.2.2.2.1 i hi

theorem W_eq {u u' : ℕ} (hu : u < bi.kids.length) (hu' : u' < bi.kids.length) {x : ℕ}
    (hx : x ∈ (kd bi u).W) (hx' : x ∈ (kd bi u').W) : u = u' := by
  have hnd := (List.nodup_append.1 h.2.2.2.1).2.1
  rw [List.nodup_flatMap, List.pairwise_iff_getElem] at hnd
  rw [kd_eq hu] at hx
  rw [kd_eq hu'] at hx'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hnd.2 u u' hu hu' hlt hx hx'
  · exact hnd.2 u' u hu' hu hlt hx' hx

theorem par_W {u : ℕ} (hu : u < bi.kids.length) {x : ℕ} (hx : x ∈ bi.par) :
    x ∉ (kd bi u).W := fun hW ↦
  (List.nodup_append.1 h.2.2.2.1).2.2 x hx x
    (List.mem_flatMap.2 ⟨kd bi u, kd_mem hu, hW⟩) rfl

theorem V_W {u : ℕ} (hu : u < bi.kids.length) {x : ℕ} (hx : x ∈ (kd bi u).V) :
    x ∈ (kd bi u).W := (OKF.kid h hu).2.1 hx

theorem memberOf_V {u : ℕ} (hu : u < bi.kids.length) {x : ℕ} (hx : x ∈ (kd bi u).V) :
    bi.memberOf x = u + 1 := by
  have hxp : x ∉ bi.par := fun hp ↦ OKF.par_W h hu hp (OKF.V_W h hu hx)
  simp only [BlockIn.memberOf, hxp, ↓reduceIte, Nat.add_right_cancel_iff]
  rw [List.findIdx_eq hu]
  refine ⟨by rw [← kd_eq hu]; simpa using hx, fun j hj ↦ ?_⟩
  have hj' : j < bi.kids.length := by omega
  by_contra hc
  have : x ∈ (kd bi j).V := by rw [kd_eq hj']; simpa using hc
  have := OKF.W_eq h hj' hu (OKF.V_W h hj' this) (OKF.V_W h hu hx)
  omega

omit h in
theorem memberOf_par {x : ℕ} (hx : x ∈ bi.par) : bi.memberOf x = 0 := by
  simp [BlockIn.memberOf, hx]

theorem mem_memV {x : ℕ} (hx : x ∈ bi.par ++ bi.kids.flatMap Kid.V) :
    bi.memberOf x ≤ bi.kids.length ∧ x ∈ memV bi (bi.memberOf x) := by
  rcases List.mem_append.1 hx with hx | hx
  · rw [OKF.memberOf_par hx]; simp [memV, hx]
  · obtain ⟨k, hk, hxk⟩ := List.mem_flatMap.1 hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hk
    rw [← kd_eq hu] at hxk
    rw [OKF.memberOf_V h hu hxk]
    exact ⟨by omega, by simpa [memV] using hxk⟩

theorem memberOf_memV {a x : ℕ} (ha : a ≤ bi.kids.length) (hx : x ∈ memV bi a) :
    bi.memberOf x = a := by
  unfold memV at hx
  split_ifs at hx with h0
  · rw [h0]; exact OKF.memberOf_par hx
  · have := OKF.memberOf_V h (u := a - 1) (by omega) hx
    omega

/-- The facts on an incidence of a kid: a block edge from the kid's vertices to another
member. -/
theorem inc_info {u : ℕ} (hu : u < bi.kids.length) {j : Inc} (hj : j ∈ (kd bi u).res.net.inc) :
    j.edge ∈ bi.edges ∧ j.port ∈ (kd bi u).V ∧ j.far ∈ bi.par ++ bi.kids.flatMap Kid.V ∧
      bi.memberOf j.far ≠ u + 1 ∧ bi.memberOf j.port = u + 1 ∧
      (Gx.edges.getD j.edge (0, 0) = (j.port, j.far) ∨
        Gx.edges.getD j.edge (0, 0) = (j.far, j.port)) := by
  obtain ⟨-, -, -, hval, hperm, -⟩ := OKF.kid h hu
  have hje : j.edge ∈ bi.edges := by
    have := hperm.subset (List.mem_map_of_mem hj)
    exact (List.mem_filter.1 this).1
  obtain ⟨-, he1, he2, hne⟩ := OKF.edge h hje
  obtain ⟨-, -, hinc, -⟩ := hval
  obtain ⟨-, hport, hfar, hends⟩ := hinc.2 j hj
  have hpV : j.port ∈ bi.par ++ bi.kids.flatMap Kid.V ∧
      j.far ∈ bi.par ++ bi.kids.flatMap Kid.V := by
    rcases hends with h' | h' <;> rw [h'] at he1 he2 <;> exact ⟨by assumption, by assumption⟩
  have hpu : j.port ∈ (kd bi u).V := by
    obtain ⟨hm, hmem⟩ := OKF.mem_memV h hpV.1
    unfold memV at hmem
    split_ifs at hmem with h0
    · exact absurd hport (OKF.par_W h hu hmem)
    · have hW := OKF.V_W h (u := bi.memberOf j.port - 1) (by omega) hmem
      rwa [← OKF.W_eq h hu (by omega) hport hW] at hmem
  have hmp := OKF.memberOf_V h hu hpu
  refine ⟨hje, hpu, hpV.2, fun hf ↦ ?_, hmp, hends⟩
  rcases hends with h' | h' <;> rw [h'] at hne <;> simp only at hne <;> omega

theorem edges_nodup : bi.edges.Nodup := h.2.2.2.2.2.1

theorem idx_he {k : ℕ} (hk : k < bi.edges.length) : bi.edges.idxOf (he bi k) = k := by
  rw [he, List.getD_eq_getElem _ _ hk]
  exact (OKF.edges_nodup h).idxOf_getElem k hk

omit h in
theorem he_idx {e : ℕ} (he' : e ∈ bi.edges) : he bi (bi.edges.idxOf e) = e := by
  rw [he, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 he'), List.getElem_idxOf]

omit h in
theorem idx_lt {e : ℕ} (he' : e ∈ bi.edges) : bi.edges.idxOf e < bi.edges.length :=
  List.idxOf_lt_length_iff.2 he'

omit h in
theorem idx_inj {e e' : ℕ} (he' : e ∈ bi.edges) (he'' : e' ∈ bi.edges)
    (hh : bi.edges.idxOf e = bi.edges.idxOf e') : e = e' := by
  rw [← he_idx he', ← he_idx he'', hh]

omit h in
theorem quot_len : (bi.quot Gx).edges.length = bi.edges.length := by simp [BlockIn.quot]

omit h in
theorem qe_quot {k : ℕ} (hk : k < bi.edges.length) :
    qe (bi.quot Gx) k = (bi.memberOf (Gx.edges.getD (he bi k) (0, 0)).1,
      bi.memberOf (Gx.edges.getD (he bi k) (0, 0)).2) := by
  simp only [qe, BlockIn.quot]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, he,
    List.getD_eq_getElem _ _ hk]

theorem quot_wf : (bi.quot Gx).WF := by
  refine ⟨List.nodup_range, fun p hp ↦ ?_⟩
  simp only [BlockIn.quot, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨-, h1, h2, hne⟩ := OKF.edge h hi
  have m1 := (OKF.mem_memV h h1).1
  have m2 := (OKF.mem_memV h h2).1
  refine ⟨?_, ?_, hne⟩ <;> simp only [BlockIn.quot, List.mem_range] <;> omega

/-- The incidence `j` of kid `u` is the quotient edge `idxOf j.edge` from `u + 1` to the member
of its far end. -/
theorem inc_joins {u : ℕ} (hu : u < bi.kids.length) {j : Inc}
    (hj : j ∈ (kd bi u).res.net.inc) :
    bi.edges.idxOf j.edge < bi.edges.length ∧ he bi (bi.edges.idxOf j.edge) = j.edge ∧
      Ears.Joins (qe (bi.quot Gx)) (bi.edges.idxOf j.edge) (u + 1) (bi.memberOf j.far) ∧
      IsEnd (bi.quot Gx) (u + 1) (bi.edges.idxOf j.edge) := by
  obtain ⟨hje, -, -, -, hmp, hends⟩ := OKF.inc_info h hu hj
  have hk := idx_lt hje
  have hq := qe_quot (Gx := Gx) hk
  rw [he_idx hje] at hq
  have hJ : Ears.Joins (qe (bi.quot Gx)) (bi.edges.idxOf j.edge) (u + 1) (bi.memberOf j.far) := by
    unfold Ears.Joins
    rcases hends with h' | h' <;> rw [h'] at hq <;> simp only at hq <;> rw [hq, hmp]
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨hk, he_idx hje, hJ, quot_len (Gx := Gx) ▸ hk, ?_⟩
  rcases hJ with h' | h' <;> simp [h']

/-- An edge at kid `u` in the quotient is one of its incidences. -/
theorem inc_of_end {u k : ℕ} (hu : u < bi.kids.length) (hk : IsEnd (bi.quot Gx) (u + 1) k) :
    ∃ j ∈ (kd bi u).res.net.inc, j.edge = he bi k := by
  obtain ⟨hkl, hk'⟩ := hk
  rw [quot_len] at hkl
  obtain ⟨-, -, -, -, hperm, -⟩ := OKF.kid h hu
  obtain ⟨-, h1, h2, -⟩ := OKF.edge h (he_mem hkl)
  rw [qe_quot hkl] at hk'
  simp only at hk'
  have hV : (Gx.edges.getD (he bi k) (0, 0)).1 ∈ (kd bi u).V ∨
      (Gx.edges.getD (he bi k) (0, 0)).2 ∈ (kd bi u).V := by
    rcases hk' with hk' | hk'
    · have := (OKF.mem_memV h h1).2
      rw [hk'] at this
      exact Or.inl (by simpa [memV] using this)
    · have := (OKF.mem_memV h h2).2
      rw [hk'] at this
      exact Or.inr (by simpa [memV] using this)
  have := hperm.symm.subset (List.mem_filter.2 ⟨he_mem hkl, by simpa using hV⟩)
  obtain ⟨j, hj, hje⟩ := List.mem_map.1 this
  exact ⟨j, hj, hje⟩

theorem inc_len {u : ℕ} (hu : u < bi.kids.length) :
    (kd bi u).res.net.inc.length ≤ bi.edges.length := by
  obtain ⟨-, -, -, -, hperm, -⟩ := OKF.kid h hu
  have := hperm.length_eq
  rw [List.length_map] at this
  rw [this]
  exact List.length_filter_le _ _

theorem two_inc {u : ℕ} (hu : u < bi.kids.length) (hA : (kd bi u).res.ty ≠ .A) :
    2 ≤ (kd bi u).res.net.inc.length := by
  obtain ⟨-, -, -, hval, -, -⟩ := OKF.kid h hu
  obtain ⟨-, -, -, -, hty⟩ := hval
  revert hty
  cases hty' : (kd bi u).res.ty with
  | A => exact absurd hty' hA
  | S =>
    intro hty
    obtain ⟨a, b, -, -, -, -, -, hlen, -, ht, hf⟩ := hty
    rw [← hlen]
    exact two_le_length ht hf (by simp)
  | P =>
    intro hty
    obtain ⟨a, -, -, -, -, h2, -⟩ := hty
    exact h2

end OKF

/-! ### The data of the two stages -/

/-- The kid `u` has type `t`. -/
def isTy (bi : BlockIn) (t : PieceTy) (u : ℕ) : Bool := decide ((kd bi u).res.ty = t)

/-- The split data of kid `u`: its member and the quotient edges of its two sides. -/
def sData (bi : BlockIn) (u : ℕ) : ℕ × List ℕ × List ℕ :=
  (u + 1, (((kd bi u).res.net.inc.zip (kd bi u).res.side).filter fun p ↦ !p.2).map
      (fun p ↦ bi.edges.idxOf p.1.edge),
    (((kd bi u).res.net.inc.zip (kd bi u).res.side).filter fun p ↦ p.2).map
      (fun p ↦ bi.edges.idxOf p.1.edge))

/-- A default incidence. -/
def dInc : Inc := ⟨0, 0, 0⟩

/-- The edge node of incidence `i` of `N`. -/
def pNode (bi : BlockIn) (N : Net) (i : ℕ) : ℕ := 2 * bi.edges.idxOf (N.inc.getD i dInc).edge + 1

/-- The pair data of kid `u`: its member and its compatible pairs as pairs of edge nodes. -/
def pData (bi : BlockIn) (u : ℕ) : ℕ × List (ℕ × ℕ) :=
  (u + 1, (kd bi u).res.compat.map fun p ↦
    (pNode bi (kd bi u).res.net p.1, pNode bi (kd bi u).res.net p.2))

/-- The kids of type (S). -/
def sList (bi : BlockIn) : List ℕ := (List.range bi.kids.length).filter (isTy bi .S)

/-- The kids of type (P). -/
def pList (bi : BlockIn) : List ℕ := (List.range bi.kids.length).filter (isTy bi .P)

/-- The split data of the block. -/
def Sd (bi : BlockIn) : List (ℕ × List ℕ × List ℕ) := (sList bi).map (sData bi)

/-- The pair data of the block. -/
def Pd (bi : BlockIn) : List (ℕ × List (ℕ × ℕ)) := (pList bi).map (pData bi)

theorem mem_sList {u : ℕ} : u ∈ sList bi ↔ u < bi.kids.length ∧ (kd bi u).res.ty = .S := by
  simp [sList, isTy]

theorem mem_pList {u : ℕ} : u ∈ pList bi ↔ u < bi.kids.length ∧ (kd bi u).res.ty = .P := by
  simp [pList, isTy]

theorem zip_eq_of_edge {l : List Inc} {m : List Bool} (hnd : (l.map Inc.edge).Nodup)
    {p q : Inc × Bool} (hp : p ∈ l.zip m) (hq : q ∈ l.zip m) (h : p.1.edge = q.1.edge) :
    p = q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.1 hq
  simp only [List.getElem_zip] at h ⊢
  have hi2 : i < (l.map Inc.edge).length := by simp at hi ⊢; omega
  have hi2' : i' < (l.map Inc.edge).length := by simp at hi' ⊢; omega
  have := (hnd.getElem_inj_iff (hi := hi2) (hj := hi2')).1 (by simpa using h)
  subst this
  rfl

theorem inc_nodup (h : bi.OK Gx) {u : ℕ} (hu : u < bi.kids.length) :
    ((kd bi u).res.net.inc.map Inc.edge).Nodup :=
  (OKF.kid h hu).2.2.2.1.2.2.1.1

theorem sok (h : bi.OK Gx) {u : ℕ} (hu : u ∈ sList bi) : SOK (bi.quot Gx) 0 (sData bi u) := by
  obtain ⟨hu, hS⟩ := mem_sList.1 hu
  obtain ⟨-, -, -, hval, -, -⟩ := OKF.kid h hu
  obtain ⟨-, -, -, -, hty⟩ := hval
  rw [hS] at hty
  obtain ⟨a, b, -, -, -, -, -, hlen, -, ht, hf⟩ := hty
  have hnd := inc_nodup h hu
  have hzip : ∀ i (hi : i < (kd bi u).res.side.length),
      ((kd bi u).res.net.inc[i]'(by omega), (kd bi u).res.side[i]) ∈
        (kd bi u).res.net.inc.zip (kd bi u).res.side := by
    intro i hi
    have hi' : i < ((kd bi u).res.net.inc.zip (kd bi u).res.side).length := by simp; omega
    have := List.getElem_mem hi'
    rwa [List.getElem_zip] at this
  have hend : ∀ p ∈ (kd bi u).res.net.inc.zip (kd bi u).res.side,
      IsEnd (bi.quot Gx) (u + 1) (bi.edges.idxOf p.1.edge) :=
    fun p hp ↦ (OKF.inc_joins h hu (List.of_mem_zip hp).1).2.2.2
  refine ⟨by simp [sData], by simp [sData, BlockIn.quot]; omega, ?_, ?_, fun e he' ↦ ?_,
    fun e hee ↦ ?_, ?_⟩
  · obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 hf
    exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hzip i hi, by simp [hi']⟩))
  · obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.1 ht
    exact List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨hzip i hi, by simp [hi']⟩))
  · simp only [sData, List.mem_append, List.mem_map, List.mem_filter] at he'
    rcases he' with ⟨p, ⟨hp, -⟩, rfl⟩ | ⟨p, ⟨hp, -⟩, rfl⟩ <;> exact hend p hp
  · obtain ⟨j, hj, hje⟩ := OKF.inc_of_end h hu hee
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hj
    have hi' : i < (kd bi u).res.side.length := by omega
    have hmem := hzip i hi'
    have hidx : bi.edges.idxOf (kd bi u).res.net.inc[i].edge = e := by
      rw [hje]; exact OKF.idx_he h (by have := hee.1; rwa [OKF.quot_len] at this)
    simp only [sData, List.mem_append, List.mem_map, List.mem_filter]
    cases hs : (kd bi u).res.side[i]
    · exact Or.inl ⟨_, ⟨hmem, by simp [hs]⟩, hidx⟩
    · exact Or.inr ⟨_, ⟨hmem, by simp [hs]⟩, hidx⟩
  · intro e he1 he2
    simp only [sData, List.mem_map, List.mem_filter] at he1 he2
    obtain ⟨p, ⟨hp, hp2⟩, rfl⟩ := he1
    obtain ⟨q, ⟨hq, hq2⟩, hpq⟩ := he2
    have hpe := (OKF.inc_info h hu (List.of_mem_zip hp).1).1
    have hqe := (OKF.inc_info h hu (List.of_mem_zip hq).1).1
    have := zip_eq_of_edge hnd hp hq (OKF.idx_inj hqe hpe hpq).symm
    subst this
    simp_all

theorem pdok (h : bi.OK Gx) : PdOK (bi.quot Gx) (Pd bi) := by
  intro d hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hd
  obtain ⟨hu, hP⟩ := mem_pList.1 hu
  obtain ⟨-, -, -, hval, -, -⟩ := OKF.kid h hu
  obtain ⟨-, -, -, -, hty⟩ := hval
  rw [hP] at hty
  obtain ⟨a, -, -, -, -, -, hcp, hconn, -⟩ := hty
  have hnd := inc_nodup h hu
  have hnode : ∀ i (hi : i < (kd bi u).res.net.inc.length),
      pNode bi (kd bi u).res.net i ∈ fanT (bi.quot Gx) (u + 1) := by
    intro i hi
    rw [mem_fanT, pNode, List.getD_eq_getElem _ _ hi, sa_vert_edge]
    exact (OKF.inc_joins h hu (List.getElem_mem hi)).2.2.2
  refine ⟨by simp [pData, BlockIn.quot]; omega, fun p hp ↦ ?_, fun s hs s' hs' ↦ ?_⟩
  · simp only [pData, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨h1, h2, hne⟩ := hcp q hq
    refine ⟨hnode _ h1, hnode _ h2, fun heq ↦ ?_⟩
    simp only [pNode, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
    have e1 := (OKF.inc_info h hu (List.getElem_mem h1)).1
    have e2 := (OKF.inc_info h hu (List.getElem_mem h2)).1
    have heq' := OKF.idx_inj e1 e2 (by omega)
    have hi1 : q.1 < ((kd bi u).res.net.inc.map Inc.edge).length := by simpa using h1
    have hi2 : q.2 < ((kd bi u).res.net.inc.map Inc.edge).length := by simpa using h2
    have := (hnd.getElem_inj_iff (hi := hi1) (hj := hi2)).1 (by simpa using heq')
    apply hne
    simp [this]
  · have hfan : ∀ t ∈ fanT (bi.quot Gx) (u + 1), ∃ i < (kd bi u).res.net.inc.length,
        pNode bi (kd bi u).res.net i = t := by
      intro t ht
      obtain ⟨k, rfl, hk⟩ := nbr_edge (mem_fanT.1 ht)
      obtain ⟨j, hj, hje⟩ := OKF.inc_of_end h hu hk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hj
      refine ⟨i, hi, ?_⟩
      rw [pNode, List.getD_eq_getElem _ _ hi, hje,
        OKF.idx_he h (by have := hk.1; rwa [OKF.quot_len] at this)]
    have hmap : ∀ x y, (⟨List.range (kd bi u).res.net.inc.length, (kd bi u).res.compat⟩ :
        MGraph).Linked (fun _ ↦ True) x y → Relation.EqvGen (fun a b ↦ (a, b) ∈ (pData bi u).2)
          (pNode bi (kd bi u).res.net x) (pNode bi (kd bi u).res.net y) := by
      intro x y hl
      induction hl with
      | rel x y hxy =>
        obtain ⟨e, -, hends⟩ := hxy
        refine Relation.EqvGen.rel _ _ ?_
        simp only [pData, List.mem_map]
        refine ⟨(x, y), ?_, rfl⟩
        rw [← hends]
        exact List.get_mem _ _
      | refl => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    obtain ⟨i, hi, rfl⟩ := hfan s hs
    obtain ⟨i', hi', rfl⟩ := hfan s' hs'
    exact hmap _ _ (hconn i (List.mem_range.2 hi) i' (List.mem_range.2 hi'))

theorem conn_quot (h : bi.OK Gx) :
    Conn2 (bi.quot Gx) (· ∈ nodesQ (bi.quot Gx)) ∨ (Sd bi = [] ∧ Pd bi = []) := by
  by_cases h2 : (bi.quot Gx).card = 2 → 2 ≤ (bi.quot Gx).edges.length
  · exact Or.inl (conn2_nodesQ (OKF.quot_wf h) h.2.2.2.2.2.2.2.1 h2)
  · right
    simp only [not_imp, not_le] at h2
    obtain ⟨hc, he1⟩ := h2
    rw [OKF.quot_len] at he1
    have hn : bi.kids.length = 1 := by simpa [MGraph.card, BlockIn.quot] using hc
    have hA : ∀ u < bi.kids.length, (kd bi u).res.ty = .A := by
      intro u hu
      by_contra hne
      have := OKF.two_inc h hu hne
      have := OKF.inc_len h hu
      omega
    constructor
    · rw [Sd, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
      intro u hu
      obtain ⟨hu, hS⟩ := mem_sList.1 hu
      rw [hA u hu] at hS
      exact PieceTy.noConfusion hS
    · rw [Pd, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
      intro u hu
      obtain ⟨hu, hP⟩ := mem_pList.1 hu
      rw [hA u hu] at hP
      exact PieceTy.noConfusion hP

end Block

/-! ### The groups of a block -/

section Groups

variable (Gx : MGraph) (bi : BlockIn) (R : List ℕ)

/-- Kid `u` is reached. -/
def reachedB (u : ℕ) : Bool := decide (2 * (u + 1) ∈ R)

/-- The reached kids. -/
def Kr : List ℕ := (List.range bi.kids.length).filter (reachedB R)

/-- The host edges of the reached edges. -/
def keepE : List ℕ :=
  ((List.range bi.edges.length).filter fun k ↦ decide (2 * k + 1 ∈ R)).map (he bi)

/-- The anchor of kid `u` in the forest of the unreached kids. -/
def anc (u : ℕ) : ℕ × ℕ := anchor (reachedV (bi.quot Gx) R) (forestT (bi.quot Gx) R) (u + 1)

/-- The quotient edge by which kid `u` joins the forest. -/
def fk (u : ℕ) : ℕ := (((forestT (bi.quot Gx) R).find? fun t ↦ t.2.2 == u + 1).getD (0, 0, 0)).1

/-- The fixed contribution of an unreached kid: its closed solution and its forest edge (twice). -/
def item (u : ℕ) : List ℕ × ℕ := ((kd bi u).res.closed, he bi (fk Gx bi R u))

/-- The multiset of a list of items, on `m` host edges. -/
def fixOf (m : ℕ) (its : List (List ℕ × ℕ)) : List ℕ :=
  (List.range m).map fun e ↦ (its.map fun it ↦ it.1.getD e 0 + if it.2 = e then 2 else 0).sum

/-- The unreached kids hanging from the reached kid `i`. -/
def attached (i : ℕ) : List ℕ :=
  (List.range bi.kids.length).filter fun u ↦ decide (2 * (u + 1) ∉ R ∧ (anc Gx bi R u).1 = i + 1)

/-- The unreached kids of the tree with top `t` hanging from the parent. -/
def under (t : ℕ) : List ℕ :=
  (List.range bi.kids.length).filter fun u ↦ decide (2 * (u + 1) ∉ R ∧ anc Gx bi R u = (0, t + 1))

/-- The tops of the trees hanging from the parent. -/
def tops : List ℕ :=
  (List.range bi.kids.length).filter fun t ↦ decide (2 * (t + 1) ∉ R ∧ anc Gx bi R t = (0, t + 1))

/-- The name of the incidence made cheaper: for a pair kid keeping exactly a compatible pair,
the first kept incidence. -/
def mkOf (i : ℕ) : Option ℕ :=
  if (kd bi i).res.ty = .P ∧ markB (bi.quot Gx) R (pData bi i) = true then
    (kept (kd bi i).res.net (keepE bi R)).head?.map (·.2.2.1)
  else none

/-- The pieces of a list of kids. -/
def piece (I : List ℕ) : List ℕ := I.flatMap fun u ↦ (kd bi u).W

/-- The part of the reached kid `i`: its part network and its piece with the hanging trees. -/
def part (i : ℕ) : Net × List ℕ :=
  (partNet (kd bi i).res.net (keepE bi R) (mkOf Gx bi R i)
      (fixOf Gx.edges.length ((attached Gx bi R i).map (item Gx bi R))),
    (kd bi i).W ++ piece bi (attached Gx bi R i))

/-- The parts. -/
def parts : List (Net × List ℕ) := (Kr bi R).map (part Gx bi R)

/-- The glued host edges: reached edges between two kids. -/
def glueE : List ℕ :=
  ((List.range bi.edges.length).filter fun k ↦
    decide (2 * k + 1 ∈ R ∧ (qe (bi.quot Gx) k).1 ≠ 0 ∧ (qe (bi.quot Gx) k).2 ≠ 0)).map (he bi)

/-- The reserved host edges: the spanning tree of the reached kids. -/
def resE : List ℕ := (spanT (bi.quot Gx) 0 R).map fun t ↦ he bi t.1

/-- The network of the variable group. -/
def varNet : Net :=
  glue ((parts Gx bi R).map Prod.fst) (onceGlue (glueE Gx bi R) (resE Gx bi R))
    (2 * (resE Gx bi R).length) (onceRules (glueE Gx bi R) (resE Gx bi R))

/-- The variable group: the reached kids glued along the reached edges. -/
def varGroup : Group := ⟨true, (parts Gx bi R).flatMap Prod.snd, varNet Gx bi R, []⟩

/-- The fixed group of the tree with top `t`. -/
def fixGroup (t : ℕ) : Group :=
  ⟨false, piece bi (under Gx bi R t), Net.zero,
    fixOf Gx.edges.length ((under Gx bi R t).map (item Gx bi R))⟩

/-- The groups of the block for the reached list `R`. -/
def groups : List Group :=
  (if Kr bi R = [] then [] else [varGroup Gx bi R]) ++ (tops Gx bi R).map (fixGroup Gx bi R)

end Groups

/-- **Rounding one block** (Lemma 5.12): the two stages on the quotient (with the
two-disjoint-paths algorithm `P`), then the groups. The join algorithm is not needed. -/
def roundBlock (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (_J : JoinQuery → Option (List Bool)) (x : MGraph × BlockIn) : List Group :=
  groups x.1 x.2 (reach P (x.2.quot x.1) 0 (Sd x.2) (Pd x.2)).1

/-! ### The reached list -/

/-- The facts on the reached list used below. -/
structure RF (Gx : MGraph) (bi : BlockIn) (R : List ℕ) : Prop where
  gx : Gx.WF
  ok : bi.OK Gx
  own : ∀ k ∈ bi.kids, k.res.net.Owned k.W
  rinv : RInv (bi.quot Gx) 0 R
  sdone : ∀ sv ∈ Sd bi, SDone R sv
  pdone : ∀ d ∈ Pd bi, 2 * d.1 ∈ R

theorem rf_reach {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : IsDisjointPathsAlg 2 P) {Gx : MGraph} {bi : BlockIn} (hGx : Gx.WF) (h : bi.OK Gx)
    (hown : ∀ k ∈ bi.kids, k.res.net.Owned k.W) :
    RF Gx bi (reach P (bi.quot Gx) 0 (Sd bi) (Pd bi)).1 := by
  have hs := reach_spec (ρ := 0) hP (OKF.quot_wf h) (conn_quot h) (by simp [BlockIn.quot])
    (fun sv hsv ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hsv; exact sok h hu) (pdok h)
  exact ⟨hGx, h, hown, hs.1, hs.2.1, hs.2.2.1⟩

/-! ### Fixed multisets -/

section Fix

variable {Gx : MGraph}

/-- The multiplicity of a list of items. -/
def fixM (Gx : MGraph) (its : List (List ℕ × ℕ)) : Gx.Edge → ℕ :=
  fun e ↦ (its.map fun it ↦ it.1.getD e.val 0 + if it.2 = e.val then 2 else 0).sum

theorem length_fixOf (m : ℕ) (its : List (List ℕ × ℕ)) : (fixOf m its).length = m := by
  simp [fixOf]

theorem mult_fixOf (its : List (List ℕ × ℕ)) :
    Gx.mult (fixOf Gx.edges.length its) = fixM Gx its := by
  funext e
  simp only [MGraph.mult, fixOf, fixM]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

theorem fixM_cons (it : List ℕ × ℕ) (its : List (List ℕ × ℕ)) :
    fixM Gx (it :: its) = (Gx.mult it.1 + 2 • fun e : Gx.Edge ↦ if it.2 = e.val then 1 else 0) +
      fixM Gx its := by
  funext e
  simp only [fixM, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, MGraph.mult,
    smul_eq_mul]
  split_ifs <;> ring

theorem fixM_pos {its : List (List ℕ × ℕ)} {e : Gx.Edge} (h : 0 < fixM Gx its e) :
    ∃ it ∈ its, 0 < Gx.mult it.1 e ∨ it.2 = e.val := by
  by_contra hno
  push Not at hno
  have : fixM Gx its e = 0 := by
    unfold fixM
    rw [List.sum_eq_zero_iff]
    intro x hx
    obtain ⟨it, hit, rfl⟩ := List.mem_map.1 hx
    have := hno it hit
    have h1 : it.1.getD e.val 0 = 0 := by have := this.1; simp only [MGraph.mult] at this; omega
    simp only [this.2, ↓reduceIte, h1, add_zero]
  omega

theorem fixM_pos_of_closed {its : List (List ℕ × ℕ)} {it : List ℕ × ℕ} (hit : it ∈ its)
    {e : Gx.Edge} (h : 0 < Gx.mult it.1 e) : 0 < fixM Gx its e := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun it : List ℕ × ℕ ↦
    it.1.getD e.val 0 + if it.2 = e.val then 2 else 0) hit)
  simp only [MGraph.mult] at h
  unfold fixM
  omega

theorem fixM_pos_of_edge {its : List (List ℕ × ℕ)} {it : List ℕ × ℕ} (hit : it ∈ its)
    {e : Gx.Edge} (h : it.2 = e.val) : 0 < fixM Gx its e := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun it : List ℕ × ℕ ↦
    it.1.getD e.val 0 + if it.2 = e.val then 2 else 0) hit)
  simp only [h, ↓reduceIte] at this
  unfold fixM
  omega

theorem fixM_even {its : List (List ℕ × ℕ)}
    (h : ∀ it ∈ its, ∀ v, Even (Gx.degOf (Gx.mult it.1) v)) (v : ℕ) :
    Even (Gx.degOf (fixM Gx its) v) := by
  induction its with
  | nil =>
    have : fixM Gx [] = 0 := by funext e; simp [fixM]
    rw [this, MGraph.degOf_zero]
    exact ⟨0, rfl⟩
  | cons it its ih =>
    rw [fixM_cons, MGraph.degOf_add, MGraph.degOf_add, MGraph.degOf_smul]
    exact ((h it List.mem_cons_self v).add (even_two_mul _)).add
      (ih fun it' hit' ↦ h it' (List.mem_cons_of_mem _ hit'))

theorem size_fixM {its : List (List ℕ × ℕ)}
    (h : ∀ it ∈ its, it.1.length = Gx.edges.length ∧ it.2 < Gx.edges.length) :
    Gx.size (fixM Gx its) = (its.map fun it ↦ it.1.sum + 2).sum := by
  induction its with
  | nil => simp [fixM, MGraph.size]
  | cons it its ih =>
    obtain ⟨h1, h2⟩ := h it List.mem_cons_self
    rw [fixM_cons, MGraph.size_add, MGraph.size_add, MGraph.size_smul, size_mult h1,
      ih fun it' hit' ↦ h it' (List.mem_cons_of_mem _ hit')]
    have : (fun e : Gx.Edge ↦ if it.2 = e.val then 1 else 0) =
        fun e ↦ if e = ⟨it.2, h2⟩ then 1 else 0 := by
      funext e
      congr 1
      exact propext ⟨fun h ↦ Fin.ext h.symm, fun h ↦ by rw [h]⟩
    rw [this, MGraph.size_indicator]
    simp

theorem sum_fixOf {its : List (List ℕ × ℕ)}
    (h : ∀ it ∈ its, it.1.length = Gx.edges.length ∧ it.2 < Gx.edges.length) :
    (fixOf Gx.edges.length its).sum = (its.map fun it ↦ it.1.sum + 2).sum := by
  rw [← size_mult (length_fixOf _ its), mult_fixOf, size_fixM h]

theorem linked_host {M : Gx.Edge → ℕ} {h : ℕ} (hh : h < Gx.edges.length)
    (hpos : ∀ e : Gx.Edge, e.val = h → 0 < M e) {x y : ℕ}
    (hxy : Gx.edges.getD h (0, 0) = (x, y) ∨ Gx.edges.getD h (0, 0) = (y, x)) :
    Gx.Linked (fun e ↦ 0 < M e) x y := by
  have hl : Gx.Linked (fun e ↦ 0 < M e) (Gx.ends ⟨h, hh⟩).1 (Gx.ends ⟨h, hh⟩).2 :=
    MGraph.linked_ends (hpos _ rfl)
  rw [← getD_edges_val] at hl
  rcases hxy with h' | h' <;> rw [h'] at hl
  · exact hl
  · exact hl.symm

end Fix

/-! ### Facts on the reached list -/

section Reached

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

theorem mem_Kr {i : ℕ} : i ∈ Kr bi R ↔ i < bi.kids.length ∧ 2 * (i + 1) ∈ R := by
  simp [Kr, reachedB]

theorem mem_T0 {v : ℕ} :
    v ∈ reachedV (bi.quot Gx) R ↔ v < bi.kids.length + 1 ∧ 2 * v ∈ R := by
  simp [reachedV, BlockIn.quot]

theorem mem_memV_succ {u x : ℕ} : x ∈ memV bi (u + 1) ↔ x ∈ (kd bi u).V := by
  simp [memV]

namespace RF

variable (hf : RF Gx bi R)
include hf

theorem qwf : (bi.quot Gx).WF := OKF.quot_wf hf.ok

theorem root : 0 ∈ R := by simpa using hf.rinv.root

theorem mem_keepE {e : ℕ} (he' : e ∈ bi.edges) :
    e ∈ keepE bi R ↔ 2 * bi.edges.idxOf e + 1 ∈ R := by
  simp only [keepE, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, hkR⟩, rfl⟩
    rwa [OKF.idx_he hf.ok hk]
  · intro h
    exact ⟨_, ⟨OKF.idx_lt he', h⟩, OKF.he_idx he'⟩

theorem ty_unreached {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    (kd bi u).res.ty = .A := by
  cases hty : (kd bi u).res.ty with
  | A => rfl
  | S =>
    exact absurd (hf.sdone _ (List.mem_map_of_mem (mem_sList.2 ⟨hu, hty⟩))).1 hR
  | P =>
    exact absurd (hf.pdone _ (List.mem_map_of_mem (mem_pList.2 ⟨hu, hty⟩))) hR

theorem validA {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    (kd bi u).res.closed.length = Gx.edges.length ∧
      Gx.InsideOn (Gx.mult (kd bi u).res.closed) (kd bi u).W ∧
      Gx.ConnOn (Gx.mult (kd bi u).res.closed) (kd bi u).W ∧
      ∀ v, Even (Gx.degOf (Gx.mult (kd bi u).res.closed) v) := by
  obtain ⟨-, -, -, hval, -, -⟩ := OKF.kid hf.ok hu
  obtain ⟨-, -, -, -, hty⟩ := hval
  rw [hf.ty_unreached hu hR] at hty
  obtain ⟨-, hlen, hin, hconn, hev⟩ := hty
  refine ⟨hlen, hin, hconn, fun v ↦ ?_⟩
  by_cases hv : v ∈ (kd bi u).W
  · exact hev v hv
  · rw [degOf_eq_zero_iff.2 fun e hie ↦ ?_]
    · exact ⟨0, rfl⟩
    · by_contra hpos
      obtain ⟨a, b⟩ := hin e (Nat.pos_of_ne_zero hpos)
      rcases hie with h | h
      · exact hv (h ▸ a)
      · exact hv (h ▸ b)

/-- Host edges of quotient edges join the vertices of their ends. -/
theorem edge_memV {k a b : ℕ} (hk : k < bi.edges.length)
    (hj : Ears.Joins (qe (bi.quot Gx)) k a b) :
    ∃ x y, x ∈ memV bi a ∧ y ∈ memV bi b ∧
      (Gx.edges.getD (he bi k) (0, 0) = (x, y) ∨ Gx.edges.getD (he bi k) (0, 0) = (y, x)) := by
  obtain ⟨-, h1, h2, -⟩ := OKF.edge hf.ok (he_mem hk)
  have m1 := (OKF.mem_memV hf.ok h1).2
  have m2 := (OKF.mem_memV hf.ok h2).2
  unfold Ears.Joins at hj
  rw [OKF.qe_quot hk] at hj
  rcases hj with hj | hj <;> simp only [Prod.mk.injEq] at hj <;> obtain ⟨ha, hb⟩ := hj
  · exact ⟨_, _, ha ▸ m1, hb ▸ m2, Or.inl rfl⟩
  · exact ⟨_, _, hb ▸ m2, ha ▸ m1, Or.inr rfl⟩

theorem he_lt {k : ℕ} (hk : k < bi.edges.length) : he bi k < Gx.edges.length :=
  (OKF.edge hf.ok (he_mem hk)).1

/-! #### The forest -/

theorem forest_step {i : ℕ} (hi : i < (forestT (bi.quot Gx) R).length) :
    (forestT (bi.quot Gx) R)[i].1 < bi.edges.length ∧
      Ears.Joins (qe (bi.quot Gx)) (forestT (bi.quot Gx) R)[i].1
        (forestT (bi.quot Gx) R)[i].2.1 (forestT (bi.quot Gx) R)[i].2.2 ∧
      ((forestT (bi.quot Gx) R)[i].2.1 ∈ reachedV (bi.quot Gx) R ∨
        (forestT (bi.quot Gx) R)[i].2.1 ∈ ((forestT (bi.quot Gx) R).take i).map (·.2.2)) ∧
      (forestT (bi.quot Gx) R)[i].2.2 - 1 < bi.kids.length ∧
      (forestT (bi.quot Gx) R)[i].2.2 = (forestT (bi.quot Gx) R)[i].2.2 - 1 + 1 ∧
      2 * (forestT (bi.quot Gx) R)[i].2.2 ∉ R := by
  unfold forestT at hi ⊢
  have hg := grow_spec' (ne := (bi.quot Gx).edges.length) (en := qe (bi.quot Gx))
    (Ek := fun _ ↦ true) (X := forestX (bi.quot Gx) R) (f := (bi.quot Gx).verts.length + 1)
    (T := reachedV (bi.quot Gx) R) hi
  obtain ⟨h1, -, h3, h4, -, h6⟩ := hg
  simp only [forestX, decide_eq_true_eq] at h6
  obtain ⟨h6a, h6b⟩ := h6
  have hne : ∀ x, 2 * x ∉ R → x ≠ 0 := fun x hx h0 ↦ hx (by rw [h0]; exact hf.root)
  have := hne _ h6b
  have hlt := List.mem_range.1 h6a
  refine ⟨lt_of_lt_of_eq h1 OKF.quot_len, h3, List.mem_append.1 h4, by omega, by omega, h6b⟩

omit hf in
theorem forest_nodup : ((forestT (bi.quot Gx) R).map (·.2.2)).Nodup :=
  (grow_new _ _).1

theorem forest_par :
    ∀ i (hi : i < (forestT (bi.quot Gx) R).length),
      (forestT (bi.quot Gx) R)[i].2.1 ∈ reachedV (bi.quot Gx) R ∨
        (forestT (bi.quot Gx) R)[i].2.1 ∈ ((forestT (bi.quot Gx) R).take i).map (·.2.2) :=
  fun _ hi ↦ (hf.forest_step hi).2.2.1

theorem exists_step {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    ∃ i, ∃ hi : i < (forestT (bi.quot Gx) R).length,
      (forestT (bi.quot Gx) R)[i].2.2 = u + 1 := by
  have := forestT_spec hf.qwf hf.ok.2.2.2.2.2.2.2.1.1 hf.rinv
    (v := u + 1) (by simp [BlockIn.quot]; omega) hR
  obtain ⟨t, ht, htu⟩ := List.mem_map.1 this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  exact ⟨i, hi, htu⟩

omit hf in
theorem fk_eq {u i : ℕ} (hi : i < (forestT (bi.quot Gx) R).length)
    (hiu : (forestT (bi.quot Gx) R)[i].2.2 = u + 1) :
    fk Gx bi R u = (forestT (bi.quot Gx) R)[i].1 := by
  unfold fk
  rw [← hiu, find_new RF.forest_nodup hi]
  rfl

omit hf in
theorem anc_eq {u i : ℕ} (hi : i < (forestT (bi.quot Gx) R).length)
    (hiu : (forestT (bi.quot Gx) R)[i].2.2 = u + 1) :
    anc Gx bi R u =
      anchor (reachedV (bi.quot Gx) R) (forestT (bi.quot Gx) R)
        (forestT (bi.quot Gx) R)[i].2.2 := by
  rw [anc, hiu]

/-- **The trees hang together**: all kids of a tree of the forest, with anchor `(a, τ)`, are
linked to one vertex of the member `a`, through their closed solutions and their forest edges. -/
theorem tree_link {M : Gx.Edge → ℕ} {a τ : ℕ}
    (hM : ∀ u, u < bi.kids.length → 2 * (u + 1) ∉ R → anc Gx bi R u = (a, τ) →
      (∀ e, 0 < Gx.mult (kd bi u).res.closed e → 0 < M e) ∧
      ∀ e : Gx.Edge, e.val = he bi (fk Gx bi R u) → 0 < M e)
    {j : ℕ} (hj : j < (forestT (bi.quot Gx) R).length)
    (hjT : (forestT (bi.quot Gx) R)[j].2.1 ∈ reachedV (bi.quot Gx) R)
    (hja : (forestT (bi.quot Gx) R)[j].2.1 = a) (hjτ : (forestT (bi.quot Gx) R)[j].2.2 = τ) :
    ∃ y ∈ memV bi a, ∀ u, u < bi.kids.length → 2 * (u + 1) ∉ R → anc Gx bi R u = (a, τ) →
      ∀ x ∈ (kd bi u).W, Gx.Linked (fun e ↦ 0 < M e) x y := by
  set F := forestT (bi.quot Gx) R with hF
  set T0 := reachedV (bi.quot Gx) R with hT0
  obtain ⟨hk, hJ, -, -, -, -⟩ := hf.forest_step hj
  rw [hja, hjτ] at hJ
  obtain ⟨y, y₀, hy, hy₀, hends⟩ := hf.edge_memV hk hJ
  refine ⟨y, hy, ?_⟩
  -- the kid at a step, linked to `y`
  have key : ∀ i (hi : i < F.length), ∀ u, u < bi.kids.length → F[i].2.2 = u + 1 →
      anchor T0 F F[i].2.2 = (a, τ) → ∀ x ∈ (kd bi u).W, Gx.Linked (fun e ↦ 0 < M e) x y := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi u hu hiu hanc x hx
      obtain ⟨hki, hJi, -, -, -, hRi⟩ := hf.forest_step hi
      rw [hiu] at hRi
      have hancu : anc Gx bi R u = (a, τ) := by rw [RF.anc_eq hi hiu]; exact hanc
      obtain ⟨hMc, hMe⟩ := hM u hu hRi hancu
      have hfk := RF.fk_eq hi hiu
      obtain ⟨-, -, hconn, -⟩ := hf.validA hu hRi
      have hVW : ∀ z ∈ (kd bi u).V, z ∈ (kd bi u).W := fun z hz ↦ OKF.V_W hf.ok hu hz
      -- `x` reaches any vertex of `V u` through the closed solution
      have hx' : ∀ z ∈ (kd bi u).V, Gx.Linked (fun e ↦ 0 < M e) x z := fun z hz ↦
        (hconn x hx z (hVW z hz)).mono fun e he ↦ hMc e he
      have hedge : ∀ z z', Gx.edges.getD (he bi F[i].1) (0, 0) = (z, z') ∨
          Gx.edges.getD (he bi F[i].1) (0, 0) = (z', z) →
          Gx.Linked (fun e ↦ 0 < M e) z z' := fun z z' hzz ↦
        linked_host (hf.he_lt hki) (fun e he ↦ hMe e (by rw [he, hfk])) hzz
      rcases anchor_spec RF.forest_nodup hf.forest_par hi with ⟨hT, h'⟩ | ⟨-, j', hj', hj'e, h'⟩
      · rw [hanc] at h'
        simp only [Prod.mk.injEq] at h'
        obtain ⟨h1, h2⟩ := h'
        have hij : i = j := by
          have := (RF.forest_nodup (Gx := Gx) (bi := bi) (R := R)).getElem_inj_iff
            (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)
          exact this.1 (by simp [← h2, hjτ])
        subst hij
        rw [hiu] at h2
        rw [h2, mem_memV_succ] at hy₀
        exact (hx' y₀ hy₀).trans (hedge y₀ y (hends.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)))
      · obtain ⟨-, -, -, hj'lt, hj'eq, hRj'⟩ := hf.forest_step (Nat.lt_trans hj' hi)
        have ih' := ih j' hj' (Nat.lt_trans hj' hi) _ hj'lt hj'eq (h'.trans hanc)
        rw [← hj'e, hj'eq, hiu] at hJi
        obtain ⟨z, z', hz, hz', hzz⟩ := hf.edge_memV hki hJi
        rw [mem_memV_succ] at hz hz'
        exact (hx' z' hz').trans
          ((hedge z' z (hzz.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h))).trans
            (ih' z (OKF.V_W hf.ok hj'lt hz)))
  intro u hu hR hanc x hx
  obtain ⟨i, hi, hiu⟩ := hf.exists_step hu hR
  exact key i hi u hu hiu (by rw [← RF.anc_eq hi hiu]; exact hanc) x hx

end RF

end Reached

/-! ### The partition of the kids -/

section Partition

theorem perm_flatMap_filter {l C : List ℕ} (hl : l.Nodup) (hC : C.Nodup) (f : ℕ → ℕ)
    (hf : ∀ u ∈ l, f u ∈ C) : (C.flatMap fun c ↦ l.filter fun u ↦ decide (f u = c)).Perm l := by
  refine (List.perm_ext_iff_of_nodup ?_ hl).2 fun u ↦ ?_
  · refine List.nodup_flatMap.2 ⟨fun c _ ↦ hl.filter _, ?_⟩
    refine hC.imp fun {c c'} hne u hu hu' ↦ hne ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hu hu'
    rw [← hu.2, ← hu'.2]
  · simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨c, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨f u, hf u hu, hu, rfl⟩⟩

theorem flatMap_range_kd {β : Type*} (bi : BlockIn) (g : Kid → List β) :
    (List.range bi.kids.length).flatMap (fun u ↦ g (kd bi u)) = bi.kids.flatMap g := by
  have : (List.range bi.kids.length).map (kd bi) = bi.kids := by
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp [kd_eq h2]
  conv_rhs => rw [← this]
  rw [List.flatMap_map]

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

theorem piece_cons (i : ℕ) (I : List ℕ) : piece bi (i :: I) = (kd bi i).W ++ piece bi I := by
  simp [piece]

theorem piece_flatMap (I : List ℕ) (g : ℕ → List ℕ) :
    piece bi (I.flatMap g) = I.flatMap fun i ↦ piece bi (g i) := by
  simp only [piece, List.flatMap_assoc]

theorem piece_nodup (h : bi.OK Gx) {I : List ℕ} (hI : I.Nodup) (hlt : ∀ i ∈ I, i < bi.kids.length) :
    (piece bi I).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun i hi ↦ ?_, hI.imp_of_mem fun {i i'} hi hi' hne x hx hx' ↦
    hne (OKF.W_eq h (hlt i hi) (hlt i' hi') hx hx')⟩
  have hnd := (List.nodup_append.1 h.2.2.2.1).2.1
  exact (List.nodup_flatMap.1 hnd).1 _ (kd_mem (hlt i hi))

theorem mem_piece {I : List ℕ} {x : ℕ} : x ∈ piece bi I ↔ ∃ u ∈ I, x ∈ (kd bi u).W := by
  simp [piece]

theorem mem_attached {i u : ℕ} : u ∈ attached Gx bi R i ↔
    u < bi.kids.length ∧ 2 * (u + 1) ∉ R ∧ (anc Gx bi R u).1 = i + 1 := by
  simp [attached]

theorem mem_under {t u : ℕ} : u ∈ under Gx bi R t ↔
    u < bi.kids.length ∧ 2 * (u + 1) ∉ R ∧ anc Gx bi R u = (0, t + 1) := by
  simp [under]

theorem mem_tops {t : ℕ} : t ∈ tops Gx bi R ↔
    t < bi.kids.length ∧ 2 * (t + 1) ∉ R ∧ anc Gx bi R t = (0, t + 1) := by
  simp [tops]

namespace RF

variable (hf : RF Gx bi R)
include hf

/-- The anchor of an unreached kid: a reached member, and the top of its tree. -/
theorem anc_info {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    (anc Gx bi R u).1 < bi.kids.length + 1 ∧ 2 * (anc Gx bi R u).1 ∈ R ∧
      (anc Gx bi R u).2 - 1 < bi.kids.length ∧ (anc Gx bi R u).2 = (anc Gx bi R u).2 - 1 + 1 ∧
      2 * (anc Gx bi R u).2 ∉ R ∧ anc Gx bi R ((anc Gx bi R u).2 - 1) = anc Gx bi R u ∧
      ∃ j, ∃ hj : j < (forestT (bi.quot Gx) R).length,
        (forestT (bi.quot Gx) R)[j].2.1 ∈ reachedV (bi.quot Gx) R ∧
        (forestT (bi.quot Gx) R)[j].2.1 = (anc Gx bi R u).1 ∧
        (forestT (bi.quot Gx) R)[j].2.2 = (anc Gx bi R u).2 := by
  obtain ⟨i, hi, hiu⟩ := hf.exists_step hu hR
  obtain ⟨j, hj, h1, h2, h3⟩ := anchor_top RF.forest_nodup hf.forest_par i hi
  rw [← RF.anc_eq hi hiu] at h3
  obtain ⟨-, -, -, hjlt, hjeq, hjR⟩ := hf.forest_step hj
  rw [h3]
  refine ⟨mem_T0.1 h1 |>.1, (mem_T0.1 h1).2, hjlt, hjeq, hjR, ?_, j, hj, h1, rfl, rfl⟩
  simp only
  rw [RF.anc_eq hj hjeq, h2]

theorem kr_flatMap_perm :
    ((Kr bi R).flatMap fun i ↦ i :: attached Gx bi R i).Perm
      ((List.range bi.kids.length).filter fun u ↦
        decide (2 * (u + 1) ∈ R ∨ (anc Gx bi R u).1 ≠ 0)) := by
  set L0 := (List.range bi.kids.length).filter fun u ↦
    decide (2 * (u + 1) ∈ R ∨ (anc Gx bi R u).1 ≠ 0)
  have hL0 : L0.Nodup := List.nodup_range.filter _
  set home : ℕ → ℕ := fun u ↦ if 2 * (u + 1) ∈ R then u else (anc Gx bi R u).1 - 1
  have h1 : ∀ i ∈ Kr bi R,
      (i :: attached Gx bi R i).Perm (L0.filter fun u ↦ decide (home u = i)) := by
    intro i hi
    obtain ⟨hin, hiR⟩ := mem_Kr.1 hi
    refine (List.perm_ext_iff_of_nodup ?_ (hL0.filter _)).2 fun u ↦ ?_
    · refine List.nodup_cons.2 ⟨fun h ↦ (mem_attached.1 h).2.1 hiR, List.nodup_range.filter _⟩
    · simp only [List.mem_cons, mem_attached, List.mem_filter, List.mem_range, decide_eq_true_eq,
        L0, home]
      constructor
      · rintro (rfl | ⟨hu, hR, ha⟩)
        · simp [hin, hiR]
        · simp [hu, hR, ha]
      · rintro ⟨⟨hu, hor⟩, hh⟩
        by_cases hR : 2 * (u + 1) ∈ R
        · simp only [hR, ↓reduceIte] at hh
          exact Or.inl hh
        · simp only [hR, ↓reduceIte] at hh
          simp only [hR, false_or] at hor
          exact Or.inr ⟨hu, hR, by omega⟩
  refine (List.Perm.flatMap_left _ h1).trans (perm_flatMap_filter hL0
    (List.nodup_range.filter _) home fun u hu ↦ ?_)
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, L0] at hu
  obtain ⟨hu, hor⟩ := hu
  change home u ∈ Kr bi R
  rw [mem_Kr]
  by_cases hR : 2 * (u + 1) ∈ R
  · have e : home u = u := by simp [home, hR]
    rw [e]
    exact ⟨hu, hR⟩
  · have e : home u = (anc Gx bi R u).1 - 1 := by simp [home, hR]
    rw [e]
    simp only [hR, false_or] at hor
    obtain ⟨h1, h2, -⟩ := hf.anc_info hu hR
    refine ⟨by omega, ?_⟩
    rwa [show (anc Gx bi R u).1 - 1 + 1 = (anc Gx bi R u).1 by omega]

omit hf in
theorem under_eq (t : ℕ) : under Gx bi R t = (List.range bi.kids.length).filter fun u ↦
    decide ((if 2 * (u + 1) ∈ R ∨ (anc Gx bi R u).1 ≠ 0 then 0 else (anc Gx bi R u).2) =
      t + 1) := by
  refine List.filter_congr fun u _ ↦ ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  split_ifs with hc
  · constructor
    · rintro ⟨hR, ha⟩
      rcases hc with hc | hc
      · exact absurd hc hR
      · exact absurd (by rw [ha]) hc
    · exact fun h ↦ h.elim
  · push Not at hc
    constructor
    · rintro ⟨-, ha⟩; rw [ha]
    · intro h; exact ⟨hc.1, Prod.ext hc.2 h⟩

/-- **The kids are partitioned**: the reached kids with their hanging trees, then the trees
hanging from the parent. -/
theorem idx_perm :
    (((Kr bi R).flatMap fun i ↦ i :: attached Gx bi R i) ++
      (tops Gx bi R).flatMap (under Gx bi R)).Perm (List.range bi.kids.length) := by
  obtain ⟨cls, hcls⟩ : ∃ f : ℕ → ℕ, ∀ u, f u =
      if 2 * (u + 1) ∈ R ∨ (anc Gx bi R u).1 ≠ 0 then 0 else (anc Gx bi R u).2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hC : (0 :: (tops Gx bi R).map (· + 1)).Nodup := by
    refine List.nodup_cons.2 ⟨by simp, (List.nodup_range.filter _).map fun a b h ↦ by omega⟩
  have hmem : ∀ u ∈ List.range bi.kids.length, cls u ∈ 0 :: (tops Gx bi R).map (· + 1) := by
    intro u hu
    rw [List.mem_range] at hu
    by_cases hc : 2 * (u + 1) ∈ R ∨ (anc Gx bi R u).1 ≠ 0
    · rw [hcls]
      simp only [hc, ↓reduceIte]
      exact List.mem_cons_self
    · have e : cls u = (anc Gx bi R u).2 := by rw [hcls]; simp only [hc, ↓reduceIte]
      push Not at hc
      obtain ⟨-, -, h3, h4, h5, h6, -⟩ := hf.anc_info hu hc.1
      refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(anc Gx bi R u).2 - 1, ?_, ?_⟩)
      · rw [mem_tops]
        refine ⟨h3, by rwa [← h4], ?_⟩
        rw [h6, ← h4]
        exact Prod.ext hc.2 rfl
      · rw [e]; omega
  have hmain := perm_flatMap_filter List.nodup_range hC cls hmem
  rw [List.flatMap_cons, List.flatMap_map] at hmain
  refine List.Perm.trans ?_ hmain
  refine List.Perm.append (hf.kr_flatMap_perm.trans (List.Perm.of_eq ?_)) (List.Perm.of_eq ?_)
  · refine List.filter_congr fun u hu ↦ ?_
    rw [List.mem_range] at hu
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, hcls]
    by_cases hc : 2 * (u + 1) ∈ R ∨ (anc Gx bi R u).1 ≠ 0
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte, false_iff]
      push Not at hc
      obtain ⟨-, -, -, h4, -⟩ := hf.anc_info hu hc.1
      omega
  · refine List.flatMap_congr fun t _ ↦ ?_
    rw [RF.under_eq t]
    exact List.filter_congr fun u _ ↦ by rw [hcls]

end RF

end Partition

/-! ### Incidences of part networks -/

section PartInc

variable {N : Net} {E : List ℕ} {mk : Option ℕ} {F : List ℕ}

theorem mem_incData_inc (hN : N.WF) {t : Inc × ℕ × ℕ × ℚ} (ht : t ∈ N.incData) :
    t.1 ∈ N.inc := by
  rw [← incData_map_inc hN.aligned]
  exact List.mem_map_of_mem ht

theorem mem_incData_att (hN : N.WF) {t : Inc × ℕ × ℕ × ℚ} (ht : t ∈ N.incData) :
    t.2.1 ∈ N.H.verts := by
  have : t.2.1 ∈ N.att := by
    rw [← incData_map_att hN.aligned]
    exact List.mem_map_of_mem ht
  exact hN.2.2.2.2.2.1 _ this

theorem incData_name (hN : N.WF) {t : Inc × ℕ × ℕ × ℚ} (ht : t ∈ N.incData) :
    t.2.2.1 = extName t.1.edge :=
  incData_ext hN.aligned hN.ext_eq t ht

theorem exists_incData (hN : N.WF) {j : Inc} (hj : j ∈ N.inc) :
    ∃ t ∈ N.incData, t.1 = j := by
  rw [← incData_map_inc hN.aligned] at hj
  exact List.mem_map.1 hj

theorem mem_partNet_inc (hN : N.WF) {j : Inc} :
    j ∈ (partNet N E mk F).inc ↔ j ∈ N.inc ∧ j.edge ∈ E := by
  simp only [partNet, kept, List.mem_map, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨t, ⟨ht, hE⟩, rfl⟩
    exact ⟨mem_incData_inc hN ht, hE⟩
  · rintro ⟨hj, hE⟩
    obtain ⟨t, ht, rfl⟩ := exists_incData hN hj
    exact ⟨t, ⟨ht, hE⟩, rfl⟩

theorem mem_partNet_attExt {x s : ℕ} :
    (x, s) ∈ (partNet N E mk F).att.zip (partNet N E mk F).ext ↔
      ∃ t ∈ N.incData, t.1.edge ∈ E ∧ t.2.1 = x ∧ t.2.2.1 = s := by
  simp only [partNet, List.zip_map', kept, List.mem_map, List.mem_filter, List.contains_iff_mem,
    Prod.mk.injEq]
  constructor
  · rintro ⟨t, ⟨ht, hE⟩, h1, h2⟩
    exact ⟨t, ht, hE, h1, h2⟩
  · rintro ⟨t, ht, hE, h1, h2⟩
    exact ⟨t, ⟨ht, hE⟩, h1, h2⟩

theorem partNet_ext_sub (hN : N.WF) {s : ℕ} (hs : s ∈ (partNet N E mk F).ext) : s ∈ N.ext := by
  simp only [partNet, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← incData_map_ext hN.aligned]
  exact List.mem_map_of_mem (mem_incData_of_kept ht)

theorem inc_nodup_of_wf (hN : N.WF) : N.inc.Nodup := by
  have := hN.nodup_ext
  rw [hN.ext_eq] at this
  exact this.of_map _

theorem incData_getElem (hN : N.WF) {j : ℕ} (hj : j < N.inc.length) :
    ∃ t ∈ N.incData, t.1 = N.inc[j] ∧ t.2.2.1 = N.ext.getD j 0 := by
  have hA := hN.aligned
  have hlen : N.ext.length = N.inc.length := by rw [hN.ext_eq, List.length_map]
  have hmem : (N.inc[j], N.ext.getD j 0) ∈ N.inc.zip N.ext := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    have hj' : j < (N.inc.zip N.ext).length := by simp; omega
    have := List.getElem_mem hj'
    rwa [List.getElem_zip] at this
  rw [← incData_map_inc_ext hA] at hmem
  obtain ⟨t, ht, he⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at he
  exact ⟨t, ht, he.1, he.2⟩

/-- The cost of a pair network: its constant. -/
theorem cost_of_pair {Gx : MGraph} {compat : List (ℕ × ℕ)} (hN : N.WF) (hP : N.IsPair Gx compat)
    (σ : ℕ → Bool) : N.cost σ = N.c0 := by
  obtain ⟨a, -, hE0, hc0, -⟩ := hP
  have haux : N.aux = [] := by
    have := hN.2.1
    rw [hE0] at this
    exact List.eq_nil_of_length_eq_zero this
  unfold cost
  rw [haux]
  have : ((N.ext.zip N.cExt).map fun p ↦ if σ p.1 then p.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    rw [hc0 _ (List.of_mem_zip hp).2]
    simp
  simp [this]

/-- **The marked pair** (Lemma 5.25): when exactly the incidences of a compatible pair are kept,
one of them may be made one cheaper. -/
theorem pair_cost {Gx : MGraph} {W : List ℕ} {compat : List (ℕ × ℕ)} {s : ℕ} (hN : N.WF)
    (hS : N.Sound Gx W) (hP : N.IsPair Gx compat) {q : ℕ × ℕ} (hq : q ∈ compat)
    (hkeep : ∀ j (hj : j < N.inc.length), N.inc[j].edge ∈ E ↔ j = q.1 ∨ j = q.2)
    (hs : ∃ t ∈ kept N E, t.2.2.1 = s) (σ : ℕ → Bool)
    (hσ : N.EvenSel (selD (dropped N E) σ)) :
    (Gx.size (N.realizeOn Gx (selD (dropped N E) σ)) : ℚ) ≤
      N.cost (selD (dropped N E) σ) - corr N E (some s) σ := by
  have hcost := cost_of_pair hN hP (selD (dropped N E) σ)
  obtain ⟨a, hV, hE0, -, hatt, -, hcp, -, hclause⟩ := hP
  obtain ⟨hq1, hq2, hport⟩ := hcp q hq
  have hq12 : q.1 ≠ q.2 := fun h ↦ hport (by rw [h])
  have hA := hN.aligned
  have hnd := names_nodup hN
  have hinc := inc_nodup_of_wf hN
  have hq1' : q.1 < N.inc.length := hq1
  have hq2' : q.2 < N.inc.length := hq2
  have hI12 : N.inc[q.1] ≠ N.inc[q.2] := fun h ↦ hq12 ((hinc.getElem_inj_iff).1 h)
  -- the kept incidences
  have hkept : ∀ t ∈ N.incData, t ∈ kept N E ↔ t.1 = N.inc[q.1] ∨ t.1 = N.inc[q.2] := by
    intro t ht
    rw [kept, List.mem_filter, List.contains_iff_mem]
    obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem (mem_incData_inc hN ht)
    rw [← hjt, hkeep j hj]
    constructor
    · rintro ⟨-, rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h)
      · exact ⟨ht, Or.inl ((hinc.getElem_inj_iff).1 h)⟩
      · exact ⟨ht, Or.inr ((hinc.getElem_inj_iff).1 h)⟩
  have hknd : ((kept N E).map (·.2.2.1)).Nodup := (List.filter_sublist.map _).nodup hnd
  -- the correction is at most the selection of `s`
  have hcorr0 : σ s = false → corr N E (some s) σ = 0 := by
    intro hσs
    refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    by_cases h1 : σ t.2.2.1 = true
    · by_cases h2 : some s = some t.2.2.1
      · rw [Option.some_inj.1 h2, h1] at hσs
        exact absurd hσs (by simp)
      · simp [h1, h2]
    · simp [h1]
  have hcorr1 : corr N E (some s) σ ≤ 1 := by
    unfold corr
    calc ((kept N E).map fun t ↦ if σ t.2.2.1 then
            (if some s = some t.2.2.1 then (1 : ℚ) else 0) else 0).sum
        ≤ ((kept N E).map fun t ↦ if s = t.2.2.1 then (1 : ℚ) else 0).sum := by
          refine List.sum_le_sum fun t _ ↦ ?_
          by_cases h1 : σ t.2.2.1 = true <;> by_cases h2 : s = t.2.2.1 <;> simp [h1, h2]
      _ = (((kept N E).map (·.2.2.1)).map fun x ↦ if s = x then (1 : ℚ) else 0).sum := by
          rw [List.map_map]; rfl
      _ ≤ 1 := by
          rw [sum_map_ite_eq hknd]
          split_ifs <;> norm_num
  by_cases hσs : σ s = true
  · -- both incidences of the pair are selected
    obtain ⟨t0, ht0, rfl⟩ := hs
    have ht0' := mem_incData_of_kept ht0
    have hname : ∀ t ∈ N.incData, t.2.2.1 = extName t.1.edge := fun t ht ↦ incData_name hN ht
    have hpermI : ((kept N E).map (·.1)).Perm [N.inc[q.1], N.inc[q.2]] := by
      refine (List.perm_ext_iff_of_nodup ?_ (by simp [hI12])).2 fun I ↦ ?_
      · refine (List.filter_sublist.map _).nodup ?_
        rw [incData_map_inc hA]
        exact hinc
      · simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact (hkept t (mem_incData_of_kept ht)).1 ht
        · rintro (rfl | rfl)
          · obtain ⟨t, ht, ht1⟩ := exists_incData hN (List.getElem_mem hq1')
            exact ⟨t, (hkept t ht).2 (Or.inl ht1), ht1⟩
          · obtain ⟨t, ht, ht1⟩ := exists_incData hN (List.getElem_mem hq2')
            exact ⟨t, (hkept t ht).2 (Or.inr ht1), ht1⟩
    have hev := hσ a (by rw [hV]; exact List.mem_singleton_self a)
    have hcount : ((N.att.zip N.ext).filter fun p ↦ p.1 == a &&
        selD (dropped N E) σ p.2).length =
        (if σ (extName N.inc[q.1].edge) then 1 else 0) +
          (if σ (extName N.inc[q.2].edge) then 1 else 0) := by
      rw [← incData_map_att_ext hA, List.filter_map, List.length_map,
        ← List.countP_eq_length_filter]
      have := countP_kept (E := E) hnd σ (fun t ↦ t.2.1 == a)
      simp only [Function.comp_def] at this ⊢
      rw [this]
      have e1 : (kept N E).countP (fun t ↦ t.2.1 == a && σ t.2.2.1) =
          ((kept N E).map (·.1)).countP fun I ↦ σ (extName I.edge) := by
        rw [List.countP_map]
        refine List.countP_congr fun t ht ↦ ?_
        have hta : t.2.1 = a := by
          refine hatt _ ?_
          rw [← incData_map_att hA]
          exact List.mem_map_of_mem (mem_incData_of_kept ht)
        simp [hta, hname t (mem_incData_of_kept ht)]
      rw [e1, hpermI.countP_eq]
      simp only [List.countP_cons, List.countP_nil]
      split_ifs <;> simp_all
    have hE0' : ((N.H.edges.zip N.aux).filter fun p ↦ (p.1.1 == a || p.1.2 == a) &&
        selD (dropped N E) σ p.2).length = 0 := by
      rw [hE0]; rfl
    rw [hE0', hcount, zero_add] at hev
    have hs' := (hkept t0 ht0').1 ht0
    rw [hname t0 ht0'] at hσs
    have hb : σ (extName N.inc[q.1].edge) = true ∧ σ (extName N.inc[q.2].edge) = true := by
      rcases hs' with h | h <;> rw [h] at hσs
      · refine ⟨hσs, ?_⟩
        by_contra h2
        simp only [hσs, ↓reduceIte, h2] at hev
        exact Nat.not_even_one hev
      · refine ⟨?_, hσs⟩
        by_contra h1
        simp only [hσs, ↓reduceIte, h1] at hev
        exact Nat.not_even_one hev
    have hpat : ∀ j < N.inc.length, selD (dropped N E) σ (N.ext.getD j 0) =
        (j == q.1 || j == q.2) := by
      intro j hj
      obtain ⟨t, ht, ht1, ht2⟩ := incData_getElem hN hj
      rw [← ht2, selD_name hnd σ ht, hname t ht, ht1]
      have hk := hkeep j hj
      by_cases hj1 : j = q.1
      · subst hj1
        simp [hk, hb.1]
      · by_cases hj2 : j = q.2
        · subst hj2
          simp [hk, hb.2]
        · have : N.inc[j].edge ∉ E := fun h ↦ (hk.1 h).elim hj1 hj2
          simp [this, hj1, hj2]
    have := hclause q hq _ hpat
    rw [hcost]
    linarith
  · rw [Bool.not_eq_true] at hσs
    rw [hcorr0 hσs, sub_zero]
    exact (hS _ hσ).2.2.2.2.2

end PartInc

/-! ### Membership in the glued edges -/

section Glued

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

theorem mem_glueE {e : ℕ} : e ∈ glueE Gx bi R ↔ ∃ k, k < bi.edges.length ∧ 2 * k + 1 ∈ R ∧
    (qe (bi.quot Gx) k).1 ≠ 0 ∧ (qe (bi.quot Gx) k).2 ≠ 0 ∧ he bi k = e := by
  simp only [glueE, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨hk, h1, h2, h3⟩, rfl⟩
    exact ⟨k, hk, h1, h2, h3, rfl⟩
  · rintro ⟨k, hk, h1, h2, h3, rfl⟩
    exact ⟨k, ⟨hk, h1, h2, h3⟩, rfl⟩

theorem he_mem_glueE (h : bi.OK Gx) {k : ℕ} (hk : k < bi.edges.length) :
    he bi k ∈ glueE Gx bi R ↔
      2 * k + 1 ∈ R ∧ (qe (bi.quot Gx) k).1 ≠ 0 ∧ (qe (bi.quot Gx) k).2 ≠ 0 := by
  rw [mem_glueE]
  constructor
  · rintro ⟨k', hk', h1, h2, h3, he'⟩
    have : k' = k := by rw [← OKF.idx_he h hk', he', OKF.idx_he h hk]
    subst this
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨k, hk, h1, h2, h3, rfl⟩

theorem glueE_nodup (h : bi.OK Gx) : (glueE Gx bi R).Nodup := by
  refine (List.nodup_range.filter _).map_on fun x hx y hy hxy ↦ ?_
  simp only [List.mem_filter, List.mem_range] at hx hy
  rw [← OKF.idx_he h hx.1, hxy, OKF.idx_he h hy.1]

theorem extName_inj {e e' : ℕ} (h : extName e = extName e') : e = e' := by
  simp only [extName] at h
  omega

end Glued

theorem count_flatMap_nodup {α : Type*} (l : List α) (f : α → List ℕ)
    (hf : ∀ a ∈ l, (f a).Nodup) (s : ℕ) :
    (l.flatMap f).count s = l.countP fun a ↦ decide (s ∈ f a) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.count_append, ih fun b hb ↦ hf b (List.mem_cons_of_mem _ hb),
      List.countP_cons, (hf a List.mem_cons_self).count]
    by_cases h : s ∈ f a
    · simp [h]; omega
    · simp [h]

/-! ### The parts -/

section Parts

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

namespace RF

variable (hf : RF Gx bi R)
include hf

theorem kid_wf {i : ℕ} (hi : i < bi.kids.length) : (kd bi i).res.net.WF :=
  (OKF.kid hf.ok hi).2.2.2.1.1

theorem kid_sound {i : ℕ} (hi : i < bi.kids.length) :
    (kd bi i).res.net.Sound Gx (kd bi i).W :=
  (OKF.kid hf.ok hi).2.2.2.1.2.1

theorem kid_incOK {i : ℕ} (hi : i < bi.kids.length) :
    IncOK Gx (kd bi i).W (kd bi i).res.net.inc :=
  (OKF.kid hf.ok hi).2.2.2.1.2.2.1

theorem part_wf {i : ℕ} (hi : i < bi.kids.length) : (part Gx bi R i).1.WF :=
  partNet_wf (hf.kid_wf hi)

theorem mem_part_inc {i : ℕ} (hi : i < bi.kids.length) {j : Inc} :
    j ∈ (part Gx bi R i).1.inc ↔
      j ∈ (kd bi i).res.net.inc ∧ 2 * bi.edges.idxOf j.edge + 1 ∈ R := by
  rw [part, mem_partNet_inc (hf.kid_wf hi)]
  refine and_congr_right fun hj ↦ ?_
  exact hf.mem_keepE (OKF.inc_info hf.ok hi hj).1

/-- The names of a part: the reached edges at the kid. -/
theorem ext_part {i : ℕ} (hi : i < bi.kids.length) {s : ℕ} :
    s ∈ (part Gx bi R i).1.ext ↔ ∃ k, k < bi.edges.length ∧ s = extName (he bi k) ∧
      IsEnd (bi.quot Gx) (i + 1) k ∧ 2 * k + 1 ∈ R := by
  rw [(hf.part_wf hi).ext_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨hj, hR⟩ := (hf.mem_part_inc hi).1 hj
    obtain ⟨hk, hhe, -, hend⟩ := OKF.inc_joins hf.ok hi hj
    exact ⟨_, hk, by rw [hhe], hend, hR⟩
  · rintro ⟨k, hk, rfl, hend, hR⟩
    obtain ⟨j, hj, hje⟩ := OKF.inc_of_end hf.ok hi hend
    refine ⟨j, (hf.mem_part_inc hi).2 ⟨hj, ?_⟩, by rw [hje]⟩
    rwa [hje, OKF.idx_he hf.ok hk]

/-- The ends of the quotient edge `k` are distinct members. -/
theorem qe_ne {k : ℕ} (hk : k < bi.edges.length) :
    (qe (bi.quot Gx) k).1 ≠ (qe (bi.quot Gx) k).2 ∧ (qe (bi.quot Gx) k).1 < bi.kids.length + 1 ∧
      (qe (bi.quot Gx) k).2 < bi.kids.length + 1 := by
  have := (OKF.quot_wf hf.ok).2 _ (List.getElem_mem (by rwa [OKF.quot_len]))
  have hq : qe (bi.quot Gx) k = (bi.quot Gx).edges[k]'(by rwa [OKF.quot_len]) :=
    List.getD_eq_getElem _ _ _
  rw [← hq] at this
  obtain ⟨h1, h2, h3⟩ := this
  simp only [BlockIn.quot, List.mem_range] at h1 h2
  exact ⟨h3, h1, h2⟩

omit hf in
theorem isEnd_iff {k v : ℕ} (hk : k < bi.edges.length) :
    IsEnd (bi.quot Gx) v k ↔ (qe (bi.quot Gx) k).1 = v ∨ (qe (bi.quot Gx) k).2 = v := by
  unfold IsEnd
  rw [OKF.quot_len]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hk, h⟩⟩

/-- Both ends of a reached edge are reached. -/
theorem ends_reached {k : ℕ} (hk : k < bi.edges.length) (hR : 2 * k + 1 ∈ R) :
    2 * (qe (bi.quot Gx) k).1 ∈ R ∧ 2 * (qe (bi.quot Gx) k).2 ∈ R :=
  ⟨hf.rinv.closed k _ ((isEnd_iff hk).2 (Or.inl rfl)) hR,
    hf.rinv.closed k _ ((isEnd_iff hk).2 (Or.inr rfl)) hR⟩

theorem part_ext_nodup {i : ℕ} (hi : i < bi.kids.length) : (part Gx bi R i).1.ext.Nodup :=
  (hf.part_wf hi).nodup_ext

theorem count_parts_ext (s : ℕ) :
    ((parts Gx bi R).flatMap fun p ↦ p.1.ext).count s =
      (Kr bi R).countP fun i ↦ decide (s ∈ (part Gx bi R i).1.ext) := by
  rw [parts, List.flatMap_map]
  exact count_flatMap_nodup _ _ (fun i hi ↦ hf.part_ext_nodup (mem_Kr.1 hi).1) s

theorem idx_nodup : (((Kr bi R).flatMap fun i ↦ i :: attached Gx bi R i) ++
    (tops Gx bi R).flatMap (under Gx bi R)).Nodup :=
  hf.idx_perm.nodup_iff.2 List.nodup_range

theorem idx_lt {u : ℕ} (hu : u ∈ ((Kr bi R).flatMap fun i ↦ i :: attached Gx bi R i) ++
    (tops Gx bi R).flatMap (under Gx bi R)) : u < bi.kids.length :=
  List.mem_range.1 (hf.idx_perm.subset hu)

omit hf in
theorem parts_U : (parts Gx bi R).flatMap Prod.snd =
    piece bi ((Kr bi R).flatMap fun i ↦ i :: attached Gx bi R i) := by
  rw [parts, List.flatMap_map, piece_flatMap]
  refine List.flatMap_congr fun i _ ↦ ?_
  rw [piece_cons]
  rfl

theorem parts_U_nodup : ((parts Gx bi R).flatMap Prod.snd).Nodup := by
  rw [parts_U]
  exact piece_nodup hf.ok (List.nodup_append.1 hf.idx_nodup).1
    fun u hu ↦ hf.idx_lt (List.mem_append_left _ hu)

theorem verts_nodup : ((parts Gx bi R).flatMap fun p ↦ p.1.H.verts).Nodup := by
  rw [parts, List.flatMap_map]
  refine List.nodup_flatMap.2 ⟨fun i hi ↦ (hf.kid_wf (mem_Kr.1 hi).1).1.1,
    (List.nodup_range.filter _).imp_of_mem fun {i i'} hi hi' hne x hx hx' ↦ hne ?_⟩
  have hi := (mem_Kr.1 hi).1
  have hi' := (mem_Kr.1 hi').1
  exact OKF.W_eq hf.ok hi hi' (hf.own _ (kd_mem hi) x hx) (hf.own _ (kd_mem hi') x hx')

omit hf in
theorem aux_sub : ((parts Gx bi R).flatMap fun p ↦ p.1.aux).Sublist bi.auxNames := by
  rw [parts, List.flatMap_map, BlockIn.auxNames,
    ← flatMap_range_kd bi fun k ↦ k.res.net.aux]
  exact List.filter_sublist.flatMap _

theorem ext_sub {s : ℕ} (hs : s ∈ (parts Gx bi R).flatMap fun p ↦ p.1.ext) :
    s ∈ bi.extNames := by
  rw [parts, List.flatMap_map] at hs
  obtain ⟨i, hi, hs⟩ := List.mem_flatMap.1 hs
  have hi := (mem_Kr.1 hi).1
  exact List.mem_flatMap.2 ⟨kd bi i, kd_mem hi, partNet_ext_sub (hf.kid_wf hi) hs⟩

theorem part_incOK {i : ℕ} (hi : i ∈ Kr bi R) :
    IncOK Gx (part Gx bi R i).2 (part Gx bi R i).1.inc := by
  have hi' := (mem_Kr.1 hi).1
  have hok := hf.kid_incOK hi'
  refine ⟨?_, fun j hj ↦ ?_⟩
  · refine (List.Sublist.map _ ?_).nodup hok.1
    rw [part, partNet, ← incData_map_inc (hf.kid_wf hi').aligned]
    exact List.filter_sublist.map _
  · obtain ⟨hj, hR⟩ := (hf.mem_part_inc hi').1 hj
    obtain ⟨h1, h2, h3, h4⟩ := hok.2 j hj
    refine ⟨h1, List.mem_append_left _ h2, ?_, h4⟩
    change j.far ∉ (kd bi i).W ++ piece bi (attached Gx bi R i)
    rw [List.mem_append, not_or]
    refine ⟨h3, fun hW ↦ ?_⟩
    obtain ⟨u, hu, hxu⟩ := mem_piece.1 hW
    obtain ⟨hult, huR, -⟩ := mem_attached.1 hu
    obtain ⟨hk, -, hJ, -⟩ := OKF.inc_joins hf.ok hi' hj
    obtain ⟨-, -, hfar, -, -, -⟩ := OKF.inc_info hf.ok hi' hj
    have hend := (isEnd_of_joins (by rwa [OKF.quot_len]) hJ).2
    have hmR := hf.rinv.closed _ _ hend hR
    obtain ⟨hm, hmem⟩ := OKF.mem_memV hf.ok hfar
    unfold memV at hmem
    split_ifs at hmem with h0
    · exact OKF.par_W hf.ok hult hmem hxu
    · have hlt : bi.memberOf j.far - 1 < bi.kids.length := by omega
      have := OKF.W_eq hf.ok hult hlt hxu (OKF.V_W hf.ok hlt hmem)
      apply huR
      rw [this, show bi.memberOf j.far - 1 + 1 = bi.memberOf j.far by omega]
      exact hmR

omit hf in
theorem glueNames_once (G R' : List ℕ) : Net.glueNames (onceGlue G R') = G.map extName := by
  simp [Net.glueNames, onceGlue]

/-- **The parts glue**: the conditions of `Net.glue` along the reached edges between kids. -/
theorem glueOK : GlueOK Gx (parts Gx bi R) (onceGlue (glueE Gx bi R) (resE Gx bi R)) := by
  have hKr : ∀ p ∈ parts Gx bi R, ∃ i ∈ Kr bi R, p = part Gx bi R i := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact ⟨i, hi, rfl⟩
  have hdisj := hf.ok.2.2.2.2.2.2.2.2.2.1
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, hf.parts_U_nodup, hf.verts_nodup,
    RF.aux_sub.nodup hf.ok.2.2.2.2.2.2.2.2.1, fun s hs hs' ↦ ?_, ?_, fun g hg ↦ ?_,
    fun s hs ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hKr p hp
    exact hf.part_wf (mem_Kr.1 hi).1
  · obtain ⟨i, hi, rfl⟩ := hKr p hp
    exact hf.part_incOK hi
  · exact hdisj (RF.aux_sub.subset hs) (hf.ext_sub hs')
  · rw [onceGlue_fst]
    exact glueE_nodup hf.ok
  · obtain ⟨e, he', rfl⟩ := List.mem_map.1 hg
    obtain ⟨k, hk, hR, h1, h2, rfl⟩ := mem_glueE.1 he'
    rw [hf.count_parts_ext, List.countP_eq_length_filter]
    obtain ⟨hne, hlt1, hlt2⟩ := hf.qe_ne hk
    obtain ⟨hR1, hR2⟩ := hf.ends_reached hk hR
    set x := (qe (bi.quot Gx) k).1 with hx
    set y := (qe (bi.quot Gx) k).2 with hy
    have hperm : ((Kr bi R).filter fun i ↦ decide (extName (he bi k) ∈ (part Gx bi R i).1.ext)).Perm
        [x - 1, y - 1] := by
      refine (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).filter _)
        (by simp; omega)).2 fun i ↦ ?_
      rw [List.mem_filter, decide_eq_true_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hi, hs⟩
        obtain ⟨k', hk', hs', hend, -⟩ := (hf.ext_part (mem_Kr.1 hi).1).1 hs
        have : k' = k := by
          rw [← OKF.idx_he hf.ok hk', ← extName_inj hs', OKF.idx_he hf.ok hk]
        subst this
        rw [isEnd_iff hk] at hend
        omega
      · intro hi
        have hi' : i < bi.kids.length ∧ 2 * (i + 1) ∈ R := by
          rcases hi with rfl | rfl
          · exact ⟨by omega, by rwa [show x - 1 + 1 = x by omega]⟩
          · exact ⟨by omega, by rwa [show y - 1 + 1 = y by omega]⟩
        refine ⟨mem_Kr.2 hi', (hf.ext_part hi'.1).2 ⟨k, hk, rfl, (isEnd_iff hk).2 ?_, hR⟩⟩
        omega
    rw [hperm.length_eq]
    rfl
  · rw [hf.count_parts_ext, List.countP_eq_length_filter]
    by_contra hc
    rw [not_le] at hc
    obtain ⟨l, hl_def⟩ : ∃ l, l = (Kr bi R).filter fun i ↦ decide (s ∈ (part Gx bi R i).1.ext) :=
      ⟨_, rfl⟩
    rw [← hl_def] at hc
    have hl : l.Nodup := hl_def ▸ (List.nodup_range.filter _).filter _
    have h0 : l[0] ∈ l := List.getElem_mem (by omega)
    have h1 : l[1] ∈ l := List.getElem_mem (by omega)
    have h01 : l[0] ≠ l[1] := fun h ↦ absurd ((hl.getElem_inj_iff).1 h) (by omega)
    obtain ⟨a, h0, b, h1, h01⟩ : ∃ a ∈ l, ∃ b ∈ l, a ≠ b := ⟨l[0], h0, l[1], h1, h01⟩
    rw [hl_def, List.mem_filter, decide_eq_true_eq] at h0 h1
    obtain ⟨k, hk, rfl, hend, hR⟩ := (hf.ext_part (mem_Kr.1 h0.1).1).1 h0.2
    obtain ⟨k', hk', hs', hend', -⟩ := (hf.ext_part (mem_Kr.1 h1.1).1).1 h1.2
    have : k' = k := by
      rw [← OKF.idx_he hf.ok hk', ← extName_inj hs', OKF.idx_he hf.ok hk]
    subst this
    rw [isEnd_iff hk] at hend hend'
    apply hs
    rw [glueNames_once]
    refine List.mem_map_of_mem ((he_mem_glueE hf.ok hk).2 ⟨hR, ?_, ?_⟩) <;> omega

/-! #### Soundness of the parts -/

/-- The forest edge of an unreached kid joins it to its parent in the forest: the root member of
its tree, or an unreached kid with the same anchor. -/
theorem fk_edge {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    fk Gx bi R u < bi.edges.length ∧ ∃ p x y, x ∈ (kd bi u).V ∧ y ∈ memV bi p ∧
      (Gx.edges.getD (he bi (fk Gx bi R u)) (0, 0) = (x, y) ∨
        Gx.edges.getD (he bi (fk Gx bi R u)) (0, 0) = (y, x)) ∧
      (p = (anc Gx bi R u).1 ∨ ∃ u', p = u' + 1 ∧ u' < bi.kids.length ∧ 2 * (u' + 1) ∉ R ∧
        anc Gx bi R u' = anc Gx bi R u) := by
  obtain ⟨i, hi, hiu⟩ := hf.exists_step hu hR
  rw [RF.fk_eq hi hiu]
  obtain ⟨hk, hJ, -, -, -, -⟩ := hf.forest_step hi
  rw [hiu] at hJ
  obtain ⟨y, x, hy, hx, hends⟩ := hf.edge_memV hk hJ
  rw [mem_memV_succ] at hx
  refine ⟨hk, _, x, y, hx, hy, hends.symm, ?_⟩
  have hanc := RF.anc_eq hi hiu
  rcases anchor_spec RF.forest_nodup hf.forest_par hi with ⟨-, h'⟩ | ⟨-, j, hj, hje, h'⟩
  · left
    rw [hanc, h']
  · right
    obtain ⟨-, -, -, hlt, heq, hRj⟩ := hf.forest_step (Nat.lt_trans hj hi)
    refine ⟨_, hje.symm.trans heq, hlt, by rwa [← heq], ?_⟩
    rw [RF.anc_eq (Nat.lt_trans hj hi) heq, hanc]
    exact h'

theorem item_len {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    (item Gx bi R u).1.length = Gx.edges.length ∧ (item Gx bi R u).2 < Gx.edges.length :=
  ⟨(hf.validA hu hR).1, hf.he_lt (hf.fk_edge hu hR).1⟩

/-- The support of the fixed multiset of a closed family `L` of unreached kids with anchor root
`a`: inside their pieces, except for ends at the member `a`. -/
theorem fix_in {L : List ℕ} {a : ℕ}
    (hL : ∀ u ∈ L, u < bi.kids.length ∧ 2 * (u + 1) ∉ R ∧ (anc Gx bi R u).1 = a)
    (hcl : ∀ u ∈ L, ∀ u', u' < bi.kids.length → 2 * (u' + 1) ∉ R →
      anc Gx bi R u' = anc Gx bi R u → u' ∈ L)
    {e : Gx.Edge} (he' : 0 < fixM Gx (L.map (item Gx bi R)) e) :
    ((Gx.ends e).1 ∈ piece bi L ∨ (Gx.ends e).2 ∈ piece bi L) ∧
      ((Gx.ends e).1 ∈ piece bi L ∨ (Gx.ends e).1 ∈ memV bi a) ∧
      ((Gx.ends e).2 ∈ piece bi L ∨ (Gx.ends e).2 ∈ memV bi a) := by
  obtain ⟨it, hit, hpos⟩ := fixM_pos he'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hit
  obtain ⟨hlt, hR, ha⟩ := hL u hu
  have hW : ∀ x ∈ (kd bi u).W, x ∈ piece bi L := fun x hx ↦ mem_piece.2 ⟨u, hu, hx⟩
  rcases hpos with hpos | hpos
  · obtain ⟨-, hin, -, -⟩ := hf.validA hlt hR
    obtain ⟨h1, h2⟩ := hin e hpos
    exact ⟨Or.inl (hW _ h1), Or.inl (hW _ h1), Or.inl (hW _ h2)⟩
  · obtain ⟨-, p, x, y, hx, hy, hends, hp⟩ := hf.fk_edge hlt hR
    have hxW := hW x (OKF.V_W hf.ok hlt hx)
    have hy' : y ∈ piece bi L ∨ y ∈ memV bi a := by
      rcases hp with rfl | ⟨u', rfl, hu', hR', hanc⟩
      · exact Or.inr (ha ▸ hy)
      · exact Or.inl (mem_piece.2 ⟨u', hcl u hu u' hu' hR' hanc,
          OKF.V_W hf.ok hu' (mem_memV_succ.1 hy)⟩)
    have hends' : Gx.ends e = (x, y) ∨ Gx.ends e = (y, x) := by
      rw [← getD_edges_val, ← hpos]
      exact hends
    rcases hends' with h | h <;> rw [h]
    · exact ⟨Or.inl hxW, Or.inl hxW, hy'⟩
    · exact ⟨Or.inr hxW, hy', Or.inl hxW⟩

/-- The fixed multiset of a closed family links each piece to a vertex of the anchor root. -/
theorem fix_link {L : List ℕ} {a : ℕ}
    (hL : ∀ u ∈ L, u < bi.kids.length ∧ 2 * (u + 1) ∉ R ∧ (anc Gx bi R u).1 = a)
    (hcl : ∀ u ∈ L, ∀ u', u' < bi.kids.length → 2 * (u' + 1) ∉ R →
      anc Gx bi R u' = anc Gx bi R u → u' ∈ L)
    {u : ℕ} (hu : u ∈ L) : ∃ y ∈ memV bi a, ∀ x ∈ (kd bi u).W,
      Gx.Linked (fun e ↦ 0 < fixM Gx (L.map (item Gx bi R)) e) x y := by
  obtain ⟨hlt, hR, ha⟩ := hL u hu
  obtain ⟨-, -, -, -, -, -, j, hj, hjT, hja, hjτ⟩ := hf.anc_info hlt hR
  obtain ⟨y, hy, hall⟩ := hf.tree_link (M := fixM Gx (L.map (item Gx bi R))) (a := a)
    (τ := (anc Gx bi R u).2) (fun u' hu' hR' hanc' ↦ by
      have hu'L : u' ∈ L := hcl u hu u' hu' hR' (hanc'.trans (Prod.ext ha.symm rfl))
      exact ⟨fun e he ↦ fixM_pos_of_closed (List.mem_map_of_mem hu'L) he,
        fun e he ↦ fixM_pos_of_edge (List.mem_map_of_mem hu'L) he.symm⟩)
    hj hjT (hja.trans ha) hjτ
  exact ⟨y, hy, hall u hlt hR (Prod.ext ha rfl)⟩

theorem fix_even {L : List ℕ}
    (hL : ∀ u ∈ L, u < bi.kids.length ∧ 2 * (u + 1) ∉ R) (v : ℕ) :
    Even (Gx.degOf (fixM Gx (L.map (item Gx bi R))) v) := by
  refine fixM_even (fun it hit ↦ ?_) v
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hit
  exact (hf.validA (hL u hu).1 (hL u hu).2).2.2.2

theorem fix_sum {L : List ℕ}
    (hL : ∀ u ∈ L, u < bi.kids.length ∧ 2 * (u + 1) ∉ R) :
    (fixOf Gx.edges.length (L.map (item Gx bi R))).sum =
      (L.map fun u ↦ (kd bi u).res.closed.sum + 2).sum := by
  rw [sum_fixOf fun it hit ↦ ?_, List.map_map]
  · rfl
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hit
    exact hf.item_len (hL u hu).1 (hL u hu).2

omit hf in
theorem attached_cl (i : ℕ) :
    (∀ u ∈ attached Gx bi R i, u < bi.kids.length ∧ 2 * (u + 1) ∉ R ∧
      (anc Gx bi R u).1 = i + 1) ∧
    ∀ u ∈ attached Gx bi R i, ∀ u', u' < bi.kids.length → 2 * (u' + 1) ∉ R →
      anc Gx bi R u' = anc Gx bi R u → u' ∈ attached Gx bi R i :=
  ⟨fun _ hu ↦ mem_attached.1 hu, fun _ hu _ hu' hR' hanc ↦
    mem_attached.2 ⟨hu', hR', by rw [hanc]; exact (mem_attached.1 hu).2.2⟩⟩

omit hf in
theorem under_cl (t : ℕ) :
    (∀ u ∈ under Gx bi R t, u < bi.kids.length ∧ 2 * (u + 1) ∉ R ∧ (anc Gx bi R u).1 = 0) ∧
    ∀ u ∈ under Gx bi R t, ∀ u', u' < bi.kids.length → 2 * (u' + 1) ∉ R →
      anc Gx bi R u' = anc Gx bi R u → u' ∈ under Gx bi R t :=
  ⟨fun _ hu ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_under.1 hu
    exact ⟨h1, h2, by rw [h3]⟩, fun _ hu _ hu' hR' hanc ↦
    mem_under.2 ⟨hu', hR', by rw [hanc]; exact (mem_under.1 hu).2.2⟩⟩

/-- The pair data of a marked pair kid: a compatible pair whose two incidences are exactly the
kept ones. -/
theorem marked_pair {i : ℕ} (hi : i < bi.kids.length) (hty : (kd bi i).res.ty = .P)
    (hm : markB (bi.quot Gx) R (pData bi i) = true) :
    ∃ q ∈ (kd bi i).res.compat, ∀ j (hj : j < (kd bi i).res.net.inc.length),
      (kd bi i).res.net.inc[j].edge ∈ keepE bi R ↔ j = q.1 ∨ j = q.2 := by
  have hnd := inc_nodup hf.ok hi
  have hnode : ∀ j (hj : j < (kd bi i).res.net.inc.length),
      pNode bi (kd bi i).res.net j ∈ fanT (bi.quot Gx) (i + 1) ∧
        (pNode bi (kd bi i).res.net j ∈ R ↔ (kd bi i).res.net.inc[j].edge ∈ keepE bi R) := by
    intro j hj
    have hmem := OKF.inc_joins hf.ok hi (List.getElem_mem hj)
    rw [pNode, List.getD_eq_getElem _ _ hj, mem_fanT, sa_vert_edge,
      hf.mem_keepE (OKF.inc_info hf.ok hi (List.getElem_mem hj)).1]
    exact ⟨hmem.2.2.2, Iff.rfl⟩
  have hinj : ∀ j j' (hj : j < (kd bi i).res.net.inc.length)
      (hj' : j' < (kd bi i).res.net.inc.length),
      pNode bi (kd bi i).res.net j = pNode bi (kd bi i).res.net j' → j = j' := by
    intro j j' hj hj' h
    rw [pNode, pNode, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj'] at h
    have e1 := (OKF.inc_info hf.ok hi (List.getElem_mem hj)).1
    have e2 := (OKF.inc_info hf.ok hi (List.getElem_mem hj')).1
    have := OKF.idx_inj e1 e2 (by omega)
    have hj2 : j < ((kd bi i).res.net.inc.map Inc.edge).length := by simpa using hj
    have hj2' : j' < ((kd bi i).res.net.inc.map Inc.edge).length := by simpa using hj'
    exact (hnd.getElem_inj_iff (hi := hj2) (hj := hj2')).1 (by simpa using this)
  rw [markB, List.any_eq_true] at hm
  obtain ⟨p, hp, hpd⟩ := hm
  rw [decide_eq_true_eq] at hpd
  obtain ⟨h1, h2, h3⟩ := hpd
  simp only [pData, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have hval := (OKF.kid hf.ok hi).2.2.2.1.2.2.2.2
  rw [hty] at hval
  obtain ⟨a, -, -, -, -, -, hcp, -⟩ := hval
  obtain ⟨hq1, hq2, -⟩ := hcp q hq
  refine ⟨q, hq, fun j hj ↦ ?_⟩
  rw [← (hnode j hj).2]
  constructor
  · intro hR
    rcases h3 _ (hnode j hj).1 hR with h | h
    · exact Or.inl (hinj _ _ hj hq1 h)
    · exact Or.inr (hinj _ _ hj hq2 h)
  · rintro (rfl | rfl)
    · exact h1
    · exact h2

/-- **Soundness of a part.** -/
theorem part_sound {i : ℕ} (hi : i ∈ Kr bi R) :
    (part Gx bi R i).1.Sound Gx (part Gx bi R i).2 := by
  obtain ⟨hi', hiR⟩ := mem_Kr.1 hi
  obtain ⟨hL, hcl⟩ := RF.attached_cl (Gx := Gx) (bi := bi) (R := R) i
  change (partNet _ _ _ _).Sound Gx ((kd bi i).W ++ piece bi (attached Gx bi R i))
  refine partNet_sound (hf.kid_wf hi') (hf.kid_sound hi') (hf.kid_incOK hi') (fun σ hσ ↦ ?_)
    (length_fixOf _ _) (fun v ↦ ?_) (fun e he' ↦ ?_) (fun v hv ↦ ?_) (fun v hv hvW ↦ ?_)
  · cases hmk : mkOf Gx bi R i with
    | none =>
      have : corr (kd bi i).res.net (keepE bi R) none σ = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
          split_ifs <;> simp_all
      rw [this, sub_zero]
      exact (hf.kid_sound hi' _ hσ).2.2.2.2.2
    | some s =>
      unfold mkOf at hmk
      split_ifs at hmk with hc
      obtain ⟨t, ht, hts⟩ := Option.map_eq_some_iff.1 hmk
      obtain ⟨q, hq, hkeep⟩ := hf.marked_pair hi' hc.1 hc.2
      have hval := (OKF.kid hf.ok hi').2.2.2.1.2.2.2.2
      rw [hc.1] at hval
      exact pair_cost (hf.kid_wf hi') (hf.kid_sound hi') hval hq hkeep
        ⟨t, List.mem_of_head? ht, hts⟩ σ hσ
  · rw [mult_fixOf]
    exact hf.fix_even (fun u hu ↦ ⟨(hL u hu).1, (hL u hu).2.1⟩) v
  · rw [mult_fixOf] at he'
    obtain ⟨-, h1, h2⟩ := hf.fix_in hL hcl he'
    have hV : ∀ x, x ∈ memV bi (i + 1) → x ∈ (kd bi i).W := fun x hx ↦
      OKF.V_W hf.ok hi' (mem_memV_succ.1 hx)
    constructor
    · rcases h1 with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ (hV _ h)
    · rcases h2 with h | h
      · exact List.mem_append_right _ h
      · exact List.mem_append_left _ (hV _ h)
  · obtain ⟨u, hu, hvu⟩ := mem_piece.1 hv
    obtain ⟨y, hy, hall⟩ := hf.fix_link hL hcl hu
    refine ⟨y, OKF.V_W hf.ok hi' (mem_memV_succ.1 hy), ?_⟩
    rw [mult_fixOf]
    exact hall v hvu
  · obtain ⟨u, hu, hvu⟩ := mem_piece.1 hv
    obtain ⟨hu', huR, -⟩ := hL u hu
    have := OKF.W_eq hf.ok hu' hi' hvu hvW
    subst this
    exact huR hiR

/-! #### Soundness of the variable group -/

end RF

/-- Two parts share a reserved edge. -/
def ResRel (Gx : MGraph) (bi : BlockIn) (R : List ℕ) (p q : Net × List ℕ) : Prop :=
  p ∈ parts Gx bi R ∧ q ∈ parts Gx bi R ∧
    ∃ e ∈ resE Gx bi R, e ∈ p.1.inc.map Inc.edge ∧ e ∈ q.1.inc.map Inc.edge

namespace RF

variable (hf : RF Gx bi R)
include hf

omit hf in
theorem spanT_step {j : ℕ} (hj : j < (spanT (bi.quot Gx) 0 R).length) :
    (spanT (bi.quot Gx) 0 R)[j].1 < bi.edges.length ∧
      2 * (spanT (bi.quot Gx) 0 R)[j].1 + 1 ∈ R ∧
      (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).1 ≠ 0 ∧
      (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).2 ≠ 0 ∧
      Ears.Joins (qe (bi.quot Gx)) (spanT (bi.quot Gx) 0 R)[j].1
        (spanT (bi.quot Gx) 0 R)[j].2.1 (spanT (bi.quot Gx) 0 R)[j].2.2 ∧
      (spanT (bi.quot Gx) 0 R)[j].2.1 ∈ [(kidsOf (bi.quot Gx) 0 R).headD 0] ++
        ((spanT (bi.quot Gx) 0 R).take j).map (·.2.2) := by
  unfold spanT at hj ⊢
  have hg := grow_spec' (ne := (bi.quot Gx).edges.length) (en := qe (bi.quot Gx))
    (Ek := spanEk (bi.quot Gx) 0 R) (X := spanX 0 R) (f := (bi.quot Gx).verts.length + 1)
    (T := [(kidsOf (bi.quot Gx) 0 R).headD 0]) hj
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hg
  simp only [spanEk, decide_eq_true_eq] at h2
  exact ⟨lt_of_lt_of_eq h1 OKF.quot_len, h2.1, h2.2.1, h2.2.2, h3, h4⟩

theorem resE_sub : ∀ e ∈ resE Gx bi R, e ∈ glueE Gx bi R := by
  intro e he'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he'
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨hk, hR, h1, h2, -⟩ := RF.spanT_step hj
  exact (he_mem_glueE hf.ok hk).2 ⟨hR, h1, h2⟩

theorem resE_nodup : (resE Gx bi R).Nodup := by
  unfold resE
  rw [show (fun t : ℕ × ℕ × ℕ ↦ he bi t.1) = he bi ∘ Prod.fst from rfl, ← List.map_map]
  refine List.Nodup.map_on (fun x hx y hy hxy ↦ ?_) (grow_edges_nodup _ _)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hy
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht'
  rw [← OKF.idx_he hf.ok (RF.spanT_step hj).1, hxy, OKF.idx_he hf.ok (RF.spanT_step hj').1]

theorem inc_part_of_end {i k : ℕ} (hi : i < bi.kids.length) (hk : k < bi.edges.length)
    (hR : 2 * k + 1 ∈ R) (hend : IsEnd (bi.quot Gx) (i + 1) k) :
    he bi k ∈ (part Gx bi R i).1.inc.map Inc.edge := by
  obtain ⟨j, hj, hje⟩ := OKF.inc_of_end hf.ok hi hend
  refine List.mem_map.2 ⟨j, (hf.mem_part_inc hi).2 ⟨hj, ?_⟩, hje⟩
  rwa [hje, OKF.idx_he hf.ok hk]

omit hf in
theorem mem_kidsOf {i : ℕ} (hi : i ∈ Kr bi R) : i + 1 ∈ kidsOf (bi.quot Gx) 0 R := by
  obtain ⟨hi, hR⟩ := mem_Kr.1 hi
  simp only [kidsOf, BlockIn.quot, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hR, by omega⟩

/-- The reserved edges connect the parts. -/
theorem parts_conn : ∀ p ∈ parts Gx bi R, ∀ q ∈ parts Gx bi R,
    Relation.EqvGen (fun p q ↦ p ∈ parts Gx bi R ∧ q ∈ parts Gx bi R ∧
      ∃ e ∈ resE Gx bi R, e ∈ p.1.inc.map Inc.edge ∧ e ∈ q.1.inc.map Inc.edge) p q := by
  intro p hp q hq
  obtain ⟨i0, hi0, -⟩ := List.mem_map.1 hp
  have hne : kidsOf (bi.quot Gx) 0 R ≠ [] := List.ne_nil_of_mem (RF.mem_kidsOf hi0)
  obtain ⟨hall, -⟩ := spanT_spec hf.qwf hf.rinv hne
  -- one reserved edge relates the parts of its ends
  have hrel : ∀ j (hj : j < (spanT (bi.quot Gx) 0 R).length),
      (part Gx bi R ((spanT (bi.quot Gx) 0 R)[j].2.1 - 1)) ∈ parts Gx bi R ∧
      (part Gx bi R ((spanT (bi.quot Gx) 0 R)[j].2.2 - 1)) ∈ parts Gx bi R ∧
      ∃ e ∈ resE Gx bi R,
        e ∈ (part Gx bi R ((spanT (bi.quot Gx) 0 R)[j].2.1 - 1)).1.inc.map Inc.edge ∧
        e ∈ (part Gx bi R ((spanT (bi.quot Gx) 0 R)[j].2.2 - 1)).1.inc.map Inc.edge := by
    intro j hj
    obtain ⟨hk, hR, h1, h2, hJ, -⟩ := RF.spanT_step hj
    obtain ⟨-, hlt1, hlt2⟩ := hf.qe_ne hk
    obtain ⟨hR1, hR2⟩ := hf.ends_reached hk hR
    have hab : ∀ a, (a = (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).1 ∨
        a = (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).2) →
        a - 1 ∈ Kr bi R ∧ IsEnd (bi.quot Gx) (a - 1 + 1) (spanT (bi.quot Gx) 0 R)[j].1 := by
      intro a ha
      have ha0 : a - 1 + 1 = a := by omega
      rw [ha0, mem_Kr, ha0, isEnd_iff hk]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rcases ha with rfl | rfl
      · exact hR1
      · exact hR2
    have hJ' : ((spanT (bi.quot Gx) 0 R)[j].2.1 =
          (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).1 ∨
        (spanT (bi.quot Gx) 0 R)[j].2.1 = (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).2) ∧
        ((spanT (bi.quot Gx) 0 R)[j].2.2 = (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).1 ∨
        (spanT (bi.quot Gx) 0 R)[j].2.2 = (qe (bi.quot Gx) (spanT (bi.quot Gx) 0 R)[j].1).2) := by
      rcases hJ with h | h <;> rw [h] <;> simp
    obtain ⟨ha, hae⟩ := hab _ hJ'.1
    obtain ⟨hb, hbe⟩ := hab _ hJ'.2
    exact ⟨List.mem_map_of_mem ha, List.mem_map_of_mem hb, he bi (spanT (bi.quot Gx) 0 R)[j].1,
      List.mem_map_of_mem (List.getElem_mem hj), hf.inc_part_of_end (mem_Kr.1 ha).1 hk hR hae,
      hf.inc_part_of_end (mem_Kr.1 hb).1 hk hR hbe⟩
  have key : ∀ j (hj : j < (spanT (bi.quot Gx) 0 R).length),
      Relation.EqvGen (ResRel Gx bi R)
        (part Gx bi R ((kidsOf (bi.quot Gx) 0 R).headD 0 - 1))
        (part Gx bi R ((spanT (bi.quot Gx) 0 R)[j].2.2 - 1)) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hr := Relation.EqvGen.rel (r := ResRel Gx bi R) _ _ (hrel j hj)
      obtain ⟨-, -, -, -, -, hpar⟩ := RF.spanT_step hj
      rcases List.mem_append.1 hpar with h | h
      · rw [List.mem_singleton.1 h] at hr
        exact hr
      · obtain ⟨t, ht, hta⟩ := List.mem_map.1 h
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem ht
        simp only [List.length_take] at hj'
        rw [List.getElem_take] at hta
        have := ih j' (by omega) (by omega)
        rw [hta] at this
        exact Relation.EqvGen.trans _ _ _ this hr
  have key' : ∀ i ∈ Kr bi R, Relation.EqvGen (ResRel Gx bi R)
      (part Gx bi R ((kidsOf (bi.quot Gx) 0 R).headD 0 - 1)) (part Gx bi R i) := by
    intro i hi
    rcases List.mem_cons.1 (hall _ (RF.mem_kidsOf hi)) with h | h
    · rw [← h]
      exact Relation.EqvGen.refl _
    · obtain ⟨t, ht, htv⟩ := List.mem_map.1 h
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      have := key j hj
      rwa [htv] at this
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hq
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (key' i hi)) (key' i' hi')

/-- **Soundness of the variable group.** -/
theorem var_sound : (varNet Gx bi R).Sound Gx ((parts Gx bi R).flatMap Prod.snd) :=
  hf.glueOK.glue_sound_once (fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    exact hf.part_sound hi) hf.resE_sub hf.resE_nodup hf.parts_conn

end RF

end Parts

/-! ### Connectivity of the variable group -/

theorem linked_lift {G K : MGraph} {P : ℕ × ℕ → Prop} (hsub : ∀ p ∈ G.edges, p ∈ K.edges ∧ P p)
    {S : G.Edge → Prop} {x y : ℕ} (h : G.Linked S x y) : K.Linked (fun e ↦ P (K.ends e)) x y := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, -, he'⟩ := hab
    have hm : (a, b) ∈ G.edges := he' ▸ List.get_mem _ _
    obtain ⟨h1, h2⟩ := hsub _ hm
    exact linked_of_mem h1 h2
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem incData_getElem' {N : Net} (hA : N.Aligned) {j : ℕ} (hj : j < N.inc.length) :
    ∃ t ∈ N.incData, t.1 = N.inc[j] ∧ t.2.1 = N.att.getD j 0 := by
  obtain ⟨-, -, h3, h4, h5⟩ := hA
  have hj' : j < N.incData.length := by simp [incData]; omega
  refine ⟨N.incData[j], List.getElem_mem hj', ?_, ?_⟩
  · simp [incData, List.getElem_zip]
  · rw [List.getD_eq_getElem _ _ (by omega)]
    simp [incData, List.getElem_zip]

/-- The vertices of the member `w` in the closed variable network: the root `ρ` for the parent,
the auxiliary vertices of the kid's network otherwise. -/
def vOf (bi : BlockIn) (ρ w x : ℕ) : Prop :=
  (w = 0 ∧ x = ρ) ∨ (w ≠ 0 ∧ x ∈ (kd bi (w - 1)).res.net.H.verts)

section Conn

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

namespace RF

variable (hf : RF Gx bi R)
include hf

theorem kid_conn {i : ℕ} (hi : i < bi.kids.length) : (kd bi i).res.net.H.IsConnected := by
  have hval := (OKF.kid hf.ok hi).2.2.2.1.2.2.2.2
  revert hval
  cases (kd bi i).res.ty with
  | A => exact fun h ↦ h.1.1
  | S =>
    rintro ⟨a, b, -, hV, hE, -⟩
    intro x hx y hy
    have hab : (kd bi i).res.net.H.Linked (fun _ ↦ True) a b := by
      have := linked_of_mem (K := (kd bi i).res.net.H) (P := fun _ ↦ True) (x := a) (y := b)
        (by rw [hE]; exact List.mem_singleton_self _) trivial
      exact this
    rw [hV] at hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Relation.EqvGen.refl _
    · exact hab
    · exact Relation.EqvGen.symm _ _ hab
    · exact Relation.EqvGen.refl _
  | P =>
    rintro ⟨a, hV, -⟩
    intro x hx y hy
    rw [hV, List.mem_singleton] at hx hy
    rw [hx, hy]
    exact Relation.EqvGen.refl _

theorem kr_of_two {v : ℕ} (hv : 2 * v ∈ R) (hv0 : v ≠ 0) : v - 1 ∈ Kr bi R := by
  have := mem_verts_of_two_mem hf.rinv.sub hv
  simp only [BlockIn.quot, List.mem_range] at this
  rw [mem_Kr, show v - 1 + 1 = v by omega]
  exact ⟨by omega, hv⟩

/-- The names of the glued edge `he k` lie in the parts of its two ends. -/
theorem atts_glue {k : ℕ} (hk : k < bi.edges.length) {z : ℕ}
    (hz : z ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).attsOf (extName (he bi k))) :
    ∃ i, ((qe (bi.quot Gx) k).1 = i + 1 ∨ (qe (bi.quot Gx) k).2 = i + 1) ∧ i ∈ Kr bi R ∧
      z ∈ (kd bi i).res.net.H.verts ∧
      (z, extName (he bi k)) ∈ (part Gx bi R i).1.att.zip (part Gx bi R i).1.ext := by
  rw [mem_attsOf_iff, GlueOK.sum_zip_ext hf.glueOK, List.mem_flatMap] at hz
  obtain ⟨p, hp, hz⟩ := hz
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have hi' := (mem_Kr.1 hi).1
  refine ⟨i, ?_, hi, ?_, hz⟩
  · obtain ⟨t, ht, -, -, hts⟩ := mem_partNet_attExt.1 hz
    rw [incData_name (hf.kid_wf hi') ht] at hts
    have he' := extName_inj hts
    have := (OKF.inc_joins hf.ok hi' (mem_incData_inc (hf.kid_wf hi') ht)).2.2.2
    rw [he', OKF.idx_he hf.ok hk, isEnd_iff hk] at this
    exact this
  · obtain ⟨t, ht, -, rfl, -⟩ := mem_partNet_attExt.1 hz
    exact mem_incData_att (hf.kid_wf hi') ht

/-- **The glued edge** of a reached edge between two kids joins their networks. -/
theorem glue_edge {k a b : ℕ} (hk : k < bi.edges.length) (hR : 2 * k + 1 ∈ R)
    (hq : qe (bi.quot Gx) k = (a + 1, b + 1)) :
    ∃ x y, x ∈ (kd bi a).res.net.H.verts ∧ y ∈ (kd bi b).res.net.H.verts ∧
      ((x, y) ∈ (varNet Gx bi R).H.edges ∨ (y, x) ∈ (varNet Gx bi R).H.edges) := by
  have hglue : he bi k ∈ glueE Gx bi R :=
    (he_mem_glueE hf.ok hk).2 ⟨hR, by rw [hq]; simp, by rw [hq]; simp⟩
  have hg : (he bi k, if he bi k ∈ resE Gx bi R then (-1 : ℚ) else 1) ∈
      onceGlue (glueE Gx bi R) (resE Gx bi R) := List.mem_map_of_mem hglue
  obtain ⟨hlen, hnd⟩ := hf.glueOK.attsOf hg
  obtain ⟨z0, z1, hA⟩ := List.length_eq_two.1 hlen
  have hz0 : z0 ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).attsOf (extName (he bi k)) := by
    rw [hA]; simp
  have hz1 : z1 ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).attsOf (extName (he bi k)) := by
    rw [hA]; simp
  have hne : z0 ≠ z1 := by
    rw [hA] at hnd
    simpa using hnd
  have hedge : (z0, z1) ∈ (varNet Gx bi R).H.edges := by
    change (z0, z1) ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).H.edges ++
      (onceGlue (glueE Gx bi R) (resE Gx bi R)).map fun g ↦
        (Net.sum ((parts Gx bi R).map Prod.fst)).glueEdge g.1
    refine List.mem_append_right _ (List.mem_map.2 ⟨_, hg, ?_⟩)
    simp only [Net.glueEdge, hA]
    rfl
  obtain ⟨i0, h0, hi0, hv0, hm0⟩ := hf.atts_glue hk hz0
  obtain ⟨i1, h1, hi1, hv1, hm1⟩ := hf.atts_glue hk hz1
  rw [hq] at h0 h1
  simp only at h0 h1
  have hi01 : i0 ≠ i1 := by
    rintro rfl
    have := eq_of_mem_zip_snd (hf.part_ext_nodup (mem_Kr.1 hi0).1) hm0 hm1 rfl
    simp only [Prod.mk.injEq] at this
    exact hne this.1
  have hab : a ≠ b := by
    have := (hf.qe_ne hk).1
    rw [hq] at this
    simp only [ne_eq, Nat.add_right_cancel_iff] at this
    exact this
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · omega
  · obtain rfl : i0 = a := by omega
    obtain rfl : i1 = b := by omega
    exact ⟨z0, z1, hv0, hv1, Or.inl hedge⟩
  · obtain rfl : i0 = b := by omega
    obtain rfl : i1 = a := by omega
    exact ⟨z1, z0, hv1, hv0, Or.inr hedge⟩
  · omega

/-- **The link** of a reached edge between the parent and a kid: an attachment of the kid's
network joined to the root of the closed variable network. -/
theorem root_edge {k b : ℕ} (hk : k < bi.edges.length) (hR : 2 * k + 1 ∈ R)
    (hq : qe (bi.quot Gx) k = (0, b + 1) ∨ qe (bi.quot Gx) k = (b + 1, 0)) :
    ∃ y ∈ (kd bi b).res.net.H.verts,
      (y, (varNet Gx bi R).root) ∈ (varNet Gx bi R).closeAt.edges := by
  have hend : IsEnd (bi.quot Gx) (b + 1) k := by
    rw [isEnd_iff hk]
    rcases hq with h | h <;> rw [h] <;> simp
  have hb : b ∈ Kr bi R := by
    have := hf.rinv.closed k _ hend hR
    have := hf.kr_of_two this (by omega)
    simpa using this
  have hb' := (mem_Kr.1 hb).1
  have hwf := hf.kid_wf hb'
  obtain ⟨j, hj, hje⟩ := OKF.inc_of_end hf.ok hb' hend
  obtain ⟨t, ht, rfl⟩ := exists_incData hwf hj
  have hkeep : t.1.edge ∈ keepE bi R := by
    rw [hf.mem_keepE (OKF.inc_info hf.ok hb' hj).1, hje, OKF.idx_he hf.ok hk]
    exact hR
  have hpart : (t.2.1, t.2.2.1) ∈ (part Gx bi R b).1.att.zip (part Gx bi R b).1.ext :=
    mem_partNet_attExt.2 ⟨t, ht, hkeep, rfl, rfl⟩
  have hsum : (t.2.1, t.2.2.1) ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).att.zip
      (Net.sum ((parts Gx bi R).map Prod.fst)).ext := by
    rw [GlueOK.sum_zip_ext hf.glueOK]
    exact List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hb, hpart⟩
  have hng : extName (he bi k) ∉ Net.glueNames (onceGlue (glueE Gx bi R) (resE Gx bi R)) := by
    rw [glueNames_once]
    intro h
    obtain ⟨e, he', hee⟩ := List.mem_map.1 h
    rw [extName_inj hee] at he'
    obtain ⟨-, h1, h2⟩ := (he_mem_glueE hf.ok hk).1 he'
    rcases hq with h | h <;> rw [h] at h1 h2 <;> simp at h1 h2
  have hkd : (t.2.1, t.2.2.1) ∈ ((Net.sum ((parts Gx bi R).map Prod.fst)).keptData
      (onceGlue (glueE Gx bi R) (resE Gx bi R))).map fun t ↦ (t.2.1, t.2.2.1) := by
    rw [keptData_map_att_ext (aligned_sum hf.glueOK.aligned), List.mem_filter]
    refine ⟨hsum, ?_⟩
    rw [incData_name hwf ht, hje]
    simpa using hng
  refine ⟨t.2.1, mem_incData_att hwf ht, ?_⟩
  rw [closeAt_edges]
  refine List.mem_append_right _ (List.mem_map.2 ⟨t.2.1, ?_, rfl⟩)
  change t.2.1 ∈ ((Net.sum ((parts Gx bi R).map Prod.fst)).keptData
      (onceGlue (glueE Gx bi R) (resE Gx bi R))).map (·.2.1)
  obtain ⟨t', ht', he'⟩ := List.mem_map.1 hkd
  exact List.mem_map.2 ⟨t', ht', by simp only [Prod.mk.injEq] at he'; exact he'.1⟩

omit hf in
theorem kid_edge_var {i : ℕ} (hi : i ∈ Kr bi R) {p : ℕ × ℕ}
    (hp : p ∈ (kd bi i).res.net.H.edges) : p ∈ (varNet Gx bi R).H.edges := by
  change p ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).H.edges ++ _
  rw [sum_edges, List.flatMap_map]
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hi, hp⟩)

omit hf in
theorem var_edge_close {p : ℕ × ℕ} (hp : p ∈ (varNet Gx bi R).H.edges) :
    p ∈ (varNet Gx bi R).closeAt.edges := by
  rw [closeAt_edges]
  exact List.mem_append_left _ hp

omit hf in
theorem var_verts {x : ℕ} :
    x ∈ (varNet Gx bi R).H.verts ↔ ∃ i ∈ Kr bi R, x ∈ (kd bi i).res.net.H.verts := by
  change x ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).H.verts ↔ _
  rw [sum_verts, List.flatMap_map, parts, List.flatMap_map, List.mem_flatMap]
  rfl

theorem verts_disj {i i' : ℕ} (hi : i ∈ Kr bi R) (hi' : i' ∈ Kr bi R) (hne : i ≠ i') {x : ℕ}
    (hx : x ∈ (kd bi i).res.net.H.verts) : x ∉ (kd bi i').res.net.H.verts := fun hx' ↦
  hne (OKF.W_eq hf.ok (mem_Kr.1 hi).1 (mem_Kr.1 hi').1 (hf.own _ (kd_mem (mem_Kr.1 hi).1) x hx)
    (hf.own _ (kd_mem (mem_Kr.1 hi').1) x hx'))

/-- **Lifting linkage** from the reached part of the quotient to a graph containing the closed
variable network. -/
theorem lift_var {K : MGraph} {ρ : ℕ} {X : ℕ → Prop} (hX : ∀ x, X x → x ∈ R)
    {P : ℕ × ℕ → Prop}
    (hH : ∀ i ∈ Kr bi R, X (2 * (i + 1)) → ∀ p ∈ (kd bi i).res.net.H.edges, p ∈ K.edges ∧ P p)
    (hG : ∀ a ∈ Kr bi R, ∀ b ∈ Kr bi R, X (2 * (a + 1)) → X (2 * (b + 1)) →
      ∀ x ∈ (kd bi a).res.net.H.verts, ∀ y ∈ (kd bi b).res.net.H.verts,
        (x, y) ∈ (varNet Gx bi R).H.edges → (x, y) ∈ K.edges ∧ P (x, y))
    (hρ : X 0 → ∀ b ∈ Kr bi R, X (2 * (b + 1)) → ∀ y ∈ (kd bi b).res.net.H.verts,
      (y, (varNet Gx bi R).root) ∈ (varNet Gx bi R).closeAt.edges → (y, ρ) ∈ K.edges ∧ P (y, ρ))
    {a b : ℕ} (hab : Lk (bi.quot Gx) X (2 * a) (2 * b)) (ha : X (2 * a)) :
    ∀ x y, vOf bi ρ a x → vOf bi ρ b y → K.Linked (fun e ↦ P (K.ends e)) x y := by
  refine lift_lk (Relation.EqvGen.equivalence _) (vOf bi ρ) (fun w hw x x' hx hx' ↦ ?_)
    (fun k v v' hk hv hv' hvk hv'k hvv' ↦ ?_) hab ha
  · rcases hx with ⟨rfl, rfl⟩ | ⟨hw0, hx⟩
    · rcases hx' with ⟨-, rfl⟩ | ⟨hw0', -⟩
      · exact Relation.EqvGen.refl _
      · exact absurd rfl hw0'
    · rcases hx' with ⟨hw0', -⟩ | ⟨-, hx'⟩
      · exact absurd hw0' hw0
      · have hi := hf.kr_of_two (hX _ hw) hw0
        have hw' : X (2 * (w - 1 + 1)) := by rwa [show w - 1 + 1 = w by omega]
        exact linked_lift (hH _ hi hw') (hf.kid_conn (mem_Kr.1 hi).1 x hx x' hx')
  · have hk' : k < bi.edges.length := by have := hvk.1; rwa [OKF.quot_len] at this
    have hkR := hX _ hk
    have hq : qe (bi.quot Gx) k = (v, v') ∨ qe (bi.quot Gx) k = (v', v) := by
      have h1 := (isEnd_iff hk').1 hvk
      have h2 := (isEnd_iff hk').1 hv'k
      generalize qe (bi.quot Gx) k = pq at h1 h2 ⊢
      obtain ⟨p1, p2⟩ := pq
      simp only [Prod.mk.injEq] at h1 h2 ⊢
      omega
    have hX0 : ∀ w, w ≠ 0 → X (2 * w) → w - 1 ∈ Kr bi R ∧ X (2 * (w - 1 + 1)) := fun w hw hXw ↦
      ⟨hf.kr_of_two (hX _ hXw) hw, by rwa [show w - 1 + 1 = w by omega]⟩
    by_cases hv0 : v = 0
    · subst hv0
      have hv'0 : v' ≠ 0 := Ne.symm hvv'
      obtain ⟨hb, hbX⟩ := hX0 v' hv'0 hv'
      obtain ⟨y, hy, hyr⟩ := hf.root_edge hk' hkR (b := v' - 1)
        (by rw [show v' - 1 + 1 = v' by omega]; exact hq)
      obtain ⟨h1, h2⟩ := hρ (by simpa using hv) _ hb hbX y hy hyr
      exact ⟨ρ, y, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨hv'0, hy⟩,
        Relation.EqvGen.symm _ _ (linked_of_mem h1 h2)⟩
    · obtain ⟨ha', haX⟩ := hX0 v hv0 hv
      by_cases hv'0 : v' = 0
      · subst hv'0
        obtain ⟨y, hy, hyr⟩ := hf.root_edge hk' hkR (b := v - 1)
          (by rw [show v - 1 + 1 = v by omega]; exact hq.symm)
        obtain ⟨h1, h2⟩ := hρ (by simpa using hv') _ ha' haX y hy hyr
        exact ⟨y, ρ, Or.inr ⟨hv0, hy⟩, Or.inl ⟨rfl, rfl⟩, linked_of_mem h1 h2⟩
      · obtain ⟨hb', hbX⟩ := hX0 v' hv'0 hv'
        have hlink : ∀ c d, c ∈ Kr bi R → d ∈ Kr bi R → X (2 * (c + 1)) → X (2 * (d + 1)) →
            ∀ x ∈ (kd bi c).res.net.H.verts, ∀ y ∈ (kd bi d).res.net.H.verts,
            ((x, y) ∈ (varNet Gx bi R).H.edges ∨ (y, x) ∈ (varNet Gx bi R).H.edges) →
            K.Linked (fun e ↦ P (K.ends e)) x y := by
          intro c d hc hd hcX hdX x hx y hy hxy
          rcases hxy with hxy | hxy
          · obtain ⟨h1, h2⟩ := hG c hc d hd hcX hdX x hx y hy hxy
            exact linked_of_mem h1 h2
          · obtain ⟨h1, h2⟩ := hG d hd c hc hdX hcX y hy x hx hxy
            exact Relation.EqvGen.symm _ _ (linked_of_mem h1 h2)
        rcases hq with hq | hq
        · obtain ⟨x, y, hx, hy, hxy⟩ := hf.glue_edge hk' hkR (a := v - 1) (b := v' - 1)
            (by rw [show v - 1 + 1 = v by omega, show v' - 1 + 1 = v' by omega]; exact hq)
          exact ⟨x, y, Or.inr ⟨hv0, hx⟩, Or.inr ⟨hv'0, hy⟩,
            hlink _ _ ha' hb' haX hbX x hx y hy hxy⟩
        · obtain ⟨x, y, hx, hy, hxy⟩ := hf.glue_edge hk' hkR (a := v' - 1) (b := v - 1)
            (by rw [show v - 1 + 1 = v by omega, show v' - 1 + 1 = v' by omega]; exact hq)
          exact ⟨y, x, Or.inr ⟨hv0, hy⟩, Or.inr ⟨hv'0, hx⟩,
            hlink _ _ ha' hb' haX hbX y hy x hx hxy.symm⟩

omit hf in
theorem vOf_kid {ρ i x : ℕ} (hx : x ∈ (kd bi i).res.net.H.verts) : vOf bi ρ (i + 1) x :=
  Or.inr ⟨by omega, by simpa using hx⟩

omit hf in
theorem var_mem_verts {ρ x : ℕ} (hx : x ∈ (varNet Gx bi R).H.verts) :
    ∃ i ∈ Kr bi R, x ∈ (kd bi i).res.net.H.verts ∧ vOf bi ρ (i + 1) x := by
  obtain ⟨i, hi, hx⟩ := var_verts.1 hx
  exact ⟨i, hi, hx, RF.vOf_kid hx⟩

/-- The closed variable network is connected. -/
theorem var_closeAt_conn : (varNet Gx bi R).closeAt.IsConnected := by
  have hvert : ∀ z ∈ (varNet Gx bi R).closeAt.verts, ∃ a, 2 * a ∈ R ∧
      vOf bi (varNet Gx bi R).root a z := by
    intro z hz
    rw [closeAt_verts, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨0, by simpa using hf.root, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨i, hi, -, hv⟩ := RF.var_mem_verts hz
      exact ⟨i + 1, (mem_Kr.1 hi).2, hv⟩
  intro x hx y hy
  obtain ⟨a, haR, hxa⟩ := hvert x hx
  obtain ⟨b, hbR, hyb⟩ := hvert y hy
  exact hf.lift_var (K := (varNet Gx bi R).closeAt) (X := (· ∈ R)) (fun _ h ↦ h)
    (P := fun _ ↦ True)
    (fun i hi _ p hp ↦ ⟨var_edge_close (RF.kid_edge_var hi hp), trivial⟩)
    (fun _ _ _ _ _ _ x _ y _ hxy ↦ ⟨var_edge_close hxy, trivial⟩)
    (fun _ _ _ _ _ _ hyr ↦ ⟨hyr, trivial⟩)
    (hf.rinv.conn2.1 _ _ haR hbR) haR x y hxa hyb

omit hf in
theorem kid_verts_var {i : ℕ} (hi : i ∈ Kr bi R) {x : ℕ}
    (hx : x ∈ (kd bi i).res.net.H.verts) : x ∈ (varNet Gx bi R).H.verts :=
  var_verts.2 ⟨i, hi, hx⟩

theorem kid_edge_verts {i : ℕ} (hi : i < bi.kids.length) {p : ℕ × ℕ}
    (hp : p ∈ (kd bi i).res.net.H.edges) :
    p.1 ∈ (kd bi i).res.net.H.verts ∧ p.2 ∈ (kd bi i).res.net.H.verts :=
  ⟨((hf.kid_wf hi).1.2 p hp).1, ((hf.kid_wf hi).1.2 p hp).2.1⟩

/-- Without the vertices of one part, the rest of the closed variable network stays linked. -/
theorem var_outside {i : ℕ} (hi : i ∈ Kr bi R) :
    GlueOK.OutsideLinked (parts Gx bi R) (onceGlue (glueE Gx bi R) (resE Gx bi R))
      (2 * (resE Gx bi R).length) (onceRules (glueE Gx bi R) (resE Gx bi R))
      (part Gx bi R i).1.H.verts := by
  intro x hx y hy hxB hyB
  change x ∉ (kd bi i).res.net.H.verts at hxB
  change y ∉ (kd bi i).res.net.H.verts at hyB
  have hvert : ∀ z ∈ (varNet Gx bi R).closeAt.verts, z ∉ (kd bi i).res.net.H.verts →
      ∃ a, (2 * a ∈ R ∧ 2 * a ≠ 2 * (i + 1)) ∧ vOf bi (varNet Gx bi R).root a z := by
    intro z hz hzB
    rw [closeAt_verts, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ⟨0, ⟨by simpa using hf.root, by omega⟩, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨i', hi', hzi', hv⟩ := RF.var_mem_verts hz
      refine ⟨i' + 1, ⟨(mem_Kr.1 hi').2, fun h ↦ hzB ?_⟩, hv⟩
      rwa [show i = i' by omega]
  obtain ⟨a, haX, hxa⟩ := hvert x hx hxB
  obtain ⟨b, hbX, hyb⟩ := hvert y hy hyB
  have hne : ∀ c, c ∈ Kr bi R → (2 * (c + 1) ∈ R ∧ 2 * (c + 1) ≠ 2 * (i + 1)) → c ≠ i :=
    fun c _ hc h ↦ hc.2 (by rw [h])
  have hroot : (varNet Gx bi R).root ∉ (kd bi i).res.net.H.verts := fun h ↦
    root_not_mem (RF.kid_verts_var hi h)
  exact hf.lift_var (K := (varNet Gx bi R).closeAt)
    (X := fun z ↦ z ∈ R ∧ z ≠ 2 * (i + 1)) (fun _ h ↦ h.1)
    (P := fun p ↦ p.1 ∉ (kd bi i).res.net.H.verts ∧ p.2 ∉ (kd bi i).res.net.H.verts)
    (fun i' hi' hX p hp ↦ ⟨var_edge_close (RF.kid_edge_var hi' hp),
      hf.verts_disj hi' hi (hne i' hi' hX) (hf.kid_edge_verts (mem_Kr.1 hi').1 hp).1,
      hf.verts_disj hi' hi (hne i' hi' hX) (hf.kid_edge_verts (mem_Kr.1 hi').1 hp).2⟩)
    (fun c hc d hd hcX hdX x hx y hy hxy ↦ ⟨var_edge_close hxy,
      hf.verts_disj hc hi (hne c hc hcX) hx, hf.verts_disj hd hi (hne d hd hdX) hy⟩)
    (fun _ d hd hdX y hy hyr ↦ ⟨hyr, hf.verts_disj hd hi (hne d hd hdX) hy, hroot⟩)
    (hf.rinv.conn2.2 (2 * (i + 1)) _ _ haX hbX) haX x y hxa hyb

/-- The variable network is connected. -/
theorem var_H_conn : (varNet Gx bi R).H.IsConnected := by
  intro x hx y hy
  obtain ⟨a, ha, -, hxa⟩ := RF.var_mem_verts (ρ := 0) hx
  obtain ⟨b, hb, -, hyb⟩ := RF.var_mem_verts (ρ := 0) hy
  have haX : 2 * (a + 1) ∈ R ∧ 2 * (a + 1) ≠ 0 := ⟨(mem_Kr.1 ha).2, by omega⟩
  have hbX : 2 * (b + 1) ∈ R ∧ 2 * (b + 1) ≠ 0 := ⟨(mem_Kr.1 hb).2, by omega⟩
  exact hf.lift_var (K := (varNet Gx bi R).H) (ρ := 0) (X := fun z ↦ z ∈ R ∧ z ≠ 0)
    (fun _ h ↦ h.1) (P := fun _ ↦ True)
    (fun i hi _ p hp ↦ ⟨RF.kid_edge_var hi hp, trivial⟩)
    (fun _ _ _ _ _ _ _ _ _ _ hxy ↦ ⟨hxy, trivial⟩)
    (fun h ↦ absurd rfl h.2)
    (hf.rinv.conn2.2 0 _ _ haX hbX) haX x y hxa hyb

omit hf in
theorem side_att {N : Net} {side : List Bool} (hS : N.IsSplit side) :
    ∃ a b, N.H.edges = [(a, b)] ∧ ∀ j (hs : j < side.length),
      N.att.getD j 0 = if side[j] then b else a := by
  obtain ⟨a, b, -, -, hE, -, -, -, hatt, -⟩ := hS
  refine ⟨a, b, hE, fun j hs ↦ ?_⟩
  rw [hatt, List.getD_eq_getElem _ _ (by simpa using hs), List.getElem_map]

/-- The closure of a part has no bridge. -/
theorem part_noBridge {i : ℕ} (hi : i ∈ Kr bi R) : (part Gx bi R i).1.closeAt.NoBridge := by
  obtain ⟨hi', hiR⟩ := mem_Kr.1 hi
  have hwf := hf.kid_wf hi'
  have hkept : ∀ j (hj : j < (kd bi i).res.net.inc.length),
      2 * bi.edges.idxOf (kd bi i).res.net.inc[j].edge + 1 ∈ R →
      (kd bi i).res.net.att.getD j 0 ∈ (part Gx bi R i).1.att := by
    intro j hj hR
    obtain ⟨t, ht, ht1, ht2⟩ := incData_getElem' hwf.aligned hj
    rw [← ht2]
    have hkeep : t.1.edge ∈ keepE bi R := by
      rw [ht1, hf.mem_keepE (OKF.inc_info hf.ok hi' (List.getElem_mem hj)).1]
      exact hR
    change t.2.1 ∈ (kept (kd bi i).res.net (keepE bi R)).map (·.2.1)
    exact List.mem_map.2 ⟨t, List.mem_filter.2 ⟨ht, by simpa using hkeep⟩, rfl⟩
  refine closeAt_noBridge' (hf.part_wf hi') (hf.kid_conn hi') ?_ ?_
  · obtain ⟨k, k', hkk, hk, hk', hR, hR'⟩ := two_edges hf.rinv hiR (by omega)
    have hkl : k < bi.edges.length := by have := hk.1; rwa [OKF.quot_len] at this
    have hkl' : k' < bi.edges.length := by have := hk'.1; rwa [OKF.quot_len] at this
    obtain ⟨j, hj, hje⟩ := OKF.inc_of_end hf.ok hi' hk
    obtain ⟨j', hj', hje'⟩ := OKF.inc_of_end hf.ok hi' hk'
    have hm : j ∈ (part Gx bi R i).1.inc :=
      (hf.mem_part_inc hi').2 ⟨hj, by rwa [hje, OKF.idx_he hf.ok hkl]⟩
    have hm' : j' ∈ (part Gx bi R i).1.inc :=
      (hf.mem_part_inc hi').2 ⟨hj', by rwa [hje', OKF.idx_he hf.ok hkl']⟩
    have hne : j ≠ j' := fun h ↦ hkk (by
      rw [← OKF.idx_he hf.ok hkl, ← hje, h, hje', OKF.idx_he hf.ok hkl'])
    have := two_le_length hm hm' hne
    simpa [part, partNet] using this
  · intro f
    have hval := (OKF.kid hf.ok hi').2.2.2.1.2.2.2.2
    revert hval
    cases hty : (kd bi i).res.ty with
    | A =>
      intro hval
      left
      have hm : (part Gx bi R i).1.H.ends f ∈ (kd bi i).res.net.H.edges := List.get_mem _ _
      obtain ⟨h1, h2, -⟩ := hwf.1.2 _ hm
      exact hval.1.2 f _ h1 _ h2
    | S =>
      intro hval
      right
      obtain ⟨a, b, hE, hatt⟩ := RF.side_att hval
      have hf1 : (part Gx bi R i).1.H.ends f = (a, b) := by
        have hm : (part Gx bi R i).1.H.ends f ∈ (kd bi i).res.net.H.edges := List.get_mem _ _
        rw [hE, List.mem_singleton] at hm
        exact hm
      rw [hf1]
      have hsd := hf.sdone _ (List.mem_map_of_mem (mem_sList.2 ⟨hi', hty⟩))
      obtain ⟨-, ⟨e, he1, hR1⟩, ⟨e', he2, hR2⟩⟩ := hsd
      simp only [sData, List.mem_map, List.mem_filter] at he1 he2
      obtain ⟨p, ⟨hp, hp2⟩, rfl⟩ := he1
      obtain ⟨p', ⟨hp', hp2'⟩, rfl⟩ := he2
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
      obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.1 hp'
      simp only [List.length_zip, lt_min_iff] at hj hj'
      simp only [List.getElem_zip] at hp2 hp2' hR1 hR2
      have ha := hkept j hj.1 hR1
      have hb := hkept j' hj'.1 hR2
      rw [hatt j hj.2] at ha
      rw [hatt j' hj'.2] at hb
      simp only [Bool.not_eq_true'] at hp2
      simp only [hp2, Bool.false_eq_true, ↓reduceIte] at ha
      simp only [hp2', ↓reduceIte] at hb
      exact ⟨ha, hb⟩
    | P =>
      intro hval
      obtain ⟨a, -, hE, -⟩ := hval
      have := f.isLt
      simp only [part, partNet, hE, List.length_nil] at this
      omega

/-- **The closed variable network is bridgeless.** -/
theorem var_bridgeless : (varNet Gx bi R).closeAt.IsBridgeless :=
  hf.glueOK.closeAt_bridgeless_of_glue _ _ (fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact hf.part_noBridge hi)
    (fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      exact hf.var_outside hi)
    hf.var_closeAt_conn

end RF

end Conn

/-! ### Validity of the groups -/

section Valid

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

namespace RF

variable (hf : RF Gx bi R)
include hf

theorem var_inc {j : Inc} : j ∈ (varNet Gx bi R).inc ↔ ∃ i ∈ Kr bi R,
    j ∈ (kd bi i).res.net.inc ∧ 2 * bi.edges.idxOf j.edge + 1 ∈ R ∧ j.edge ∉ glueE Gx bi R := by
  have hiff : ((glueE Gx bi R).map extName).contains (extName j.edge) = true ↔
      j.edge ∈ glueE Gx bi R := by
    rw [List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨e, he', hee⟩ ↦ extName_inj hee ▸ he', fun h ↦ ⟨_, h, rfl⟩⟩
  rw [varNet, GlueOK.inc_glue hf.glueOK, List.mem_filter, glueNames_once, Bool.not_eq_true',
    ← Bool.not_eq_true, hiff, parts, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨⟨i, hi, hj⟩, hng⟩
    obtain ⟨hj, hR⟩ := (hf.mem_part_inc (mem_Kr.1 hi).1).1 hj
    exact ⟨i, hi, hj, hR, hng⟩
  · rintro ⟨i, hi, hj, hR, hng⟩
    exact ⟨⟨i, hi, (hf.mem_part_inc (mem_Kr.1 hi).1).2 ⟨hj, hR⟩⟩, hng⟩

/-- The links of the variable group lead to the parent. -/
theorem var_far {i : ℕ} (hi : i ∈ Kr bi R) {j : Inc} (hj : j ∈ (kd bi i).res.net.inc)
    (hR : 2 * bi.edges.idxOf j.edge + 1 ∈ R) (hng : j.edge ∉ glueE Gx bi R) :
    j.far ∈ bi.par := by
  have hi' := (mem_Kr.1 hi).1
  obtain ⟨hk, hhe, hJ, -⟩ := OKF.inc_joins hf.ok hi' hj
  obtain ⟨-, -, hfar, -, -, -⟩ := OKF.inc_info hf.ok hi' hj
  have hm0 : bi.memberOf j.far = 0 := by
    by_contra h0
    apply hng
    rw [← hhe]
    refine (he_mem_glueE hf.ok hk).2 ⟨hR, ?_, ?_⟩ <;> rcases hJ with h | h <;> rw [h] <;> simp [h0]
  have := (OKF.mem_memV hf.ok hfar).2
  rw [hm0] at this
  simpa [memV] using this

theorem par_not_U {x : ℕ} (hx : x ∈ bi.par) : x ∉ (parts Gx bi R).flatMap Prod.snd := by
  rw [parts_U]
  intro h
  obtain ⟨u, hu, hxu⟩ := mem_piece.1 h
  exact OKF.par_W hf.ok (hf.idx_lt (List.mem_append_left _ hu)) hx hxu

theorem U_sub {x : ℕ} (hx : x ∈ (parts Gx bi R).flatMap Prod.snd) : x ∈ Gx.verts := by
  rw [parts_U] at hx
  obtain ⟨u, hu, hxu⟩ := mem_piece.1 hx
  exact (OKF.kid hf.ok (hf.idx_lt (List.mem_append_left _ hu))).2.2.1 hxu

theorem var_inc_ne (hne : Kr bi R ≠ []) : (varNet Gx bi R).inc ≠ [] := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
  have hiR := (mem_Kr.1 hi).2
  obtain ⟨x, hx, hxR⟩ := (hf.rinv.conn2.1 _ _ (by simpa using hf.root : 2 * 0 ∈ R) hiR).exists_nbr
    (by simpa using hf.root) (by omega)
  obtain ⟨k, rfl, hk⟩ := nbr_edge hx
  have hkl : k < bi.edges.length := by have := hk.1; rwa [OKF.quot_len] at this
  have h0 := (isEnd_iff hkl).1 hk
  obtain ⟨hne', -, -⟩ := hf.qe_ne hkl
  have hq : ∃ b, qe (bi.quot Gx) k = (0, b + 1) ∨ qe (bi.quot Gx) k = (b + 1, 0) := by
    generalize qe (bi.quot Gx) k = pq at h0 hne'
    obtain ⟨p1, p2⟩ := pq
    simp only [Prod.mk.injEq] at h0 hne' ⊢
    rcases h0 with rfl | rfl
    · exact ⟨p2 - 1, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨p1 - 1, Or.inr ⟨by omega, rfl⟩⟩
  obtain ⟨b, hq⟩ := hq
  have hend : IsEnd (bi.quot Gx) (b + 1) k := by
    rw [isEnd_iff hkl]
    rcases hq with h | h <;> rw [h] <;> simp
  have hb : b ∈ Kr bi R := by
    have := hf.kr_of_two (hf.rinv.closed k _ hend hxR) (by omega)
    simpa using this
  obtain ⟨j, hj, hje⟩ := OKF.inc_of_end hf.ok (mem_Kr.1 hb).1 hend
  refine List.ne_nil_of_mem (hf.var_inc.2 ⟨b, hb, hj, by rwa [hje, OKF.idx_he hf.ok hkl], ?_⟩)
  rw [hje, he_mem_glueE hf.ok hkl]
  rintro ⟨-, h1, h2⟩
  rcases hq with h | h <;> rw [h] at h1 h2 <;> simp at h1 h2

/-- **The variable group is valid.** -/
theorem var_valid (hne : Kr bi R ≠ []) : (varGroup Gx bi R).Valid Gx bi.par := by
  have hP := hf.glueOK
  refine ⟨?_, hf.parts_U_nodup, fun x hx ↦ hf.U_sub hx, fun x hx hx' ↦ hf.par_not_U hx' hx, ?_⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (OKF.kid hf.ok (mem_Kr.1 hi).1).1
    exact List.ne_nil_of_mem (a := v) (List.mem_flatMap.2 ⟨part Gx bi R i, List.mem_map_of_mem hi,
      List.mem_append_left _ (OKF.V_W hf.ok (mem_Kr.1 hi).1 hv)⟩)
  · simp only [varGroup, ↓reduceIte]
    refine ⟨hP.wf_glue _ _, hf.var_sound, hf.var_inc_ne hne, ?_, fun j hj ↦ ?_,
      hf.var_bridgeless, hf.var_H_conn⟩
    · refine hP.incOK_glue (fun p hp j hj hng ↦ ?_) _ _
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
      obtain ⟨hj, hR⟩ := (hf.mem_part_inc (mem_Kr.1 hi).1).1 hj
      rw [onceGlue_fst] at hng
      exact hf.par_not_U (hf.var_far hi hj hR hng)
    · obtain ⟨i, hi, hj, hR, hng⟩ := hf.var_inc.1 hj
      exact hf.var_far hi hj hR hng

/-- A top of a tree hanging from the parent: in its own tree, whose fixed multiset uses an edge
at the parent. -/
theorem top_info {t : ℕ} (ht : t ∈ tops Gx bi R) :
    t ∈ under Gx bi R t ∧ ∃ e : Gx.Edge,
      0 < fixM Gx ((under Gx bi R t).map (item Gx bi R)) e ∧
        ((Gx.ends e).1 ∈ bi.par ∨ (Gx.ends e).2 ∈ bi.par) := by
  obtain ⟨htn, htR, hanc⟩ := mem_tops.1 ht
  have hmem : t ∈ under Gx bi R t := mem_under.2 ⟨htn, htR, hanc⟩
  refine ⟨hmem, ?_⟩
  obtain ⟨-, -, -, -, -, -, j, hj, -, hja, hjτ⟩ := hf.anc_info htn htR
  rw [hanc] at hja hjτ
  have hfk := RF.fk_eq hj hjτ
  obtain ⟨hk, hJ, -, -, -, -⟩ := hf.forest_step hj
  rw [hja, hjτ] at hJ
  obtain ⟨y, x, hy, -, hends⟩ := hf.edge_memV hk hJ
  have hy' : y ∈ bi.par := by simpa [memV] using hy
  refine ⟨⟨he bi (forestT (bi.quot Gx) R)[j].1, hf.he_lt hk⟩,
    fixM_pos_of_edge (List.mem_map_of_mem hmem) (by simp only [item]; rw [hfk]), ?_⟩
  rw [← getD_edges_val]
  rcases hends with h | h <;> simp only [h]
  · exact Or.inl hy'
  · exact Or.inr hy'

/-- **The fixed groups are valid.** -/
theorem fix_valid {t : ℕ} (ht : t ∈ tops Gx bi R) : (fixGroup Gx bi R t).Valid Gx bi.par := by
  obtain ⟨hmem, e0, he0, hpar0⟩ := hf.top_info ht
  obtain ⟨htn, htR, hanc⟩ := mem_tops.1 ht
  obtain ⟨hL, hcl⟩ := RF.under_cl (Gx := Gx) (bi := bi) (R := R) t
  have hlt : ∀ u ∈ under Gx bi R t, u < bi.kids.length := fun u hu ↦ (hL u hu).1
  refine ⟨?_, piece_nodup hf.ok (List.nodup_range.filter _) hlt, fun x hx ↦ ?_,
    fun x hx hx' ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (OKF.kid hf.ok htn).1
    exact List.ne_nil_of_mem (mem_piece.2 ⟨t, hmem, OKF.V_W hf.ok htn hv⟩)
  · obtain ⟨u, hu, hxu⟩ := mem_piece.1 hx
    exact (OKF.kid hf.ok (hlt u hu)).2.2.1 hxu
  · obtain ⟨u, hu, hxu⟩ := mem_piece.1 hx
    exact OKF.par_W hf.ok (hlt u hu) hx' hxu
  simp only [fixGroup, Bool.false_eq_true, ↓reduceIte]
  rw [mult_fixOf]
  have hpar : ∀ x, x ∈ memV bi 0 → x ∈ bi.par := fun x hx ↦ by simpa [memV] using hx
  refine ⟨length_fixOf _ _, fun e he' ↦ ?_, ?_, ⟨e0, he0, hpar0⟩,
    fun v _ ↦ hf.fix_even (fun u hu ↦ ⟨(hL u hu).1, (hL u hu).2.1⟩) v⟩
  · obtain ⟨h0, h1, h2⟩ := hf.fix_in hL hcl he'
    refine ⟨h0, ?_, ?_⟩
    · rcases h1 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hpar _ h)
    · rcases h2 with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hpar _ h)
  · obtain ⟨-, -, -, -, -, -, j, hj, hjT, hja, hjτ⟩ := hf.anc_info htn htR
    rw [hanc] at hja hjτ
    obtain ⟨y, -, hall⟩ := hf.tree_link (M := fixM Gx ((under Gx bi R t).map (item Gx bi R)))
      (a := 0) (τ := t + 1) (fun u' hu' hR' hanc' ↦ by
        have hu'L : u' ∈ under Gx bi R t := mem_under.2 ⟨hu', hR', hanc'⟩
        exact ⟨fun e he ↦ fixM_pos_of_closed (List.mem_map_of_mem hu'L) he,
          fun e he ↦ fixM_pos_of_edge (List.mem_map_of_mem hu'L) he.symm⟩)
      hj hjT hja hjτ
    have hlk : ∀ x ∈ piece bi (under Gx bi R t),
        Gx.Linked (fun e ↦ 0 < fixM Gx ((under Gx bi R t).map (item Gx bi R)) e) x y := by
      intro x hx
      obtain ⟨u, hu, hxu⟩ := mem_piece.1 hx
      obtain ⟨hu', hR', ha'⟩ := mem_under.1 hu
      exact hall u hu' hR' ha' x hxu
    intro x hx x' hx'
    exact (hlk x hx).trans (hlk x' hx').symm

omit hf in
theorem groups_var : (groups Gx bi R).filter (·.var) =
    if Kr bi R = [] then [] else [varGroup Gx bi R] := by
  have : ((tops Gx bi R).map (fixGroup Gx bi R)).filter (·.var) = [] := by
    rw [List.filter_eq_nil_iff]
    intro g hg
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hg
    simp [fixGroup]
  rw [groups, List.filter_append, this, List.append_nil]
  split_ifs <;> simp [varGroup]

omit hf in
theorem mem_groups_var {g : Group} (hg : g ∈ groups Gx bi R) (hv : g.var = true) :
    Kr bi R ≠ [] ∧ g = varGroup Gx bi R := by
  have : g ∈ (groups Gx bi R).filter (·.var) := List.mem_filter.2 ⟨hg, hv⟩
  rw [RF.groups_var] at this
  split_ifs at this with h
  · simp at this
  · exact ⟨h, List.mem_singleton.1 this⟩

/-- **The groups partition the pieces.** -/
theorem groups_U : ((groups Gx bi R).flatMap Group.U).Perm (bi.kids.flatMap Kid.W) := by
  have h1 : ((if Kr bi R = [] then [] else [varGroup Gx bi R]).flatMap Group.U) =
      piece bi ((Kr bi R).flatMap fun i ↦ i :: attached Gx bi R i) := by
    split_ifs with h
    · simp [h, piece]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, varGroup]
      exact parts_U
  have h2 : ((tops Gx bi R).map (fixGroup Gx bi R)).flatMap Group.U =
      piece bi ((tops Gx bi R).flatMap (under Gx bi R)) := by
    rw [List.flatMap_map, piece_flatMap]
    rfl
  rw [groups, List.flatMap_append, h1, h2]
  have h3 : ∀ A B : List ℕ, piece bi A ++ piece bi B = piece bi (A ++ B) := fun A B ↦ by
    simp [piece, List.flatMap_append]
  rw [h3, ← flatMap_range_kd bi Kid.W]
  exact hf.idx_perm.flatMap_right _

/-- The links of the variable group are block edges. -/
theorem groups_links : ∀ g ∈ groups Gx bi R, g.var = true → ∀ j ∈ g.net.inc, j.edge ∈ bi.edges := by
  intro g hg hv j hj
  obtain ⟨-, rfl⟩ := RF.mem_groups_var hg hv
  obtain ⟨i, hi, hj, -, -⟩ := hf.var_inc.1 hj
  exact (OKF.inc_info hf.ok (mem_Kr.1 hi).1 hj).1

theorem var_wf (hne : Kr bi R ≠ []) : (varNet Gx bi R).WF := by
  have := hf.var_valid hne
  simp only [Group.Valid, varGroup, ↓reduceIte] at this
  exact this.2.2.2.2.1

theorem groups_aux_nodup :
    (((groups Gx bi R).filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup := by
  rw [RF.groups_var]
  split_ifs with h
  · simp
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, varGroup]
    exact (List.nodup_append.1 (hf.var_wf h).2.2.2.2.2.2.2).1

theorem groups_aux_ext :
    (((groups Gx bi R).filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
      (((groups Gx bi R).filter (·.var)).flatMap fun g ↦ g.net.ext) := by
  rw [RF.groups_var]
  split_ifs with h
  · simp
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, varGroup]
    intro s hs hs'
    exact (List.nodup_append.1 (hf.var_wf h).2.2.2.2.2.2.2).2.2 s hs s hs' rfl

/-- **No fresh names**: the auxiliary names of the variable group are the kids' auxiliary names
and the names of the glued host edges (incidence names of the kids). -/
theorem groups_aux_mem : ∀ g ∈ groups Gx bi R, g.var = true → ∀ s ∈ g.net.aux,
    s ∈ bi.auxNames ∨ s ∈ bi.extNames := by
  intro g hg hv s hs
  obtain ⟨-, rfl⟩ := RF.mem_groups_var hg hv
  change s ∈ (Net.sum ((parts Gx bi R).map Prod.fst)).aux ++
    Net.glueNames (onceGlue (glueE Gx bi R) (resE Gx bi R)) at hs
  rw [sum_aux, List.flatMap_map, glueNames_once, List.mem_append] at hs
  rcases hs with hs | hs
  · exact Or.inl (RF.aux_sub.subset hs)
  · right
    obtain ⟨e, he', rfl⟩ := List.mem_map.1 hs
    obtain ⟨k, hk, -, h1, -, rfl⟩ := mem_glueE.1 he'
    obtain ⟨-, hlt, -⟩ := hf.qe_ne hk
    have hend : IsEnd (bi.quot Gx) ((qe (bi.quot Gx) k).1 - 1 + 1) k := by
      rw [show (qe (bi.quot Gx) k).1 - 1 + 1 = (qe (bi.quot Gx) k).1 by omega, isEnd_iff hk]
      exact Or.inl rfl
    have hu : (qe (bi.quot Gx) k).1 - 1 < bi.kids.length := by omega
    obtain ⟨j, hj, hje⟩ := OKF.inc_of_end hf.ok hu hend
    refine List.mem_flatMap.2 ⟨_, kd_mem hu, ?_⟩
    rw [(hf.kid_wf hu).ext_eq, ← hje]
    exact List.mem_map_of_mem hj

theorem groups_names : ∀ g ∈ groups Gx bi R, g.var = true → ∀ s ∈ g.net.aux,
    s ∈ bi.auxNames ∨ s ∈ bi.extNames ∨ ∃ i, s = freshName bi.tag i :=
  fun g hg hv s hs ↦ (hf.groups_aux_mem g hg hv s hs).imp_right Or.inl

/-- The variable network is owned by the group's vertices. -/
theorem groups_owned : ∀ g ∈ groups Gx bi R, g.var = true → g.net.Owned g.U := by
  intro g hg hv
  obtain ⟨-, rfl⟩ := RF.mem_groups_var hg hv
  intro x hx
  obtain ⟨i, hi, hx⟩ := var_verts.1 hx
  have := hf.own _ (kd_mem (mem_Kr.1 hi).1) x hx
  exact List.mem_flatMap.2 ⟨part Gx bi R i, List.mem_map_of_mem hi, List.mem_append_left _ this⟩

/-- **All groups are valid.** -/
theorem groups_valid : ∀ g ∈ groups Gx bi R, g.Valid Gx bi.par := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · split_ifs at h with hne
    · simp at h
    · rw [List.mem_singleton.1 h]
      exact hf.var_valid hne
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact hf.fix_valid ht

end RF

end Valid

/-! ### Constants in thirds -/

theorem third_iff {q : ℚ} : (3 * q).den = 1 ↔ ∃ z : ℤ, 3 * q = z :=
  ⟨fun h ↦ ⟨(3 * q).num, ((Rat.den_eq_one_iff _).1 h).symm⟩, fun ⟨z, hz⟩ ↦ by
    rw [hz]; exact Rat.den_intCast z⟩

theorem third_sum {l : List ℚ} (h : ∀ q ∈ l, ∃ z : ℤ, 3 * q = z) : ∃ z : ℤ, 3 * l.sum = z := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨z, hz⟩ := h a List.mem_cons_self
    obtain ⟨z', hz'⟩ := ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨z + z', by rw [List.sum_cons, mul_add, hz, hz']; push_cast; ring⟩

@[simp] theorem sum_c0 (Ns : List Net) : (Net.sum Ns).c0 = (Ns.map Net.c0).sum := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => rw [sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl

@[simp] theorem sum_cExt (Ns : List Net) : (Net.sum Ns).cExt = Ns.flatMap Net.cExt := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => rw [sum_cons, List.flatMap_cons, ← ih]; rfl

section Thirds

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

namespace RF

variable (hf : RF Gx bi R)
include hf

/-- **The variable network keeps constants in thirds.** -/
theorem var_thirds (hT : ∀ k ∈ bi.kids, k.res.net.Thirds) : (varNet Gx bi R).Thirds := by
  have hT' : ∀ i ∈ Kr bi R, (kd bi i).res.net.Thirds := fun i hi ↦ hT _ (kd_mem (mem_Kr.1 hi).1)
  constructor
  · rw [third_iff]
    change ∃ z : ℤ, 3 * ((Net.sum ((parts Gx bi R).map Prod.fst)).c0 +
      2 * ((resE Gx bi R).length : ℚ)) = z
    rw [sum_c0, mul_add]
    obtain ⟨z, hz⟩ := third_sum (l := ((parts Gx bi R).map Prod.fst).map Net.c0) fun q hq ↦ by
      simp only [List.map_map, parts, List.mem_map, Function.comp_apply] at hq
      obtain ⟨i, hi, rfl⟩ := hq
      obtain ⟨z, hz⟩ := third_iff.1 (hT' i hi).1
      refine ⟨z + 3 * ((fixOf Gx.edges.length ((attached Gx bi R i).map (item Gx bi R))).sum : ℤ),
        ?_⟩
      change 3 * ((kd bi i).res.net.c0 + _) = _
      rw [mul_add, hz]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    exact ⟨z + 6 * (resE Gx bi R).length, by rw [hz]; push_cast; ring⟩
  · intro q hq
    rw [third_iff]
    change q ∈ ((Net.sum ((parts Gx bi R).map Prod.fst)).keptData
      (onceGlue (glueE Gx bi R) (resE Gx bi R))).map (·.2.2.2) at hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h1 := List.mem_map_of_mem (f := fun t : Inc × ℕ × ℕ × ℚ ↦ (t.2.2.1, t.2.2.2)) ht
    rw [keptData_map_ext_cExt (aligned_sum hf.glueOK.aligned), List.mem_filter] at h1
    have h2 := (List.of_mem_zip h1.1).2
    rw [sum_cExt, List.flatMap_map, parts, List.flatMap_map, List.mem_flatMap] at h2
    obtain ⟨i, hi, h2⟩ := h2
    change t.2.2.2 ∈ (kept (kd bi i).res.net (keepE bi R)).map fun t ↦
      if mkOf Gx bi R i = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2 at h2
    obtain ⟨t', ht', heq⟩ := List.mem_map.1 h2
    have hc : t'.2.2.2 ∈ (kd bi i).res.net.cExt := by
      have := List.mem_map_of_mem (f := fun t : Inc × ℕ × ℕ × ℚ ↦ (t.2.2.1, t.2.2.2))
        (mem_incData_of_kept ht')
      rw [incData_map_ext_cExt (hf.kid_wf (mem_Kr.1 hi).1).aligned] at this
      exact (List.of_mem_zip this).2
    obtain ⟨z, hz⟩ := third_iff.1 ((hT' i hi).2 _ hc)
    rw [← heq]
    split_ifs
    · exact ⟨z - 3, by rw [mul_sub, hz]; push_cast; ring⟩
    · exact ⟨z, hz⟩

theorem groups_thirds (hT : ∀ k ∈ bi.kids, k.res.net.Thirds) :
    ∀ g ∈ groups Gx bi R, g.var = true → g.net.Thirds := by
  intro g hg hv
  obtain ⟨-, rfl⟩ := RF.mem_groups_var hg hv
  exact hf.var_thirds hT

end RF

end Thirds

/-! ### The charge -/

/-- The saving of a reached kid that pays for the ears: `2/3` for (S), `2/9` for (P) and `2/3`
more for a marked (P). -/
def slack (Gx : MGraph) (bi : BlockIn) (R : List ℕ) (i : ℕ) : ℚ :=
  (if (kd bi i).res.ty = .S then 2 / 3 else 0) + (if (kd bi i).res.ty = .P then 2 / 9 else 0) +
    (if (kd bi i).res.ty = .P ∧ markB (bi.quot Gx) R (pData bi i) = true then 2 / 3 else 0)

theorem incData_map_cExt {N : Net} (hA : N.Aligned) : N.incData.map (·.2.2.2) = N.cExt := by
  have := congrArg (List.map Prod.snd) (incData_map_ext_cExt hA)
  rw [List.map_map, List.map_snd_zip (by obtain ⟨-, -, -, h4, h5⟩ := hA; omega)] at this
  exact this

section Charge

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

namespace RF

variable (hf : RF Gx bi R)
include hf

omit hf in
theorem mkOf_none {i : ℕ}
    (h : ¬((kd bi i).res.ty = .P ∧ markB (bi.quot Gx) R (pData bi i) = true)) :
    mkOf Gx bi R i = none := by
  simp only [mkOf, h, ↓reduceIte]

omit hf in
/-- The kept incidence coefficients when all of them are zero. -/
theorem kept_cExt_zero {N : Net} {E : List ℕ} {mk : Option ℕ} (hA : N.Aligned)
    (h0 : ∀ c ∈ N.cExt, c = 0) :
    ((kept N E).map fun t ↦ if mk = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2).sum =
      -((kept N E).map fun t ↦ if mk = some t.2.2.1 then (1 : ℚ) else 0).sum := by
  have e : ∀ t ∈ kept N E, (if mk = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2) =
      (fun _ ↦ (0 : ℚ)) t - (if mk = some t.2.2.1 then (1 : ℚ) else 0) := by
    intro t ht
    have : t.2.2.2 = 0 := h0 _ (by
      rw [← incData_map_cExt hA]
      exact List.mem_map_of_mem (mem_incData_of_kept ht))
    split_ifs <;> simp [this]
  rw [List.map_congr_left e, sum_map_sub']
  simp

/-- **The bound of a reached kid** (Lemma 5.25): its part's value without the hanging trees,
plus `4/3`, plus its saving, is at most its effective budget. -/
theorem kid_bound {i : ℕ} (hi : i ∈ Kr bi R) :
    (part Gx bi R i).1.value -
        ((fixOf Gx.edges.length ((attached Gx bi R i).map (item Gx bi R))).sum : ℚ) +
      4 / 3 + slack Gx bi R i ≤ (kd bi i).res.eff := by
  have hi' := (mem_Kr.1 hi).1
  have hwf := hf.kid_wf hi'
  have hA := hwf.aligned
  have hval := (OKF.kid hf.ok hi').2.2.2.1
  rw [part, partNet_value]
  simp only [slack, Res.eff, Res.beta]
  cases hty : (kd bi i).res.ty with
  | A =>
    have hcExt := hval.2.2.2.1
    rw [RF.mkOf_none (by rw [hty]; simp)]
    simp only [reduceCtorEq, false_and, ↓reduceIte, add_zero, sub_zero]
    have hle : ((kept (kd bi i).res.net (keepE bi R)).map fun t ↦ t.2.2.2).sum ≤
        (kd bi i).res.net.cExt.sum := by
      rw [← incData_map_cExt hA]
      refine (List.filter_sublist.map _).sum_le_sum fun c hc ↦ hcExt c ?_
      rwa [incData_map_cExt hA] at hc
    have hmax := le_max_left ((kd bi i).res.net.value + 4 / 3)
      (((kd bi i).res.closed.sum : ℕ) + 2 : ℚ)
    have hv : (kd bi i).res.net.value = (kd bi i).res.net.c0 +
        2 / 3 * ((kd bi i).res.net.cAux.sum + (kd bi i).res.net.cExt.sum) := rfl
    linarith
  | S =>
    have hS := hval.2.2.2.2
    rw [hty] at hS
    obtain ⟨a, b, -, -, -, hcAux, hc0, -⟩ := hS
    rw [RF.mkOf_none (by rw [hty]; simp), RF.kept_cExt_zero hA hc0, hcAux]
    simp only [reduceCtorEq, ↓reduceIte, List.map_const', List.sum_replicate, nsmul_eq_mul,
      mul_zero, neg_zero, add_zero, List.sum_cons, List.sum_nil, false_and]
    linarith
  | P =>
    have hP := hval.2.2.2.2
    rw [hty] at hP
    obtain ⟨a, -, hE, hc0, -, -, hcp, -⟩ := hP
    have hcAux : (kd bi i).res.net.cAux = [] := by
      have := hwf.2.2.1
      rw [hE] at this
      exact List.eq_nil_of_length_eq_zero this
    rw [RF.kept_cExt_zero hA hc0, hcAux]
    by_cases hm : markB (bi.quot Gx) R (pData bi i) = true
    · obtain ⟨q, hq, hkeep⟩ := hf.marked_pair hi' hty hm
      have hq1 : q.1 < (kd bi i).res.net.inc.length := (hcp q hq).1
      obtain ⟨t, ht, ht1, -⟩ := incData_getElem hwf hq1
      have htk : t ∈ kept (kd bi i).res.net (keepE bi R) := by
        rw [kept, List.mem_filter, List.contains_iff_mem, ht1]
        exact ⟨ht, (hkeep q.1 hq1).2 (Or.inl rfl)⟩
      obtain ⟨t0, ks, hks⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem htk)
      have hmk : mkOf Gx bi R i = some t0.2.2.1 := by
        simp only [mkOf, hty, hm, and_self, ↓reduceIte, hks]
        rfl
      have hnd : ((kept (kd bi i).res.net (keepE bi R)).map (·.2.2.1)).Nodup :=
        (List.filter_sublist.map _).nodup (names_nodup hwf)
      have hsum : ((kept (kd bi i).res.net (keepE bi R)).map fun t ↦
          if some t0.2.2.1 = some t.2.2.1 then (1 : ℚ) else 0).sum = 1 := by
        have hmem : t0.2.2.1 ∈ (kept (kd bi i).res.net (keepE bi R)).map (·.2.2.1) := by
          rw [hks]
          exact List.mem_cons_self ..
        have := sum_map_ite_eq hnd t0.2.2.1 (1 : ℚ)
        simp only [hmem, ↓reduceIte, List.map_map] at this
        refine Eq.trans (congrArg List.sum (List.map_congr_left fun x _ ↦ ?_)) this
        simp only [Function.comp_apply, Option.some.injEq]
      rw [hmk, hsum]
      simp only [hm, and_self, ↓reduceIte, reduceCtorEq, List.sum_nil]
      linarith
    · rw [RF.mkOf_none (by rw [hty]; simp [hm])]
      simp only [hm, reduceCtorEq, ↓reduceIte, and_false, List.map_const', List.sum_replicate,
        nsmul_eq_mul, mul_zero, neg_zero, add_zero, List.sum_nil]
      linarith

/-- The links of the variable group are at distinct host edges. -/
theorem var_inc_nodup (hne : Kr bi R ≠ []) : ((varNet Gx bi R).inc.map Inc.edge).Nodup := by
  have := hf.var_valid hne
  simp only [Group.Valid, varGroup, ↓reduceIte] at this
  exact this.2.2.2.2.2.2.2.1.1

/-- **The reached edges** pay for the glued edges and the links of the variable group. -/
theorem count_edges (hne : Kr bi R ≠ []) :
    (glueE Gx bi R).length + (varNet Gx bi R).inc.length ≤ Ears.oddCount R := by
  set K := (List.range bi.edges.length).filter fun k ↦ decide (2 * k + 1 ∈ R) with hK
  have h1 : (glueE Gx bi R ++ (varNet Gx bi R).inc.map Inc.edge).length ≤ K.length := by
    have hnd : (glueE Gx bi R ++ (varNet Gx bi R).inc.map Inc.edge).Nodup := by
      refine List.nodup_append.2 ⟨glueE_nodup hf.ok, hf.var_inc_nodup hne, ?_⟩
      intro a ha b hb hab
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, -, -, -, hng⟩ := hf.var_inc.1 hj
      exact hng (hab ▸ ha)
    have hsub : glueE Gx bi R ++ (varNet Gx bi R).inc.map Inc.edge ⊆ K.map (he bi) := by
      intro e he'
      rcases List.mem_append.1 he' with h | h
      · rw [glueE] at h
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
        simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hk
        refine List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hk.1, ?_⟩)
        exact decide_eq_true hk.2.1
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        obtain ⟨i, hi, hji, hR, -⟩ := hf.var_inc.1 hj
        obtain ⟨hk, hhe, -⟩ := OKF.inc_joins hf.ok (mem_Kr.1 hi).1 hji
        rw [← hhe]
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hk, decide_eq_true hR⟩)
    simpa using (hnd.subperm hsub).length_le
  have h2 : K.length ≤ Ears.oddCount R := by
    have hnd : (K.map fun k ↦ 2 * k + 1).Nodup :=
      (List.nodup_range.filter _).map fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
    have hsub : K.map (fun k ↦ 2 * k + 1) ⊆ R.filter fun x ↦ decide (x % 2 = 1) := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      rw [hK, List.mem_filter, decide_eq_true_eq] at hk
      exact List.mem_filter.2 ⟨hk.2, decide_eq_true (by omega)⟩
    have := (hnd.subperm hsub).length_le
    rw [List.length_map] at this
    rw [Ears.oddCount, List.countP_eq_length_filter]
    exact this
  simp only [List.length_append, List.length_map] at h1
  omega

/-- The reserved edges form a spanning tree of the reached kids. -/
theorem count_res (hne : Kr bi R ≠ []) : (resE Gx bi R).length + 1 ≤ (Kr bi R).length := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
  have hne' : kidsOf (bi.quot Gx) 0 R ≠ [] := List.ne_nil_of_mem (RF.mem_kidsOf hi)
  obtain ⟨-, hlen⟩ := spanT_spec hf.qwf hf.rinv hne'
  rw [resE, List.length_map, hlen]
  have hnd : (kidsOf (bi.quot Gx) 0 R).Nodup := List.nodup_range.filter _
  have hsub : kidsOf (bi.quot Gx) 0 R ⊆ (Kr bi R).map (· + 1) := by
    intro v hv
    simp only [kidsOf, BlockIn.quot, List.mem_filter, List.mem_range, decide_eq_true_eq] at hv
    exact List.mem_map.2 ⟨v - 1, hf.kr_of_two hv.2.1 hv.2.2, by omega⟩
  simpa using (hnd.subperm hsub).length_le

/-- The reached vertex nodes are the parent and the reached kids. -/
theorem count_even : Ears.evenCount R ≤ (Kr bi R).length + 1 := by
  have hnd : (R.filter fun x ↦ decide (x % 2 = 0)).Nodup := hf.rinv.nodup.filter _
  have hsub : (R.filter fun x ↦ decide (x % 2 = 0)) ⊆
      0 :: (Kr bi R).map fun i ↦ 2 * (i + 1) := by
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨v, rfl⟩ : ∃ v, x = 2 * v := ⟨x / 2, by omega⟩
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨v - 1, hf.kr_of_two hx.1 (by omega),
        by omega⟩)
  have := (hnd.subperm hsub).length_le
  simp only [List.length_cons, List.length_map] at this
  rw [Ears.evenCount, List.countP_eq_length_filter]
  exact this

end RF

theorem sum_filter_eq {l : List ℕ} (p : ℕ → Bool) (f : ℕ → ℚ)
    (h : ∀ x ∈ l, p x = false → f x = 0) : ((l.filter p).map f).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.filter_cons]
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, List.map_cons, List.sum_cons, ih h.2]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, ih h.2,
        h.1 (by simpa using ha), zero_add]

namespace RF

variable (hf : RF Gx bi R)
include hf

/-- **The savings of the reached kids** pay for the ears. -/
theorem slack_sum : (2 / 3 : ℚ) * (Sd bi).length + 2 / 9 * (Pd bi).length +
    2 / 3 * ((Pd bi).filter (markB (bi.quot Gx) R)).length =
      ((Kr bi R).map (slack Gx bi R)).sum := by
  have hz : ∀ u ∈ List.range bi.kids.length, reachedB R u = false → slack Gx bi R u = 0 := by
    intro u hu hR
    have hty := hf.ty_unreached (List.mem_range.1 hu) (by simpa [reachedB] using hR)
    simp [slack, hty]
  rw [Kr, sum_filter_eq _ _ hz]
  unfold slack
  rw [List.sum_map_add, List.sum_map_add, sum_map_ite_const, sum_map_ite_const,
    sum_map_ite_const, Sd, Pd, List.filter_map, List.length_map, List.length_map,
    List.length_map, sList, pList, List.filter_filter, ← List.countP_eq_length_filter,
    ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  congr 3
  exact List.countP_congr fun u _ ↦ by simp [isTy, and_comm]

/-- An unreached kid (of type (A)) pays for its closed solution and its forest edge twice. -/
theorem unreached_bound {u : ℕ} (hu : u < bi.kids.length) (hR : 2 * (u + 1) ∉ R) :
    ((kd bi u).res.closed.sum : ℚ) + 2 ≤ (kd bi u).res.eff := by
  have hty := hf.ty_unreached hu hR
  simp only [Res.eff, Res.beta, hty, reduceCtorEq, ↓reduceIte, sub_zero]
  exact le_max_right _ _

/-- The charge of a fixed group. -/
theorem fix_charge {t : ℕ} : (fixGroup Gx bi R t).charge =
    ((under Gx bi R t).map fun u ↦ ((kd bi u).res.closed.sum : ℚ) + 2).sum := by
  have hL : ∀ u ∈ under Gx bi R t, u < bi.kids.length ∧ 2 * (u + 1) ∉ R := fun u hu ↦
    ⟨(mem_under.1 hu).1, (mem_under.1 hu).2.1⟩
  simp only [Group.charge, fixGroup, Bool.false_eq_true, ↓reduceIte]
  rw [hf.fix_sum hL, Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ ↦ ?_)
  simp

/-- The bound of a part: its kid and the kids hanging from it pay for its value, `4/3` and its
saving. -/
theorem part_bound {i : ℕ} (hi : i ∈ Kr bi R) :
    (part Gx bi R i).1.value + 4 / 3 + slack Gx bi R i ≤
      (kd bi i).res.eff + ((attached Gx bi R i).map fun u ↦ (kd bi u).res.eff).sum := by
  have h1 := hf.kid_bound hi
  have hL : ∀ u ∈ attached Gx bi R i, u < bi.kids.length ∧ 2 * (u + 1) ∉ R := fun u hu ↦
    ⟨(mem_attached.1 hu).1, (mem_attached.1 hu).2.1⟩
  have h2 : (((fixOf Gx.edges.length ((attached Gx bi R i).map (item Gx bi R))).sum : ℕ) : ℚ) ≤
      ((attached Gx bi R i).map fun u ↦ (kd bi u).res.eff).sum := by
    rw [hf.fix_sum hL, Nat.cast_list_sum, List.map_map]
    refine List.sum_le_sum fun u hu ↦ ?_
    simpa using hf.unreached_bound (hL u hu).1 (hL u hu).2
  linarith

end RF

theorem map_range_kd {β : Type*} (bi : BlockIn) (g : Kid → β) :
    (List.range bi.kids.length).map (fun u ↦ g (kd bi u)) = bi.kids.map g := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [kd_eq (by simpa using h2)]

theorem sum_map_flatMap {l : List ℕ} (f : ℕ → List ℕ) (e : ℕ → ℚ) :
    ((l.flatMap f).map e).sum = (l.map fun x ↦ ((f x).map e).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

namespace RF

variable (hf : RF Gx bi R)
include hf

/-- **The charge of the groups** (§5.8) is at most the effective budgets of the kids,
given the count of the two stages. -/
theorem groups_charge {r : ℕ} (hcnt : Ears.oddCount R + 1 = Ears.evenCount R + r)
    (hr : 3 * r ≤ 3 * (Sd bi).length + (Pd bi).length +
      3 * ((Pd bi).filter (markB (bi.quot Gx) R)).length) :
    ((groups Gx bi R).map Group.charge).sum ≤ (bi.kids.map fun k ↦ k.res.eff).sum := by
  have hrhs : (bi.kids.map fun k ↦ k.res.eff).sum =
      ((Kr bi R).map fun i ↦ (kd bi i).res.eff +
        ((attached Gx bi R i).map fun u ↦ (kd bi u).res.eff).sum).sum +
      ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map fun u ↦ (kd bi u).res.eff).sum).sum := by
    rw [← map_range_kd bi (fun k ↦ k.res.eff),
      ← (hf.idx_perm.map fun u ↦ (kd bi u).res.eff).sum_eq, List.map_append, List.sum_append,
      sum_map_flatMap, sum_map_flatMap]
    simp only [List.map_cons, List.sum_cons]
  have htops : ((tops Gx bi R).map fun t ↦ (fixGroup Gx bi R t).charge).sum ≤
      ((tops Gx bi R).map fun t ↦ ((under Gx bi R t).map fun u ↦ (kd bi u).res.eff).sum).sum := by
    refine List.sum_le_sum fun t _ ↦ ?_
    rw [hf.fix_charge]
    exact List.sum_le_sum fun u hu ↦
      hf.unreached_bound (mem_under.1 hu).1 (mem_under.1 hu).2.1
  have hlhs : ((groups Gx bi R).map Group.charge).sum =
      (if Kr bi R = [] then 0 else (varGroup Gx bi R).charge) +
        ((tops Gx bi R).map fun t ↦ (fixGroup Gx bi R t).charge).sum := by
    unfold groups
    rw [List.map_append, List.sum_append, List.map_map]
    congr 1
    split_ifs <;> simp
  rw [hrhs, hlhs]
  by_cases hK : Kr bi R = []
  · simp only [hK, ↓reduceIte, List.map_nil, List.sum_nil, zero_add]
    exact htops
  · simp only [hK, ↓reduceIte]
    have hv : (varGroup Gx bi R).charge =
        ((Kr bi R).map fun i ↦ (part Gx bi R i).1.value).sum +
          2 / 3 * (((glueE Gx bi R).length : ℚ) + (resE Gx bi R).length) +
          2 / 3 * (((varNet Gx bi R).inc.length : ℚ) + 1) := by
      simp only [Group.charge, varGroup, ↓reduceIte]
      rw [varNet, GlueOK.value_glue_once hf.glueOK hf.resE_sub hf.resE_nodup, parts,
        List.map_map]
      rfl
    have hparts := List.sum_le_sum (l := Kr bi R)
      (f := fun i ↦ (part Gx bi R i).1.value + 4 / 3 + slack Gx bi R i)
      (g := fun i ↦ (kd bi i).res.eff +
        ((attached Gx bi R i).map fun u ↦ (kd bi u).res.eff).sum) fun i hi ↦ hf.part_bound hi
    rw [List.sum_map_add, List.sum_map_add, List.map_const', List.sum_replicate,
      nsmul_eq_mul] at hparts
    have hs := hf.slack_sum
    have h1 := hf.count_edges hK
    have h2 := hf.count_res hK
    have h3 := hf.count_even
    have hq : ((glueE Gx bi R).length : ℚ) + (varNet Gx bi R).inc.length +
        (resE Gx bi R).length + 1 ≤ 2 * (Kr bi R).length + r := by
      have : (glueE Gx bi R).length + (varNet Gx bi R).inc.length + (resE Gx bi R).length + 1 ≤
          2 * (Kr bi R).length + r := by omega
      exact_mod_cast this
    have hr' : (3 * r : ℚ) ≤ 3 * (Sd bi).length + (Pd bi).length +
        3 * ((Pd bi).filter (markB (bi.quot Gx) R)).length := by exact_mod_cast hr
    rw [hv]
    linarith

end RF

end Charge

/-! ### Sizes

What the polynomial-time and growth bounds need: no fresh names (`groups_aux_mem`), one rule
more per reached kid and one per glued edge (`varNet_rules_length`), at most one group per kid
and the variable group (`groups_length`). -/

section Sizes

variable {Gx : MGraph} {bi : BlockIn} {R : List ℕ}

theorem sum_rules (Ns : List Net) : (Net.sum Ns).rules = Ns.flatMap Net.rules := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => rw [sum_cons, List.flatMap_cons, ← ih]; rfl

theorem part_rules (i : ℕ) : (part Gx bi R i).1.rules =
    (kd bi i).res.net.rules.map (dropRule (dropped (kd bi i).res.net (keepE bi R))) ++
      [fixRule (fixOf Gx.edges.length ((attached Gx bi R i).map (item Gx bi R)))] := rfl

/-- The rules of the variable group: those of its parts, then one per glued edge. -/
theorem varNet_rules : (varNet Gx bi R).rules =
    ((Kr bi R).flatMap fun i ↦ (part Gx bi R i).1.rules) ++
      onceRules (glueE Gx bi R) (resE Gx bi R) := by
  change (Net.sum ((parts Gx bi R).map Prod.fst)).rules ++ _ = _
  rw [sum_rules, parts, List.map_map, List.flatMap_map]
  rfl

/-- **The rules of the variable group**: the kids' rules, one fixed rule per reached kid, one
rule per glued edge and one per reserved edge. -/
theorem varNet_rules_length : (varNet Gx bi R).rules.length =
    ((Kr bi R).map fun i ↦ (kd bi i).res.net.rules.length + 1).sum + (glueE Gx bi R).length +
      (resE Gx bi R).length := by
  rw [varNet_rules, List.length_append, List.length_flatMap, onceRules, List.length_append,
    List.length_map, List.length_map, add_assoc]
  congr 2
  refine List.map_congr_left fun i _ ↦ ?_
  rw [part_rules, List.length_append, List.length_map, List.length_singleton]

theorem glueE_length_le : (glueE Gx bi R).length ≤ bi.edges.length := by
  rw [glueE, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem groups_length : (groups Gx bi R).length ≤ bi.kids.length + 1 := by
  have : (tops Gx bi R).length ≤ bi.kids.length :=
    (List.length_filter_le _ _).trans (by simp)
  unfold groups
  rw [List.length_append, List.length_map]
  split_ifs <;> simp only [List.length_nil, List.length_singleton] <;> omega

/-- A fixed group has the empty network and a multiset on the host edges. -/
theorem fixGroup_net (t : ℕ) : (fixGroup Gx bi R t).net = Net.zero := rfl

theorem fixGroup_fix_length (t : ℕ) : (fixGroup Gx bi R t).fix.length = Gx.edges.length :=
  length_fixOf _ _

namespace RF

variable (hf : RF Gx bi R)
include hf

theorem resE_length_le : (resE Gx bi R).length ≤ (glueE Gx bi R).length :=
  (hf.resE_nodup.subperm hf.resE_sub).length_le

end RF

end Sizes

/-! ### Rounding one block -/

/-- With only (A) kids there is nothing to reach, so there is no variable group. -/
theorem roundBlock_allA (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (J : JoinQuery → Option (List Bool)) {Gx : MGraph} {bi : BlockIn}
    (hA : ∀ k ∈ bi.kids, k.res.ty = .A) : ∀ g ∈ roundBlock P J (Gx, bi), g.var = false := by
  have hS : Sd bi = [] := by
    rw [Sd, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro u hu
    obtain ⟨hu, hty⟩ := mem_sList.1 hu
    rw [hA _ (kd_mem hu)] at hty
    cases hty
  have hP : Pd bi = [] := by
    rw [Pd, List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro u hu
    obtain ⟨hu, hty⟩ := mem_pList.1 hu
    rw [hA _ (kd_mem hu)] at hty
    cases hty
  have hK : Kr bi [2 * 0] = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro i hi
    have := (mem_Kr.1 hi).2
    simp at this
  intro g hg
  simp only [roundBlock, hS, hP, reach_nil] at hg
  unfold groups at hg
  rw [hK] at hg
  simp only [↓reduceIte, List.nil_append, List.mem_map] at hg
  obtain ⟨t, -, rfl⟩ := hg
  rfl

/-- **Rounding one block** (Lemma 5.12): given a two-disjoint-paths algorithm, the groups of
`roundBlock` meet every correctness clause of `IsRoundBlockAlg`. -/
theorem roundBlock_correct {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : IsDisjointPathsAlg 2 P) (J : JoinQuery → Option (List Bool)) :
    ∀ (Gx : MGraph) (bi : BlockIn), Gx.WF → bi.OK Gx → (∀ k ∈ bi.kids, k.res.net.Owned k.W) →
      (∀ g ∈ roundBlock P J (Gx, bi), g.Valid Gx bi.par) ∧
      ((roundBlock P J (Gx, bi)).flatMap Group.U).Perm (bi.kids.flatMap Kid.W) ∧
      (∀ g ∈ roundBlock P J (Gx, bi), g.var = true → ∀ j ∈ g.net.inc, j.edge ∈ bi.edges) ∧
      (((roundBlock P J (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup ∧
      (((roundBlock P J (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
        (((roundBlock P J (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.ext) ∧
      (∀ g ∈ roundBlock P J (Gx, bi), g.var = true → ∀ s ∈ g.net.aux,
        s ∈ bi.auxNames ∨ s ∈ bi.extNames ∨ ∃ i, s = freshName bi.tag i) ∧
      ((roundBlock P J (Gx, bi)).map Group.charge).sum ≤ (bi.kids.map fun k ↦ k.res.eff).sum ∧
      ((∀ k ∈ bi.kids, k.res.net.Thirds) →
        ∀ g ∈ roundBlock P J (Gx, bi), g.var = true → g.net.Thirds) ∧
      (∀ g ∈ roundBlock P J (Gx, bi), g.var = true → g.net.Owned g.U) ∧
      ((∀ k ∈ bi.kids, k.res.ty = .A) → ∀ g ∈ roundBlock P J (Gx, bi), g.var = false) := by
  intro Gx bi hGx h hown
  have hf := rf_reach hP hGx h hown
  have hs := reach_spec (ρ := 0) hP (OKF.quot_wf h) (conn_quot h) (by simp [BlockIn.quot])
    (fun sv hsv ↦ by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hsv; exact sok h hu) (pdok h)
  exact ⟨hf.groups_valid, hf.groups_U, hf.groups_links, hf.groups_aux_nodup, hf.groups_aux_ext,
    hf.groups_names, hf.groups_charge hs.2.2.2.1 hs.2.2.2.2, fun hT ↦ hf.groups_thirds hT,
    hf.groups_owned, roundBlock_allA P J⟩

end Round

end GraphicTSP
