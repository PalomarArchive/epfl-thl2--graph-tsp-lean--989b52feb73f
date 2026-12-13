module

public import GraphicTSP.Mass.Combine

/-!
# The slack of a combined network (Lemma 7.7 (b))

For a unit network `N` combined with its groups (`combine N gs`, under `CombOK`):

* `cmb_evenSel_iff`: an even selection of the combination is one that is even on every part;
* `cmb_cost_congr`: the cost of the combination minus the cost of `N` only depends on the
  selection on the names of the variable groups and of the links;
* `cmb_size_slack`: the realization of an even selection has size at most the cost, less the
  slack `cost N − size N` of the unit network (each part realizes within its cost, and the glued
  links and fixed groups exactly at their cost).
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph Nets

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}

/-- The standard gluing rules: nonnegative, supported on the links, with the parity of the bit. -/
theorem once_glueRules {L R : List ℕ} (hL : L.Nodup) (hR : R.Nodup) (hRL : ∀ e ∈ R, e ∈ L)
    (σ : ℕ → Bool) : Net.GlueRules (Net.onceGlue L R) (Net.onceRules L R) σ := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun g hg ↦ ?_⟩
  · rw [Net.evalRules_onceRules hL hR]
    positivity
  · rw [Net.onceGlue_fst] at hi
    have hiR : i ∉ R := fun h ↦ hi (hRL i h)
    rw [Net.evalRules_onceRules hL hR]
    simp [hi, hiR]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    rw [Net.evalRules_onceRules hL hR]
    by_cases h1 : e ∈ R <;> by_cases h2 : σ (extName e) <;> simp [h1, h2, he]

/-- The standard gluing realizes the links exactly at their cost. -/
theorem once_sum_le {L R : List ℕ} (hL : L.Nodup) (hR : R.Nodup) (hRL : ∀ e ∈ R, e ∈ L)
    (σ : ℕ → Bool) :
    (((Net.onceGlue L R).map fun g ↦ evalRules (Net.onceRules L R) σ g.1).sum : ℚ) ≤
      2 * (R.length : ℚ) +
        ((Net.onceGlue L R).map fun g ↦ if σ (extName g.1) then g.2 else 0).sum := by
  have hterm : ∀ e ∈ L, ((evalRules (Net.onceRules L R) σ e : ℤ) : ℚ) =
      (if e ∈ R then 2 else 0) + (if σ (extName e) then (if e ∈ R then -1 else 1) else 0) := by
    intro e he
    rw [Net.evalRules_onceRules hL hR]
    by_cases h1 : e ∈ R <;> by_cases h2 : σ (extName e) <;> norm_num [h1, h2, he]
  have hS : (((Net.onceGlue L R).map fun g ↦ evalRules (Net.onceRules L R) σ g.1).sum : ℚ) =
      (L.map fun e ↦ (if e ∈ R then (2 : ℚ) else 0) +
        (if σ (extName e) then (if e ∈ R then -1 else 1) else 0)).sum := by
    rw [Int.cast_list_sum, Net.onceGlue, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left hterm)
  have hRhs : ((Net.onceGlue L R).map fun g ↦ if σ (extName g.1) then g.2 else 0).sum =
      (L.map fun e ↦ if σ (extName e) then (if e ∈ R then (-1 : ℚ) else 1) else 0).sum := by
    rw [Net.onceGlue, List.map_map]
    rfl
  rw [hS, hRhs, List.sum_map_add, Net.sum_map_ite_const, Net.countP_mem_eq_length hL hR hRL]

/-- A list sum with one term short of its bound by `g a − f a`. -/
theorem sum_slack {α : Type*} (a : α) (t : List α) (f g : α → ℚ) (h : ∀ p ∈ t, f p ≤ g p) :
    ((a :: t).map f).sum + (g a - f a) ≤ ((a :: t).map g).sum := by
  simp only [List.map_cons, List.sum_cons]
  have := List.sum_le_sum h
  linarith

theorem combParts_eq :
    combParts V N gs = (N, V) :: (gs.filter (·.var)).map fun g ↦ (g.net, g.U) := rfl

section Comb

variable (h : CombOK Gx V N gs)
include h

/-- **The even selections of the combination** are those even on every part. -/
theorem cmb_evenSel_iff (σ : ℕ → Bool) :
    (combine N gs).EvenSel σ ↔ ∀ p ∈ combParts V N gs, p.1.EvenSel σ := by
  rw [combine_eq V, evenSel_withFixed]
  exact h.glueOK.evenSel_glue_iff _ _ σ

theorem cmb_sound_part {p : Net × List ℕ} (hp : p ∈ combParts V N gs) : p.1.Sound Gx p.2 := by
  rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
  · exact h.sound
  · exact (h.var_valid hg).2.2.1

/-- The parts are in contact through the designated links (realized once or twice). -/
theorem cmb_contact (σ : ℕ → Bool) :
    ∀ p ∈ combParts V N gs, ∀ q ∈ combParts V N gs, Relation.EqvGen
      (Net.GlueContact (combParts V N gs) (Net.onceGlue (linkEdges gs) (desLinks gs))
        (Net.onceRules (linkEdges gs) (desLinks gs)) σ) p q := by
  have hL := h.nodup_links
  have hR := h.nodup_desLinks
  have hRL := h.desLinks_sub
  have hp₀ : (N, V) ∈ combParts V N gs := List.mem_cons_self
  have to₀ : ∀ p ∈ combParts V N gs, Relation.EqvGen
      (Net.GlueContact (combParts V N gs) (Net.onceGlue (linkEdges gs) (desLinks gs))
        (Net.onceRules (linkEdges gs) (desLinks gs)) σ) p (N, V) := by
    intro p hp
    rcases mem_combParts hp with rfl | ⟨g, hg, rfl⟩
    · exact Relation.EqvGen.refl _
    · have hhd := headD_mem (h.var_valid hg).2.2.2.1
      set e := (g.net.inc.headD ⟨0, 0, 0⟩).edge with he_def
      have he : e ∈ desLinks gs := List.mem_map_of_mem hg
      refine Relation.EqvGen.rel _ _ ⟨hp, hp₀, (e, -1),
        List.mem_map.2 ⟨e, hRL e he, by simp [he]⟩, ?_, List.mem_map_of_mem hhd, ?_⟩
      · change 0 < evalRules (Net.onceRules (linkEdges gs) (desLinks gs)) σ e
        rw [Net.evalRules_onceRules hL hR]
        by_cases hs : σ (extName e) <;> simp [hs, he, hRL e he]
      · exact h.links g (List.mem_filter.1 hg).1 (by simpa using (List.mem_filter.1 hg).2) _ hhd
  intro p hp q hq
  exact (to₀ p hp).trans _ _ _ (Relation.EqvGen.symm _ _ (to₀ q hq))

/-- **The slack of the combination**: an even selection realizes a multiset of size at most the
cost, less the slack of the unit network. -/
theorem cmb_size_slack {σ : ℕ → Bool} (hσ : (combine N gs).EvenSel σ) :
    (Gx.size ((combine N gs).realizeOn Gx σ) : ℚ) + (N.cost σ - Gx.size (N.realizeOn Gx σ)) ≤
      (combine N gs).cost σ := by
  have hσP := (cmb_evenSel_iff h σ).1 hσ
  have hS' : ∀ p ∈ combParts V N gs,
      p.1.Shape Gx p.2 σ ∧ (Gx.size (p.1.realizeOn Gx σ) : ℚ) ≤ p.1.cost σ :=
    fun p hp ↦ (Net.sound_iff_shape _ _ _).1 (cmb_sound_part h hp) σ (hσP p hp)
  have hR1 := once_glueRules h.nodup_links h.nodup_desLinks h.desLinks_sub σ
  obtain ⟨hsh, hsize⟩ := h.glueOK.shape_glue (fun p hp ↦ (hS' p hp).1) hR1 (cmb_contact h σ)
    (2 * (desLinks gs).length)
  set MG := Net.glue ((combParts V N gs).map Prod.fst) (Net.onceGlue (linkEdges gs) (desLinks gs))
    (2 * (desLinks gs).length) (Net.onceRules (linkEdges gs) (desLinks gs)) with hMG
  have hglued : (Gx.size (MG.realizeOn Gx σ) : ℚ) + (N.cost σ - Gx.size (N.realizeOn Gx σ)) ≤
      MG.cost σ := by
    rw [hsize, h.glueOK.cost_glue, Nat.cast_add, Nat.cast_list_sum, Nat.cast_list_sum,
      List.map_map, List.map_map]
    have h1 := sum_slack (N, V) ((gs.filter (·.var)).map fun g ↦ (g.net, g.U))
      ((Nat.cast : ℕ → ℚ) ∘ fun p ↦ Gx.size (p.1.realizeOn Gx σ)) (fun p ↦ p.1.cost σ)
      (fun p hp ↦ (hS' p (List.mem_cons_of_mem _ hp)).2)
    rw [← combParts_eq] at h1
    have h2 : ((Net.onceGlue (linkEdges gs) (desLinks gs)).map ((Nat.cast : ℕ → ℚ) ∘
        fun g ↦ (evalRules (Net.onceRules (linkEdges gs) (desLinks gs)) σ g.1).toNat)).sum =
        (((Net.onceGlue (linkEdges gs) (desLinks gs)).map fun g ↦
          evalRules (Net.onceRules (linkEdges gs) (desLinks gs)) σ g.1).sum : ℚ) := by
      rw [Int.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun g _ ↦ ?_
      simp only [Function.comp_apply]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hR1.1 _)]
    have h3 := once_sum_le h.nodup_links h.nodup_desLinks h.desLinks_sub σ
    simp only [Function.comp_apply] at h1
    linarith
  -- the fixed groups
  have hfs : ∀ g ∈ gs.filter (fun g ↦ !g.var), g.fix.length = Gx.edges.length := fun g hg ↦
    (valid_fix (h.groups g (List.mem_filter.1 hg).1) (by simpa using (List.mem_filter.1 hg).2)).2.1
  have hreal : (combine N gs).realizeOn Gx σ = fun e ↦
      ((gs.filter fun g ↦ !g.var).map fun g ↦ Gx.mult g.fix e).sum + MG.realizeOn Gx σ e := by
    rw [combine_eq V]
    funext e
    simp only [Net.realizeOn, realize_withFixed]
    have hc : ((gs.filter fun g ↦ !g.var).map fun g ↦ ((g.fix.getD e.val 0 : ℕ) : ℤ)).sum =
        ((((gs.filter fun g ↦ !g.var).map fun g ↦ g.fix.getD e.val 0).sum : ℕ) : ℤ) := by
      rw [Nat.cast_list_sum, List.map_map]
      rfl
    rw [hc, Int.toNat_add (hsh.1 _) (Int.natCast_nonneg _), Int.toNat_natCast, add_comm]
    rfl
  have hcost : (combine N gs).cost σ =
      MG.cost σ + ((gs.filter fun g ↦ !g.var).map fun g ↦ (g.fix.sum : ℚ)).sum := by
    rw [combine_eq V, cost_withFixed]
  rw [hreal, Net.size_listSum, hcost]
  have key : ((((gs.filter fun g ↦ !g.var).map fun g ↦ Gx.size (Gx.mult g.fix)).sum : ℕ) : ℚ) =
      ((gs.filter fun g ↦ !g.var).map fun g ↦ (g.fix.sum : ℚ)).sum := by
    rw [Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun g hg ↦ by
      rw [Function.comp_apply, Exact.size_mult_eq_sum (hfs g hg)])
  rw [Nat.cast_add, key]
  linarith

/-- **The cost of the combination beyond the unit network** depends only on the selection on the
names of the variable groups and of the links. -/
theorem cmb_cost_congr {σ τ : ℕ → Bool}
    (hg : ∀ g ∈ gs.filter (·.var), ∀ s ∈ g.net.aux ++ g.net.ext, σ s = τ s)
    (hl : ∀ e ∈ linkEdges gs, σ (extName e) = τ (extName e)) :
    (combine N gs).cost σ - N.cost σ = (combine N gs).cost τ - N.cost τ := by
  rw [combine_eq V, cost_withFixed, cost_withFixed, h.glueOK.cost_glue, h.glueOK.cost_glue,
    combParts_eq]
  simp only [List.map_cons, List.sum_cons, List.map_map]
  have e1 : ((gs.filter (·.var)).map ((fun p : Net × List ℕ ↦ p.1.cost σ) ∘
      fun g ↦ (g.net, g.U))).sum = ((gs.filter (·.var)).map ((fun p : Net × List ℕ ↦
      p.1.cost τ) ∘ fun g ↦ (g.net, g.U))).sum :=
    congrArg List.sum (List.map_congr_left fun g hg' ↦ Net.cost_congr _ (hg g hg'))
  have e2 : ((Net.onceGlue (linkEdges gs) (desLinks gs)).map fun g ↦
      if σ (extName g.1) then g.2 else 0).sum = ((Net.onceGlue (linkEdges gs) (desLinks gs)).map
      fun g ↦ if τ (extName g.1) then g.2 else 0).sum :=
    congrArg List.sum (List.map_congr_left fun g hg' ↦ by
      rw [hl g.1 (fst_mem_of_mem_onceGlue hg')])
  rw [e1, e2]
  ring

end Comb

end GraphicTSP.Mass.SmallCfg
