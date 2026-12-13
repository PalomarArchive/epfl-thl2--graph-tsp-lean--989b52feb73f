module

public import GraphicTSP.Ring.AlgNorm
public import GraphicTSP.Ring.AlgEnc

/-!
# The ring algorithm: the normalized simplification as loops

Restatements of `Ring.simplifyN` used by its polynomial-time certificate, and its shape:

* `Ring.SP.preNorm_cfgOf`: the normalized configuration of the groups is a left fold whose state
  stays normalized (`Ring.SP.addStep`, normalizing after every group), since normalization
  commutes with adding a group (`Ring.SP.preNorm_addGroup`);
* `Ring.SP.loop_iterate`: the loop `binLoop` of Lemma 6.8, with its fixed part normalized after
  every step, is an iteration of `Ring.SP.loopStep` with a done flag;
* `Ring.SP.simplifyN_eq`: the normalized simplification as the fold followed by the iteration;
* `Ring.shape_simplifyN`: the normalized simplification has the shape `Ring.cfgShape`.
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph RingIn Mass

namespace Ring

namespace SP

variable {Gx : MGraph} {ri : RingIn}

/-! ### Normalization commutes with the steps -/

theorem normM_normM_add (x y : ℕ) : normM (normM x + y) = normM (x + y) := by
  unfold normM
  split_ifs <;> omega

theorem normSol_addL_normSol (n : ℕ) (a b : List ℕ) :
    normSol (addL n (normSol a) b) = normSol (addL n a b) := by
  simp only [normSol, addL, List.map_map]
  refine List.map_congr_left fun i _ ↦ ?_
  simp only [Function.comp_apply]
  rw [← normSol, getD_normSol, normM_normM_add]

theorem normBin_normBin (b : Bin) : normBin (normBin b) = normBin b := by
  simp only [normBin, normSol_normSol]

theorem map_normBin_normBin (bs : List Bin) : (bs.map normBin).map normBin = bs.map normBin := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ ↦ normBin_normBin b

/-- **Normalization commutes with adding a group.** -/
theorem preNorm_addGroup (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (g : Group) (cf : Cfg) :
    preNorm (addGroup A Gx ri g (preNorm cf)) = preNorm (addGroup A Gx ri g cf) := by
  unfold addGroup
  split_ifs <;>
    simp only [preNorm, normSol_addL_normSol, map_normBin_normBin, List.map_cons,
      normSol_normSol]

/-- One normalized step of the configuration of the groups. -/
def addStep (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (cf : Cfg)
    (g : Group) : Cfg :=
  preNorm (addGroup A Gx ri g cf)

theorem preNorm_foldr (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (gs : List Group) :
    preNorm (gs.foldr (addGroup A Gx ri) (Cfg.init Gx)) =
      gs.foldr (fun g cf ↦ addStep A Gx ri cf g) (preNorm (Cfg.init Gx)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih, addStep, preNorm_addGroup]

/-- **The normalized configuration of the groups as a left fold.** -/
theorem preNorm_cfgOf (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    preNorm (cfgOf A Gx ri) = ri.gs.reverse.foldl (addStep A Gx ri) (preNorm (Cfg.init Gx)) := by
  rw [cfgOf, preNorm_foldr, List.foldl_reverse]

/-! ### The loop with a done flag -/

/-- One step of `binLoop` with its fixed part normalized, with a done flag. -/
def loopStep (n : ℕ) (ri : RingIn) (s : Bool × Cfg) : Bool × Cfg :=
  if s.1 then s
  else if (s.2.us ri).length ≤ 2 then (true, normFix (pairOff n s.2))
  else if (picks s.2 ri).all (· < s.2.bins.length) then
    (false, normFix (fixPicks n s.2 (picks s.2 ri)))
  else (true, s.2)

theorem normFix_pairOff (n : ℕ) (cf : Cfg) :
    normFix (pairOff n (normFix cf)) = normFix (pairOff n cf) := by
  simp only [normFix, pairOff, normSol_addL_normSol]

theorem normFix_fixPicks (n : ℕ) (cf : Cfg) (ps : List ℕ) :
    normFix (fixPicks n (normFix cf) ps) = normFix (fixPicks n cf ps) := by
  simp only [normFix, fixPicks, normSol_addL_normSol]

theorem loopStep_done (n : ℕ) (ri : RingIn) (f : ℕ) (cf : Cfg) :
    (loopStep n ri)^[f] (true, cf) = (true, cf) := by
  induction f with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply]; exact ih

/-- **`binLoop` as an iteration**, with its fixed part normalized. -/
theorem loop_iterate (n : ℕ) (ri : RingIn) (f : ℕ) (cf : Cfg) :
    ((loopStep n ri)^[f] (false, normFix cf)).2 = normFix (binLoop n ri f cf) := by
  induction f generalizing cf with
  | zero => rfl
  | succ f ih =>
    rw [Function.iterate_succ_apply]
    have hus : (normFix cf).us ri = cf.us ri := rfl
    have hpk : picks (normFix cf) ri = picks cf ri := rfl
    have hbl : (normFix cf).bins = cf.bins := rfl
    simp only [loopStep, Bool.false_eq_true, ↓reduceIte, hus, hpk, hbl, binLoop]
    split_ifs with h1 h2
    · rw [loopStep_done, normFix_pairOff]
    · rw [normFix_fixPicks, ih]
    · rw [loopStep_done]

/-- The normalized configuration of the groups, before the loop. -/
def cfg1 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Cfg :=
  demote Gx.edges.length (ri.gs.reverse.foldl (addStep A Gx ri) (preNorm (Cfg.init Gx)))

theorem normCfg_cfgOf (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    normCfg Gx.edges.length (cfgOf A Gx ri) = cfg1 A Gx ri := by
  rw [normCfg, preNorm_cfgOf, cfg1]

/-- **The normalized simplification as a fold followed by an iteration.** -/
theorem simplifyN_eq (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    simplifyN A Gx ri = ((loopStep Gx.edges.length ri)^[(cfg1 A Gx ri).bins.length]
      (false, normFix (cfg1 A Gx ri))).2 := by
  rw [loop_iterate, simplifyN, normCfg_cfgOf]

/-! ### The shape -/

theorem length_fixd_binLoop {n : ℕ} (f : ℕ) {cf : Cfg} (h : cf.fixd.length = n) :
    (binLoop n ri f cf).fixd.length = n := by
  induction f generalizing cf with
  | zero => exact h
  | succ f ih =>
    simp only [binLoop]
    split_ifs
    · simp [pairOff, length_addL]
    · exact ih (by simp [fixPicks, length_addL])
    · exact h

theorem bins_binLoop_sub (n : ℕ) (f : ℕ) (cf : Cfg) :
    ∀ b ∈ (binLoop n ri f cf).bins, b ∈ cf.bins := by
  induction f generalizing cf with
  | zero => exact fun b hb ↦ hb
  | succ f ih =>
    simp only [binLoop]
    split_ifs
    · intro b hb
      exact List.mem_of_mem_drop hb
    · intro b hb
      have := ih _ b hb
      simp only [fixPicks, List.mem_map, List.mem_filter, List.mem_range] at this
      obtain ⟨t, ⟨ht, -⟩, rfl⟩ := this
      rw [List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem ht
    · exact fun b hb ↦ hb

theorem bins_addGroup (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (g : Group) (cf : Cfg) :
    ∀ b ∈ (addGroup A Gx ri g cf).bins, b = twoBin A Gx ri g ∨ b ∈ cf.bins := by
  intro b hb
  unfold addGroup at hb
  split_ifs at hb <;> simp_all

theorem bins_foldr_twoBin (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (gs : List Group) :
    ∀ b ∈ (gs.foldr (addGroup A Gx ri) (Cfg.init Gx)).bins, ∃ g ∈ gs, b = twoBin A Gx ri g := by
  induction gs with
  | nil => simp [Cfg.init]
  | cons g gs ih =>
    intro b hb
    rw [List.foldr_cons] at hb
    rcases bins_addGroup A Gx ri g _ b hb with rfl | hb
    · exact ⟨g, List.mem_cons_self, rfl⟩
    · obtain ⟨g', hg', e⟩ := ih b hb
      exact ⟨g', List.mem_cons_of_mem _ hg', e⟩

theorem le_two_of_mem_normSol {l : List ℕ} {m : ℕ} (h : m ∈ normSol l) : m ≤ 2 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 h
  exact normM_le_two x

theorem idxOf_le_k_sp (ri : RingIn) (v : ℕ) : ri.cyc.idxOf v ≤ ri.k := by
  unfold RingIn.k
  exact List.idxOf_le_length

/-- The binary links of the normalized configuration are normalized two-site links. -/
theorem bins_cfg1 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    ∀ b ∈ (cfg1 A Gx ri).bins, ∃ g ∈ ri.gs, b = normBin (twoBin A Gx ri g) := by
  intro b hb
  rw [← normCfg_cfgOf, normCfg, demote, preNorm] at hb
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hb).1
  obtain ⟨g, hg, rfl⟩ := bins_foldr_twoBin A Gx ri ri.gs b0 hb0
  exact ⟨g, hg, rfl⟩

theorem shape_normBin_twoBin (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn)
    (g : Group) :
    let b := normBin (twoBin A Gx ri g)
    b.m0.length = Gx.edges.length ∧ b.m1.length = Gx.edges.length ∧ (∀ m ∈ b.m0, m ≤ 2) ∧
      (∀ m ∈ b.m1, m ≤ 2) ∧ b.x ≤ ri.k ∧ b.y ≤ ri.k := by
  refine ⟨?_, ?_, fun m hm ↦ le_two_of_mem_normSol hm, fun m hm ↦ le_two_of_mem_normSol hm,
    idxOf_le_k_sp ri _, idxOf_le_k_sp ri _⟩
  · simp only [normBin_m0, length_normSol]
    exact length_grpSol _ _ _ _
  · simp only [normBin_m1, length_normSol]
    exact length_grpSol _ _ _ _

theorem length_fixd_cfg1 (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    (cfg1 A Gx ri).fixd.length = Gx.edges.length := by
  simp [cfg1, demote, length_addL]

end SP

open SP in
/-- **The shape of the normalized simplification**: its fixed part and its binary links are
aligned with the host edges with multiplicities at most two, and the sites of its links are at
most `k`. -/
theorem shape_simplifyN (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    cfgShape Gx.edges.length ri.k (simplifyN A Gx ri) := by
  rw [simplifyN, normCfg_cfgOf]
  refine ⟨?_, fun m hm ↦ le_two_of_mem_normSol hm, fun b hb ↦ ?_⟩
  · simp only [normFix, length_normSol]
    exact length_fixd_binLoop _ (length_fixd_cfg1 A Gx ri)
  · have hb' := bins_binLoop_sub _ _ _ b hb
    obtain ⟨g, -, rfl⟩ := bins_cfg1 A Gx ri b hb'
    exact shape_normBin_twoBin A Gx ri g

end Ring

end GraphicTSP
