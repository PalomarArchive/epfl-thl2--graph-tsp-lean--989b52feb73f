module

public import GraphicTSP.Ring.Lemma51
public import GraphicTSP.Mass.ClosedPolyTime

/-!
# The ring algorithm: normalized simplification

The simplification `Ring.simplify` (Lemma 6.8) writes multiplicities computed from the groups'
rules, whose deltas are binary, so its multisets can be exponentially large in unary. The algorithm
uses a normalized form (multiplicities `0`, `1`, `2`, `Mass.normSol`), which keeps the support
and the parity of every multiplicity and does not increase any size:

* `Ring.normBin`: a binary link with normalized realizations; `Ring.preNorm`: the fixed part and
  the binary links normalized; `Ring.demote`: binary links whose normalized costs no longer satisfy
  `C₁ < C₀` are fixed at parity zero; `Ring.normCfg := demote ∘ preNorm`;
* `Ring.normCfg_ok`: from a valid configuration, a valid configuration of no larger charge;
* `Ring.simplifyN`: the normalized configuration of the groups, simplified by `binLoop`, with its
  fixed part normalized again; `Ring.simplifyN_spec`: valid, charge at most `F`, simplified,
  variable groups a sublist of the input's; `Ring.conOK_simplifyN`: the hypotheses of Lemma 6.11
  with at least three used sites.
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph RingIn Mass

namespace Ring

variable {Gx : MGraph} {ri : RingIn}

/-! ### Normalization keeps the properties of multisets -/

section norm

theorem mult_normSol_pos (l : List ℕ) (e : Gx.Edge) :
    (0 < Gx.mult (normSol l) e) ↔ 0 < Gx.mult l e := by
  rw [mult_normSol, normM_pos]

theorem attOn_normSol {l : List ℕ} {U V : List ℕ} :
    AttOn Gx (Gx.mult (normSol l)) U V ↔ AttOn Gx (Gx.mult l) U V := by
  unfold AttOn
  simp only [mult_normSol_pos]

theorem linked_normSol {l : List ℕ} {u v : ℕ} :
    Gx.Linked (fun e ↦ 0 < Gx.mult (normSol l) e) u v ↔
      Gx.Linked (fun e ↦ 0 < Gx.mult l e) u v := by
  simp only [mult_normSol_pos]

theorem FixPiece.normSol' {m U : List ℕ} (h : FixPiece Gx ri m U) :
    FixPiece Gx ri (normSol m) U := by
  obtain ⟨hl, hU, hin, hev, hatt⟩ := h
  exact ⟨by rw [length_normSol, hl], hU, insideOn_normSol.2 hin,
    fun v hv ↦ even_degOf_normSol.2 (hev v hv), attOn_normSol.2 hatt⟩

theorem normM_idem (m : ℕ) : normM (normM m) = normM m := by
  unfold normM
  split_ifs with h1 h2 <;> omega

theorem normSol_normSol (l : List ℕ) : normSol (normSol l) = normSol l := by
  simp only [normSol, List.map_map]
  exact List.map_congr_left fun m _ ↦ normM_idem m

theorem normM_le_two (m : ℕ) : normM m ≤ 2 := by
  unfold normM
  split_ifs <;> omega

end norm

/-! ### Normalized binary links -/

/-- A binary link with normalized realizations. -/
def normBin (b : Bin) : Bin := { b with m0 := normSol b.m0, m1 := normSol b.m1 }

@[simp] theorem normBin_x (b : Bin) : (normBin b).x = b.x := rfl
@[simp] theorem normBin_y (b : Bin) : (normBin b).y = b.y := rfl
@[simp] theorem normBin_U (b : Bin) : (normBin b).U = b.U := rfl
@[simp] theorem normBin_m0 (b : Bin) : (normBin b).m0 = normSol b.m0 := rfl
@[simp] theorem normBin_m1 (b : Bin) : (normBin b).m1 = normSol b.m1 := rfl

theorem normBin_m (b : Bin) (β : Bool) : (normBin b).m β = normSol (b.m β) := by
  cases β <;> rfl

theorem normBin_C0_le (b : Bin) : (normBin b).C0 ≤ b.C0 := sum_normSol_le _

theorem normBin_C1_le (b : Bin) : (normBin b).C1 ≤ b.C1 := sum_normSol_le _

/-- A valid binary link whose normalized costs still satisfy `C₁ < C₀` stays valid. -/
theorem normBin_ok {b : Bin} (hb : b.OK Gx ri) (hlt : (normBin b).C1 < (normBin b).C0) :
    (normBin b).OK Gx ri := by
  obtain ⟨hx, hy, hxy, hUW, hUc, -, hβ⟩ := hb
  refine ⟨hx, hy, hxy, hUW, hUc, hlt, fun β ↦ ?_⟩
  obtain ⟨hl, hin, hev, hpar, hatt, hlink⟩ := hβ β
  rw [normBin_m]
  refine ⟨by rw [length_normSol, hl], insideOn_normSol.2 hin,
    fun u hu ↦ even_degOf_normSol.2 (hev u hu), fun i hi ↦ ?_, attOn_normSol.2 hatt,
    fun h ↦ linked_normSol.2 (hlink h)⟩
  rw [degOf_normSol_mod]
  exact hpar i hi

/-- A valid binary link at parity zero is a fixed piece. -/
theorem fixPiece_m0 {b : Bin} (hb : b.OK Gx ri) : FixPiece Gx ri b.m0 b.U := by
  obtain ⟨-, -, -, hUW, -, -, hβ⟩ := hb
  obtain ⟨hl, hin, hev, hpar, hatt, -⟩ := hβ false
  have e : b.m false = b.m0 := rfl
  rw [e] at hl hin hev hpar hatt
  have hsubW : b.U ++ ri.cyc ⊆ ri.W :=
    List.append_subset.2 ⟨hUW, List.subset_append_left _ _⟩
  refine ⟨hl, hUW, insideOn_mono hin hsubW, fun v hv ↦ ?_, hatt⟩
  by_cases hvU : v ∈ b.U
  · exact hev v hvU
  by_cases hvc : v ∈ ri.cyc
  · rw [← pos_idxOf hvc, Nat.even_iff]
    have := hpar _ (idxOf_lt hvc)
    simpa using this
  · rw [degOf_eq_zero_of_insideOn hin (by simp [hvU, hvc])]
    exact ⟨0, rfl⟩

/-! ### Normalized configurations -/

/-- The fixed part and the binary links normalized. -/
def preNorm (cf : Cfg) : Cfg := ⟨cf.fixU, normSol cf.fixd, cf.bins.map normBin, cf.vars⟩

/-- The parity-zero states of a list of binary links, added up. -/
def fixBins0 (n : ℕ) : List Bin → List ℕ
  | [] => List.replicate n 0
  | b :: bs => addL n b.m0 (fixBins0 n bs)

/-- Binary links still worth keeping: `C₁ < C₀`. -/
def keepB (b : Bin) : Bool := decide (b.C1 < b.C0)

/-- **Demotion**: binary links with `C₁ ≥ C₀` are fixed at parity zero. -/
def demote (n : ℕ) (cf : Cfg) : Cfg :=
  ⟨cf.fixU ++ (cf.bins.filter fun b ↦ !keepB b).flatMap Bin.U,
    addL n cf.fixd (fixBins0 n (cf.bins.filter fun b ↦ !keepB b)),
    cf.bins.filter keepB, cf.vars⟩

/-- **The normalized configuration**: normalized, with the links no longer worth keeping fixed. -/
def normCfg (n : ℕ) (cf : Cfg) : Cfg := demote n (preNorm cf)

/-- The fixed part normalized again. -/
def normFix (cf : Cfg) : Cfg := ⟨cf.fixU, normSol cf.fixd, cf.bins, cf.vars⟩

theorem fixPiece_fixBins0 {bs : List Bin}
    (hbs : ∀ b ∈ bs, FixPiece Gx ri b.m0 b.U) :
    FixPiece Gx ri (fixBins0 Gx.edges.length bs) (bs.flatMap Bin.U) := by
  induction bs with
  | nil => exact fixPiece_zero
  | cons b bs ih =>
    rw [fixBins0, List.flatMap_cons]
    exact (hbs b List.mem_cons_self).add (ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb'))

theorem sum_fixBins0 {bs : List Bin} (hbs : ∀ b ∈ bs, b.m0.length = Gx.edges.length) :
    (fixBins0 Gx.edges.length bs).sum = (bs.map Bin.C0).sum := by
  induction bs with
  | nil => simp [fixBins0]
  | cons b bs ih =>
    have hl : (fixBins0 Gx.edges.length bs).length = Gx.edges.length := by
      cases bs <;> simp [fixBins0, length_addL]
    rw [fixBins0, sum_addL (hbs b List.mem_cons_self) hl,
      ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')]
    simp [Bin.C0]

/-- The charge of a demoted link: `C₀' ≤ C₁' ≤ C₁ ≤ (C₀ + 2C₁)/3`. -/
theorem C0_norm_le_val {b : Bin} (hlt : b.C1 < b.C0) (hk : keepB (normBin b) = false) :
    ((normBin b).C0 : ℚ) ≤ b.val := by
  have h1 : (normBin b).C0 ≤ (normBin b).C1 := by
    simpa [keepB] using hk
  have h2 := normBin_C1_le b
  have h3 : ((normBin b).C0 : ℚ) ≤ b.C1 := by exact_mod_cast h1.trans h2
  exact h3.trans (Bin.C1_le_val hlt)

theorem val_norm_le (b : Bin) : (normBin b).val ≤ b.val := by
  unfold Bin.val
  have h0 : ((normBin b).C0 : ℚ) ≤ b.C0 := by exact_mod_cast normBin_C0_le b
  have h1 : ((normBin b).C1 : ℚ) ≤ b.C1 := by exact_mod_cast normBin_C1_le b
  linarith

/-- The charge accounting of normalization, link by link. -/
theorem sum_normCfg_le {bs : List Bin} (h : ∀ b ∈ bs, b.C1 < b.C0) :
    ((bs.map normBin).filter (fun b ↦ !keepB b) |>.map Bin.C0 |>.sum : ℚ) +
        (((bs.map normBin).filter keepB).map Bin.val).sum ≤ (bs.map Bin.val).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have ih' := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    have hb := h b List.mem_cons_self
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    cases hk : keepB (normBin b)
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add,
        Bool.false_eq_true]
      have := C0_norm_le_val hb hk
      push_cast at ih' ⊢
      linarith
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have := val_norm_le b
      linarith

/-- **Normalization keeps validity and does not raise the charge.** -/
theorem normCfg_ok {cf : Cfg} (hcf : cf.OK Gx ri) :
    (normCfg Gx.edges.length cf).OK Gx ri ∧ (normCfg Gx.edges.length cf).F ≤ cf.F := by
  obtain ⟨hl, hU, hin, hev, hatt, hbins, hvars, hcov⟩ := hcf
  have hfix : FixPiece Gx ri cf.fixd cf.fixU := ⟨hl, hU, hin, hev, hatt⟩
  have hbad : ∀ b ∈ (cf.bins.map normBin).filter (fun b ↦ !keepB b),
      FixPiece Gx ri b.m0 b.U := by
    intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hb).1
    rw [normBin_m0, normBin_U]
    exact (fixPiece_m0 (hbins b0 hb0)).normSol'
  have hP := hfix.normSol'.add (fixPiece_fixBins0 hbad)
  obtain ⟨hl', hU', hin', hev', hatt'⟩ := hP
  refine ⟨⟨hl', hU', hin', hev', hatt', fun b hb ↦ ?_, hvars, ?_⟩, ?_⟩
  · obtain ⟨hb1, hb2⟩ := List.mem_filter.1 hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb1
    exact normBin_ok (hbins b0 hb0) (by simpa [keepB] using hb2)
  · intro v hv
    have := hcov hv
    simp only [normCfg, demote, preNorm, List.mem_append, List.mem_flatMap, List.mem_filter,
      List.mem_map] at this ⊢
    rcases this with ((h | h) | ⟨b0, hb0, hv0⟩) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · cases hk : keepB (normBin b0)
      · exact Or.inl (Or.inl (Or.inr (Or.inr
          ⟨normBin b0, ⟨⟨b0, hb0, rfl⟩, by simp [hk]⟩, hv0⟩)))
      · exact Or.inl (Or.inr ⟨normBin b0, ⟨⟨b0, hb0, rfl⟩, hk⟩, hv0⟩)
    · exact Or.inr h
  · have hlen : ∀ b ∈ (cf.bins.map normBin).filter (fun b ↦ !keepB b),
        b.m0.length = Gx.edges.length := fun b hb ↦ (hbad b hb).1
    have hs := sum_normCfg_le (bs := cf.bins) fun b hb ↦ (hbins b hb).2.2.2.2.2.1
    have hn : ((normSol cf.fixd).sum : ℚ) ≤ cf.fixd.sum := by exact_mod_cast sum_normSol_le _
    simp only [normCfg, demote, preNorm, Cfg.F]
    rw [sum_addL (by rw [length_normSol, hl]) (by
      have := (fixPiece_fixBins0 hbad).1; exact this), sum_fixBins0 hlen]
    push_cast at hs hn ⊢
    linarith

theorem normFix_ok {cf : Cfg} (hcf : cf.OK Gx ri) :
    (normFix cf).OK Gx ri ∧ (normFix cf).F ≤ cf.F := by
  obtain ⟨hl, hU, hin, hev, hatt, hbins, hvars, hcov⟩ := hcf
  obtain ⟨hl', hU', hin', hev', hatt'⟩ :=
    (FixPiece.normSol' (ri := ri) ⟨hl, hU, hin, hev, hatt⟩)
  refine ⟨⟨hl', hU', hin', hev', hatt', hbins, hvars, hcov⟩, ?_⟩
  have hn : ((normSol cf.fixd).sum : ℚ) ≤ cf.fixd.sum := by exact_mod_cast sum_normSol_le _
  simp only [normFix, Cfg.F]
  linarith

theorem us_normFix (cf : Cfg) : (normFix cf).us ri = cf.us ri := rfl

theorem simple_normFix {cf : Cfg} (h : cf.Simple ri) : (normFix cf).Simple ri := h

/-! ### The normalized simplification -/

/-- **The normalized simplification**: the normalized configuration of the groups, simplified by
`binLoop`, with its fixed part normalized again. -/
def simplifyN (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Cfg :=
  normFix (binLoop Gx.edges.length ri (normCfg Gx.edges.length (cfgOf A Gx ri)).bins.length
    (normCfg Gx.edges.length (cfgOf A Gx ri)))

theorem simplifyN_vars (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) :
    (simplifyN A Gx ri).vars.Sublist ri.gs := by
  change (binLoop _ _ _ _).vars.Sublist ri.gs
  rw [binLoop_vars]
  exact cfgOf_vars A Gx ri

/-- **The normalized simplification is valid, within the charge, and simplified.** -/
theorem simplifyN_spec {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) :
    (simplifyN A Gx ri).OK Gx ri ∧ (simplifyN A Gx ri).F ≤ ri.F ∧
      (simplifyN A Gx ri).Simple ri := by
  obtain ⟨hcf, hF⟩ := (cfgOf_inv hA hTT hOK).ok
  obtain ⟨hcf', hF'⟩ := normCfg_ok hcf
  obtain ⟨h1, h2, h3⟩ := binLoop_spec _ _ hcf' (hF'.trans hF) le_rfl
  obtain ⟨h1', h2'⟩ := normFix_ok h1
  exact ⟨h1', h2'.trans h2, simple_normFix h3⟩

/-- The hypotheses of Lemma 6.11 for the normalized simplification with at least three used
sites. -/
theorem conOK_simplifyN {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) (hOK : ri.OK Gx)
    (hown : ∀ g ∈ ri.gs, g.var = true → g.net.Owned g.U)
    (h3 : 3 ≤ ((simplifyN A Gx ri).us ri).length) : ConOK Gx ri (simplifyN A Gx ri) := by
  obtain ⟨hcf, -, hs⟩ := simplifyN_spec hA hTT hOK
  exact ⟨hOK, hcf, hs, h3, simplifyN_vars A Gx ri, fun g hg ↦
    hown g ((simplifyN_vars A Gx ri).subset hg) (hcf.2.2.2.2.2.2.1 g hg).1⟩

end Ring

end GraphicTSP
