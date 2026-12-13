module

public import GraphicTSP.Mass.SizeUnit

/-!
# Additive size bounds of the unit candidates (split, ring, the unit result)

The other candidates of the menu of a unit, on valid inputs with normalized fixed groups
(multiplicities at most `2`), are at most the measure of the groups plus a polynomial in the rest
of the input (`skelU`):

* **`resMu_split_le`**: the split candidate (`splitCands`), given the certificates of `splitD` and
  `swNet` (the hypotheses of `RPT.swUnitNet_polytime`), through which the size of the split-walk
  network is polynomial;
* **`resMu_ring_le`**: the normalized mixtures of the candidates of the ring algorithm at a
  simple-cycle unit, by the growth clause of the ring algorithm (on the groups with the fixed
  networks dropped, `sz_grpMu_cleanG_le`) and, for a mixture, the length of the closed solution of a
  valid (A) candidate;
* **`resMu_unitResP_le`**: the unit result `unitResP` (every branch, through `pick_mem_or`), given
  such bounds for the plug-in candidates `P` and `S` on the inputs satisfying a predicate `Ok`;
  `resMu_unitResP_le_BT`: the same for the tree of a block-tree algorithm on reduced graphs, in
  the form of the hypothesis `hsz` of `roundCoverK_ok`.

The statements quantify the constants before the inputs, in the form the clamp of the
algorithm (`unitResK`) needs.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM PolyTime RPT

/-! ### The split candidate -/

section Split

variable (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
    (encList encCyc))
  (hN : ComputableInPolyTime
    (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
    encSW encNet)

include hD hN in
/-- The split-walk network of a unit with given incidences, in polynomial time. -/
theorem sz_swNetInc_polytime : ComputableInPolyTime
    (fun y : ((MGraph × Cover × BTree) × ℕ) × List Inc ↦
      ownNet (uRoot (unitAt y.1.1.2.1 y.1.2)) (swNet (unitAt y.1.1.2.1 y.1.2).V
        (splitD (unitAt y.1.1.2.1 y.1.2).pos
          (uEdges (hostOf y.1.1.1 y.1.1.2.1) (unitAt y.1.1.2.1 y.1.2))) y.2 (2 * y.1.2)))
    (encPair (encPair (encPair encMGraph (encPair encCover encBTree)) encUnary)
      (encList encInc)) encNet := by
  exact ownNet' (by fun_prop) (rpt_swNet' hN (by fun_prop)
    (rpt_splitD' hD (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

include hD hN in
/-- The size of the split-walk network of a valid input. -/
theorem sz_poly_swNet : PolyOn SzIn szSk fun x ↦
    (encNet (swUnitNet x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)).length :=
  PolyOn.of_polytime (sz_swNetInc_polytime hD hN)
    (fun x ↦ ((x.1, x.2.1),
      incOf (hostOf x.1.1 x.1.2.1) (pieceC x.1.1 x.1.2.1 x.1.2.2 x.2.1) ++ linkIncs x.2.2))
    ((((PolyOn.const 8).mul PolyOn.self).add (PolyOn.const 11)).add sz_poly_inc |>.of_le
      fun x _ ↦ by
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        unfold szSk skelU
        omega)
    (fun _ _ ↦ le_rfl)

include hD hN in
/-- **The split candidate fits the budget** on valid inputs with normalized fixed groups. -/
theorem resMu_split_le : ∃ c d : ℕ, ∀ (J : JoinQuery → Option (List Bool)) (G : MGraph)
    (C : Cover) (T : BTree) (w : ℕ) (gs : List Group), G.WF → CoverOK G C → T.OK G C →
    w < C.units.length → UIn G C T w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
    ∀ r ∈ splitCands J G C T w gs, resMu r ≤ grpMu gs + c * (skelU G C T w + 2) ^ d := by
  obtain ⟨c, d, hcd⟩ := sz_poly_combB (sz_poly_swNet hD hN) fun _ h ↦ h
  refine ⟨c, d, fun J G C T w gs hG hC hT hw hin hfix r hr ↦ ?_⟩
  unfold splitCands at hr
  split_ifs at hr with hs
  · rw [List.mem_singleton] at hr
    subst hr
    have hsw := (swokB_iff (wf_hostOf hG hC)).1 hs
    have hb := hcd ((G, C, T), w, gs) ⟨hG, hC, hT, hw, hin, hfix⟩
    have h := sz_resMu_comb_le (combOK_base hG hC hT hw hin (su_baseOK hG hC hT hw hin hsw))
      ((thirds_ownNet).2 thirds_swNet) (fun g hg hv ↦ (hin.thirds g hg hv).1) J
    simp only [szSk] at hb
    omega
  · simp at hr

end Split

/-! ### The candidates of the ring algorithm -/

section Ring

/-- The skeleton of the ring input at a unit (the input without the groups) is polynomial. -/
theorem sz_poly_ringSkel {P : UArg → Prop} : PolyOn P szSk fun x ↦
    ringSkel (hostOf x.1.1 x.1.2.1, ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 (x.2.2.map cleanG)) :=
  (sz_poly_host.add (PolyOn.of_polytime RPT.ringIn_polytime
    (fun x ↦ (x.1, x.2.1, ([] : List Group)))
    (PolyOn.of_le_lin (a := 4) (b := 6) fun x _ ↦ by
      simp only [length_encPair, encUnary_apply, List.length_replicate, encList_nil,
        List.length_nil]
      unfold szSk skelU
      omega)
    (fun _ _ ↦ le_rfl))).of_le fun _ _ ↦ le_rfl

/-- **The normalized mixtures of the candidates of the ring algorithm fit the budget** at a
simple-cycle unit, on valid inputs with normalized fixed groups. -/
theorem resMu_ring_le {R : MGraph × RingIn → List Res} (hR : IsRingAlg R) :
    ∃ c d : ℕ, ∀ (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) (gs : List Group), G.WF →
    CoverOK G C → T.OK G C → w < C.units.length → UIn G C T w gs →
    (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) → (unitAt C w).d = 0 →
    ∀ r ∈ (ringCands R G C T w gs).map normRes,
      resMu r ≤ grpMu gs + c * (skelU G C T w + 2) ^ d := by
  obtain ⟨cR, dR, hRg⟩ := hR.2.1
  obtain ⟨c, d, hcd⟩ : PolyOn (fun _ ↦ True) szSk fun x ↦
      cR * (ringSkel (hostOf x.1.1 x.1.2.1, ringIn x.1.1 x.1.2.1 x.1.2.2 x.2.1
        (x.2.2.map cleanG)) + 2) ^ dR + 20 * (hostOf x.1.1 x.1.2.1).edges.length :=
    (PolyOn.comp (sz_poly_ringSkel.add (PolyOn.const 1)) (c := cR) (d := dR)
      fun _ _ ↦ le_rfl).add ((PolyOn.const 20).mul sz_poly_E)
  refine ⟨c, d, fun G C T w gs hG hC hT hw hin hfix hd r hr ↦ ?_⟩
  have hb := hcd ((G, C, T), w, gs) trivial
  simp only [szSk] at hb
  obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
  unfold ringCands at hr'
  split_ifs at hr' with hgB
  · have hth : ∀ g ∈ (ringIn G C T w (gs.map cleanG)).gs, g.var = true →
        g.net.Thirds ∧ g.net.Owned g.U := fun g hg hv ↦ (uin_cleanG hin).thirds g hg hv
    have hgrow : ∀ r ∈ R (hostOf G C, ringIn G C T w (gs.map cleanG)),
        resMu r ≤ grpMu (gs.map cleanG) + cR * (ringSkel (hostOf G C,
          ringIn G C T w (gs.map cleanG)) + 2) ^ dR :=
      (hRg (hostOf G C, ringIn G C T w (gs.map cleanG)) hth).2
    have hcl := sz_grpMu_cleanG_le gs
    unfold mixMenu at hr'
    rcases List.mem_append.1 hr' with h1 | h2
    · have := sz_resMu_normRes_le r'
      have := hgrow r' h1
      omega
    · obtain ⟨r₁, hr₁, hmix⟩ := List.mem_flatMap.1 h2
      obtain ⟨r₂, hr₂, rfl⟩ := List.mem_map.1 hmix
      obtain ⟨hr₁c, -⟩ := List.mem_filter.1 hr₁
      obtain ⟨hr₂c, hA⟩ := List.mem_filter.1 hr₂
      have hval := (uout_ring hR hG hC hT hw hd hin r₂ hr₂c).valid
      have hlen : r₂.closed.length = (hostOf G C).edges.length := by
        have hA' : r₂.ty = .A := by simpa using hA
        obtain ⟨-, -, -, -, h5⟩ := hval
        rw [hA'] at h5
        exact h5.2.1
      have := sz_resMu_normRes_mixA_le r₁ r₂
      have := hgrow r₁ hr₁c
      omega
  · simp at hr'

end Ring

/-! ### The unit result -/

section Unit

theorem sz_pow_le {c d K D n : ℕ} (hc : c ≤ K) (hd : d ≤ D) :
    c * (n + 2) ^ d ≤ K * (n + 2) ^ D :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)

variable {R : MGraph × RingIn → List Res}
  {P : MGraph → Cover → BTree → ℕ → List Group → List Res}
  {S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res}

/-- **The unit result fits the budget**: on valid inputs with normalized fixed groups, given
additive bounds for the plug-in candidates `P` and `S` on the inputs satisfying `Ok` (a predicate
on `(walk, G, C, T)` implying a valid cover and tree), every branch of `unitResP` returns a
result of measure at most `grpMu gs + K (skelU + 2)^D`. -/
theorem resMu_unitResP_le {Ok : Bool → MGraph → Cover → BTree → Prop}
    (hOk : ∀ walk G C T, Ok walk G C T → G.WF ∧ CoverOK G C ∧ T.OK G C)
    (hR : IsRingAlg R)
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    (hP : ∃ cP dP : ℕ, ∀ walk G C T, Ok walk G C T → ∀ w < C.units.length, ∀ gs,
      UIn G C T w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      ∀ r ∈ P G C T w gs, resMu r ≤ grpMu gs + cP * (skelU G C T w + 2) ^ dP)
    (hS : ∃ cS dS : ℕ, ∀ walk G C T, Ok walk G C T → ∀ w < C.units.length, ∀ gs,
      UIn G C T w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      ∀ r ∈ S walk G C T w gs, resMu r ≤ grpMu gs + cS * (skelU G C T w + 2) ^ dS) :
    ∃ K D : ℕ, ∀ (J : JoinQuery → Option (List Bool)) walk G C T, Ok walk G C T →
      ∀ w < C.units.length, ∀ gs, UIn G C T w gs →
      (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      resMu (unitResP J R P S walk G C T w gs) ≤ grpMu gs + K * (skelU G C T w + 2) ^ D := by
  obtain ⟨cT, dT, hT⟩ := resMu_tcN_le
  obtain ⟨cSp, dSp, hSp⟩ := resMu_split_le hD hN
  obtain ⟨cR, dR, hRg⟩ := resMu_ring_le hR
  obtain ⟨cP, dP, hP⟩ := hP
  obtain ⟨cS, dS, hS⟩ := hS
  refine ⟨cT + cSp + cR + cP + cS, max (max (max dT dSp) (max dR dP)) dS,
    fun J walk G C T hok w hw gs hin hfix ↦ ?_⟩
  obtain ⟨hG, hC, hTr⟩ := hOk walk G C T hok
  have hT' := hT J G C T w gs hG hC hTr hw hin hfix
  have eT := sz_pow_le (n := skelU G C T w) (c := cT) (K := cT + cSp + cR + cP + cS) (by omega)
    (d := dT) (D := max (max (max dT dSp) (max dR dP)) dS) (by omega)
  have eSp := sz_pow_le (n := skelU G C T w) (c := cSp) (K := cT + cSp + cR + cP + cS) (by omega)
    (d := dSp) (D := max (max (max dT dSp) (max dR dP)) dS) (by omega)
  have eR := sz_pow_le (n := skelU G C T w) (c := cR) (K := cT + cSp + cR + cP + cS) (by omega)
    (d := dR) (D := max (max (max dT dSp) (max dR dP)) dS) (by omega)
  have eP := sz_pow_le (n := skelU G C T w) (c := cP) (K := cT + cSp + cR + cP + cS) (by omega)
    (d := dP) (D := max (max (max dT dSp) (max dR dP)) dS) (by omega)
  have eS := sz_pow_le (n := skelU G C T w) (c := cS) (K := cT + cSp + cR + cP + cS) (by omega)
    (d := dS) (D := max (max (max dT dSp) (max dR dP)) dS) (by omega)
  unfold unitResP
  split_ifs with h1 h2 h3
  · have hd : (unitAt C w).d = 0 := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      exact h1.2
    rcases pick_mem_or (reqTopB (unitAt C w) (gs.map Group.charge).sum)
      ((ringCands R G C T w gs).map normRes) (normRes (tcRes J G C T w gs)) with h | h
    · have := hRg G C T w gs hG hC hTr hw hin hfix hd _ h
      omega
    · rw [h]
      omega
  · rcases pick_mem_or (reqTopB (unitAt C w) (gs.map Group.charge).sum)
      (P G C T w gs ++ splitCands J G C T w gs) (normRes (tcRes J G C T w gs)) with h | h
    · rcases List.mem_append.1 h with h | h
      · have := hP walk G C T hok w hw gs hin hfix _ h
        omega
      · have := hSp J G C T w gs hG hC hTr hw hin hfix _ h
        omega
    · rw [h]
      omega
  · rcases pick_mem_or (reqSmBP walk T C w) (S walk G C T w gs)
      (normRes (tcRes J G C T w gs)) with h | h
    · have := hS walk G C T hok w hw gs hin hfix _ h
      omega
    · rw [h]
      omega
  · omega

/-- **`resMu_unitResP_le` in the form of the clamped rounding** (`roundCoverK_ok`'s `hsz`): the
tree of a block-tree algorithm on reduced graphs, `P` bounded on valid covers, `S` on the covers
of the case. -/
theorem resMu_unitResP_le_BT {BT : MGraph × Cover → BTree} (hBT : IsBlockTreeAlg BT)
    (hR : IsRingAlg R)
    (hD : ComputableInPolyTime (fun x : List ℕ × List ℕ ↦ splitD x.1 x.2) encCyc
      (encList encCyc))
    (hN : ComputableInPolyTime
      (fun x : (List ℕ × List (List ℕ × List ℕ)) × (List Inc × ℕ) ↦ swNet x.1.1 x.1.2 x.2.1 x.2.2)
      encSW encNet)
    (hP : ∃ cP dP : ℕ, ∀ (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' → ReducedProps K' G →
      CoverOK G C → ∀ w < C.units.length, ∀ gs, UIn G C (BT (G, C)) w gs →
      (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) → ∀ r ∈ P G C (BT (G, C)) w gs,
        resMu r ≤ grpMu gs + cP * (skelU G C (BT (G, C)) w + 2) ^ dP)
    (hS : ∃ cS dS : ℕ, ∀ (walk : Bool) (K' : ℕ) (G : MGraph) (C : Cover), 30 ≤ K' →
      ReducedProps K' G → CaseOK walk G C → ∀ w < C.units.length, ∀ gs,
      UIn G C (BT (G, C)) w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      ∀ r ∈ S walk G C (BT (G, C)) w gs,
        resMu r ≤ grpMu gs + cS * (skelU G C (BT (G, C)) w + 2) ^ dS) :
    ∃ K D : ℕ, ∀ (J : JoinQuery → Option (List Bool)) (walk : Bool) (K' : ℕ) (G : MGraph)
      (C : Cover), 30 ≤ K' → ReducedProps K' G → CaseOK walk G C → ∀ w < C.units.length,
      ∀ gs, UIn G C (BT (G, C)) w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
      resMu (unitResP J R P S walk G C (BT (G, C)) w gs) ≤
        grpMu gs + K * (skelU G C (BT (G, C)) w + 2) ^ D := by
  obtain ⟨cP, dP, hP⟩ := hP
  obtain ⟨cS, dS, hS⟩ := hS
  obtain ⟨K, D, h⟩ := resMu_unitResP_le (R := R) (P := P) (S := S)
    (Ok := fun walk G C T ↦ ∃ K', 30 ≤ K' ∧ ReducedProps K' G ∧ CaseOK walk G C ∧ T = BT (G, C))
    (fun walk G C T ⟨K', hK, hRd, hcase, hT⟩ ↦ by
      subst hT
      exact ⟨hRd.simpleConn.1.1, hcase.coverOK, hBT.2 K' G C hK hRd hcase.coverOK⟩)
    hR hD hN
    ⟨cP, dP, fun walk G C T ⟨K', hK, hRd, hcase, hT⟩ ↦ by
      subst hT
      exact hP K' G C hK hRd hcase.coverOK⟩
    ⟨cS, dS, fun walk G C T ⟨K', hK, hRd, hcase, hT⟩ ↦ by
      subst hT
      exact hS walk K' G C hK hRd hcase⟩
  exact ⟨K, D, fun J walk K' G C hK hRd hcase ↦ h J walk G C (BT (G, C)) ⟨K', hK, hRd, hcase, rfl⟩⟩

end Unit

end GraphicTSP.Mass
