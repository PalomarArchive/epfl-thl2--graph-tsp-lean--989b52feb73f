module

public import GraphicTSP.Ring.Growth
public import GraphicTSP.Ring.AlgPolySimp5
public import GraphicTSP.Ring.PortTest
public import GraphicTSP.Found.Join.MinJoin

/-!
# The ring algorithm and the port test (§6)

`GraphicTSP.Ring.spec : RingSpec`: the ring algorithm `Ring.ringAlg joinA farAlg` (normalized
simplification of the groups, the candidates of Lemmas 6.11 and 6.12 with the far-row (S) network,
minimum `T`-joins by `minJoin Matching.edmondsAlg`) is a polynomial-time ring algorithm
(`IsRingAlg`, Theorem 6.17), and `portTest` proves the port test (Lemma 6.16).

* polynomial time: `simplifyN_polytime` (Ring/AlgPolySimp*.lean) and `ringCandsCf_polytime`
  (Ring/AlgPolyCands*.lean) with `farAlg_polytime` (Ring/FarNetPolyTime.lean);
* growth: `GR.gen_size`, `GR.two_size` (Ring/Growth.lean) and `farAlg_size`, on the shape
  `shape_simplifyN` of the normalized configuration;
* correctness: `ringAlg_correct` (Ring/Alg.lean) with `farOK` (Ring/FarNet.lean).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Mass

namespace Ring

/-- The minimum `T`-join algorithm of the ring algorithm. -/
abbrev joinA : JoinQuery → Option (List Bool) := minJoin Matching.edmondsAlg

theorem ringAlg_polytime {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A) :
    ComputableInPolyTime (ringAlg A farAlg) (encPair encMGraph encRingIn) (encList encRes) :=
  (ringCandsCf_polytime hA.1 farAlg_polytime).comp
    (g := fun x : MGraph × RingIn ↦ (x, simplifyN A x.1 x.2)) (id'.prod (simplifyN_polytime hA.1))

theorem le_pow_skel {c d c' d' S : ℕ} (hc : c ≤ c') (hd : d ≤ d') :
    c * (S + 2) ^ d ≤ c' * (S + 2) ^ d' :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)

/-- **Growth of the ring algorithm** (Theorem 6.17). -/
theorem ringAlg_growth {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A) :
    ∃ c d : ℕ, ∀ x : MGraph × RingIn,
      (∀ g ∈ x.2.gs, g.var = true → g.net.Thirds ∧ g.net.Owned g.U) →
      (ringAlg A farAlg x).length ≤ c * (ringSkel x + 2) ^ d ∧
      ∀ r ∈ ringAlg A farAlg x, (encList encRes [r]).length + 16 * r.net.attW ≤
        (encList encGroup x.2.gs).length + 16 * (x.2.gs.map fun g ↦ g.net.attW).sum +
          c * (ringSkel x + 2) ^ d := by
  obtain ⟨c1, d1, h1⟩ := GR.gen_size
  obtain ⟨c2, d2, h2⟩ := GR.two_size hA.1
  obtain ⟨c3, d3, h3⟩ := farAlg_size
  refine ⟨c1 + c2 + c3 + 3, d1 + d2 + d3, fun ⟨Gx, ri⟩ hx ↦ ?_⟩
  dsimp only at hx ⊢
  have hT : ∀ g ∈ ri.gs, g.var = true → g.net.Thirds := fun g hg hv ↦ (hx g hg hv).1
  have hs := shape_simplifyN A Gx ri
  have hP : 1 ≤ (ringSkel (Gx, ri) + 2) ^ (d1 + d2 + d3) := Nat.one_le_pow _ _ (by omega)
  have k1 := le_pow_skel (S := ringSkel (Gx, ri)) (c := c1) (c' := c1 + c2 + c3 + 3)
    (d := d1) (d' := d1 + d2 + d3) (by omega) (by omega)
  have k2 := le_pow_skel (S := ringSkel (Gx, ri)) (c := c2) (c' := c1 + c2 + c3 + 3)
    (d := d2) (d' := d1 + d2 + d3) (by omega) (by omega)
  have k3 := le_pow_skel (S := ringSkel (Gx, ri)) (c := c3) (c' := c1 + c2 + c3 + 3)
    (d := d3) (d' := d1 + d2 + d3) (by omega) (by omega)
  have k0 : 3 ≤ (c1 + c2 + c3 + 3) * (ringSkel (Gx, ri) + 2) ^ (d1 + d2 + d3) :=
    le_trans (by omega) (Nat.mul_le_mul_left _ hP)
  change (ringCandsCf A farAlg Gx ri (simplifyN A Gx ri)).length ≤ _ ∧
    ∀ r ∈ ringCandsCf A farAlg Gx ri (simplifyN A Gx ri), _
  unfold ringCandsCf
  by_cases hu : 3 ≤ ((simplifyN A Gx ri).us ri).length
  · simp only [hu, ↓reduceIte]
    by_cases hc : genChk Gx ri = true
    · simp only [hc, ↓reduceIte]
      refine ⟨by simp only [List.length_cons, List.length_nil]; omega, fun r hr ↦ ?_⟩
      have := h1 A Gx ri (simplifyN A Gx ri) hc hT r hr
      omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]
      exact ⟨by simp, fun r hr ↦ by simp at hr⟩
  · simp only [hu, ↓reduceIte]
    by_cases hb : (simplifyN A Gx ri).bins.length ≤ 1
    · simp only [hb, ↓reduceIte]
      have hl := length_farAlg_le Gx ri (simplifyN A Gx ri)
      refine ⟨?_, fun r hr ↦ ?_⟩
      · by_cases hf : farB ri (simplifyN A Gx ri) = true
        · simp only [hf, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
          omega
        · simp only [hf, ↓reduceIte, Bool.false_eq_true, List.length_append, List.length_cons,
            List.length_nil]
          omega
      · rcases List.mem_append.1 hr with hr | hr
        · have := h2 Gx ri (simplifyN A Gx ri) hs hb r hr
          omega
        · by_cases hf : farB ri (simplifyN A Gx ri) = true
          · simp only [hf, ↓reduceIte] at hr
            have := h3 Gx ri (simplifyN A Gx ri) hs hb r hr
            omega
          · simp only [hf, ↓reduceIte, Bool.false_eq_true] at hr
            simp at hr
    · simp only [hb, ↓reduceIte]
      exact ⟨by simp, fun r hr ↦ by simp at hr⟩

/-- **The ring algorithm** is a polynomial-time ring algorithm. -/
theorem isRingAlg_ringAlg {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A) :
    IsRingAlg (ringAlg A farAlg) := by
  refine ⟨ringAlg_polytime hA, ringAlg_growth hA, fun Gx ri hG hOK hown ha8 ha9 ↦ ?_⟩
  obtain ⟨hc, hout⟩ := ringAlg_correct hA farOK hG hOK hown ha8 ha9
  exact ⟨fun r hr ↦ ⟨(hc r hr).1, (hc r hr).2.1, (hc r hr).2.2.1⟩, hout,
    fun hT r hr ↦ (hc r hr).2.2.2.1 hT, fun r hr ↦ (hc r hr).2.2.2.2⟩

end Ring

/-- **The contracts of `Ring`** (§6): a polynomial-time ring algorithm exists (Theorem 6.17), and
the port test holds (Lemma 6.16). -/
theorem Ring.spec : RingSpec :=
  ⟨⟨_, Ring.isRingAlg_ringAlg isMinJoinAlg_minJoin_edmondsAlg⟩, portTest⟩

end GraphicTSP
