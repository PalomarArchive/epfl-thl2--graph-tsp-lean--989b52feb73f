module

public import GraphicTSP.Mass.Lemma71
public import GraphicTSP.Mass.ClosedPolyTime

/-!
# Split walks with polynomial-time closed results, and the canonical pendant pair

* `reqTop_closedResN_split`, `reqSmall_closedResN_split`: the split-walk requirements for the
  normalized closed result `closedResN` (`Mass/ClosedPolyTime.lean`), which is computed in
  polynomial time.
* `pendPair p e`: the doubled edge and the long cycle read off the cycle decomposition of the
  walk (`decomp`); `split_or_pendant'`: the case analysis of `split_or_pendant`, with this pair in
  the pendant case.
* `lemma71_d12N`: `lemma71_d12` for candidate lists built from `closedResN`, with the pendant
  case needed only for the canonical pair.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

variable {Gx : MGraph}

section ClosedN

/-- **Split walk** (Lemma 8.5(b)), for the normalized closed result. -/
theorem reqTop_closedResN_split {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {U : UnitW} (he : U.exc = false) (hd : U.d ≤ 2) {M : Net} {W : List ℕ} (hM : M.WF)
    (hS : M.Sound Gx W) (hb : M.H.IsBridgeless) (hc : ∀ c ∈ M.cExt, 0 ≤ c) {F : ℚ}
    (hv : M.value ≤ 4 / 3 * (U.k : ℚ) + F - 7 / 3) : ReqTop U F (closedResN J Gx M) :=
  reqTop_split he hd rfl hv (closed_closedResN_le hJ hM hS hb hc)

/-- **Small pieces with a repeated visit at the center**, for the normalized closed result. -/
theorem reqSmall_closedResN_split {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {M : Net} {W : List ℕ} (hM : M.WF) (hS : M.Sound Gx W) (hb : M.H.IsBridgeless)
    (hc : ∀ c ∈ M.cExt, 0 ≤ c) {k : ℕ} {F B : ℚ} (hv : M.value ≤ 4 / 3 * (k : ℚ) + F - 7 / 3)
    (hB : 4 / 3 * (k : ℚ) + F ≤ B) (walk mk : Bool) :
    ReqSmall walk B mk (closedResN J Gx M) := by
  refine reqSmall_of_A rfl ?_
  have := beta_closedResN_le hJ hM hS hb hc
  split_ifs <;> linarith

end ClosedN

section Canonical

/-- **The canonical pendant pair** `(c, C)` of a walk: when the cycle decomposition has two
constituents, the one of length two and the other one. -/
def pendPair (p e : List ℕ) : (List ℕ × List ℕ) × (List ℕ × List ℕ) :=
  match decomp p.length p e with
  | [a, b] => if a.1.length = 2 then (a, b) else (b, a)
  | _ => (([], []), ([], []))

/-- The case analysis of `split_or_pendant`, with the canonical pair in the pendant case. -/
theorem split_or_pendant' {p e : List ℕ} (h : WalkOK Gx p e) (hk : 7 ≤ p.length)
    (hd : p.dedup.length < p.length) :
    (SWOK Gx p.dedup (splitD p e) ∧
      ((splitD p e).map swVal).sum ≤ 4 / 3 * (p.length : ℚ) - 7 / 3) ∨
    PendantOK Gx p (pendPair p e).1 (pendPair p e).2 := by
  obtain ⟨hf, hnd⟩ := decomp_facts p.length p e h
  have hnd := hnd le_rfl
  have hsw := swok_decomp h p.length
  set D := decomp p.length p e with hD
  have hpn : ¬ p.Nodup := fun hn ↦ by
    have := List.Nodup.dedup hn
    rw [this] at hd
    omega
  have h2 := two_le_length_decomp (n := p.length) (e := e) (by omega) hpn
  rw [← hD] at h2
  have hsum : (D.map fun c ↦ c.1.length).sum = p.length := hf.sum
  by_cases h7 : 7 ≤ (D.map swMin).sum
  · left
    have hs : splitD p e = D := by simp only [splitD, ← hD, h7, ↓reduceIte]
    rw [hs]
    refine ⟨hsw, ?_⟩
    rw [sum_swVal, hsum]
    have : (7 : ℚ) ≤ (D.map swMin).sum := by exact_mod_cast h7
    linarith
  · have hc := lengths_cases (D.map fun c ↦ c.1.length)
      (fun x hx ↦ by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact (hf.walk c hc).two)
      (by rw [hsum]; exact hk) (by rw [List.length_map]; exact h2)
      (by rw [List.map_map]; exact lt_of_not_ge h7)
    obtain ⟨x, y, hxy, hxy2⟩ := hc
    obtain ⟨c₁, c₂, hD2⟩ : ∃ c₁ c₂, D = [c₁, c₂] := by
      rcases hD' : D with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨c₃, rest⟩⟩⟩ <;> rw [hD'] at hxy <;> simp at hxy
      exact ⟨c₁, c₂, rfl⟩
    rw [hD2] at hxy
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hxy
    obtain ⟨hx, hy⟩ := hxy
    have hm1 : c₁ ∈ D := by rw [hD2]; simp
    have hm2 : c₂ ∈ D := by rw [hD2]; simp
    have hs2 : c₁.1.length + c₂.1.length = p.length := by
      rw [← hsum, hD2]; simp
    obtain ⟨c, C, hcD, hCD, hc2, hCl, hpermD⟩ : ∃ c C, c ∈ D ∧ C ∈ D ∧ c.1.length = 2 ∧
        C.1.length + 2 = p.length ∧ (D = [c, C] ∨ D = [C, c]) := by
      rcases hxy2 with h' | h'
      · exact ⟨c₁, c₂, hm1, hm2, hx ▸ h', by omega, Or.inl hD2⟩
      · exact ⟨c₂, c₁, hm2, hm1, hy ▸ h', by omega, Or.inr hD2⟩
    have hpp : pendPair p e = (c, C) := by
      unfold pendPair
      rw [← hD]
      rcases hpermD with hP | hP <;> rw [hP]
      · simp [hc2]
      · simp [show C.1.length ≠ 2 by omega]
    have hCn := hnd C hCD
    have hCle := length_le_dedup hCn (hf.sub C hCD)
    have hcover : ∀ v ∈ p, v ∈ c.1 ++ C.1 := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      have hs := hf.steps i hi
      rw [List.getD_eq_getElem _ _ hi] at hs
      obtain ⟨c', hc', i', hi', he⟩ := mem_flatMap_swSteps hs
      simp only [Prod.mk.injEq] at he
      rw [he.1]
      have hmem := Circle.pos_mem hi'
      have hc'' : c' = c ∨ c' = C := by
        rcases hpermD with hP | hP <;> rw [hP] at hc' <;> simp at hc' <;> tauto
      rcases hc'' with rfl | rfl
      · exact List.mem_append_left _ hmem
      · exact List.mem_append_right _ hmem
    by_cases hd2 : C.1.length = p.dedup.length
    · left
      have hcovC : ∀ v ∈ p.dedup, v ∈ C.1 := by
        intro v hv
        by_contra hvC
        have h1 : (v :: C.1).Nodup := List.nodup_cons.2 ⟨hvC, hCn⟩
        have := length_le_dedup h1 fun w hw ↦ by
          rcases List.mem_cons.1 hw with rfl | hw
          · exact List.mem_dedup.1 hv
          · exact hf.sub C hCD w hw
        simp at this
        omega
      have hs : splitD p e = [C] := by
        have hC3 : 3 ≤ C.1.length := by omega
        simp only [splitD, ← hD, h7, ↓reduceIte]
        rcases hpermD with hP | hP <;> rw [hP] <;> simp [List.filter, hc2, hC3]
      rw [hs]
      refine ⟨swok_single (hf.walk C hCD) (List.nodup_dedup _)
        (fun v hv ↦ List.mem_dedup.2 (hf.sub C hCD v hv)) hcovC, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, swVal]
      simp only [show 4 ≤ C.1.length by omega, ↓reduceIte]
      have : (C.1.length : ℚ) + 2 = p.length := by exact_mod_cast hCl
      linarith
    · right
      rw [hpp]
      have hlt : C.1.length < p.dedup.length := lt_of_le_of_ne hCle hd2
      obtain ⟨z, hz, hzC⟩ : ∃ z ∈ p.dedup, z ∉ C.1 := by
        by_contra hc
        have hc' : ∀ z ∈ p.dedup, z ∈ C.1 := fun z hz ↦ by
          by_contra h'
          exact hc ⟨z, hz, h'⟩
        have := (List.nodup_dedup p).length_le_of_subset hc'
        omega
      have hzp := List.mem_dedup.1 hz
      have hzc : z ∈ c.1 := by
        rcases List.mem_append.1 (hcover z hzp) with h' | h'
        · exact h'
        · exact absurd h' hzC
      refine ⟨hf.walk c hcD, hc2, hf.walk C hCD, hCn, hCl, fun v hv ↦ ?_, hcover,
        ⟨z, hzc, hzC, hzp⟩, by omega⟩
      rcases List.mem_append.1 hv with hv | hv
      · exact hf.sub c hcD v hv
      · exact hf.sub C hCD v hv

end Canonical

section Lemma71N

/-- **Lemmas 8.5 and 8.9 for `d ∈ {1, 2}`** (top units), for candidate lists built from the
normalized closed result `closedResN`: among the candidates there is one meeting the requirement,
given the closed result of the split walk combined with the groups (when the walk is not the
doubled pendant edge) and, for the canonical doubled pendant edge (`pendPair`), a valid candidate
meeting the requirement. -/
theorem lemma71_d12N {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) {U : UnitW}
    (he : U.exc = false) (hd1 : 1 ≤ U.d) (hd2 : U.d ≤ 2) (hn : 5 < U.nv) {es : List ℕ}
    (hW : WalkOK Gx U.pos es) {W : List ℕ} {F : ℚ} {cands : List Res} (inc : List Inc) (t : ℕ)
    (hsplit : SWOK Gx U.V (splitD U.pos es) → ∃ M : Net, closedResN J Gx M ∈ cands ∧ M.WF ∧
      M.Sound Gx W ∧ IncOK Gx W M.inc ∧ M.H.IsBridgeless ∧ (∀ c ∈ M.cExt, 0 ≤ c) ∧
      M.value ≤ (swNet U.V (splitD U.pos es) inc t).value + F)
    (hpend : PendantOK Gx U.pos (pendPair U.pos es).1 (pendPair U.pos es).2 →
      ∃ r ∈ cands, r.Valid Gx W ∧ ReqTop U F r) :
    ∃ r ∈ cands, r.Valid Gx W ∧ ReqTop U F r := by
  have hk : 7 ≤ U.k := by
    unfold UnitW.d at hd1
    omega
  have hd' : U.pos.dedup.length < U.pos.length := by
    unfold UnitW.d UnitW.nv UnitW.V UnitW.k at hd1
    omega
  rcases split_or_pendant' hW hk hd' with ⟨hs, hv⟩ | hp
  · obtain ⟨M, hmem, hM, hS, hinc, hb, hc, hMv⟩ := hsplit hs
    have hv' : (swNet U.V (splitD U.pos es) inc t).value ≤ 4 / 3 * (U.k : ℚ) - 7 / 3 := by
      rw [value_swNet fun c hc ↦ (hs.cyc c hc).k_pos]
      exact hv
    exact ⟨_, hmem, valid_closedResN hJ hM hS hinc hc hb,
      reqTop_closedResN_split hJ he hd2 hM hS hb hc (by linarith)⟩
  · exact hpend hp

end Lemma71N

end GraphicTSP.Mass
