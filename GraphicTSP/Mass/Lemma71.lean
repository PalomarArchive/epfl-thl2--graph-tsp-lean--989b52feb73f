module

public import GraphicTSP.Mass.SplitDecomp
public import GraphicTSP.Mass.Repeated
public import GraphicTSP.Mass.ClosedValue

/-!
# One or two repeated visits: split walks and the doubled pendant edge (Lemmas 8.5 and 8.7)

A nonexceptional unit `U` of the rest of the tree (`n_v ≥ 6`) with `d ∈ {1, 2}` repeated visits
walks along host edges `es` (`WalkOK Gx U.pos es`). By the case analysis of `SplitDecomp`:

* **split walk** (`splitNet_bound`): unless the walk is the doubled pendant edge, the split-walk
  network on the constituents `splitD U.pos es` (all of them when `Σ min(4, j) ≥ 7`, else the
  Hamiltonian constituent beside a doubled edge, the `(2, n)` circle) has value at most
  `4k/3 − 7/3`; combined with the groups (value `+ F`) and closed by a minimum even set
  (`closedRes`, closed size at most the value), it meets `ReqTop` (`reqTop_closedRes_split`);
* **doubled pendant edge** (`swok_pendant`, `value_pendant`, `reqTop_pendant_mix`): the split walk
  over the `j`-cycle and the doubled edge has value `4k/3 − 2`; mixed with a closed solution of
  size at most `k + F` (the walk once with the groups' closed realizations) it meets `ReqTop`.

`lemma71_d12` collects the cases for a candidate list, with the closed solution of the pendant
case as a hypothesis (it is available when every group at the unit is fixed; with variable groups
the other pendant candidates of §8.3 are used, see `Mass/Pendant.lean` and `Mass/PendCDefs.lean`).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

variable {Gx : MGraph}

section Lemma71

/-- A unit with a repeated visit and a walk of length at least seven: the split walk has value at
most `4k/3 − 7/3` unless the walk is the doubled pendant edge. -/
theorem splitNet_bound {U : UnitW} {es : List ℕ} (hW : WalkOK Gx U.pos es) (hk : 7 ≤ U.k)
    (hd : 1 ≤ U.d) (hnp : ¬ ∃ c C, PendantOK Gx U.pos c C) (inc : List Inc) (t : ℕ) :
    SWOK Gx U.V (splitD U.pos es) ∧
      (swNet U.V (splitD U.pos es) inc t).value ≤ 4 / 3 * (U.k : ℚ) - 7 / 3 := by
  have hd' : U.pos.dedup.length < U.pos.length := by
    unfold UnitW.d UnitW.nv UnitW.V UnitW.k at hd
    omega
  rcases split_or_pendant hW hk hd' with ⟨hs, hv⟩ | hp
  · refine ⟨hs, ?_⟩
    rw [value_swNet fun c hc ↦ (hs.cyc c hc).k_pos]
    exact hv
  · exact absurd hp hnp

/-- **Split walk** (Lemma 8.5(b)): the closed result of a network of value at most
`4k/3 + F − 7/3` (the split walk combined with the groups) meets the requirement. -/
theorem reqTop_closedRes_split {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {U : UnitW} (he : U.exc = false) (hd : U.d ≤ 2) {M : Net} {W : List ℕ} (hM : M.WF)
    (hS : M.Sound Gx W) (hb : M.H.IsBridgeless) (hc : ∀ c ∈ M.cExt, 0 ≤ c) {F : ℚ}
    (hv : M.value ≤ 4 / 3 * (U.k : ℚ) + F - 7 / 3) : ReqTop U F (closedRes J Gx M) :=
  reqTop_split he hd rfl hv (closed_closedRes_le hJ hM hS hb hc)

/-- When `Σ min(4, j) ≥ 7` over the constituents (any walk length), the split walk has value at
most `4k/3 − 7/3`. -/
theorem split_of_min {p e : List ℕ} (h : WalkOK Gx p e)
    (h7 : 7 ≤ ((decomp p.length p e).map swMin).sum) (inc : List Inc) (t : ℕ) :
    SWOK Gx p.dedup (splitD p e) ∧
      (swNet p.dedup (splitD p e) inc t).value ≤ 4 / 3 * (p.length : ℚ) - 7 / 3 := by
  have hs : splitD p e = decomp p.length p e := by simp only [splitD, h7, ↓reduceIte]
  have hsw := swok_decomp h p.length
  rw [hs]
  refine ⟨hsw, ?_⟩
  rw [value_swNet fun c hc ↦ (hsw.cyc c hc).k_pos, sum_swVal, (decomp_facts p.length p e h).1.sum]
  have : (7 : ℚ) ≤ ((decomp p.length p e).map swMin).sum := by exact_mod_cast h7
  linarith

/-- **Small pieces with a repeated visit at the center** (Lemma 8.5(b), for Lemma 8.17): the
closed result of a network of value at most `4k/3 + F − 7/3` meets `ReqSmall` at any budget
`B ≥ 4k/3 + F`, marked or not. -/
theorem reqSmall_closedRes_split {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J)
    {M : Net} {W : List ℕ} (hM : M.WF) (hS : M.Sound Gx W) (hb : M.H.IsBridgeless)
    (hc : ∀ c ∈ M.cExt, 0 ≤ c) {k : ℕ} {F B : ℚ} (hv : M.value ≤ 4 / 3 * (k : ℚ) + F - 7 / 3)
    (hB : 4 / 3 * (k : ℚ) + F ≤ B) (walk mk : Bool) : ReqSmall walk B mk (closedRes J Gx M) := by
  refine reqSmall_of_A rfl ?_
  have := beta_closedRes_le hJ hM hS hb hc
  split_ifs <;> linarith

/-! ### The doubled pendant edge -/

/-- The constituents of the pendant network: the long cycle and the doubled edge. -/
def pendantD (c C : List ℕ × List ℕ) : List (List ℕ × List ℕ) := [C, c]

theorem swok_pendant {p : List ℕ} {c C : List ℕ × List ℕ} (h : PendantOK Gx p c C) :
    SWOK Gx p.dedup (pendantD c C) := by
  have hS : ∀ c' ∈ pendantD c C, ∀ i < c'.1.length,
      (c'.1.getD i 0, c'.1.getD ((i + 1) % c'.1.length) 0) ∈ (pendantD c C).flatMap swSteps :=
    fun c' hc' i hi ↦ List.mem_flatMap.2 ⟨c', hc', mem_swSteps_getD hi⟩
  have hlC := linked_walk (hS C (by simp [pendantD]))
  have hlc := linked_walk (hS c (by simp [pendantD]))
  -- a vertex of the doubled edge lies on the long cycle
  obtain ⟨x, hxc, hxC⟩ : ∃ x ∈ c.1, x ∈ C.1 := by
    by_contra hno
    have h01 := (h.walk2.step 0 (by rw [h.two]; omega)).2.2
    rw [h.two] at h01
    have hc0 : c.1.getD 0 0 ∈ c.1 := Circle.pos_mem (by rw [h.two]; omega)
    have hc1 : c.1.getD 1 0 ∈ c.1 := Circle.pos_mem (by rw [h.two]; omega)
    have hn0 : c.1.getD 0 0 ∉ C.1 := fun hm ↦ hno ⟨_, hc0, hm⟩
    have hn1 : c.1.getD 1 0 ∉ C.1 := fun hm ↦ hno ⟨_, hc1, hm⟩
    have hnd : (c.1.getD 0 0 :: c.1.getD 1 0 :: C.1).Nodup := by
      refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hn1, h.nodupC⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨h01, hn0⟩
    have := length_le_dedup hnd fun v hv ↦ by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact h.sub _ (List.mem_append_left _ hc0)
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact h.sub _ (List.mem_append_left _ hc1)
        · exact h.sub _ (List.mem_append_right _ hv)
    have := h.d1
    have := h.lenC
    simp only [List.length_cons] at *
    omega
  refine ⟨List.nodup_dedup _, fun c' hc' ↦ ?_, fun c' hc' v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · simp only [pendantD, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact h.walkC.cycOK
    · exact h.walk2.cycOK
  · simp only [pendantD, List.mem_cons, List.not_mem_nil, or_false] at hc'
    refine List.mem_dedup.2 (h.sub v ?_)
    rcases hc' with rfl | rfl
    · exact List.mem_append_right _ hv
    · exact List.mem_append_left _ hv
  · have hx : ∀ w ∈ c.1 ++ C.1, Relation.EqvGen
        (fun a b ↦ (a, b) ∈ (pendantD c C).flatMap swSteps) w x := by
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact hlc w hw x hxc
      · exact hlC w hw x hxC
    exact (hx u (h.cover u (List.mem_dedup.1 hu))).trans _ _ _
      (hx v (h.cover v (List.mem_dedup.1 hv))).symm

theorem value_pendant {p : List ℕ} {c C : List ℕ × List ℕ} (h : PendantOK Gx p c C)
    (hk : 6 ≤ p.length) (vs : List ℕ) (inc : List Inc) (t : ℕ) :
    (swNet vs (pendantD c C) inc t).value = 4 / 3 * (p.length : ℚ) - 2 := by
  rw [value_swNet fun c' hc' ↦ by
    simp only [pendantD, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl
    · exact h.walkC.pos
    · exact h.walk2.pos]
  have hl : (C.1.length : ℚ) + 2 = p.length := by exact_mod_cast h.lenC
  simp only [pendantD, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, swVal,
    h.two, show 4 ≤ C.1.length by have := h.lenC; omega, show ¬ 4 ≤ 2 by omega, ↓reduceIte]
  push_cast
  linarith

/-- **Doubled pendant edge** (the arithmetic of Lemma 8.7(ii)): an (A) network of value at most
`4k/3 − 2 + F` mixed with a closed solution of size at most `k + F` meets the requirement when
`k ≥ 7`. -/
theorem reqTop_pendant_mix {U : UnitW} (he : U.exc = false) (hd : U.d = 1) (hk : 7 ≤ U.k)
    {F : ℚ} {r₁ r₂ : Res} (hty₁ : r₁.ty = .A) (hv : r₁.net.value ≤ 4 / 3 * (U.k : ℚ) - 2 + F)
    (hc : (r₂.closed.sum : ℚ) ≤ U.k + F) : ReqTop U F (mixA r₁ r₂) := by
  refine (reqTop_nonexc he).2 ?_
  have hty : (mixA r₁ r₂).ty = .A := hty₁
  rw [eff_of_A hty, beta_mixA hty₁, hd, Nat.cast_one]
  have hk' : (7 : ℚ) ≤ U.k := by exact_mod_cast hk
  exact max_le (by linarith) (by linarith)

/-- **Lemmas 8.5 and 8.9 for `d ∈ {1, 2}`** (top units): among the candidates there is one
meeting the requirement, given the closed result of the split walk combined with the groups (when
the walk is not the doubled pendant edge) and, for the doubled pendant edge, a valid candidate
meeting the requirement (e.g. by `reqTop_pendant_mix`). -/
theorem lemma71_d12 {J : JoinQuery → Option (List Bool)} (hJ : IsMinJoinAlg J) {U : UnitW}
    (he : U.exc = false) (hd1 : 1 ≤ U.d) (hd2 : U.d ≤ 2) (hn : 5 < U.nv) {es : List ℕ}
    (hW : WalkOK Gx U.pos es) {W : List ℕ} {F : ℚ} {cands : List Res} (inc : List Inc) (t : ℕ)
    (hsplit : SWOK Gx U.V (splitD U.pos es) → ∃ M : Net, closedRes J Gx M ∈ cands ∧ M.WF ∧
      M.Sound Gx W ∧ IncOK Gx W M.inc ∧ M.H.IsBridgeless ∧ (∀ c ∈ M.cExt, 0 ≤ c) ∧
      M.value ≤ (swNet U.V (splitD U.pos es) inc t).value + F)
    (hpend : ∀ c C, PendantOK Gx U.pos c C → ∃ r ∈ cands, r.Valid Gx W ∧ ReqTop U F r) :
    ∃ r ∈ cands, r.Valid Gx W ∧ ReqTop U F r := by
  by_cases hp : ∃ c C, PendantOK Gx U.pos c C
  · obtain ⟨c, C, hp⟩ := hp
    exact hpend c C hp
  · have hk : 7 ≤ U.k := by
      unfold UnitW.d at hd1
      omega
    obtain ⟨hs, hv⟩ := splitNet_bound hW hk hd1 hp inc t
    obtain ⟨M, hmem, hM, hS, hinc, hb, hc, hMv⟩ := hsplit hs
    exact ⟨_, hmem, valid_closedRes hJ hM hS hinc hc hb,
      reqTop_closedRes_split hJ he hd2 hM hS hb hc (by linarith)⟩

end Lemma71

end GraphicTSP.Mass
