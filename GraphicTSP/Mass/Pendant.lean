module

public import GraphicTSP.Mass.PendantB
public import GraphicTSP.Mass.PendantSplit

/-!
# The doubled pendant edge: candidates and requirement (Lemmas 8.7 and 8.9)

A nonexceptional unit `U` with one repeated visit (`d = 1`, `n_v ≥ 6`) whose walk is the doubled
pendant edge `xz` beside the long cycle `C` (the canonical pair `pendPair`). The candidates
(`pendCands`):

* **(a)** the pendant split walk combined with the groups (`unitRes … (pendantD c C)`): it meets
  the requirement when every group is fixed (`reqTop_unitRes_fixed`: value `4k/3 − 2 + F`, closed
  solution at most the walk once with the fixed groups, `k + F`);
* **(b)** when some variable group is linked at `z` and at another vertex (`mixedB`), the network
  with one auxiliary edge at `z` (`bRes`, value `4k/3 − 8/3 + F`, `reqTop_bRes`).

In the remaining case (c) (variable groups, none linked at `z` and elsewhere) the contacts of `z`
are rerouted to `x` and the ring algorithm is called on the long cycle (`Mass/PendCDefs.lean`);
that case is a hypothesis of `pendant_req` (candidates `extra`).

* `valid_pendCands`: every candidate is valid, with the outer incidences, owned by the piece.
* `pendant_req`: some candidate meets the requirement.
* `lemma71_pendant`: Lemmas 8.5 and 8.9 for `d ∈ {1, 2}` with the split walk and the pendant
  candidates (`l71Cands`), given the remaining case.
-/

@[expose] public section

namespace GraphicTSP.Mass.Pend

open MGraph Nets

variable {Gx : MGraph}

section Pendant

/-- **The candidates of the doubled pendant edge** of the walk `p` along the host edges `es`, at a
unit with actual vertices `V`. -/
def pendCands (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (V p es : List ℕ)
    (gs : List Group) (inc : List Inc) (t : ℕ) : List Res :=
  unitRes J Gx V (pendantD (pendPair p es).1 (pendPair p es).2) gs inc t ::
    if mixedB (zOf (pendPair p es).1 (pendPair p es).2) gs then
      [bRes J Gx V (pendPair p es).1 (pendPair p es).2 gs inc t]
    else []

variable {J : JoinQuery → Option (List Bool)} {gs : List Group} {inc : List Inc} {t : ℕ}

theorem mem_pendCands {V p es : List ℕ} {r : Res} :
    r ∈ pendCands J Gx V p es gs inc t ↔
      r = unitRes J Gx V (pendantD (pendPair p es).1 (pendPair p es).2) gs inc t ∨
      (mixedB (zOf (pendPair p es).1 (pendPair p es).2) gs = true ∧
        r = bRes J Gx V (pendPair p es).1 (pendPair p es).2 gs inc t) := by
  unfold pendCands
  split_ifs with hm <;> simp [hm]

/-- **Every pendant candidate is valid**, has the outer incidences and is owned by the piece. -/
theorem valid_pendCands (hJ : IsMinJoinAlg J) {U : UnitW} (hk : 7 ≤ U.k) {es : List ℕ}
    (hP : PendantOK Gx U.pos (pendPair U.pos es).1 (pendPair U.pos es).2)
    (h : UnitOK Gx U.V gs inc t) :
    ∀ r ∈ pendCands J Gx U.V U.pos es gs inc t, r.Valid Gx (U.V ++ gs.flatMap Group.U) ∧
      r.net.inc = inc ∧ r.net.Owned (U.V ++ gs.flatMap Group.U) := by
  intro r hr
  have hD := swok_pendant hP
  rcases mem_pendCands.1 hr with rfl | ⟨hm, rfl⟩
  · exact ⟨valid_unitRes hJ h hD, inc_unitRes h hD, owned_unitRes h hD⟩
  · exact ⟨valid_bRes hJ hk hP h hm, inc_bRes hk hP h, owned_bRes hk hP h⟩

/-- The pendant candidates keep thirds when the variable groups do. -/
theorem thirds_pendCands {V p es : List ℕ} (hth : ∀ g ∈ gs, g.var = true → g.net.Thirds) :
    ∀ r ∈ pendCands J Gx V p es gs inc t, r.net.Thirds := by
  intro r hr
  rcases mem_pendCands.1 hr with rfl | ⟨-, rfl⟩
  · exact thirds_unitRes hth
  · exact thirds_bRes hth

/-- The auxiliary names of the pendant candidates: fresh names of tag `t`, auxiliary names of the
variable groups, and the names of the links. -/
theorem aux_pendCands {V p es : List ℕ} :
    ∀ r ∈ pendCands J Gx V p es gs inc t, ∀ s ∈ r.net.aux, (∃ i, s = freshName t i) ∨
      s ∈ ((gs.filter (·.var)).flatMap fun g ↦ g.net.aux) ∨ s ∈ (linkEdges gs).map extName := by
  intro r hr s hs
  rcases mem_pendCands.1 hr with rfl | ⟨-, rfl⟩
  · change s ∈ (combine _ gs).aux at hs
    rw [aux_combine] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · left
        change s ∈ (swNet V (pendantD (pendPair p es).1 (pendPair p es).2)
          (inc ++ linkIncs gs) t).aux at hs
        rw [aux_swNet] at hs
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hs
        exact ⟨i, rfl⟩
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hs)
  · change s ∈ (combine _ gs).aux at hs
    rw [aux_combine] at hs
    rcases List.mem_append.1 hs with hs | hs
    · rcases List.mem_append.1 hs with hs | hs
      · left
        change s ∈ swNames t 0 [_] ++ [_] at hs
        rcases List.mem_append.1 hs with hs | hs
        · exact mem_swNames hs
        · exact ⟨_, List.mem_singleton.1 hs⟩
      · exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr hs)

/-- **Doubled pendant edge** (Lemma 8.9(ii)): some pendant candidate (or, in the remaining case
of variable groups none of which is linked at the pendant vertex and elsewhere, some candidate of
`extra`) is valid and meets the requirement. -/
theorem pendant_req (hJ : IsMinJoinAlg J) {U : UnitW} (he : U.exc = false) (hd : U.d = 1)
    (hn : 5 < U.nv) {es : List ℕ}
    (hP : PendantOK Gx U.pos (pendPair U.pos es).1 (pendPair U.pos es).2)
    (h : UnitOK Gx U.V gs inc t) {extra : List Res}
    (hc : (∃ g ∈ gs, g.var = true) →
      mixedB (zOf (pendPair U.pos es).1 (pendPair U.pos es).2) gs = false →
      ∃ r ∈ extra, r.Valid Gx (U.V ++ gs.flatMap Group.U) ∧
        ReqTop U (gs.map Group.charge).sum r) :
    ∃ r ∈ pendCands J Gx U.V U.pos es gs inc t ++ extra,
      r.Valid Gx (U.V ++ gs.flatMap Group.U) ∧ ReqTop U (gs.map Group.charge).sum r := by
  have hk : 7 ≤ U.k := by
    unfold UnitW.d at hd
    omega
  have hD := swok_pendant hP
  by_cases hfix : ∀ g ∈ gs, g.var = false
  · refine ⟨_, List.mem_append_left _ (mem_pendCands.2 (Or.inl rfl)), valid_unitRes hJ h hD,
      reqTop_unitRes_fixed hJ he hd hk hP h hfix⟩
  · have hvar : ∃ g ∈ gs, g.var = true := by
      push Not at hfix
      obtain ⟨g, hg, hv⟩ := hfix
      exact ⟨g, hg, by simpa using hv⟩
    cases hm : mixedB (zOf (pendPair U.pos es).1 (pendPair U.pos es).2) gs
    · obtain ⟨r, hr, hv, hq⟩ := hc hvar hm
      exact ⟨r, List.mem_append_right _ hr, hv, hq⟩
    · exact ⟨_, List.mem_append_left _ (mem_pendCands.2 (Or.inr ⟨hm, rfl⟩)),
        valid_bRes hJ hk hP h hm, reqTop_bRes hJ he hd hk hP h hm⟩

/-- **The candidates of Lemmas 8.5 and 8.9** at a unit with `d ∈ {1, 2}`: the split walk combined
with the groups, and the pendant candidates. -/
def l71Cands (J : JoinQuery → Option (List Bool)) (Gx : MGraph) (U : UnitW) (es : List ℕ)
    (gs : List Group) (inc : List Inc) (t : ℕ) : List Res :=
  unitRes J Gx U.V (splitD U.pos es) gs inc t :: pendCands J Gx U.V U.pos es gs inc t

/-- **Lemmas 8.5 and 8.9 for `d ∈ {1, 2}`** (top units): some candidate meets the requirement,
given the remaining pendant case. -/
theorem lemma71_pendant (hJ : IsMinJoinAlg J) {U : UnitW} (he : U.exc = false) (hd1 : 1 ≤ U.d)
    (hd2 : U.d ≤ 2) (hn : 5 < U.nv) {es : List ℕ} (hW : WalkOK Gx U.pos es)
    (h : UnitOK Gx U.V gs inc t) {extra : List Res}
    (hc : PendantOK Gx U.pos (pendPair U.pos es).1 (pendPair U.pos es).2 →
      (∃ g ∈ gs, g.var = true) →
      mixedB (zOf (pendPair U.pos es).1 (pendPair U.pos es).2) gs = false →
      ∃ r ∈ extra, r.Valid Gx (U.V ++ gs.flatMap Group.U) ∧
        ReqTop U (gs.map Group.charge).sum r) :
    ∃ r ∈ l71Cands J Gx U es gs inc t ++ extra,
      r.Valid Gx (U.V ++ gs.flatMap Group.U) ∧ ReqTop U (gs.map Group.charge).sum r := by
  refine lemma71_d12N hJ he hd1 hd2 hn hW (inc ++ linkIncs gs) t (fun hs ↦ ?_) fun hP ↦ ?_
  · have hcb := h.combOK_unitNet (t := t) hs
    refine ⟨combine (unitNet U.V (splitD U.pos es) gs inc t) gs, List.mem_cons_self,
      hcb.wf_combine, hcb.sound_combine, hcb.incOK_combine, hcb.isBridgeless_combine
      (isBridgeless_unitNet hs), hcb.cExt_combine cExt_unitNet, ?_⟩
    rw [hcb.value_combine]
    exact le_rfl
  · have hd : U.d = 1 := by
      have h1 := hP.d1
      have h2 : U.d = U.pos.length - U.pos.dedup.length := rfl
      omega
    obtain ⟨r, hr, hv, hq⟩ := pendant_req hJ he hd hn hP h (hc hP)
    refine ⟨r, ?_, hv, hq⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hr)
    · exact List.mem_append_right _ hr

end Pendant

end GraphicTSP.Mass.Pend
