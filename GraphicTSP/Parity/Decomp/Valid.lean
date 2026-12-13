module

public import GraphicTSP.Parity.Decomp.Walks
public import GraphicTSP.Parity.Decomp.Count

/-!
# Validity of the decomposition (Lemma 9.4)

The last part of the validity proof of the decomposition (Lemma 9.4): `decomp_valid`, the fields of
`PDec.Valid` for `decomp q G`, one by one, from the final round (`rounds_spec'`):

* `r_pos`, `r_le`: `1 ≤ r ≤ (H + 1)^⌈1/δ⌉ ≤ C`;
* `disj`, `part`, `sealed`, `rb`: the parts (`Parts.lean`);
* `D_on`, `D_comp`: the skeleton (`Skel.lean`); `DV_sub` by construction; `D_size`: `Count.lean`;
* `walks`, `bdry`: the walks (`Walks.lean`); the vertices outside the part interiors are those
  outside `jInt`.
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

section

variable {q : ℚ} {G : MGraph} {R : Round}

theorem decompOf_walkOf {v : ℕ} (hv : v ∈ G.verts) :
    (decompOf G R q).walkOf G v = walkOf G R q v := by
  have hlt := List.idxOf_lt_length_of_mem hv
  change (G.verts.map (walkOf G R q)).getD (G.verts.idxOf v) [] = _
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]

theorem decompOf_tgt {v : ℕ} (hv : v ∈ G.verts) :
    (decompOf G R q).tgt G v = (walkOf G R q v).getLastD v := by
  unfold PDec.tgt
  rw [decompOf_walkOf hv]

theorem mem_decompOf_J0 {v : ℕ} : v ∈ (decompOf G R q).J0 ↔ v ∈ jInt G R q := by
  simp [PDec.J0, jInt, decompOf]

/-- **The decomposition of a final round is valid.** -/
theorem decompOf_valid (hq : 0 < q) (hq' : q < 1 / 10) (hG : G.IsSimpleConn)
    (hF : FinalSpec q G R) : (decompOf G R q).Valid G q (decompC q) where
  r_pos := hF.r_pos
  r_le := hF.r_le.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (cK_pos hq) (cD0_pos hq)))
  disj := parts_disj hq hq' hG.1.1.1 hF
  part := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hp
    exact part_valid hq hq' hG.1.1.1 hF hP
  sealed := by
    intro p hp v hv hm hpp w hw
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hp
    exact sealed_valid hq hq' hG.1.1 hF hP hv hm hpp hw
  rb := rb_valid hq hq' hG.1.1.1 hF
  D_on := fun _ hi ↦ D_on_valid hq hq' hG.1.1 hF hi
  DV_sub := fun _ hv ↦ (List.mem_filter.1 hv).1
  D_size := D_size_valid hq hq' hG.1 hF
  D_comp := by
    have := D_comp_valid hq hq' hG.1.1 hF
    change (skelOf G R q).numComponents (fun _ ↦ True) ≤
      1 + ((selected G R q).map (partOf G R q)).length
    rw [List.length_map]
    exact this
  walks := by
    intro v hv
    have hvG := (List.mem_filter.1 hv).1
    have hvJ : v ∉ jInt G R q := fun h ↦ by
      have := (List.mem_filter.1 hv).2
      simp only [decide_eq_true_eq] at this
      exact this (mem_decompOf_J0.2 h)
    rw [decompOf_tgt hvG, decompOf_walkOf hvG]
    exact walkOf_valid hq hq' hG hF hvG hvJ
  bdry := by
    intro p hp
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hp
    have hmem : ∀ v ∈ (partOf G R q P).I, v ∈ G.verts := fun v hv ↦
      (mem_elig.1 (mem_partI.1 hv).1).1
    refine ⟨fun v hv w hw ↦ ?_, fun v hv w hw ↦ ?_⟩
    · unfold PDec.SameComp
      rw [decompOf_tgt (hmem v (mem_Bm.1 hv).1), decompOf_tgt (hmem w (mem_Bm.1 hw).1),
        tgt_Bm hq hq' hG hF hP hv, tgt_Bm hq hq' hG hF hP hw]
      exact Relation.EqvGen.refl _
    · unfold PDec.SameComp
      rw [decompOf_tgt (hmem v (mem_Bp.1 hv).1), decompOf_tgt (hmem w (mem_Bp.1 hw).1),
        tgt_Bp hq hq' hG hF hP hv, tgt_Bp hq hq' hG hF hP hw]
      exact Relation.EqvGen.refl _

end

/-- **Lemma 9.4, validity**: the decomposition of a simple connected graph with at least two
vertices is valid with parameters `q` and `C_q = K D₀ (H + 1)^⌈1/δ⌉`. -/
theorem decomp_valid (q : ℚ) (hq : 0 < q) (hq' : q < 1 / 10) (G : MGraph)
    (hG : G.IsSimpleConn) : (decomp q G).Valid G q (decompC q) :=
  decompOf_valid hq hq' hG (rounds_spec' hq hG)

end GraphicTSP.Decomp
