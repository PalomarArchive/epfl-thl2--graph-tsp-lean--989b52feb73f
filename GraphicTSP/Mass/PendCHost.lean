module

public import GraphicTSP.Mass.PendCDefs

/-!
# The doubled pendant edge, case (c): the auxiliary host and the ring input

* `Ctx`: the facts of case (c) at a unit (`Pend.UnitOK`, the doubled pendant edge, no variable
  group linked at `z` and elsewhere); `xOf_shape`, `exz_ok`, `mem_V`: the shape of the walk.
* `transfer`: two hosts agreeing on the edges used by a multiset give it the same support,
  connectivity, degrees and size.
* The piece `W` is the ring piece `W'` and the outside vertices `Zs`, disjoint (`mem_W_iff`,
  `not_mem_zs`).
* `wf_auxHost`, `auxE_inside` (an edge with both ends in `W'` is kept), `ringInC_ok`: the ring
  input is valid in the auxiliary host.
-/

@[expose] public section

namespace GraphicTSP.Mass.PendC

open MGraph Nets

/-! ### Transfer between hosts -/

section Transfer

variable {Gx Gx' : MGraph}

theorem ends_eq_getD (Gx : MGraph) (e : Gx.Edge) : Gx.ends e = Gx.edges.getD e.val (0, 0) := by
  simp [MGraph.ends]

theorem degOf_eq_range (Gx : MGraph) (m : ℕ → ℕ) (v : ℕ) :
    Gx.degOf (fun e ↦ m e.val) v = ∑ i ∈ Finset.range Gx.edges.length,
      if (Gx.edges.getD i (0, 0)).1 = v ∨ (Gx.edges.getD i (0, 0)).2 = v then m i else 0 := by
  unfold MGraph.degOf
  have : ∀ e : Gx.Edge, (if Gx.Incident e v then m e.val else 0) =
      (fun i ↦ if (Gx.edges.getD i (0, 0)).1 = v ∨ (Gx.edges.getD i (0, 0)).2 = v then m i
        else 0) e.val := by
    intro e
    simp only [MGraph.Incident, ends_eq_getD]
  rw [Finset.sum_congr rfl fun e _ ↦ this e]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if (Gx.edges.getD i (0, 0)).1 = v ∨
    (Gx.edges.getD i (0, 0)).2 = v then m i else 0) Gx.edges.length

theorem size_eq_range (Gx : MGraph) (m : ℕ → ℕ) :
    Gx.size (fun e ↦ m e.val) = ∑ i ∈ Finset.range Gx.edges.length, m i := by
  unfold MGraph.size
  exact Fin.sum_univ_eq_sum_range m _

/-- **Transfer**: two hosts with the same number of edges, agreeing on the edges used by `m`. -/
theorem transfer (hlen : Gx'.edges.length = Gx.edges.length) {m : ℕ → ℕ}
    (hag : ∀ i < Gx.edges.length, 0 < m i → Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0))
    (W : List ℕ) :
    (Gx'.InsideOn (fun e ↦ m e.val) W ↔ Gx.InsideOn (fun e ↦ m e.val) W) ∧
    (Gx'.ConnOn (fun e ↦ m e.val) W ↔ Gx.ConnOn (fun e ↦ m e.val) W) ∧
    (∀ v, Gx'.degOf (fun e ↦ m e.val) v = Gx.degOf (fun e ↦ m e.val) v) ∧
    Gx'.size (fun e ↦ m e.val) = Gx.size (fun e ↦ m e.val) := by
  have key : ∀ (G₁ G₂ : MGraph) (hl : G₂.edges.length = G₁.edges.length)
      (hag : ∀ i < G₁.edges.length, 0 < m i → G₂.edges.getD i (0, 0) = G₁.edges.getD i (0, 0)),
      (G₂.InsideOn (fun e ↦ m e.val) W → G₁.InsideOn (fun e ↦ m e.val) W) ∧
      (G₂.ConnOn (fun e ↦ m e.val) W → G₁.ConnOn (fun e ↦ m e.val) W) := by
    intro G₁ G₂ hl hag
    refine ⟨fun h e he ↦ ?_, fun h u hu v hv ↦ ?_⟩
    · have := h ⟨e.val, by have := e.isLt; omega⟩ he
      rw [ends_eq_getD, hag e.val e.isLt he, ← ends_eq_getD] at this
      exact this
    · refine Relation.EqvGen.mono (fun a b hab ↦ ?_) _ _ (h u hu v hv)
      obtain ⟨e, he, hab⟩ := hab
      have hlt : e.val < G₁.edges.length := by have := e.isLt; omega
      refine ⟨⟨e.val, hlt⟩, he, ?_⟩
      rw [ends_eq_getD, ← hag e.val hlt he, ← ends_eq_getD]
      exact hab
  have hag' : ∀ i < Gx'.edges.length, 0 < m i →
      Gx.edges.getD i (0, 0) = Gx'.edges.getD i (0, 0) :=
    fun i hi hm ↦ (hag i (hlen ▸ hi) hm).symm
  obtain ⟨k1, k2⟩ := key Gx Gx' hlen hag
  obtain ⟨k3, k4⟩ := key Gx' Gx hlen.symm hag'
  refine ⟨⟨k1, k3⟩, ⟨k2, k4⟩, fun v ↦ ?_, ?_⟩
  · rw [degOf_eq_range, degOf_eq_range, hlen]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hm : 0 < m i
    · rw [hag i (Finset.mem_range.1 hi) hm]
    · have : m i = 0 := by omega
      simp [this]
  · rw [size_eq_range, size_eq_range, hlen]

/-- **Soundness transfers** to a host with the same number of edges agreeing on the edges inside
the piece. -/
theorem sound_of_agree {N : Net} {U : List ℕ} (hlen : Gx'.edges.length = Gx.edges.length)
    (hag : ∀ i < Gx.edges.length, (Gx.edges.getD i (0, 0)).1 ∈ U →
      (Gx.edges.getD i (0, 0)).2 ∈ U → Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0))
    (hS : N.Sound Gx U) : N.Sound Gx' U := by
  intro σ hσ
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS σ hσ
  have hag' : ∀ i < Gx.edges.length, 0 < (N.realize σ i).toNat →
      Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0) := by
    intro i hi hm
    have := h3 ⟨i, hi⟩ hm
    rw [ends_eq_getD] at this
    exact hag i hi this.1 this.2
  obtain ⟨t1, t2, t3, t4⟩ := transfer hlen hag' U
  refine ⟨h1, fun i hi ↦ h2 i (hlen ▸ hi), t1.2 h3, t2.2 h4, fun v hv ↦ ?_, ?_⟩
  · change Gx'.degOf (fun e ↦ (N.realize σ e.val).toNat) v % 2 = 1 ↔ _
    rw [t3 v]
    exact h5 v hv
  · change (Gx'.size (fun e ↦ (N.realize σ e.val).toNat) : ℚ) ≤ _
    rw [t4]
    exact h6

/-- A closed solution transfers to a host agreeing on the edges inside the piece. -/
theorem closed_of_agree {l : List ℕ} {U : List ℕ} (hlen : Gx'.edges.length = Gx.edges.length)
    (hag : ∀ i < Gx.edges.length, (Gx.edges.getD i (0, 0)).1 ∈ U →
      (Gx.edges.getD i (0, 0)).2 ∈ U → Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0))
    (h : l.length = Gx.edges.length ∧ Gx.InsideOn (Gx.mult l) U ∧ Gx.ConnOn (Gx.mult l) U ∧
      ∀ v ∈ U, Even (Gx.degOf (Gx.mult l) v)) :
    l.length = Gx'.edges.length ∧ Gx'.InsideOn (Gx'.mult l) U ∧ Gx'.ConnOn (Gx'.mult l) U ∧
      ∀ v ∈ U, Even (Gx'.degOf (Gx'.mult l) v) := by
  obtain ⟨h1, h3, h4, h5⟩ := h
  have hag' : ∀ i < Gx.edges.length, 0 < l.getD i 0 →
      Gx'.edges.getD i (0, 0) = Gx.edges.getD i (0, 0) := by
    intro i hi hm
    have := h3 ⟨i, hi⟩ hm
    rw [ends_eq_getD] at this
    exact hag i hi this.1 this.2
  obtain ⟨t1, t2, t3, -⟩ := transfer hlen hag' U
  refine ⟨h1.trans hlen.symm, t1.2 h3, t2.2 h4, fun v hv ↦ ?_⟩
  change Even (Gx'.degOf (fun e ↦ l.getD e.val 0) v)
  rw [t3 v]
  exact h5 v hv

/-- `IncOK` transfers to a host agreeing on the incidence edges. -/
theorem incOK_of_agree {inc : List Inc} {U : List ℕ} (hlen : Gx'.edges.length = Gx.edges.length)
    (hag : ∀ j ∈ inc, Gx'.edges.getD j.edge (0, 0) = Gx.edges.getD j.edge (0, 0))
    (h : IncOK Gx U inc) : IncOK Gx' U inc := by
  refine ⟨h.1, fun j hj ↦ ?_⟩
  obtain ⟨hlt, hp, hf, he⟩ := h.2 j hj
  exact ⟨hlen ▸ hlt, hp, hf, by rw [hag j hj]; exact he⟩

end Transfer

/-! ### The shape of the walk -/

section Shape

variable {Gx : MGraph} {p : List ℕ} {c C : List ℕ × List ℕ}

/-- The ends of the doubled edge: `x` on the long cycle, `z` off it. -/
theorem xOf_shape (h : PendantOK Gx p c C) :
    xOf c C ∈ C.1 ∧ Pend.zOf c C ∉ C.1 ∧
      ((c.1.getD 0 0 = xOf c C ∧ c.1.getD 1 0 = Pend.zOf c C) ∨
        (c.1.getD 0 0 = Pend.zOf c C ∧ c.1.getD 1 0 = xOf c C)) := by
  obtain ⟨hs, hz, -⟩ := Pend.pendant_shape h
  rcases hs with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · have hx : xOf c C = c.1.getD 0 0 := by
      simp only [xOf, List.contains_iff_mem.2 h0, ↓reduceIte]
    rw [hx]
    exact ⟨h0, hz, Or.inl ⟨rfl, h1⟩⟩
  · have hc : C.1.contains (c.1.getD 0 0) = false := by
      rw [h0]
      exact Bool.eq_false_iff.2 fun h' ↦ hz (List.contains_iff_mem.1 h')
    have hx : xOf c C = c.1.getD 1 0 := by
      simp only [xOf, hc, Bool.false_eq_true, ↓reduceIte]
    rw [hx]
    exact ⟨h1, hz, Or.inr ⟨h0, rfl⟩⟩

theorem xOf_ne_zOf (h : PendantOK Gx p c C) : xOf c C ≠ Pend.zOf c C := fun he ↦
  (xOf_shape h).2.1 (he ▸ (xOf_shape h).1)

/-- The doubled edge `exz` joins `x` and `z`. -/
theorem exz_ok (h : PendantOK Gx p c C) : c.2.getD 0 0 < Gx.edges.length ∧
    (Gx.edges.getD (c.2.getD 0 0) (0, 0) = (xOf c C, Pend.zOf c C) ∨
      Gx.edges.getD (c.2.getD 0 0) (0, 0) = (Pend.zOf c C, xOf c C)) := by
  have hs := h.walk2.step 0 (by rw [h.two]; omega)
  rw [h.two] at hs
  obtain ⟨hlt, he, -⟩ := hs
  refine ⟨hlt, ?_⟩
  rcases (xOf_shape h).2.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, show (0 + 1) % 2 = 1 from rfl, h1] at he
    exact he
  · rw [h0, show (0 + 1) % 2 = 1 from rfl, h1] at he
    exact he.symm

/-- The vertices of the walk: the long cycle and `z`. -/
theorem mem_dedup (h : PendantOK Gx p c C) (v : ℕ) :
    v ∈ p.dedup ↔ v ∈ C.1 ∨ v = Pend.zOf c C := by
  rw [List.mem_dedup]
  refine ⟨(Pend.pendant_shape h).2.2 v, ?_⟩
  rintro (hv | rfl)
  · exact h.sub v (List.mem_append_right _ hv)
  · rcases (xOf_shape h).2.2 with ⟨-, h1⟩ | ⟨h0, -⟩
    · rw [← h1]
      exact h.sub _ (List.mem_append_left _ (Circle.pos_mem (by rw [h.two]; omega)))
    · rw [← h0]
      exact h.sub _ (List.mem_append_left _ (Circle.pos_mem (by rw [h.two]; omega)))

/-- The vertices of a walk are vertices of the host. -/
theorem walk_sub_verts {q e : List ℕ} (hW : WalkOK Gx q e) (hG : Gx.WF) :
    ∀ v ∈ q, v ∈ Gx.verts := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨hlt, he, -⟩ := hW.step i hi
  have hm : Gx.edges.getD (e.getD i 0) (0, 0) ∈ Gx.edges := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  have h2 := hG.2 _ hm
  rw [← List.getD_eq_getElem _ 0 hi]
  rcases he with he | he <;> rw [he] at h2
  · exact h2.1
  · exact h2.2.1

/-- The circle edges of a simple cycle of length at least three are distinct. -/
theorem ces_nodup (hW : WalkOK Gx C.1 C.2) (hnd : C.1.Nodup) (h3 : 3 ≤ C.1.length) :
    C.2.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  rw [hW.len] at hi hj
  have hI := (hW.step i hi).2.1
  have hJ := (hW.step j hj).2.1
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0] at heq
  rw [heq] at hI
  refine absurd (ru_cyc_inj hnd h3 hi hj ?_) (Nat.ne_of_lt hij)
  rcases hI with hI | hI <;> rcases hJ with hJ | hJ <;> rw [hI] at hJ <;>
    simp only [Prod.mk.injEq] at hJ <;> obtain ⟨h1, h2⟩ := hJ
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact Or.inl h2

end Shape

/-! ### The groups and the auxiliary host -/

theorem ringG_iff {z : ℕ} {g : Group} :
    ringG z g = true ↔ g.var = true ∧ ∀ j ∈ g.net.inc, j.far ≠ z := by
  simp [ringG]

theorem zG_iff {z : ℕ} {g : Group} :
    zG z g = true ↔ g.var = true ∧ ∃ j ∈ g.net.inc, j.far = z := by
  simp [zG]

theorem freshV_not_mem (Gx : MGraph) : freshV Gx ∉ Gx.verts := by
  intro hm
  have := List.le_sum_of_mem hm
  unfold freshV at this
  omega

/-- The three kinds of edges of the auxiliary host. -/
theorem auxE_cases (W Zs : List ℕ) (x z ν a b : ℕ) :
    ((a ∈ W ↔ b ∉ W) ∧ auxE W Zs x z ν (a, b) = (swp x z a, swp x z b)) ∨
    (¬(a ∈ W ↔ b ∉ W) ∧ (a ∈ Zs ∨ b ∈ Zs) ∧ auxE W Zs x z ν (a, b) = (z, ν)) ∨
    (¬(a ∈ W ↔ b ∉ W) ∧ a ∉ Zs ∧ b ∉ Zs ∧ auxE W Zs x z ν (a, b) = (a, b)) := by
  unfold auxE
  by_cases ha : a ∈ W <;> by_cases hb : b ∈ W <;> by_cases hza : a ∈ Zs <;>
    by_cases hzb : b ∈ Zs <;> simp [ha, hb, hza, hzb]

theorem auxHost_getD {Gx : MGraph} {i : ℕ} (hi : i < Gx.edges.length) (W Zs : List ℕ) (x z : ℕ) :
    (auxHost Gx W Zs x z).edges.getD i (0, 0) =
      auxE W Zs x z (freshV Gx) (Gx.edges.getD i (0, 0)) := by
  simp only [auxHost]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

theorem length_auxHost (Gx : MGraph) (W Zs : List ℕ) (x z : ℕ) :
    (auxHost Gx W Zs x z).edges.length = Gx.edges.length := by
  simp [auxHost]

/-! ### The context of case (c) -/

/-- **The facts of case (c)** at a unit with actual vertices `V`, walk `p`, groups `gs`, outer
incidences `inc`, tag `t`, doubled edge `c` beside the long cycle `C`. -/
structure Ctx (Gx : MGraph) (V p : List ℕ) (gs : List Group) (inc : List Inc) (t : ℕ)
    (c C : List ℕ × List ℕ) : Prop where
  unit : Pend.UnitOK Gx V gs inc t
  pend : PendantOK Gx p c C
  hV : V = p.dedup
  k7 : 7 ≤ p.length
  mix : Pend.mixedB (Pend.zOf c C) gs = false

namespace Ctx

variable {Gx : MGraph} {V p : List ℕ} {gs : List Group} {inc : List Inc} {t : ℕ}
  {c C : List ℕ × List ℕ} (h : Ctx Gx V p gs inc t c C)
include h

theorem mem_V (v : ℕ) : v ∈ V ↔ v ∈ C.1 ∨ v = Pend.zOf c C := by
  rw [h.hV]
  exact mem_dedup h.pend v

theorem z_mem_V : Pend.zOf c C ∈ V := (h.mem_V _).2 (Or.inr rfl)

theorem x_mem_V : xOf c C ∈ V := (h.mem_V _).2 (Or.inl (xOf_shape h.pend).1)

theorem cyc_sub_V {v : ℕ} (hv : v ∈ C.1) : v ∈ V := (h.mem_V v).2 (Or.inl hv)

theorem z_mem_c : Pend.zOf c C ∈ c.1 := by
  rcases (xOf_shape h.pend).2.2 with ⟨-, h1⟩ | ⟨h0, -⟩
  · rw [← h1]; exact Circle.pos_mem (by rw [h.pend.two]; omega)
  · rw [← h0]; exact Circle.pos_mem (by rw [h.pend.two]; omega)

theorem V_sub_verts : ∀ v ∈ V, v ∈ Gx.verts := by
  intro v hv
  rcases (h.mem_V v).1 hv with hv | rfl
  · exact walk_sub_verts h.pend.walkC h.unit.wf v hv
  · exact walk_sub_verts h.pend.walk2 h.unit.wf _ h.z_mem_c

/-! #### The groups and the pieces -/

/-- A variable group linked at `z` has all its links at `z`. -/
theorem zG_far {g : Group} (hg : g ∈ gs) (hz : zG (Pend.zOf c C) g = true) :
    ∀ j ∈ g.net.inc, j.far = Pend.zOf c C := by
  intro j hj
  by_contra hne
  have := h.mix
  rw [Bool.eq_false_iff, ne_eq, Pend.mixedB_iff] at this
  exact this ⟨g, hg, (zG_iff.1 hz).1, (zG_iff.1 hz).2, j, hj, hne⟩

/-- The piece split: the actual vertices, the ring groups and the outside groups. -/
theorem nodup_split : (V ++ ((gs.filter (ringG (Pend.zOf c C))).flatMap Group.U ++
    (gs.filter fun g ↦ !ringG (Pend.zOf c C) g).flatMap Group.U)).Nodup := by
  refine (List.Perm.nodup_iff ?_).2 h.unit.nodup
  refine List.Perm.append_left V ?_
  rw [← List.flatMap_append]
  exact (List.filter_append_perm _ gs).flatMap_right _

theorem not_mem_U_of_mem_V {g : Group} (hg : g ∈ gs) {v : ℕ} (hv : v ∈ V) : v ∉ g.U :=
  fun hu ↦ h.unit.not_mem_V_of_mem_U hg hu hv

theorem mem_W'_imp {v : ℕ} (hv : v ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    v ∈ V ++ gs.flatMap Group.U := by
  rcases List.mem_append.1 hv with hv | hv
  · exact List.mem_append_left _ (h.cyc_sub_V hv)
  · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hv
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, (List.mem_filter.1 hg).1, hu⟩)

theorem zs_imp {v : ℕ} (hv : v ∈ zsOf (Pend.zOf c C) gs) : v ∈ V ++ gs.flatMap Group.U := by
  rcases List.mem_cons.1 hv with rfl | hv
  · exact List.mem_append_left _ h.z_mem_V
  · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hv
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨g, (List.mem_filter.1 hg).1, hu⟩)

theorem mem_W_iff (v : ℕ) : v ∈ V ++ gs.flatMap Group.U ↔
    v ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U ∨
      v ∈ zsOf (Pend.zOf c C) gs := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ hv.elim h.mem_W'_imp h.zs_imp⟩
  rcases List.mem_append.1 hv with hv | hv
  · rcases (h.mem_V v).1 hv with hv | rfl
    · exact Or.inl (List.mem_append_left _ hv)
    · exact Or.inr List.mem_cons_self
  · obtain ⟨g, hg, hu⟩ := List.mem_flatMap.1 hv
    cases hr : ringG (Pend.zOf c C) g
    · refine Or.inr (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨g, ?_, hu⟩))
      exact List.mem_filter.2 ⟨hg, by simp [hr]⟩
    · exact Or.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨g, List.mem_filter.2 ⟨hg, hr⟩,
        hu⟩))

theorem not_mem_zs {v : ℕ}
    (hv : v ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    v ∉ zsOf (Pend.zOf c C) gs := by
  intro hz
  have hnd := h.nodup_split
  rw [List.nodup_append, List.nodup_append] at hnd
  obtain ⟨-, ⟨-, -, hRO⟩, hVRO⟩ := hnd
  rcases List.mem_append.1 hv with hv | hv <;> rcases List.mem_cons.1 hz with rfl | hz
  · exact (xOf_shape h.pend).2.1 hv
  · exact hVRO v (h.cyc_sub_V hv) v (List.mem_append_right _ hz) rfl
  · exact hVRO _ h.z_mem_V _ (List.mem_append_left _ hv) rfl
  · exact hRO v hv v hz rfl

theorem not_mem_W'_of_not_mem_W {v : ℕ} (hv : v ∉ V ++ gs.flatMap Group.U) :
    v ∉ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U :=
  fun h' ↦ hv (h.mem_W'_imp h')

/-! #### The auxiliary host -/

theorem swp_of_not_mem_W {v : ℕ} (hv : v ∉ V ++ gs.flatMap Group.U) :
    swp (xOf c C) (Pend.zOf c C) v = v := by
  unfold swp
  split_ifs with hz
  · exact absurd (hz ▸ List.mem_append_left _ h.z_mem_V) hv
  · rfl

/-- An edge with both ends in the ring piece is kept. -/
theorem auxE_inside {a b : ℕ}
    (ha : a ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U)
    (hb : b ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    auxE (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C)
      (freshV Gx) (a, b) = (a, b) := by
  unfold auxE
  have h1 : (V ++ gs.flatMap Group.U).contains a = true :=
    List.contains_iff_mem.2 (h.mem_W'_imp ha)
  have h2 : (V ++ gs.flatMap Group.U).contains b = true :=
    List.contains_iff_mem.2 (h.mem_W'_imp hb)
  have h3 : (zsOf (Pend.zOf c C) gs).contains a = false :=
    Bool.eq_false_iff.2 fun h' ↦ h.not_mem_zs ha (List.contains_iff_mem.1 h')
  have h4 : (zsOf (Pend.zOf c C) gs).contains b = false :=
    Bool.eq_false_iff.2 fun h' ↦ h.not_mem_zs hb (List.contains_iff_mem.1 h')
  simp only [h1, h2, h3, h4, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

/-- An edge of the auxiliary host with both ends in the ring piece is the edge of the host. -/
theorem auxE_back {q : ℕ × ℕ}
    (h1 : (auxE (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C)
      (freshV Gx) q).1 ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U)
    (h2 : (auxE (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C)
      (freshV Gx) q).2 ∈ C.1 ++ (gs.filter (ringG (Pend.zOf c C))).flatMap Group.U) :
    auxE (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C) (Pend.zOf c C)
      (freshV Gx) q = q := by
  obtain ⟨a, b⟩ := q
  rcases auxE_cases (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
    (Pend.zOf c C) (freshV Gx) a b with ⟨hc, he⟩ | ⟨-, -, he⟩ | ⟨-, -, -, he⟩ <;>
    rw [he] at h1 h2 ⊢
  · exfalso
    by_cases ha : a ∈ V ++ gs.flatMap Group.U
    · have hb := hc.1 ha
      rw [h.swp_of_not_mem_W hb] at h2
      exact hb (h.mem_W'_imp h2)
    · rw [h.swp_of_not_mem_W ha] at h1
      exact ha (h.mem_W'_imp h1)
  · exact absurd List.mem_cons_self (h.not_mem_zs h1)

theorem swp_mem_verts {v : ℕ} (hv : v ∈ Gx.verts) : swp (xOf c C) (Pend.zOf c C) v ∈ Gx.verts := by
  unfold swp
  split_ifs
  · exact h.V_sub_verts _ h.x_mem_V
  · exact hv

/-- **The auxiliary host is well formed.** -/
theorem wf_auxHost : (auxHost Gx (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
    (Pend.zOf c C)).WF := by
  have hG := h.unit.wf
  refine ⟨List.nodup_append.2 ⟨hG.1, List.nodup_singleton _, fun a ha b hb hab ↦ ?_⟩,
    fun q hq ↦ ?_⟩
  · rw [List.mem_singleton.1 hb] at hab
    exact freshV_not_mem Gx (hab ▸ ha)
  · simp only [auxHost, List.mem_map] at hq
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hq
    obtain ⟨ha, hb, hne⟩ := hG.2 _ hab
    have hv : ∀ v, v ∈ Gx.verts → v ∈ Gx.verts ++ [freshV Gx] :=
      fun v hv ↦ List.mem_append_left _ hv
    have hx : xOf c C ∈ V ++ gs.flatMap Group.U := List.mem_append_left _ h.x_mem_V
    rcases auxE_cases (V ++ gs.flatMap Group.U) (zsOf (Pend.zOf c C) gs) (xOf c C)
      (Pend.zOf c C) (freshV Gx) a b with ⟨hc, he⟩ | ⟨-, -, he⟩ | ⟨-, -, -, he⟩ <;> rw [he]
    · refine ⟨hv _ (h.swp_mem_verts ha), hv _ (h.swp_mem_verts hb), ?_⟩
      by_cases haW : a ∈ V ++ gs.flatMap Group.U
      · have hbW := hc.1 haW
        rw [h.swp_of_not_mem_W hbW]
        unfold swp
        split_ifs
        · exact fun he ↦ hbW (by simp only at he; rw [← he]; exact hx)
        · exact hne
      · rw [h.swp_of_not_mem_W haW]
        have hbW : b ∈ V ++ gs.flatMap Group.U := by
          by_contra hbW
          exact haW (hc.2 hbW)
        unfold swp
        split_ifs
        · exact fun he ↦ haW (by simp only at he; rw [he]; exact hx)
        · exact hne
    · refine ⟨hv _ (h.V_sub_verts _ h.z_mem_V), List.mem_append_right _
        (List.mem_singleton_self _), fun he ↦ freshV_not_mem Gx ?_⟩
      simp only at he
      rw [← he]
      exact h.V_sub_verts _ h.z_mem_V
    · exact ⟨hv _ ha, hv _ hb, hne⟩

end Ctx

end GraphicTSP.Mass.PendC
