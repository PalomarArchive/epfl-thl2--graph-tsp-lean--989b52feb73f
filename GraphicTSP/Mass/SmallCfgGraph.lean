module

public import GraphicTSP.Ring.PortTest
public import GraphicTSP.Found.Graph.Euler
public import GraphicTSP.Found.Graph.Ops

/-!
# The lone doubled pendant edge on a square (Lemma 8.14)

Graph facts for the doubled pendant edge on a square (Lemma 8.14, `2, 4` with one repeated
visit) when the piece is the unit alone: the square `b₀ b₁ b₂ b₃` and the pendant vertex `z`
adjacent to `b₀`, with `z` not a port and the ports an opposite pair of the square.

* `exists_adj_ne`: a vertex has a neighbor other than a given one (no cut vertex);
* `cW_nil_le_of_cycle`: a spanning closed walk bounds the cost of the empty prescription;
* `six_le_size`: three pairwise nonadjacent vertices outside `∂W` force `ℓ(W) ≥ 6`;
* **`lone_false`**: when both the empty prescription and the pair of ports cost `6`, a Hamilton
  cycle or path through `z` is cheaper, or `z` and the other two vertices of the square are
  pairwise nonadjacent nonports, so `ℓ(W) ≥ 6` and contracting `W` is cheap.
-/

@[expose] public section

namespace GraphicTSP.Mass.SmallCfg

open MGraph RingPort

variable {G : MGraph}

/-- Adjacent vertices of a well-formed graph are distinct. -/
theorem adj_ne (hG : G.WF) {u v : ℕ} (h : G.Adj u v) : u ≠ v := by
  rcases adj_iff_mem.1 h with h | h
  · exact (hG.2 _ h).2.2
  · exact fun e ↦ (hG.2 _ h).2.2 e.symm

/-- A neighbor of a vertex of `W` outside `∂W` lies in `W`. -/
theorem mem_of_adj_not_bdry {W : List ℕ} {z u : ℕ} (hz : z ∈ W) (hzb : z ∉ G.bdry W)
    (h : G.Adj z u) : u ∈ W := by
  by_contra hu
  apply hzb
  rw [mem_bdry]
  refine ⟨hz, ?_⟩
  rcases adj_iff_mem.1 h with h | h
  · exact ⟨_, h, Or.inl ⟨rfl, hu⟩⟩
  · exact ⟨_, h, Or.inr ⟨rfl, hu⟩⟩

/-- **No cut vertex**: a vertex `z` has a neighbor other than `a` when some third vertex
exists. -/
theorem exists_adj_ne {K : ℕ} (hR : ReducedProps K G) {z a y : ℕ} (hz : z ∈ G.verts)
    (ha : a ∈ G.verts) (hy : y ∈ G.verts) (hza : z ≠ a) (hya : y ≠ a) (hzy : z ≠ y) :
    ∃ u, G.Adj z u ∧ u ≠ a := by
  have hG : G.WF := hR.simpleConn.1.1
  have hc := hR.twoConn a ha
  have hz' : z ∈ (G.induce (G.verts.erase a)).verts :=
    mem_induce_verts.2 ⟨hz, (hG.1.mem_erase_iff).2 ⟨hza, hz⟩⟩
  have hy' : y ∈ (G.induce (G.verts.erase a)).verts :=
    mem_induce_verts.2 ⟨hy, (hG.1.mem_erase_iff).2 ⟨hya, hy⟩⟩
  obtain ⟨j, -, hj⟩ := (hc z hz' y hy').exists_incident_of_ne hzy
  rw [induce_incident] at hj
  have hin := isInside_induceEdge (G := G) (U := G.verts.erase a) j
  set e := G.induceEdge (G.verts.erase a) j
  rcases hj with h | h
  · refine ⟨(G.ends e).2, ⟨e, Or.inl (Prod.ext h rfl)⟩, fun h' ↦ ?_⟩
    have := ((hG.1.mem_erase_iff).1 hin.2).1
    exact this h'
  · refine ⟨(G.ends e).1, ⟨e, Or.inr (Prod.ext rfl h)⟩, fun h' ↦ ?_⟩
    have := ((hG.1.mem_erase_iff).1 hin.1).1
    exact this h'

/-- A spanning closed walk of `W` bounds the cost of the empty prescription. -/
theorem cW_nil_le_of_cycle (hG : G.WF) {W vs : List ℕ} {a : ℕ} (hne : vs ≠ [])
    (hch : vs.IsChain G.Adj) (hvs : vs ⊆ W) (hcov : ∀ v ∈ W, v ∈ vs) (ha : vs.head? = some a)
    (hb : vs.getLast? = some a) : G.cW W [] ≤ vs.length - 1 := by
  have := cW_le_extend (m := 0) (L := []) hG (fun e he ↦ absurd he (lt_irrefl 0)) hne hch
    hvs (fun v hv ↦ ⟨v, hcov v hv, Linked.refl _ _⟩) (fun v _ ↦ by
      rw [ha, hb, degOf_zero]
      by_cases h : a = v <;> simp [h])
  simpa using this

/-- An edge incident with two distinct vertices joins them. -/
theorem adj_of_incident {e : G.Edge} {u v : ℕ} (hu : G.Incident e u) (hv : G.Incident e v)
    (huv : u ≠ v) : G.Adj u v := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact absurd (hu.symm.trans hv) huv
  · exact ⟨e, Or.inl (Prod.ext hu hv)⟩
  · exact ⟨e, Or.inr (Prod.ext hv hu)⟩
  · exact absurd (hu.symm.trans hv) huv

/-- **Three pairwise nonadjacent vertices of `W` outside `∂W`** force size at least `6` on an
admissible multiset: each has even positive degree, and no edge meets two of them. -/
theorem six_le_size {W : List ℕ} {m : G.Edge → ℕ} (hm : EllAdm G W m) {u v w : ℕ} (hu : u ∈ W)
    (hv : v ∈ W) (hw : w ∈ W) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a1 : ¬ G.Adj u v)
    (a2 : ¬ G.Adj u w) (a3 : ¬ G.Adj v w) (hub : u ∉ G.bdry W) (hvb : v ∉ G.bdry W)
    (hwb : w ∉ G.bdry W) : 6 ≤ G.size m := by
  have two : ∀ x ∈ W, x ∉ G.bdry W → 2 ≤ G.degOf m x := by
    intro x hx hxb
    obtain ⟨b, hb, hl⟩ := hm.2.2 x hx
    have hxb' : x ≠ b := fun h ↦ hxb (h ▸ hb)
    obtain ⟨e, he, hinc⟩ := hl.exists_incident_of_ne hxb'
    have h1 : 1 ≤ G.degOf m x := le_trans he (le_degOf m hinc)
    have h2 : G.degOf m x % 2 ≠ 1 := fun h ↦ hxb (hm.2.1 x hx h)
    omega
  have hsum : G.degOf m u + G.degOf m v + G.degOf m w ≤ G.size m := by
    unfold degOf size
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    by_cases h1 : G.Incident e u <;> by_cases h2 : G.Incident e v <;>
      by_cases h3 : G.Incident e w <;> simp only [h1, h2, h3, ↓reduceIte] <;> try omega
    all_goals first
      | exact absurd (adj_of_incident h1 h2 huv) a1
      | exact absurd (adj_of_incident h1 h3 huw) a2
      | exact absurd (adj_of_incident h2 h3 hvw) a3
  have := two u hu hub
  have := two v hv hvb
  have := two w hw hwb
  omega

/-- **The lone doubled pendant edge on a square** (Lemma 8.14 with the piece the unit
alone): `W = {z, b₀, b₁, b₂, b₃}` with the square `b₀ b₁ b₂ b₃`, `z` adjacent to `b₀` and not a
port, the ports an opposite pair of the square, and both `∅` and the pair of ports costing `6`,
contradicts the reduction. -/
theorem lone_false {K : ℕ} {W : List ℕ} (S : Setup K G W 6) {z b0 b1 b2 b3 : ℕ}
    (hW : ∀ v, v ∈ W ↔ v = z ∨ v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b3)
    (hd : [z, b0, b1, b2, b3].Nodup) (h01 : G.Adj b0 b1) (h12 : G.Adj b1 b2)
    (h23 : G.Adj b2 b3) (h30 : G.Adj b3 b0) (hz0 : G.Adj z b0) (hzb : z ∉ G.bdry W)
    (h0 : 6 ≤ G.cW W [])
    (hp : ((∀ v ∈ G.bdry W, v = b0 ∨ v = b2) ∧ 6 ≤ G.cW W [b0, b2]) ∨
      ((∀ v ∈ G.bdry W, v = b1 ∨ v = b3) ∧ 6 ≤ G.cW W [b1, b3])) : False := by
  have hG := S.wf
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hd
  obtain ⟨⟨hz0', hz1', hz2', hz3'⟩, ⟨h01', h02', h03'⟩, ⟨h12', h13'⟩, h23'⟩ := hd
  have mem : ∀ l : List ℕ, (∀ v ∈ l, v = z ∨ v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b3) → l ⊆ W :=
    fun l h v hv ↦ (hW v).2 (h v hv)
  have cyc : ∀ l : List ℕ, l ≠ [] → l.IsChain G.Adj →
      (∀ v ∈ l, v = z ∨ v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b3) →
      (∀ v, v = z ∨ v = b0 ∨ v = b1 ∨ v = b2 ∨ v = b3 → v ∈ l) →
      ∀ a, l.head? = some a → l.getLast? = some a → G.cW W [] ≤ l.length - 1 :=
    fun l hne hch hs hc a ha hb ↦ cW_nil_le_of_cycle hG hne hch (mem l hs)
      (fun v hv ↦ hc v ((hW v).1 hv)) ha hb
  obtain ⟨y, hy, hyW⟩ := S.out
  have hzW : z ∈ W := (hW z).2 (Or.inl rfl)
  have hb0W : b0 ∈ W := (hW b0).2 (Or.inr (Or.inl rfl))
  obtain ⟨u, hzu, hu0⟩ := exists_adj_ne S.red (S.sub hzW) (S.sub hb0W) hy hz0'
    (fun h ↦ hyW (h ▸ hb0W)) (fun h ↦ hyW (h ▸ hzW))
  have huW := mem_of_adj_not_bdry hzW hzb hzu
  have huz := adj_ne hG hzu
  by_cases hz1 : G.Adj z b1
  · have := cyc [z, b1, b2, b3, b0, z] (by simp)
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hz1, h12, h23, h30, hz0.symm⟩)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto) z rfl rfl
    simp at this
    omega
  by_cases hz3 : G.Adj z b3
  · have := cyc [z, b3, b2, b1, b0, z] (by simp)
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨hz3, h23.symm, h12.symm, h01.symm, hz0.symm⟩)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto) z rfl rfl
    simp at this
    omega
  have hz2 : G.Adj z b2 := by
    rcases (hW u).1 huW with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl huz
    · exact absurd rfl hu0
    · exact absurd hzu hz1
    · exact hzu
    · exact absurd hzu hz3
  rcases hp with ⟨hb, h2⟩ | ⟨hb, h2⟩
  · by_cases h13 : G.Adj b1 b3
    · have := cyc [b0, b1, b3, b2, z, b0] (by simp)
        (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
            exact ⟨h01, h13, h23.symm, hz2.symm, hz0⟩)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto) b0 rfl rfl
      simp at this
      omega
    · obtain ⟨m, hm, hsize⟩ := S.exists_min h0 (by norm_num)
      have h6 := six_le_size hm hzW ((hW b1).2 (by tauto)) ((hW b3).2 (by tauto)) hz1' hz3'
        h13' hz1 hz3 h13 hzb
        (fun h ↦ by rcases hb b1 h with h | h <;> [exact h01' h.symm; exact h12' h])
        (fun h ↦ by rcases hb b3 h with h | h <;> [exact h03' h.symm; exact h23' h.symm])
      exact S.false_of_le (by omega)
  · have := cW_pair_le_of_cover (vs := [b1, b0, z, b2, b3]) hG (by simp)
      (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
          exact ⟨h01.symm, hz0.symm, hz2, h23⟩)
      (mem _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto))
      (fun v hv ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rcases (hW v).1 hv with h | h | h | h | h <;> simp [h])
      rfl rfl h13'
    simp at this
    omega

end GraphicTSP.Mass.SmallCfg
