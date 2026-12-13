module

public import GraphicTSP.Reduce.Spec

/-!
# Transport between multigraphs, joins, and counting (toolkit of the reduction)

The reduction (§3) moves multisets of edges between a graph `G`, its induced subgraphs
`G.induce U` and its contractions. This file collects the generic tools, in the namespace
`GraphicTSP.Reduce` (local helpers).

* **Linkage along a vertex map** (`linked_map`): if every edge of `S` is sent by a vertex map `f`
  to two vertices linked by `T`, then `f` sends `S`-linked vertices to `T`-linked vertices. This is
  the single transport lemma used for induced subgraphs and contractions. `linked_restrict`: a
  linkage only needs the edges inside the class of its ends.
* **Pushforward along a map of edges** (`pushE ι m`): the multiset on `G` obtained from a multiset
  `m` on `H` by sending each edge `j` to `ι j`. Sums, sizes and degrees are computed through `ι`
  (`sum_mul_pushE`, `size_pushE`, `degOf_pushE`); for injective `ι` the pushforward takes the
  value `m j` at `ι j` and vanishes elsewhere.
* **Induced subgraphs**: `indE U j`, the edge of `G` behind edge `j` of `G.induce U`, with the
  same ends; the edges of the form `indE U j` are exactly those inside `U`. A multiset of `G`
  inside `U` restricts to `G.induce U` (`restr`) and pushes back (`pushE_restr`); `liftSol` is the
  pushforward (`mult_liftSol`). Linkage, degrees and sizes transfer both ways.
* **Joins** (`exists_join`): for an even list `X` of vertices linked pairwise by `S`, some multiset
  supported on `S` has odd degree exactly at `X`.
* **Counting**: odd vertices come in even number (`even_length_filter_odd`, the handshake
  identity), `card_le_numComponents_add_size` (Kruskal: `n ≤ c(F) + |F|`) and
  `numComponents_le_of_linked` (components meeting a set).
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

/-! ### Linkage -/

section Linkage

variable {G H : MGraph}

/-- **Transport of linkage along a vertex map.** If every edge of `S` is sent by `f` to two
vertices linked by `T` in `H`, then `f` sends vertices linked by `S` in `G` to vertices linked by
`T` in `H`. -/
theorem linked_map (f : ℕ → ℕ) {S : G.Edge → Prop} {T : H.Edge → Prop}
    (h : ∀ e, S e → H.Linked T (f (G.ends e).1) (f (G.ends e).2)) {u v : ℕ}
    (huv : G.Linked S u v) : H.Linked T (f u) (f v) := by
  induction huv with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    have := h e he
    rwa [hends] at this
  | refl => exact Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Transport of linkage with the identity map. -/
theorem linked_transfer {S : G.Edge → Prop} {T : H.Edge → Prop}
    (h : ∀ e, S e → H.Linked T (G.ends e).1 (G.ends e).2) {u v : ℕ}
    (huv : G.Linked S u v) : H.Linked T u v :=
  linked_map id h huv

/-- **Restriction to a class**: a linkage by `S` uses only edges of `S` whose first end is linked
to its start. -/
theorem linked_restrict {S : G.Edge → Prop} {u v : ℕ} (h : G.Linked S u v) :
    G.Linked (fun e ↦ S e ∧ G.Linked S u (G.ends e).1) u v := by
  suffices key : ∀ x y, G.Linked S x y → G.Linked S u x →
      G.Linked (fun e ↦ S e ∧ G.Linked S u (G.ends e).1) x y from
    key u v h (Linked.refl _ _)
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    intro hux
    obtain ⟨e, he, hends⟩ := hxy
    have h1 : G.Linked (fun e ↦ S e ∧ G.Linked S u (G.ends e).1) (G.ends e).1 (G.ends e).2 :=
      linked_ends ⟨he, by rw [hends]; exact hux⟩
    rwa [hends] at h1
  | refl => intro _; exact Linked.refl _ _
  | symm x y hxy ih =>
    intro huy
    exact (ih (huy.trans hxy.symm)).symm
  | trans x y z hxy _ ih₁ ih₂ =>
    intro hux
    exact (ih₁ hux).trans (ih₂ (hux.trans hxy))

/-- A property preserved by the edges of `S` holds along `S`-linkage (`Linked.iff_of_forall`,
one direction). -/
theorem linked_of_preserved {S : G.Edge → Prop} {P : ℕ → Prop}
    (hP : ∀ e, S e → P (G.ends e).1 → P (G.ends e).2) (hP' : ∀ e, S e → P (G.ends e).2 →
      P (G.ends e).1) {u v : ℕ} (h : G.Linked S u v) (hu : P u) : P v :=
  (h.iff_of_forall fun e he ↦ ⟨hP e he, hP' e he⟩).1 hu

/-- Vertices linked by edges inside `U` to a vertex of `U` are in `U`. -/
theorem linked_mem_of_inside {S : G.Edge → Prop} {U : List ℕ}
    (hS : ∀ e, S e → (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U) {u v : ℕ} (h : G.Linked S u v)
    (hu : u ∈ U) : v ∈ U :=
  linked_of_preserved (fun e he _ ↦ (hS e he).2) (fun e he _ ↦ (hS e he).1) h hu

end Linkage

/-! ### Degrees modulo two -/

section Parity

variable {G : MGraph}

/-- The degree as a sum of products. -/
theorem degOf_eq_sum (m : G.Edge → ℕ) (v : ℕ) :
    G.degOf m v = ∑ e, (if G.Incident e v then 1 else 0) * m e := by
  unfold degOf
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- The parities of the degrees only depend on the parities of the multiplicities. -/
theorem degOf_mod_two_congr {m m' : G.Edge → ℕ} (h : ∀ e, m e % 2 = m' e % 2) (v : ℕ) :
    G.degOf m v % 2 = G.degOf m' v % 2 := by
  unfold degOf
  rw [Finset.sum_nat_mod, Finset.sum_nat_mod (f := fun e ↦ if G.Incident e v then m' e else 0)]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · exact h e
  · rfl

/-- `degOf` of a sum, modulo two. -/
theorem degOf_add_mod_two (m₁ m₂ : G.Edge → ℕ) (v : ℕ) :
    G.degOf (m₁ + m₂) v % 2 = (G.degOf m₁ v + G.degOf m₂ v) % 2 := by
  rw [degOf_add]

/-- A multiset inside `U` has degree `0` outside `U`. -/
theorem degOf_eq_zero_of_insideOn {m : G.Edge → ℕ} {U : List ℕ} (hm : G.InsideOn m U) {v : ℕ}
    (hv : v ∉ U) : G.degOf m v = 0 := by
  refine degOf_eq_zero_iff.2 fun e he ↦ ?_
  by_contra hne
  have := hm e (Nat.pos_of_ne_zero hne)
  rcases he with h | h
  · exact hv (h ▸ this.1)
  · exact hv (h ▸ this.2)

end Parity

/-! ### Pushforward along a map of edges -/

section Push

variable {G H : MGraph}

/-- The **pushforward** of a multiset `m` of edges of `H` along a map of edges
`ι : H.Edge → G.Edge`: each edge `j` contributes `m j` copies of `ι j`. -/
def pushE (ι : H.Edge → G.Edge) (m : H.Edge → ℕ) : G.Edge → ℕ :=
  fun e ↦ ∑ j, if ι j = e then m j else 0

/-- Weighted sums of a pushforward are computed through `ι`. -/
theorem sum_mul_pushE (ι : H.Edge → G.Edge) (m : H.Edge → ℕ) (g : G.Edge → ℕ) :
    ∑ e, g e * pushE ι m e = ∑ j, g (ι j) * m j := by
  unfold pushE
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The size of a pushforward. -/
theorem size_pushE (ι : H.Edge → G.Edge) (m : H.Edge → ℕ) : G.size (pushE ι m) = H.size m := by
  have := sum_mul_pushE ι m fun _ ↦ 1
  simpa [size] using this

/-- The degrees of a pushforward. -/
theorem degOf_pushE (ι : H.Edge → G.Edge) (m : H.Edge → ℕ) (v : ℕ) :
    G.degOf (pushE ι m) v = ∑ j, (if G.Incident (ι j) v then 1 else 0) * m j := by
  rw [degOf_eq_sum, sum_mul_pushE ι m fun e ↦ if G.Incident e v then 1 else 0]

/-- The degrees of a pushforward along a map of edges keeping the ends. -/
theorem degOf_pushE_of_ends {ι : H.Edge → G.Edge} (hι : ∀ j, G.ends (ι j) = H.ends j)
    (m : H.Edge → ℕ) (v : ℕ) : G.degOf (pushE ι m) v = H.degOf m v := by
  rw [degOf_pushE, degOf_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Incident, hι]

/-- For injective `ι`, the pushforward takes the value `m j` at `ι j`. -/
theorem pushE_apply {ι : H.Edge → G.Edge} (hι : Function.Injective ι) (m : H.Edge → ℕ)
    (j : H.Edge) : pushE ι m (ι j) = m j := by
  unfold pushE
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hι.ne hk]) (by simp)]
  simp

/-- The pushforward vanishes outside the image of `ι`. -/
theorem pushE_apply_of_not_mem {ι : H.Edge → G.Edge} (m : H.Edge → ℕ) {e : G.Edge}
    (he : ∀ j, ι j ≠ e) : pushE ι m e = 0 := by
  unfold pushE
  exact Finset.sum_eq_zero fun j _ ↦ by simp [he j]

/-- The edges used by a pushforward along an injective map. -/
theorem pos_pushE_iff {ι : H.Edge → G.Edge} (hι : Function.Injective ι) (m : H.Edge → ℕ)
    (e : G.Edge) : 0 < pushE ι m e ↔ ∃ j, ι j = e ∧ 0 < m j := by
  constructor
  · intro h
    by_cases he : ∃ j, ι j = e
    · obtain ⟨j, rfl⟩ := he
      exact ⟨j, rfl, by rwa [pushE_apply hι] at h⟩
    · simp only [not_exists] at he
      rw [pushE_apply_of_not_mem m he] at h
      exact absurd h (lt_irrefl 0)
  · rintro ⟨j, rfl, hj⟩
    rwa [pushE_apply hι]

/-- The pushforward of a sum is the sum of the pushforwards. -/
theorem pushE_add (ι : H.Edge → G.Edge) (m₁ m₂ : H.Edge → ℕ) :
    pushE ι (m₁ + m₂) = pushE ι m₁ + pushE ι m₂ := by
  funext e
  simp only [pushE, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

end Push

/-! ### Induced subgraphs -/

section Induce

variable {G : MGraph} {U : List ℕ}

/-- The edges of `G` with both ends in `U`. -/
def Inside (G : MGraph) (U : List ℕ) (e : G.Edge) : Prop :=
  (G.ends e).1 ∈ U ∧ (G.ends e).2 ∈ U

instance (G : MGraph) (U : List ℕ) (e : G.Edge) : Decidable (Inside G U e) := by
  unfold Inside; infer_instance

theorem mem_insideIdx {i : ℕ} :
    i ∈ G.insideIdx U ↔ i < G.edges.length ∧ (G.edges.getD i (0, 0)).1 ∈ U ∧
      (G.edges.getD i (0, 0)).2 ∈ U := by
  simp [insideIdx]

theorem nodup_insideIdx : (G.insideIdx U).Nodup :=
  List.nodup_range.filter _

theorem lt_of_mem_insideIdx {i : ℕ} (h : i ∈ G.insideIdx U) : i < G.edges.length :=
  (mem_insideIdx.1 h).1

@[simp] theorem length_induce_edges : (G.induce U).edges.length = (G.insideIdx U).length := by
  simp [induce]

@[simp] theorem induce_verts : (G.induce U).verts = G.verts.filter (· ∈ U) := rfl

theorem mem_induce_verts {v : ℕ} : v ∈ (G.induce U).verts ↔ v ∈ G.verts ∧ v ∈ U := by
  simp [induce]

/-- The edge of `G` behind edge `j` of `G.induce U`. -/
def indE (U : List ℕ) (j : (G.induce U).Edge) : G.Edge :=
  ⟨(G.insideIdx U)[j.val]'(by simpa using j.isLt),
    lt_of_mem_insideIdx (List.getElem_mem _)⟩

theorem getD_edges_eq (e : G.Edge) : G.edges.getD e.val (0, 0) = G.ends e := by
  rw [List.getD_eq_getElem _ _ e.isLt]; rfl

/-- Edge `j` of `G.induce U` has the ends of `indE U j`. -/
theorem ends_indE (j : (G.induce U).Edge) : G.ends (indE U j) = (G.induce U).ends j := by
  have hj : j.val < (G.insideIdx U).length := by simpa using j.isLt
  change G.edges.get (indE U j) = (G.induce U).edges.get j
  simp only [List.get_eq_getElem]
  have : (G.induce U).edges[j.val] = G.edges.getD ((G.insideIdx U)[j.val]) (0, 0) := by
    simp [induce]
  rw [this, ← List.getD_eq_getElem _ (0, 0)]
  rfl

theorem indE_injective : Function.Injective (indE (G := G) U) := by
  intro j k h
  have h' : (G.insideIdx U)[j.val]'(by simpa using j.isLt) =
      (G.insideIdx U)[k.val]'(by simpa using k.isLt) := congrArg Fin.val h
  exact Fin.ext ((List.Nodup.getElem_inj_iff nodup_insideIdx).1 h')

/-- The edges of the form `indE U j` are exactly the edges inside `U`. -/
theorem exists_indE_iff (e : G.Edge) : (∃ j, indE U j = e) ↔ Inside G U e := by
  constructor
  · rintro ⟨j, rfl⟩
    have := (mem_insideIdx (G := G) (U := U)).1 (List.getElem_mem (l := G.insideIdx U)
      (by simpa using j.isLt))
    have h2 : G.edges.getD (G.insideIdx U)[j.val] (0, 0) = G.ends (indE U j) :=
      getD_edges_eq (indE U j)
    rw [h2] at this
    exact this.2
  · intro he
    have hmem : e.val ∈ G.insideIdx U :=
      mem_insideIdx.2 ⟨e.isLt, by rw [getD_edges_eq]; exact he⟩
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨i, by simpa using hi⟩, Fin.ext hie⟩

theorem inside_indE (j : (G.induce U).Edge) : Inside G U (indE U j) :=
  (exists_indE_iff _).1 ⟨j, rfl⟩

/-- The restriction of a multiset of `G` to `G.induce U`. -/
def restr (U : List ℕ) (m : G.Edge → ℕ) : (G.induce U).Edge → ℕ := fun j ↦ m (indE U j)

/-- A multiset inside `U` is the pushforward of its restriction. -/
theorem pushE_restr {m : G.Edge → ℕ} (hm : G.InsideOn m U) :
    pushE (indE U) (restr U m) = m := by
  funext e
  by_cases he : ∃ j, indE U j = e
  · obtain ⟨j, rfl⟩ := he
    exact pushE_apply indE_injective _ j
  · simp only [not_exists] at he
    rw [pushE_apply_of_not_mem _ he]
    by_contra hne
    exact (not_exists.2 he) ((exists_indE_iff e).2 (hm e (Nat.pos_of_ne_zero (Ne.symm hne))))

/-- Pushforwards from `G.induce U` live inside `U`. -/
theorem insideOn_pushE (m : (G.induce U).Edge → ℕ) : G.InsideOn (pushE (indE U) m) U := by
  intro e he
  obtain ⟨j, rfl, -⟩ := (pos_pushE_iff indE_injective m e).1 he
  exact inside_indE j

/-- Degrees of a pushforward from `G.induce U`. -/
theorem degOf_pushE_indE (m : (G.induce U).Edge → ℕ) (v : ℕ) :
    G.degOf (pushE (indE U) m) v = (G.induce U).degOf m v :=
  degOf_pushE_of_ends ends_indE m v

/-- Degrees of a restriction. -/
theorem degOf_restr {m : G.Edge → ℕ} (hm : G.InsideOn m U) (v : ℕ) :
    (G.induce U).degOf (restr U m) v = G.degOf m v := by
  rw [← degOf_pushE_indE, pushE_restr hm]

/-- Size of a restriction. -/
theorem size_restr {m : G.Edge → ℕ} (hm : G.InsideOn m U) :
    (G.induce U).size (restr U m) = G.size m := by
  rw [← size_pushE (indE U), pushE_restr hm]

/-- Linkage in `G.induce U` gives linkage in `G`. -/
theorem linked_of_induce {T : (G.induce U).Edge → Prop} {S : G.Edge → Prop}
    (h : ∀ j, T j → S (indE U j)) {u v : ℕ} (huv : (G.induce U).Linked T u v) :
    G.Linked S u v :=
  linked_transfer (fun j hj ↦ by rw [← ends_indE]; exact linked_ends (h j hj)) huv

/-- Linkage in `G` by edges inside `U` gives linkage in `G.induce U`. -/
theorem linked_induce_of {S : G.Edge → Prop} {T : (G.induce U).Edge → Prop}
    (hS : ∀ e, S e → Inside G U e) (h : ∀ j, S (indE U j) → T j) {u v : ℕ}
    (huv : G.Linked S u v) : (G.induce U).Linked T u v := by
  refine linked_transfer (fun e he ↦ ?_) huv
  obtain ⟨j, rfl⟩ := (exists_indE_iff e).2 (hS e he)
  rw [ends_indE]
  exact linked_ends (h j he)

/-- Linkage by a pushforward from `G.induce U`. -/
theorem linked_pushE_iff (m : (G.induce U).Edge → ℕ) {u v : ℕ} :
    G.Linked (fun e ↦ 0 < pushE (indE U) m e) u v ↔ (G.induce U).Linked (fun j ↦ 0 < m j) u v := by
  constructor
  · refine linked_induce_of (fun e he ↦ insideOn_pushE m e he) fun j hj ↦ ?_
    rwa [pushE_apply indE_injective] at hj
  · refine linked_of_induce fun j hj ↦ ?_
    rwa [pushE_apply indE_injective]

/-- Linkage by a restriction. -/
theorem linked_restr_iff {m : G.Edge → ℕ} (hm : G.InsideOn m U) {u v : ℕ} :
    (G.induce U).Linked (fun j ↦ 0 < restr U m j) u v ↔ G.Linked (fun e ↦ 0 < m e) u v := by
  conv_rhs => rw [← pushE_restr hm]
  exact (linked_pushE_iff _).symm

/-- `liftSol` is the pushforward of a solution of the induced subgraph whose list is not longer
than the edge list of the induced subgraph. -/
theorem mult_liftSol {l : List ℕ} (hl : l.length ≤ (G.insideIdx U).length) :
    G.mult (G.liftSol U l) = pushE (indE U) ((G.induce U).mult l) := by
  funext e
  have hget : G.mult (G.liftSol U l) e = l.getD ((G.insideIdx U).idxOf e.val) 0 := by
    simp [mult, liftSol, List.getD_eq_getElem?_getD, e.isLt]
  rw [hget]
  by_cases he : ∃ j, indE U j = e
  · obtain ⟨j, rfl⟩ := he
    rw [pushE_apply indE_injective]
    have : (G.insideIdx U).idxOf (indE U j).val = j.val :=
      nodup_insideIdx.idxOf_getElem _ _
    rw [this]
    rfl
  · simp only [not_exists] at he
    rw [pushE_apply_of_not_mem _ he]
    have hnot : e.val ∉ G.insideIdx U := by
      intro hmem
      obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hmem
      exact he ⟨i, by simpa using hi⟩ (Fin.ext hie)
    rw [List.idxOf_eq_length hnot, List.getD_eq_default _ _ (by omega)]

/-- An induced subgraph of a well-formed graph is well formed. -/
theorem wf_induce (hG : G.WF) : (G.induce U).WF := by
  refine ⟨hG.nodup.filter _, fun p hp ↦ ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hp
  have h := inside_indE (G := G) (U := U) j
  have hends : G.ends (indE U j) = (G.induce U).edges.get j := ends_indE (G := G) (U := U) j
  refine ⟨?_, ?_, ?_⟩
  · exact mem_induce_verts.2 ⟨by rw [← hends]; exact hG.fst_mem _, by rw [← hends]; exact h.1⟩
  · exact mem_induce_verts.2 ⟨by rw [← hends]; exact hG.snd_mem _, by rw [← hends]; exact h.2⟩
  · rw [← hends]; exact hG.fst_ne_snd _

/-- The number of vertices of an induced subgraph. -/
theorem card_induce (hG : G.verts.Nodup) (hU : U.Nodup) (hUV : U ⊆ G.verts) :
    (G.induce U).card = U.length := by
  unfold card
  rw [induce_verts]
  refine ((List.perm_ext_iff_of_nodup (hG.filter _) hU).2 fun v ↦ ?_).length_eq
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hUV h, h⟩⟩

/-- `ConnSet` in terms of linkage in `G` by the edges inside `U`. -/
theorem connSet_iff (hUV : U ⊆ G.verts) :
    G.ConnSet U ↔ U ≠ [] ∧ ∀ u ∈ U, ∀ v ∈ U, G.Linked (Inside G U) u v := by
  unfold ConnSet MGraph.IsConnected ConnectedBy
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · exact linked_of_induce (fun j _ ↦ inside_indE j)
      (h u (mem_induce_verts.2 ⟨hUV hu, hu⟩) v (mem_induce_verts.2 ⟨hUV hv, hv⟩))
  · exact linked_induce_of (fun _ h ↦ h) (fun _ _ ↦ trivial)
      (h u (mem_induce_verts.1 hu).2 v (mem_induce_verts.1 hv).2)

end Induce

/-! ### Joins -/

section Joins

variable {G : MGraph}

/-- The parity function of the pair `{u, v}`. -/
def pairPar (u v z : ℕ) : ℕ := ((if z = u then 1 else 0) + (if z = v then 1 else 0)) % 2

/-- **A path as a parity correction**: linked vertices `u`, `v` are the odd vertices (when
distinct) of some multiset supported on the linking edges. -/
theorem exists_parity_of_linked {S : G.Edge → Prop} {u v : ℕ} (h : G.Linked S u v) :
    ∃ m : G.Edge → ℕ, (∀ e, 0 < m e → S e) ∧ ∀ z, G.degOf m z % 2 = pairPar u v z := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    by_cases hxy' : x = y
    · subst hxy'
      refine ⟨0, fun e he ↦ absurd he (lt_irrefl 0), fun z ↦ ?_⟩
      simp only [degOf_zero, pairPar]
      split_ifs <;> simp
    · refine ⟨fun f ↦ if f = e then 1 else 0, fun f hf ↦ ?_, fun z ↦ ?_⟩
      · by_cases hfe : f = e
        · exact hfe ▸ he
        · simp [hfe] at hf
      · simp only [degOf_indicator, incident_iff, hends, pairPar]
        by_cases h1 : x = z <;> by_cases h2 : y = z
        · exact absurd (h1.trans h2.symm) hxy'
        all_goals simp [h1, h2, eq_comm]
  | refl x =>
    refine ⟨0, fun e he ↦ absurd he (lt_irrefl 0), fun z ↦ ?_⟩
    simp only [degOf_zero, pairPar]
    split_ifs <;> simp
  | symm x y _ ih =>
    obtain ⟨m, hm, hpar⟩ := ih
    exact ⟨m, hm, fun z ↦ by rw [hpar, pairPar, pairPar, Nat.add_comm]⟩
  | trans x y z _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, hpar₁⟩ := ih₁
    obtain ⟨m₂, hm₂, hpar₂⟩ := ih₂
    refine ⟨m₁ + m₂, fun e he ↦ ?_, fun t ↦ ?_⟩
    · simp only [Pi.add_apply] at he
      rcases Nat.eq_zero_or_pos (m₁ e) with h0 | h0
      · exact hm₂ e (by omega)
      · exact hm₁ e h0
    · have h1 := hpar₁ t
      have h2 := hpar₂ t
      rw [degOf_add]
      unfold pairPar at h1 h2 ⊢
      generalize (if t = x then 1 else 0) = a at h1 h2 ⊢
      generalize (if t = y then 1 else 0) = b at h1 h2 ⊢
      generalize (if t = z then 1 else 0) = c at h1 h2 ⊢
      omega

/-- **Joins**: for a list `X` of distinct vertices of even length, linked pairwise by `S`, some
multiset supported on `S` has odd degree exactly at the vertices of `X`. -/
theorem exists_join {S : G.Edge → Prop} :
    ∀ (n : ℕ) (X : List ℕ), X.length = 2 * n → X.Nodup →
      (∀ x ∈ X, ∀ y ∈ X, G.Linked S x y) →
      ∃ m : G.Edge → ℕ, (∀ e, 0 < m e → S e) ∧ ∀ z, G.degOf m z % 2 = if z ∈ X then 1 else 0
  | 0, X, hX, _, _ => by
    have : X = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨0, fun e he ↦ absurd he (lt_irrefl 0), fun z ↦ by simp⟩
  | n + 1, X, hX, hnd, hlink => by
    match X, hX with
    | x :: y :: rest, hX =>
      have hlen : rest.length = 2 * n := by simp at hX; omega
      have hnd' : rest.Nodup := (hnd.sublist (List.sublist_cons_self _ _)).sublist
        (List.sublist_cons_self _ _)
      obtain ⟨m₁, hm₁, hpar₁⟩ := exists_join n rest hlen hnd' fun a ha b hb ↦
        hlink a (by simp [ha]) b (by simp [hb])
      obtain ⟨m₂, hm₂, hpar₂⟩ := exists_parity_of_linked (hlink x (by simp) y (by simp))
      refine ⟨m₁ + m₂, fun e he ↦ ?_, fun z ↦ ?_⟩
      · simp only [Pi.add_apply] at he
        rcases Nat.eq_zero_or_pos (m₁ e) with h0 | h0
        · exact hm₂ e (by omega)
        · exact hm₁ e h0
      · rw [degOf_add_mod_two, Nat.add_mod, hpar₁, hpar₂, pairPar]
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        by_cases hzx : z = x
        · subst hzx
          have : z ∉ rest := hnd.1.2
          simp [this, hnd.1.1]
        · by_cases hzy : z = y
          · subst hzy
            have : z ∉ rest := hnd.2.1
            simp [this, hzx]
          · by_cases hz : z ∈ rest <;> simp [hz, hzx, hzy]

/-- `exists_join` with an evenness hypothesis. -/
theorem exists_join' {S : G.Edge → Prop} {X : List ℕ} (hev : Even X.length) (hnd : X.Nodup)
    (hlink : ∀ x ∈ X, ∀ y ∈ X, G.Linked S x y) :
    ∃ m : G.Edge → ℕ, (∀ e, 0 < m e → S e) ∧ ∀ z, G.degOf m z % 2 = if z ∈ X then 1 else 0 := by
  obtain ⟨n, hn⟩ := hev
  exact exists_join n X (by omega) hnd hlink

end Joins

/-! ### Counting -/

section Counting

/-- The parity of a sum is the parity of the number of odd terms. -/
theorem sum_mod_two_eq (l : List ℕ) (f : ℕ → ℕ) :
    (l.map f).sum % 2 = (l.filter fun v ↦ f v % 2 = 1).length % 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    split_ifs with h
    · simp only [List.length_cons]
      simp only [decide_eq_true_eq] at h
      omega
    · simp only [decide_eq_true_eq] at h
      omega

/-- Filtering two duplicate-free lists with the same members of the filter gives lists of the
same length. -/
theorem length_filter_congr {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (p : ℕ → Bool)
    (h : ∀ v, p v = true → (v ∈ l₁ ↔ v ∈ l₂)) : (l₁.filter p).length = (l₂.filter p).length := by
  refine ((List.perm_ext_iff_of_nodup (h₁.filter _) (h₂.filter _)).2 fun v ↦ ?_).length_eq
  simp only [List.mem_filter]
  constructor
  · rintro ⟨hv, hp⟩; exact ⟨(h v hp).1 hv, hp⟩
  · rintro ⟨hv, hp⟩; exact ⟨(h v hp).2 hv, hp⟩

/-- A duplicate-free list inside another duplicate-free list, filtered: lengths compare. -/
theorem length_filter_le_of_subset {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (p : ℕ → Bool)
    (h : ∀ v ∈ l₁, p v = true → v ∈ l₂) : (l₁.filter p).length ≤ l₂.length := by
  classical
  rw [← List.toFinset_card_of_nodup (h₁.filter _)]
  refine (Finset.card_le_card fun v hv ↦ ?_).trans (List.toFinset_card_le l₂)
  simp only [List.mem_toFinset, List.mem_filter] at hv ⊢
  exact h v hv.1 hv.2

/-- The length of a duplicate-free list inside another one. -/
theorem length_le_of_subset {l₁ l₂ : List ℕ} (h₁ : l₁.Nodup) (h : l₁ ⊆ l₂) :
    l₁.length ≤ l₂.length := by
  have := length_filter_le_of_subset h₁ (fun _ ↦ true) fun v hv _ ↦ h hv
  simpa using this

/-- Splitting a filtered list by a second predicate. -/
theorem length_filter_split (l : List ℕ) (p q : ℕ → Bool) :
    (l.filter p).length = (l.filter fun v ↦ p v && q v).length +
      (l.filter fun v ↦ p v && !q v).length := by
  rw [List.length_eq_length_filter_add q, List.filter_filter, List.filter_filter]
  have h1 : (fun a ↦ q a && p a) = fun v ↦ p v && q v := funext fun v ↦ Bool.and_comm _ _
  have h2 : (fun a ↦ !q a && p a) = fun v ↦ p v && !q v := funext fun v ↦ Bool.and_comm _ _
  rw [h1, h2]

variable {G : MGraph}

/-- **The odd vertices of a multiset come in even number** (handshake). -/
theorem even_length_filter_odd (hG : G.WF) (m : G.Edge → ℕ) :
    Even (G.verts.filter fun v ↦ G.degOf m v % 2 = 1).length := by
  have h1 := sum_map_degOf hG m
  have h2 := sum_mod_two_eq G.verts (G.degOf m)
  rw [h1] at h2
  exact Nat.even_iff.2 (by omega)

/-- The odd vertices of a multiset inside `U`, counted on `U`, come in even number. -/
theorem even_length_filter_odd_of_insideOn (hG : G.WF) {m : G.Edge → ℕ} {U : List ℕ}
    (hm : G.InsideOn m U) (hU : U.Nodup) (hUV : U ⊆ G.verts) :
    Even (U.filter fun v ↦ G.degOf m v % 2 = 1).length := by
  have := even_length_filter_odd hG m
  rwa [length_filter_congr hG.nodup hU _ fun v hv ↦ ⟨fun _ ↦ by
    by_contra hvU
    rw [degOf_eq_zero_of_insideOn hm hvU] at hv
    simp at hv, fun h ↦ hUV h⟩] at this

/-- `numComponents` only depends on the linkage relation. -/
theorem numComponents_congr {S T : G.Edge → Prop} (h : ∀ u v, G.Linked S u v ↔ G.Linked T u v) :
    G.numComponents S = G.numComponents T := by
  classical
  unfold numComponents
  congr 1
  refine Finset.image_congr fun v _ ↦ ?_
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ h v x

/-- **Kruskal's count**: a well-formed graph has at most as many vertices as the components of a
multiset plus its size (`n ≤ c(F) + |F|`). -/
theorem card_le_numComponents_add_size (hG : G.WF) (m : G.Edge → ℕ) :
    G.verts.length ≤ G.numComponents (fun e ↦ 0 < m e) + G.size m := by
  classical
  set ks : List ℕ := ((List.finRange G.edges.length).filter fun e ↦ 0 < m e).map Fin.val
    with hks_def
  have hks : ∀ k ∈ ks, k < G.edges.length := by
    intro k hk
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk
    exact e.isLt
  have hmem : ∀ e : G.Edge, e.val ∈ ks ↔ 0 < m e := by
    intro e
    simp only [hks_def, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨f, hf, hfe⟩
      rwa [← Fin.ext hfe]
    · intro h
      exact ⟨e, h, rfl⟩
  obtain ⟨h1, h2, h3⟩ := kruskal_spec hG ks hks G.verts (fun _ ↦ False) isLabeling_verts
  set A := (G.kruskal G.verts ks).2
  have hsub : A.Sublist ks := kruskal_sublist _ _
  have hlink : ∀ u v, G.Linked (fun e ↦ False ∨ e.val ∈ A) u v ↔
      G.Linked (fun e ↦ 0 < m e) u v := by
    intro u v
    constructor
    · refine Linked.mono fun e he ↦ ?_
      rcases he with he | he
      · exact he.elim
      · exact (hmem e).1 (hsub.subset he)
    · exact Linked.of_forall fun e he ↦ h2 e ((hmem e).2 he)
  have hcomp : G.numComponents (fun e ↦ 0 < m e) = G.numLabels (G.kruskal G.verts ks).1 := by
    rw [← numComponents_congr hlink, numComponents_eq_numLabels h1]
  have hA : A.length ≤ ks.length := hsub.length_le
  have hks_len : ks.length ≤ G.size m := by
    have hnd : ((List.finRange G.edges.length).filter fun e ↦ 0 < m e).Nodup :=
      (List.nodup_finRange _).filter _
    rw [hks_def, List.length_map, ← List.toFinset_card_of_nodup hnd]
    have : ((List.finRange G.edges.length).filter fun e ↦ 0 < m e).toFinset =
        Finset.univ.filter fun e ↦ 0 < m e := by
      ext e; simp
    rw [this, Finset.card_filter]
    exact Finset.sum_le_sum fun e _ ↦ by split_ifs <;> omega
  rw [numLabels_verts hG] at h3
  omega

/-- **Components meeting a set**: if every vertex of `W` is linked to a vertex of `B`, the
components number at most the vertices outside `W` plus `|B|`. -/
theorem numComponents_le_of_linked (S : G.Edge → Prop) (W B : List ℕ)
    (hB : ∀ v ∈ W, ∃ b ∈ B, G.Linked S v b) :
    G.numComponents S ≤ (G.verts.filter fun v ↦ v ∉ W).length + B.length := by
  classical
  unfold numComponents
  set cls := fun v ↦ G.verts.toFinset.filter (G.Linked S v)
  have hsub : G.verts.toFinset.image cls ⊆
      (G.verts.filter fun v ↦ v ∉ W).toFinset.image cls ∪ B.toFinset.image cls := by
    intro C hC
    simp only [Finset.mem_image, List.mem_toFinset] at hC
    obtain ⟨v, hv, rfl⟩ := hC
    by_cases hvW : v ∈ W
    · obtain ⟨b, hb, hvb⟩ := hB v hvW
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨b, List.mem_toFinset.2 hb, ?_⟩)
      ext x
      simp only [cls, Finset.mem_filter]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ hvb.trans h, fun h ↦ hvb.symm.trans h⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.2
        ⟨v, List.mem_toFinset.2 (List.mem_filter.2 ⟨hv, by simpa using hvW⟩), rfl⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add ((Finset.card_image_le).trans (List.toFinset_card_le _))
    ((Finset.card_image_le).trans (List.toFinset_card_le _))

/-- The vertices outside a duplicate-free list of vertices. -/
theorem length_filter_not_mem (hG : G.verts.Nodup) {W : List ℕ} (hW : W.Nodup)
    (hWV : W ⊆ G.verts) :
    (G.verts.filter fun v ↦ v ∉ W).length + W.length = G.verts.length := by
  have h := List.length_eq_length_filter_add (l := G.verts) fun v ↦ decide (v ∉ W)
  have h2 : (G.verts.filter fun v ↦ !decide (v ∉ W)).length = W.length := by
    refine ((List.perm_ext_iff_of_nodup (hG.filter _) hW).2 fun v ↦ ?_).length_eq
    simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hWV h, h⟩⟩
  omega

end Counting

end GraphicTSP.Reduce
