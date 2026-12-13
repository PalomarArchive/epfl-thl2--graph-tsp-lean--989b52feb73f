module

public import GraphicTSP.Found.Graph.Defs

/-!
# Multigraphs: basic lemmas

Elementary facts about the shared definitions of `Found/Graph/Defs.lean`.

* **Well-formedness**: the ends of an edge of a well-formed graph are two distinct vertices of
  the graph (`WF.fst_mem`, `WF.snd_mem`, `WF.fst_ne_snd`, `WF.mem_of_incident`).
* **Connectivity**: `Linked S` is an equivalence relation (`equivalence_linked`) containing the
  edges in `S` in both directions (`linked_ends`, `linked_ends'`) and monotone in `S`
  (`Linked.mono`, `ConnectedBy.mono`). A property that does not change along the edges in `S`
  does not change along `Linked S` (`Linked.iff_of_forall`); so two distinct linked vertices need
  an edge of `S` at the first one (`Linked.exists_incident_of_ne`).
* **Degrees and sizes** of multisets of edges: `degOf` and `size` are additive and monotone
  (`degOf_add`, `degOf_smul`, `degOf_mono`, `size_add`, ...); `degOf m v = 0` exactly when `m`
  vanishes on the edges at `v` (`degOf_eq_zero_iff`); a multiset with multiplicities at most `c`
  has degree at most `deg v * c` (`degOf_le_deg_mul`, `degOf_le_deg_mul_sup`); and the
  **handshake identity** `∑ v ∈ verts, degOf m v = 2 * size m` for a well-formed graph
  (`sum_degOf`, `sum_map_degOf`).
* **Tours**: `tsp_le` and, when some tour exists, a tour of size `tsp` (`exists_isTour_size_eq`).
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-! ### Edges and well-formedness -/

/-- The ends of an edge form an entry of the edge list. -/
theorem ends_mem (e : G.Edge) : G.ends e ∈ G.edges := List.get_mem _ _

/-- `e` is incident with `v` when one of its ends is `v`. -/
theorem incident_iff {e : G.Edge} {v : ℕ} :
    G.Incident e v ↔ (G.ends e).1 = v ∨ (G.ends e).2 = v := Iff.rfl

/-- A well-formed graph lists each vertex once. -/
theorem WF.nodup (hG : G.WF) : G.verts.Nodup := hG.1

/-- The first end of an edge of a well-formed graph is a vertex. -/
theorem WF.fst_mem (hG : G.WF) (e : G.Edge) : (G.ends e).1 ∈ G.verts :=
  (hG.2 _ (G.ends_mem e)).1

/-- The second end of an edge of a well-formed graph is a vertex. -/
theorem WF.snd_mem (hG : G.WF) (e : G.Edge) : (G.ends e).2 ∈ G.verts :=
  (hG.2 _ (G.ends_mem e)).2.1

/-- A well-formed graph has no loops. -/
theorem WF.fst_ne_snd (hG : G.WF) (e : G.Edge) : (G.ends e).1 ≠ (G.ends e).2 :=
  (hG.2 _ (G.ends_mem e)).2.2

/-- A vertex incident with an edge of a well-formed graph is a vertex of the graph. -/
theorem WF.mem_of_incident (hG : G.WF) {e : G.Edge} {v : ℕ} (h : G.Incident e v) :
    v ∈ G.verts := by
  rcases h with h | h
  · exact h ▸ hG.fst_mem e
  · exact h ▸ hG.snd_mem e

/-! ### Connectivity -/

/-- `Linked S` is an equivalence relation. -/
theorem equivalence_linked (S : G.Edge → Prop) : Equivalence (G.Linked S) :=
  Relation.EqvGen.equivalence _

/-- Every vertex is linked to itself. -/
theorem Linked.refl (S : G.Edge → Prop) (u : ℕ) : G.Linked S u u :=
  Relation.EqvGen.refl u

/-- `Linked S` is symmetric. -/
theorem Linked.symm {S : G.Edge → Prop} {u v : ℕ} (h : G.Linked S u v) : G.Linked S v u :=
  Relation.EqvGen.symm _ _ h

/-- `Linked S` is transitive. -/
theorem Linked.trans {S : G.Edge → Prop} {u v w : ℕ} (h₁ : G.Linked S u v)
    (h₂ : G.Linked S v w) : G.Linked S u w :=
  Relation.EqvGen.trans _ _ _ h₁ h₂

/-- The ends of an edge in `S` are linked by `S`. -/
theorem linked_ends {S : G.Edge → Prop} {e : G.Edge} (he : S e) :
    G.Linked S (G.ends e).1 (G.ends e).2 :=
  Relation.EqvGen.rel _ _ ⟨e, he, rfl⟩

/-- The ends of an edge in `S` are linked by `S`, in the other order. -/
theorem linked_ends' {S : G.Edge → Prop} {e : G.Edge} (he : S e) :
    G.Linked S (G.ends e).2 (G.ends e).1 :=
  (linked_ends he).symm

/-- `Linked S` is monotone in `S`. -/
theorem Linked.mono {S T : G.Edge → Prop} (hST : ∀ e, S e → T e) {u v : ℕ}
    (h : G.Linked S u v) : G.Linked T u v :=
  Relation.EqvGen.mono (fun _ _ ⟨e, he, hends⟩ ↦ ⟨e, hST e he, hends⟩) _ _ h

/-- `ConnectedBy S` is monotone in `S`. -/
theorem ConnectedBy.mono {S T : G.Edge → Prop} (hST : ∀ e, S e → T e)
    (h : G.ConnectedBy S) : G.ConnectedBy T :=
  fun u hu v hv ↦ (h u hu v hv).mono hST

/-- A property of vertices that agrees at the two ends of every edge in `S` agrees at any two
vertices linked by `S`. -/
theorem Linked.iff_of_forall {S : G.Edge → Prop} {P : ℕ → Prop}
    (hP : ∀ e, S e → (P (G.ends e).1 ↔ P (G.ends e).2)) {u v : ℕ} (h : G.Linked S u v) :
    P u ↔ P v := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    have := hP e he
    rwa [hends] at this
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two distinct vertices linked by `S` need an edge in `S` at the first one. -/
theorem Linked.exists_incident_of_ne {S : G.Edge → Prop} {u v : ℕ} (h : G.Linked S u v)
    (huv : u ≠ v) : ∃ e, S e ∧ G.Incident e u := by
  by_contra hno
  have key := h.iff_of_forall (P := fun x ↦ x = u) fun e he ↦ by
    have : ¬ G.Incident e u := fun hi ↦ hno ⟨e, he, hi⟩
    simp only [incident_iff, not_or] at this
    exact iff_of_false this.1 this.2
  exact huv (key.1 rfl).symm

/-! ### Degrees -/

/-- The empty multiset has degree `0` everywhere. -/
@[simp] theorem degOf_zero (v : ℕ) : G.degOf 0 v = 0 := by
  simp [degOf]

/-- `degOf` is additive in the multiset. -/
theorem degOf_add (m₁ m₂ : G.Edge → ℕ) (v : ℕ) :
    G.degOf (m₁ + m₂) v = G.degOf m₁ v + G.degOf m₂ v := by
  unfold degOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- `degOf` commutes with scaling the multiset. -/
theorem degOf_smul (c : ℕ) (m : G.Edge → ℕ) (v : ℕ) : G.degOf (c • m) v = c * G.degOf m v := by
  unfold degOf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs <;> simp

/-- `degOf` is monotone in the multiset. -/
theorem degOf_mono {m₁ m₂ : G.Edge → ℕ} (h : m₁ ≤ m₂) (v : ℕ) :
    G.degOf m₁ v ≤ G.degOf m₂ v :=
  Finset.sum_le_sum fun e _ ↦ by split_ifs <;> simp [h e]

/-- An edge at `v` contributes its multiplicity to the degree of `v`. -/
theorem le_degOf (m : G.Edge → ℕ) {e : G.Edge} {v : ℕ} (h : G.Incident e v) :
    m e ≤ G.degOf m v := by
  unfold degOf
  have := Finset.single_le_sum (f := fun e ↦ if G.Incident e v then m e else 0)
    (s := Finset.univ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
  simpa only [h, ite_true] using this

/-- The degree of `v` vanishes exactly when every edge at `v` has multiplicity `0`. -/
theorem degOf_eq_zero_iff {m : G.Edge → ℕ} {v : ℕ} :
    G.degOf m v = 0 ↔ ∀ e, G.Incident e v → m e = 0 := by
  unfold degOf
  rw [Finset.sum_eq_zero_iff]
  refine forall_congr' fun e ↦ ?_
  by_cases he : G.Incident e v <;> simp [he]

/-- In a well-formed graph, a number that is not a vertex has degree `0`. -/
theorem degOf_eq_zero_of_not_mem (hG : G.WF) (m : G.Edge → ℕ) {v : ℕ} (hv : v ∉ G.verts) :
    G.degOf m v = 0 :=
  degOf_eq_zero_iff.2 fun _ he ↦ absurd (hG.mem_of_incident he) hv

/-- The degree of a single edge `e₀`. -/
theorem degOf_indicator (e₀ : G.Edge) (v : ℕ) :
    G.degOf (fun e ↦ if e = e₀ then 1 else 0) v = if G.Incident e₀ v then 1 else 0 := by
  unfold degOf
  rw [Finset.sum_eq_single e₀ (fun e _ he ↦ by simp [he]) (by simp)]
  simp

/-- In a well-formed graph, the edge `e₀` contributes one to the degree of each of its ends. -/
theorem WF.ite_incident (hG : G.WF) (e₀ : G.Edge) (v : ℕ) :
    (if G.Incident e₀ v then 1 else 0) =
      (if (G.ends e₀).1 = v then 1 else 0) + (if (G.ends e₀).2 = v then 1 else 0) := by
  have hne := hG.fst_ne_snd e₀
  by_cases h₁ : (G.ends e₀).1 = v <;> by_cases h₂ : (G.ends e₀).2 = v
  · exact absurd (h₁.trans h₂.symm) hne
  all_goals simp [incident_iff, h₁, h₂]

/-- The degree is the degree of the multiset with every multiplicity `1`. -/
theorem deg_eq_degOf_one (v : ℕ) : G.deg v = G.degOf 1 v := by
  unfold deg degOf
  rw [Finset.card_filter]
  rfl

/-- A multiset with multiplicities at most `c` has degree at most `deg v * c`. -/
theorem degOf_le_deg_mul {m : G.Edge → ℕ} {c : ℕ} (h : ∀ e, m e ≤ c) (v : ℕ) :
    G.degOf m v ≤ G.deg v * c := by
  calc G.degOf m v ≤ G.degOf (c • 1) v := degOf_mono (fun e ↦ by simpa using h e) v
    _ = G.deg v * c := by rw [degOf_smul, ← deg_eq_degOf_one, mul_comm]

/-- The degree of a multiset is at most the degree times the largest multiplicity. -/
theorem degOf_le_deg_mul_sup (m : G.Edge → ℕ) (v : ℕ) :
    G.degOf m v ≤ G.deg v * Finset.univ.sup m :=
  degOf_le_deg_mul (fun _ ↦ Finset.le_sup (Finset.mem_univ _)) v

/-! ### Sizes -/

/-- The empty multiset has size `0`. -/
@[simp] theorem size_zero : G.size 0 = 0 := by
  simp [size]

/-- `size` is additive. -/
theorem size_add (m₁ m₂ : G.Edge → ℕ) : G.size (m₁ + m₂) = G.size m₁ + G.size m₂ := by
  simp [size, Finset.sum_add_distrib]

/-- `size` commutes with scaling the multiset. -/
theorem size_smul (c : ℕ) (m : G.Edge → ℕ) : G.size (c • m) = c * G.size m := by
  simp [size, Finset.mul_sum]

/-- `size` is monotone in the multiset. -/
theorem size_mono {m₁ m₂ : G.Edge → ℕ} (h : m₁ ≤ m₂) : G.size m₁ ≤ G.size m₂ :=
  Finset.sum_le_sum fun e _ ↦ h e

/-- Each multiplicity is at most the size. -/
theorem le_size (m : G.Edge → ℕ) (e : G.Edge) : m e ≤ G.size m :=
  Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)

/-- The size vanishes exactly for the empty multiset. -/
theorem size_eq_zero_iff {m : G.Edge → ℕ} : G.size m = 0 ↔ ∀ e, m e = 0 := by
  simp [size, Finset.sum_eq_zero_iff]

/-- The size of the single edge `e₀`. -/
theorem size_indicator (e₀ : G.Edge) : G.size (fun e ↦ if e = e₀ then 1 else 0) = 1 := by
  simp [size]

/-- **Handshake identity**: in a well-formed graph the degrees of a multiset of edges add up to
twice its size. -/
theorem sum_degOf (hG : G.WF) (m : G.Edge → ℕ) :
    ∑ v ∈ G.verts.toFinset, G.degOf m v = 2 * G.size m := by
  unfold degOf size
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsplit : ∀ v, (if G.Incident e v then m e else 0) =
      (if (G.ends e).1 = v then m e else 0) + (if (G.ends e).2 = v then m e else 0) := by
    intro v
    have := hG.ite_incident e v
    split_ifs at this ⊢ <;> omega
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, List.mem_toFinset,
    hG.fst_mem e, hG.snd_mem e, ite_true]
  omega

/-- The handshake identity, summing over the list of vertices. -/
theorem sum_map_degOf (hG : G.WF) (m : G.Edge → ℕ) :
    (G.verts.map (G.degOf m)).sum = 2 * G.size m := by
  rw [← List.sum_toFinset _ hG.nodup, sum_degOf hG]

/-! ### Tours -/

/-- The least size of a tour is at most the size of any tour. -/
theorem tsp_le {m : G.Edge → ℕ} (hm : G.IsTour m) : G.tsp ≤ G.size m :=
  Nat.sInf_le ⟨m, hm, rfl⟩

/-- If some tour exists, some tour has size `tsp`. -/
theorem exists_isTour_size_eq (h : ∃ m, G.IsTour m) : ∃ m, G.IsTour m ∧ G.size m = G.tsp := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm', hsize⟩ := Nat.sInf_mem (s := {k | ∃ m, G.IsTour m ∧ G.size m = k})
    ⟨_, m, hm, rfl⟩
  exact ⟨m', hm', hsize⟩

end MGraph

end GraphicTSP
