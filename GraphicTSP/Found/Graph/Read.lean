module

public import GraphicTSP.Found.Graph.EulerWalk

/-!
# Reading a multigraph's lists

Computable reading functions on the lists of a multigraph `H` (`MGraph`), by edge index, as plain
list code (for polynomial-time certificates, `Found/PolyTime/Basic.lean`).

* `H.endsN i`, `H.incN i x`, `H.edgesAtN x`, `H.degN x`: the ends of the edge with index `i`,
  incidence, the indices of the edges at `x` and the degree, read from the lists
  (`degN_eq : H.degN x = H.deg x`).
* A **dart** `(i, x)` is an edge index `i` together with an end `x` of it (its *head*); its
  *tail* is the other end `H.otherN i x`, and `H.revDart (i, x) = (i, H.otherN i x)` is the
  reversed dart. `H.nextN x i` is the first edge at `x` other than `i`, and `H.stepN (i, x)`
  continues along it; at a vertex of degree two this is the only other edge (`nextN_spec`).
* In a well-formed graph: `otherN_mem`, `otherN_ne`, `otherN_otherN`, `eq_or_eq_otherN`,
  `joins_otherN`.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable (H : MGraph)

/-! ### Data -/

/-- The ends of the edge with index `i` (`(0, 0)` if there is no such edge). -/
def endsN (i : ℕ) : ℕ × ℕ := H.edges.getD i (0, 0)

/-- The edge with index `i` has `x` as an end. -/
def incN (i x : ℕ) : Bool := (H.endsN i).1 == x || (H.endsN i).2 == x

/-- The indices of the edges at `x`, in increasing order. -/
def edgesAtN (x : ℕ) : List ℕ := (List.range H.edges.length).filter fun i ↦ H.incN i x

/-- The degree of `x`, computed from the lists (`degN_eq`). -/
def degN (x : ℕ) : ℕ := (H.edgesAtN x).length

/-- The end of the edge with index `i` other than `x` (the first end if `x` is not an end). -/
def otherN (i x : ℕ) : ℕ := if (H.endsN i).1 = x then (H.endsN i).2 else (H.endsN i).1

/-- The first edge at `x` other than `i` (`i` itself if there is none). -/
def nextN (x i : ℕ) : ℕ := ((H.edgesAtN x).filter fun j ↦ j != i).headD i

/-- The reverse of the dart `d = (i, x)`: the same edge, with head the other end. -/
def revDart (d : ℕ × ℕ) : ℕ × ℕ := (d.1, H.otherN d.1 d.2)

/-- One step from the dart `d = (i, x)` (the edge `i` entering `x`) to the first edge at `x` other
than `i`, entering its other end. -/
def stepN (d : ℕ × ℕ) : ℕ × ℕ := (H.nextN d.2 d.1, H.otherN (H.nextN d.2 d.1) d.2)

variable {H}

/-! ### Edges and degrees from the lists -/

theorem endsN_eq {i : ℕ} (hi : i < H.edges.length) : H.endsN i = H.ends ⟨i, hi⟩ := by
  simp [endsN, ends, List.getD_eq_getElem?_getD, hi]

theorem incN_iff {i x : ℕ} (hi : i < H.edges.length) :
    H.incN i x = true ↔ H.Incident ⟨i, hi⟩ x := by
  simp [incN, incident_iff, endsN_eq hi]

theorem mem_edgesAtN {i x : ℕ} : i ∈ H.edgesAtN x ↔ i < H.edges.length ∧ H.incN i x = true := by
  simp [edgesAtN]

theorem nodup_edgesAtN (x : ℕ) : (H.edgesAtN x).Nodup :=
  List.nodup_range.filter _

theorem lt_of_mem_edgesAtN {i x : ℕ} (h : i ∈ H.edgesAtN x) : i < H.edges.length :=
  (mem_edgesAtN.1 h).1

theorem incN_of_mem_edgesAtN {i x : ℕ} (h : i ∈ H.edgesAtN x) :
    (H.endsN i).1 = x ∨ (H.endsN i).2 = x := by
  have := (mem_edgesAtN.1 h).2
  simpa [incN] using this

theorem mem_edgesAtN_of_incN {i x : ℕ} (hi : i < H.edges.length)
    (h : (H.endsN i).1 = x ∨ (H.endsN i).2 = x) : i ∈ H.edgesAtN x := by
  refine mem_edgesAtN.2 ⟨hi, ?_⟩
  simpa [incN] using h

/-- An edge is at both of its ends. -/
theorem mem_edgesAtN_fst {i : ℕ} (hi : i < H.edges.length) : i ∈ H.edgesAtN (H.endsN i).1 :=
  mem_edgesAtN_of_incN hi (Or.inl rfl)

theorem mem_edgesAtN_snd {i : ℕ} (hi : i < H.edges.length) : i ∈ H.edgesAtN (H.endsN i).2 :=
  mem_edgesAtN_of_incN hi (Or.inr rfl)

/-- The edge `e` is at `x` exactly when its index is in `H.edgesAtN x`. -/
theorem val_mem_edgesAtN_iff {e : H.Edge} {x : ℕ} : e.val ∈ H.edgesAtN x ↔ H.Incident e x := by
  rw [mem_edgesAtN, incN_iff e.isLt]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨e.isLt, h⟩⟩

/-- The degree computed from the lists is the degree. -/
theorem degN_eq (x : ℕ) : H.degN x = H.deg x := by
  unfold degN deg
  rw [← List.toFinset_card_of_nodup (H.nodup_edgesAtN x), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [List.mem_toFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · intro h
    exact ⟨⟨n, lt_of_mem_edgesAtN h⟩, val_mem_edgesAtN_iff.1 h, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact val_mem_edgesAtN_iff.2 he

/-! ### Other ends -/

section WF

variable (hW : H.WF)
include hW

omit hW in
theorem otherN_mem {i x : ℕ} (h : i ∈ H.edgesAtN x) : i ∈ H.edgesAtN (H.otherN i x) := by
  have hi := lt_of_mem_edgesAtN h
  unfold otherN
  split_ifs
  · exact mem_edgesAtN_snd hi
  · exact mem_edgesAtN_fst hi

theorem endsN_fst_ne_snd {i : ℕ} (hi : i < H.edges.length) : (H.endsN i).1 ≠ (H.endsN i).2 := by
  rw [endsN_eq hi]
  exact hW.fst_ne_snd _

theorem mem_verts_of_mem_edgesAtN {i x : ℕ} (h : i ∈ H.edgesAtN x) : x ∈ H.verts := by
  have hi := lt_of_mem_edgesAtN h
  rcases incN_of_mem_edgesAtN h with h' | h' <;> rw [← h', endsN_eq hi]
  · exact hW.fst_mem _
  · exact hW.snd_mem _

theorem otherN_ne {i x : ℕ} (h : i ∈ H.edgesAtN x) : H.otherN i x ≠ x := by
  have hi := lt_of_mem_edgesAtN h
  have hne := endsN_fst_ne_snd hW hi
  unfold otherN
  rcases incN_of_mem_edgesAtN h with h' | h'
  · rw [ite_eq_left h']
    exact fun h'' ↦ hne (h'.trans h''.symm)
  · rw [ite_eq_right (fun h'' ↦ hne (h''.trans h'.symm))]
    exact fun h'' ↦ hne (h''.trans h'.symm)

theorem otherN_otherN {i x : ℕ} (h : i ∈ H.edgesAtN x) : H.otherN i (H.otherN i x) = x := by
  have hi := lt_of_mem_edgesAtN h
  have hne := endsN_fst_ne_snd hW hi
  unfold otherN
  rcases incN_of_mem_edgesAtN h with h' | h'
  · rw [ite_eq_left h', ite_eq_right hne]
    exact h'
  · have h1 : (H.endsN i).1 ≠ x := fun h'' ↦ hne (h''.trans h'.symm)
    rw [ite_eq_right h1, ite_eq_left rfl]
    exact h'

omit hW in
/-- An edge at `x` and at `y` has `y = x` or `y` the other end. -/
theorem eq_or_eq_otherN {i x y : ℕ} (h : i ∈ H.edgesAtN x) (h' : i ∈ H.edgesAtN y) :
    y = x ∨ y = H.otherN i x := by
  unfold otherN
  rcases incN_of_mem_edgesAtN h with hx | hx <;> rcases incN_of_mem_edgesAtN h' with hy | hy
  · exact Or.inl (hy.symm.trans hx)
  · rw [ite_eq_left hx]; exact Or.inr hy.symm
  · by_cases h1 : (H.endsN i).1 = x
    · exact Or.inl (hy.symm.trans h1)
    · rw [ite_eq_right h1]; exact Or.inr hy.symm
  · exact Or.inl (hy.symm.trans hx)

theorem joins_otherN {i x : ℕ} (h : i ∈ H.edgesAtN x) :
    H.Joins ⟨i, lt_of_mem_edgesAtN h⟩ (H.otherN i x) x := by
  have hi := lt_of_mem_edgesAtN h
  have hne := endsN_fst_ne_snd hW hi
  unfold Joins
  rw [← endsN_eq hi]
  unfold otherN
  rcases incN_of_mem_edgesAtN h with h' | h'
  · rw [ite_eq_left h']
    right
    rw [← h']
  · have h1 : (H.endsN i).1 ≠ x := fun h'' ↦ hne (h''.trans h'.symm)
    rw [ite_eq_right h1]
    left
    rw [← h']

end WF

/-! ### Vertices of degree two -/

/-- At a vertex of degree two, `nextN` gives the other edge, and these two are all the edges. -/
theorem nextN_spec {x i : ℕ} (hx : H.degN x = 2) (h : i ∈ H.edgesAtN x) :
    H.nextN x i ≠ i ∧ ∀ j, j ∈ H.edgesAtN x ↔ j = i ∨ j = H.nextN x i := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hx
  have hnd := H.nodup_edgesAtN x
  rw [hab] at hnd h
  have hne : a ≠ b := by simpa using hnd
  unfold nextN
  rw [hab]
  rcases List.mem_pair.1 h with rfl | rfl
  · have : [i, b].filter (fun j ↦ j != i) = [b] := by simp [Ne.symm hne]
    rw [this]
    refine ⟨Ne.symm hne, fun j ↦ ?_⟩
    simp
  · have : [a, i].filter (fun j ↦ j != i) = [a] := by simp [hne]
    rw [this]
    refine ⟨hne, fun j ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, List.headD_cons]
    tauto

theorem nextN_mem {x i : ℕ} (hx : H.degN x = 2) (h : i ∈ H.edgesAtN x) :
    H.nextN x i ∈ H.edgesAtN x :=
  ((nextN_spec hx h).2 _).2 (Or.inr rfl)

theorem nextN_ne {x i : ℕ} (hx : H.degN x = 2) (h : i ∈ H.edgesAtN x) : H.nextN x i ≠ i :=
  (nextN_spec hx h).1

theorem eq_or_eq_nextN {x i j : ℕ} (hx : H.degN x = 2) (h : i ∈ H.edgesAtN x)
    (hj : j ∈ H.edgesAtN x) : j = i ∨ j = H.nextN x i :=
  ((nextN_spec hx h).2 j).1 hj

theorem nextN_nextN {x i : ℕ} (hx : H.degN x = 2) (h : i ∈ H.edgesAtN x) :
    H.nextN x (H.nextN x i) = i := by
  have hm := nextN_mem hx h
  rcases eq_or_eq_nextN hx hm h with h' | h'
  · exact absurd h'.symm (nextN_ne hx h)
  · exact h'.symm

end MGraph

end GraphicTSP
