module

public import GraphicTSP.Mass.Facts
public import GraphicTSP.Mass.UnitNets
public import GraphicTSP.Found.Graph.Euler

/-!
# The walk of a unit as a tree-credit network

The tree-credit network (`treeNet`, Definition 7.9) of a unit needs the unit's non-loop steps, a
host edge for each step, and tree flags marking a spanning tree (`TNetOK`). This file computes them:

* `noLoops`: dropping the loops of a closed walk keeps a closed walk (`noLoops_chain`);
* `fvFlags r st`: the **first-visit** flags (step `k` is a tree step when its end is new);
  their steps link every visited vertex to the start (`fv_linked`), and there are as many as new
  vertices (`fv_count`);
* `edgeIdx Gx p`: the first host edge with the ends of `p`;
* for a unit `U` of a cover: `tnetOK_unit`, `count_uFlags` (`n_v − 1` tree steps) and
  `length_uSteps_le` (at most `k` steps), the inputs of `value_treeNet_le`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

/-! ### Chains of steps -/

/-- Consecutive steps meet. -/
abbrev Meet (a b : ℕ × ℕ) : Prop := a.2 = b.1

/-- The non-loop steps. -/
def noLoops (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.filter fun p ↦ p.1 != p.2

theorem noLoops_cons (a : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    noLoops (a :: l) = if a.1 = a.2 then noLoops l else a :: noLoops l := by
  unfold noLoops
  by_cases h : a.1 = a.2 <;> simp [h]

/-- Dropping the loops of a chain of steps keeps a chain, with the same start and end (or, if
every step is a loop, the chain ends where it starts). -/
theorem noLoops_chain : ∀ {l : List (ℕ × ℕ)}, l.IsChain Meet →
    (noLoops l).IsChain Meet ∧
    (noLoops l ≠ [] → ((noLoops l).headD (0, 0)).1 = (l.headD (0, 0)).1 ∧
      ((noLoops l).getLastD (0, 0)).2 = (l.getLastD (0, 0)).2) ∧
    (l ≠ [] → noLoops l = [] → (l.getLastD (0, 0)).2 = (l.headD (0, 0)).1)
  | [], _ => by simp [noLoops]
  | [a], _ => by
    rw [noLoops_cons]
    by_cases h : a.1 = a.2
    · simp [h, noLoops]
    · simp [h, noLoops]
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨hab, hl⟩ := h
    obtain ⟨c1, c2, c3⟩ := noLoops_chain hl
    rw [noLoops_cons]
    by_cases ha : a.1 = a.2
    · simp only [ha, ↓reduceIte]
      refine ⟨c1, fun hne ↦ ?_, fun _ hnil ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := c2 hne
        refine ⟨?_, ?_⟩
        · rw [h1]; simp only [List.headD_cons]; rw [← hab, ha]
        · rw [h2]; simp only [List.getLastD_cons]
      · have := c3 (List.cons_ne_nil _ _) hnil
        simp only [List.getLastD_cons, List.headD_cons] at this ⊢
        rw [this, ← hab, ha]
    · simp only [ha, ↓reduceIte]
      refine ⟨?_, fun _ ↦ ⟨rfl, ?_⟩, fun _ h ↦ absurd h (List.cons_ne_nil _ _)⟩
      · by_cases hnil : noLoops (b :: l) = []
        · rw [hnil]; exact List.isChain_singleton _
        · obtain ⟨h1, -⟩ := c2 hnil
          obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hnil
          rw [hx] at h1 c1 ⊢
          refine c1.cons_cons ?_
          simp only [List.headD_cons] at h1
          change a.2 = x.1
          rw [h1, hab]
      · by_cases hnil : noLoops (b :: l) = []
        · have := c3 (List.cons_ne_nil _ _) hnil
          rw [hnil]
          simp only [List.getLastD_cons, List.headD_cons, List.getLastD_nil] at this ⊢
          rw [this]
          exact hab
        · obtain ⟨-, h2⟩ := c2 hnil
          obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hnil
          rw [hx] at h2 ⊢
          simp only [List.getLastD_cons] at h2 ⊢
          exact h2

theorem getD_zero_eq_headD (l : List (ℕ × ℕ)) : l.getD 0 (0, 0) = l.headD (0, 0) := by
  cases l <;> rfl

theorem getD_last_eq_getLastD (l : List (ℕ × ℕ)) (hl : l ≠ []) :
    l.getD (l.length - 1) (0, 0) = l.getLastD (0, 0) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl, Option.getD_some,
    List.getLast_eq_getElem, List.getD_eq_getElem]

/-- A closed chain of steps, in index form. -/
theorem walk_of_chain {l : List (ℕ × ℕ)} (h : l.IsChain Meet)
    (hc : l ≠ [] → (l.getLastD (0, 0)).2 = (l.headD (0, 0)).1) :
    ∀ k < l.length, (l.getD k (0, 0)).2 = (l.getD ((k + 1) % l.length) (0, 0)).1 := by
  intro k hk
  by_cases hk1 : k + 1 < l.length
  · rw [Nat.mod_eq_of_lt hk1, List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk1]
    exact List.isChain_iff_getElem.1 h k hk1
  · have hl : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hkk : k = l.length - 1 := by omega
    rw [show k + 1 = l.length by omega, Nat.mod_self, getD_zero_eq_headD, hkk,
      getD_last_eq_getLastD l hl]
    exact hc hl

/-! ### First visits -/

/-- The **first-visit flags** of a walk from `r` with steps `st`: step `k` is a tree step when its
end is neither `r` nor the end of an earlier step. -/
def fvFlags (r : ℕ) (st : List (ℕ × ℕ)) : List Bool :=
  (List.range st.length).map fun k ↦
    !((r :: (st.take k).map Prod.snd).contains (st.getD k (0, 0)).2)

/-- The relation of the tree steps. -/
def TreeRel (st : List (ℕ × ℕ)) (tr : List Bool) (a b : ℕ) : Prop :=
  ∃ k < st.length, tr.getD k false = true ∧ st.getD k (0, 0) = (a, b)

theorem fvFlags_getD {r : ℕ} {st : List (ℕ × ℕ)} {k : ℕ} (hk : k < st.length) :
    (fvFlags r st).getD k false =
      !((r :: (st.take k).map Prod.snd).contains (st.getD k (0, 0)).2) := by
  unfold fvFlags
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem take_succ_map_snd {st : List (ℕ × ℕ)} {k : ℕ} (hk : k < st.length) :
    (st.take (k + 1)).map Prod.snd = (st.take k).map Prod.snd ++ [(st.getD k (0, 0)).2] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.getD_eq_getElem _ _ hk]
  rfl

/-- Every vertex visited by the first `k` steps is linked to the start by tree steps. -/
theorem fv_linked {r : ℕ} {st : List (ℕ × ℕ)} (hch : st.IsChain Meet)
    (hr : st ≠ [] → (st.headD (0, 0)).1 = r) :
    ∀ k ≤ st.length, ∀ x ∈ r :: (st.take k).map Prod.snd,
      Relation.EqvGen (TreeRel st (fvFlags r st)) x r := by
  intro k
  induction k with
  | zero =>
    intro _ x hx
    rw [List.take_zero, List.map_nil, List.mem_singleton] at hx
    rw [hx]; exact Relation.EqvGen.refl _
  | succ k ih =>
    intro hk x hx
    have hk' : k < st.length := hk
    rw [take_succ_map_snd hk', ← List.cons_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih hk'.le x hx
    · rw [List.mem_singleton] at hx
      subst hx
      -- the start of step `k` was visited before
      have hy : (st.getD k (0, 0)).1 ∈ r :: (st.take k).map Prod.snd := by
        rcases k with _ | k
        · refine List.mem_cons.2 (Or.inl ?_)
          rw [getD_zero_eq_headD]
          exact hr (List.ne_nil_of_length_pos (by omega))
        · refine List.mem_cons.2 (Or.inr ?_)
          have h1 := List.isChain_iff_getElem.1 hch k (by omega)
          rw [List.getD_eq_getElem _ _ hk']
          change (st[k + 1]).1 ∈ _
          rw [← h1, take_succ_map_snd (by omega), List.getD_eq_getElem _ _ (by omega)]
          simp
      by_cases hf : (fvFlags r st).getD k false = true
      · have hrel : TreeRel st (fvFlags r st) (st.getD k (0, 0)).1 (st.getD k (0, 0)).2 :=
          ⟨k, hk', hf, rfl⟩
        exact (Relation.EqvGen.rel _ _ hrel).symm.trans _ _ _ (ih hk'.le _ hy)
      · rw [fvFlags_getD hk'] at hf
        have hm : (st.getD k (0, 0)).2 ∈ r :: (st.take k).map Prod.snd := by
          rw [← List.contains_iff_mem]
          revert hf
          cases (r :: (st.take k).map Prod.snd).contains (st.getD k (0, 0)).2 <;> simp
        exact ih hk'.le _ hm

/-- The number of tree steps among the first `k` is the number of new vertices. -/
theorem fv_count (r : ℕ) (st : List (ℕ × ℕ)) :
    ∀ k ≤ st.length, (r :: (st.take k).map Prod.snd).toFinset.card =
      ((List.range k).filter fun j ↦ (fvFlags r st).getD j false).length + 1 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k < st.length := hk
    rw [take_succ_map_snd hk', ← List.cons_append, List.toFinset_append, List.range_succ,
      List.filter_append, List.length_append, add_right_comm, ← ih hk'.le]
    simp only [List.filter_cons, List.filter_nil, fvFlags_getD hk', List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.union_singleton]
    by_cases hm : (st.getD k (0, 0)).2 ∈ r :: (st.take k).map Prod.snd
    · have hc : (r :: (st.take k).map Prod.snd).contains (st.getD k (0, 0)).2 = true :=
        List.contains_iff_mem.2 hm
      rw [hc, Finset.insert_eq_of_mem (by simpa using hm)]
      simp
    · have hc : (r :: (st.take k).map Prod.snd).contains (st.getD k (0, 0)).2 = false := by
        simpa using hm
      rw [hc, Finset.card_insert_of_notMem (by simpa using hm)]
      simp

/-! ### The walk of a unit -/

/-- The non-loop steps of a unit. -/
def uSteps (U : UnitW) : List (ℕ × ℕ) := noLoops U.steps

/-- The start of a unit's walk. -/
def uRoot (U : UnitW) : ℕ := U.pos.headD 0

/-- The first-visit tree flags of a unit's walk. -/
def uFlags (U : UnitW) : List Bool := fvFlags (uRoot U) (uSteps U)

/-- The first host edge with the ends of `p` (in either order). -/
def edgeIdx (Gx : MGraph) (p : ℕ × ℕ) : ℕ :=
  Gx.edges.findIdx fun q ↦ (q.1 == p.1 && q.2 == p.2) || (q.1 == p.2 && q.2 == p.1)

/-- The host edges of a unit's non-loop steps. -/
def uEdges (Gx : MGraph) (U : UnitW) : List ℕ := (uSteps U).map (edgeIdx Gx)

theorem edgeIdx_spec {Gx : MGraph} {p : ℕ × ℕ} (h : p ∈ Gx.edges ∨ p.swap ∈ Gx.edges) :
    edgeIdx Gx p < Gx.edges.length ∧ (Gx.edges.getD (edgeIdx Gx p) (0, 0) = p ∨
      Gx.edges.getD (edgeIdx Gx p) (0, 0) = p.swap) := by
  have hex : ∃ q ∈ Gx.edges,
      ((q.1 == p.1 && q.2 == p.2) || (q.1 == p.2 && q.2 == p.1)) = true := by
    rcases h with h | h
    · exact ⟨p, h, by simp⟩
    · exact ⟨p.swap, h, by simp⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  unfold edgeIdx
  rw [List.getD_eq_getElem _ _ hlt]
  generalize Gx.edges[List.findIdx _ Gx.edges] = q at this
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact Prod.ext h1 h2
  · right; exact Prod.ext h1 h2

section Unit

variable {U : UnitW}

theorem length_steps : U.steps.length = U.k := by
  simp [UnitW.steps, UnitW.k]

theorem steps_getD {i : ℕ} (hi : i < U.k) :
    U.steps.getD i (0, 0) = (U.pos.getD i 0, U.pos.getD ((i + 1) % U.k) 0) := by
  have hk : 0 < U.pos.length := by unfold UnitW.k at hi; omega
  rw [List.getD_eq_getElem _ _ (by rw [length_steps]; exact hi)]
  simp only [UnitW.steps, List.getElem_zip, List.getElem_rotate, UnitW.k]
  rw [List.getD_eq_getElem _ _ (by unfold UnitW.k at hi; exact hi),
    List.getD_eq_getElem _ _ (Nat.mod_lt _ hk)]
  rfl

theorem steps_chain : U.steps.IsChain Meet := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hl := length_steps (U := U)
  have h1 := steps_getD (U := U) (i := i) (by omega)
  have h2 := steps_getD (U := U) (i := i + 1) (by omega)
  rw [List.getD_eq_getElem _ _ (by omega)] at h1
  rw [List.getD_eq_getElem _ _ hi] at h2
  rw [h1, h2]
  change U.pos.getD ((i + 1) % U.k) 0 = U.pos.getD (i + 1) 0
  rw [Nat.mod_eq_of_lt (by omega)]

theorem getD_zero_nat (l : List ℕ) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

theorem steps_headD (h : U.pos ≠ []) : (U.steps.headD (0, 0)).1 = uRoot U := by
  have hk : 0 < U.k := List.length_pos_iff.2 h
  rw [← getD_zero_eq_headD, steps_getD hk, uRoot, getD_zero_nat]

theorem steps_closed (h : U.pos ≠ []) :
    (U.steps.getLastD (0, 0)).2 = (U.steps.headD (0, 0)).1 := by
  have hk : 0 < U.k := List.length_pos_iff.2 h
  have hl : U.steps ≠ [] := by
    rw [← List.length_pos_iff, length_steps]; exact hk
  rw [← getD_last_eq_getLastD _ hl, ← getD_zero_eq_headD, length_steps,
    steps_getD (by omega), steps_getD hk]
  change U.pos.getD ((U.k - 1 + 1) % U.k) 0 = U.pos.getD 0 0
  rw [show U.k - 1 + 1 = U.k by omega, Nat.mod_self]

theorem uSteps_chain : (uSteps U).IsChain Meet := (noLoops_chain steps_chain).1

theorem uSteps_headD (h : U.pos ≠ []) (hne : uSteps U ≠ []) :
    ((uSteps U).headD (0, 0)).1 = uRoot U := by
  have := ((noLoops_chain (steps_chain (U := U))).2.1 hne).1
  change ((noLoops U.steps).headD (0, 0)).1 = uRoot U
  rw [this, steps_headD h]

theorem uSteps_closed (h : U.pos ≠ []) (hne : uSteps U ≠ []) :
    ((uSteps U).getLastD (0, 0)).2 = ((uSteps U).headD (0, 0)).1 := by
  obtain ⟨h1, h2⟩ := (noLoops_chain (steps_chain (U := U))).2.1 hne
  change ((noLoops U.steps).getLastD (0, 0)).2 = ((noLoops U.steps).headD (0, 0)).1
  rw [h1, h2, steps_closed h]

theorem mem_of_mem_uSteps {p : ℕ × ℕ} (hp : p ∈ uSteps U) : p ∈ U.steps ∧ p.1 ≠ p.2 := by
  unfold uSteps noLoops at hp
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hp
  exact ⟨h1, by simpa using h2⟩

theorem length_uSteps_le : (uSteps U).length ≤ U.k :=
  (List.length_filter_le _ _).trans_eq length_steps

/-- Every vertex of the walk is the start or the end of a non-loop step. -/
theorem mem_root_or_ends {x : ℕ} (hx : x ∈ U.pos) :
    x ∈ uRoot U :: (uSteps U).map Prod.snd := by
  have key : ∀ i < U.k, U.pos.getD i 0 ∈ uRoot U :: (uSteps U).map Prod.snd := by
    intro i
    induction i with
    | zero =>
      intro _
      exact List.mem_cons.2 (Or.inl (getD_zero_nat _))
    | succ i ih =>
      intro hi
      have hst := steps_getD (U := U) (i := i) (by omega)
      rw [Nat.mod_eq_of_lt hi] at hst
      by_cases heq : U.pos.getD i 0 = U.pos.getD (i + 1) 0
      · rw [← heq]; exact ih (by omega)
      · refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨U.steps.getD i (0, 0), ?_, by rw [hst]⟩))
        unfold uSteps noLoops
        refine List.mem_filter.2 ⟨?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [length_steps]; omega)]; exact List.getElem_mem _
        · rw [hst]; simpa using heq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [← List.getD_eq_getElem _ 0 hi]
  exact key i hi

theorem mem_pos_of_root_or_ends (h : U.pos ≠ []) {x : ℕ}
    (hx : x ∈ uRoot U :: (uSteps U).map Prod.snd) : x ∈ U.pos := by
  rcases List.mem_cons.1 hx with rfl | hx
  · obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil h
    simp [uRoot, hl]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact (mem_steps (mem_of_mem_uSteps hp).1).2

/-- **The tree steps**: `n_v − 1` of them. -/
theorem count_uFlags (h : U.pos ≠ []) :
    ((List.range (uSteps U).length).filter fun k ↦ (uFlags U).getD k false).length + 1 =
      U.nv := by
  have hc := fv_count (uRoot U) (uSteps U) _ le_rfl
  rw [List.take_length] at hc
  unfold uFlags
  rw [← hc, UnitW.nv, UnitW.V, ← List.card_toFinset]
  congr 1
  ext x
  simp only [List.mem_toFinset]
  exact ⟨mem_pos_of_root_or_ends h, mem_root_or_ends⟩

/-- **The unit's walk is a tree-credit walk** on the host graph. -/
theorem tnetOK_unit {G : MGraph} {C : Cover} (hC : CoverOK G C) (hU : U ∈ C.units) :
    TNetOK (hostOf G C) U.V (uSteps U) (uEdges (hostOf G C) U) (uFlags U) := by
  have hpos : U.pos ≠ [] := by
    have := (hC.1 U hU).2
    intro h; rw [UnitW.k, h] at this; simp at this
  refine ⟨List.nodup_dedup _, fun p hp ↦ ?_, fun k hk ↦ ?_, fun u hu v hv ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := mem_of_mem_uSteps hp
    exact ⟨List.mem_dedup.2 (mem_steps h1).1, List.mem_dedup.2 (mem_steps h1).2, h2⟩
  · -- a host edge for step `k`
    have hpm : (uSteps U).getD k (0, 0) ∈ uSteps U := by
      rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _
    obtain ⟨hps, hne⟩ := mem_of_mem_uSteps hpm
    have hex : (uSteps U).getD k (0, 0) ∈ (hostOf G C).edges ∨
        ((uSteps U).getD k (0, 0)).swap ∈ (hostOf G C).edges := by
      obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hps
      have hik : i < U.k := by rwa [length_steps] at hi
      by_cases hart : U.art.getD i false = true
      · left
        have hmem : (uSteps U).getD k (0, 0) ∈ C.artEdges := by
          refine List.mem_flatMap.2 ⟨U, hU, ?_⟩
          unfold UnitW.artSteps
          have hal : i < U.art.length := by rw [(hC.1 U hU).1]; exact hik
          refine List.mem_map.2 ⟨(U.steps[i], U.art[i]), List.mem_filter.2 ⟨?_, ?_⟩, by
            simp [hie]⟩
          · have : (U.steps.zip U.art)[i]'(by simp; omega) = (U.steps[i], U.art[i]) :=
              List.getElem_zip
            rw [← this]; exact List.getElem_mem _
          · rw [List.getD_eq_getElem _ _ hal] at hart
            simp only [hart, Bool.true_and, bne_iff_ne, ne_eq]
            rw [hie]; exact hne
        simp only [hostOf, addEdges_edges, List.mem_append]
        exact Or.inr hmem
      · have hadj := hC.2.1 U hU i hik (by simpa using hart)
        rw [MGraph.adj_iff_mem] at hadj
        have hst := steps_getD (U := U) hik
        rw [List.getD_eq_getElem _ _ hi, hie] at hst
        have e1 : U.pos.getD i 0 = ((uSteps U).getD k (0, 0)).1 := by rw [hst]
        have e2 : U.pos.getD ((i + 1) % U.k) 0 = ((uSteps U).getD k (0, 0)).2 := by rw [hst]
        rw [e1, e2] at hadj
        simp only [hostOf, addEdges_edges, List.mem_append]
        rcases hadj with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
    have := edgeIdx_spec hex
    unfold uEdges
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      ← List.getD_eq_getElem _ (0, 0) hk]
    exact this
  · -- spanning: every vertex is linked to the start by tree steps
    have hch := uSteps_chain (U := U)
    have hr : uSteps U ≠ [] → ((uSteps U).headD (0, 0)).1 = uRoot U := uSteps_headD hpos
    have hl := fv_linked hch hr _ le_rfl
    rw [List.take_length] at hl
    have hu' := hl u (mem_root_or_ends (List.mem_dedup.1 hu))
    have hv' := hl v (mem_root_or_ends (List.mem_dedup.1 hv))
    exact hu'.trans _ _ _ hv'.symm
  · exact walk_of_chain uSteps_chain (uSteps_closed hpos) k hk

end Unit

end GraphicTSP.Mass
