module

public import GraphicTSP.Found.Graph.Basic

/-!
# Merging classes by relabeling

A computable union–find by relabeling, used to build tours from even covers
(`Found/Graph/EvenCover.lean`) and to count the edges needed to connect the classes of an edge set.

The **state** is a list `st` of pairs `(vertex, label)`; `label v st` is the label of the first
pair for `v` (and `v` itself if there is none), and the **keys** of `st` are the first entries
`st.map Prod.fst`. Two keys are in the same class when they have the same label.

* `relabelPairs a b st`: every label `a` becomes `b`.
* `mergeStep st p`: merge the classes of the two ends of the pair `p` (relabel the class of the
  first end to the label of the second).
* `mergeScan st ps`: merge along the pairs of `ps` in order; returns the final state and, for each
  pair, whether its ends were in different classes when it was reached (the pair **joined** two
  classes). It is a left fold of `scanStep`; `mergeScan_cons` unfolds it one pair at a time.
* `selectEdges ps bs`: the entries of `ps` whose entries in the aligned list `bs` are `true`.

All functions are structural recursions or folds on lists with no other loop, written for later
certification as polynomial-time functions.

## Main results

For a set of keys `K` containing the ends of all pairs of `ps`:

* `card_image_label_mergeScan`: the number of classes met by `K` drops by exactly the number of
  joining pairs;
* `label_eq_label_mergeScan`: classes only merge, and `label_fst_eq_snd_mergeScan`: the ends of
  every pair of `ps` end in the same class;
* `eqvGen_of_label_eq_mergeScan`: if keys in the same class are related by the equivalence
  closure of a relation `R` containing every joining pair, this stays true;
* `getD_mergeScan_eq_false`: a pair whose ends are already in the same class joins nothing.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

/-! ### The algorithm -/

/-- The label of `v` in the state `st`: the second entry of the first pair `(v, ℓ)` of `st`, or
`v` itself if `v` is not a key. -/
def label (v : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => v
  | p :: ps => if p.1 = v then p.2 else label v ps

/-- The state `st` with every label `a` replaced by `b`. -/
def relabelPairs (a b : ℕ) (st : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  st.map fun p ↦ (p.1, if p.2 = a then b else p.2)

/-- Merge the classes of the two ends of `p`: the class of `p.1` takes the label of `p.2`. -/
def mergeStep (st : List (ℕ × ℕ)) (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  relabelPairs (label p.1 st) (label p.2 st) st

/-- One step of `mergeScan` on `(state, flags so far)`: merge along `p`, and record whether its
ends had different labels. -/
def scanStep (acc : List (ℕ × ℕ) × List Bool) (p : ℕ × ℕ) : List (ℕ × ℕ) × List Bool :=
  (mergeStep acc.1 p, acc.2 ++ [label p.1 acc.1 != label p.2 acc.1])

/-- Merge along the pairs of `ps` in order, starting from the state `st`. Returns the final state
and the list of flags, aligned with `ps`: the flag of a pair is `true` when its ends were in
different classes when it was reached. -/
def mergeScan (st : List (ℕ × ℕ)) (ps : List (ℕ × ℕ)) : List (ℕ × ℕ) × List Bool :=
  ps.foldl scanStep (st, [])

/-- The entries of `ps` whose entries in the aligned list `bs` are `true` (missing entries count as
`false`). -/
def selectEdges : List (ℕ × ℕ) → List Bool → List (ℕ × ℕ)
  | p :: ps, b :: bs => if b then p :: selectEdges ps bs else selectEdges ps bs
  | _, _ => []

/-! ### Unfolding the scan -/

theorem foldl_scanStep (ps : List (ℕ × ℕ)) (st : List (ℕ × ℕ)) (out : List Bool) :
    ps.foldl scanStep (st, out) = ((mergeScan st ps).1, out ++ (mergeScan st ps).2) := by
  induction ps generalizing st out with
  | nil => simp [mergeScan]
  | cons p ps ih =>
    simp only [mergeScan, List.foldl_cons, scanStep, List.nil_append] at ih ⊢
    rw [ih, ih (out := [_])]
    simp

@[simp] theorem mergeScan_nil (st : List (ℕ × ℕ)) : mergeScan st [] = (st, []) := rfl

/-- `mergeScan` one pair at a time. -/
theorem mergeScan_cons (st : List (ℕ × ℕ)) (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) :
    mergeScan st (p :: ps) = ((mergeScan (mergeStep st p) ps).1,
      (label p.1 st != label p.2 st) :: (mergeScan (mergeStep st p) ps).2) := by
  conv_lhs => rw [mergeScan, List.foldl_cons]
  simp only [scanStep, List.nil_append]
  rw [foldl_scanStep]
  rfl

/-- There is one flag for each pair. -/
@[simp] theorem length_mergeScan (st : List (ℕ × ℕ)) (ps : List (ℕ × ℕ)) :
    (mergeScan st ps).2.length = ps.length := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih => simp [mergeScan_cons, ih]

/-! ### Labels -/

/-- The keys of the identity state are labeled by themselves; so are non-keys. -/
@[simp] theorem label_map_self (v : ℕ) (l : List ℕ) : label v (l.map fun w ↦ (w, w)) = v := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.map_cons, label]
    split_ifs with h
    · exact h
    · exact ih

/-- Relabeling keeps the keys. -/
@[simp] theorem map_fst_relabelPairs (a b : ℕ) (st : List (ℕ × ℕ)) :
    (relabelPairs a b st).map Prod.fst = st.map Prod.fst := by
  simp [relabelPairs, Function.comp_def]

/-- Relabeling `a` to itself does nothing. -/
@[simp] theorem relabelPairs_self (a : ℕ) (st : List (ℕ × ℕ)) : relabelPairs a a st = st := by
  unfold relabelPairs
  conv_rhs => rw [← List.map_id st]
  refine List.map_congr_left fun p _ ↦ ?_
  split_ifs with h
  · rw [← h]
    rfl
  · rfl

/-- The label of a key after relabeling. -/
theorem label_relabelPairs {a b v : ℕ} {st : List (ℕ × ℕ)} (hv : v ∈ st.map Prod.fst) :
    label v (relabelPairs a b st) = if label v st = a then b else label v st := by
  induction st with
  | nil => simp at hv
  | cons p ps ih =>
    simp only [relabelPairs, List.map_cons, label] at ih ⊢
    by_cases hp : p.1 = v
    · simp [hp]
    · simp only [hp, ite_false]
      have hv' : v ∈ ps.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hv
        exact hv.resolve_left fun h ↦ hp h.symm
      exact ih hv'

/-- Merging keeps the keys. -/
@[simp] theorem map_fst_mergeStep (st : List (ℕ × ℕ)) (p : ℕ × ℕ) :
    (mergeStep st p).map Prod.fst = st.map Prod.fst :=
  map_fst_relabelPairs _ _ _

/-- The scan keeps the keys. -/
@[simp] theorem map_fst_mergeScan (st : List (ℕ × ℕ)) (ps : List (ℕ × ℕ)) :
    (mergeScan st ps).1.map Prod.fst = st.map Prod.fst := by
  induction ps generalizing st with
  | nil => rfl
  | cons p ps ih => rw [mergeScan_cons, ih, map_fst_mergeStep]

/-- The label of a key after merging along `p`. -/
theorem label_mergeStep {st : List (ℕ × ℕ)} {p : ℕ × ℕ} {v : ℕ} (hv : v ∈ st.map Prod.fst) :
    label v (mergeStep st p) =
      if label v st = label p.1 st then label p.2 st else label v st :=
  label_relabelPairs hv

/-- Merging keeps keys with equal labels together. -/
theorem label_eq_label_mergeStep {st : List (ℕ × ℕ)} (p : ℕ × ℕ) {u v : ℕ}
    (hu : u ∈ st.map Prod.fst) (hv : v ∈ st.map Prod.fst) (h : label u st = label v st) :
    label u (mergeStep st p) = label v (mergeStep st p) := by
  rw [label_mergeStep hu, label_mergeStep hv, h]

/-- After merging along `p`, its ends (keys) have the same label. -/
theorem label_fst_eq_snd_mergeStep {st : List (ℕ × ℕ)} {p : ℕ × ℕ}
    (h₁ : p.1 ∈ st.map Prod.fst) (h₂ : p.2 ∈ st.map Prod.fst) :
    label p.1 (mergeStep st p) = label p.2 (mergeStep st p) := by
  rw [label_mergeStep h₁, label_mergeStep h₂]
  split_ifs <;> simp_all

/-! ### Invariants of the scan -/

/-- **Classes only merge**: keys with equal labels keep equal labels. -/
theorem label_eq_label_mergeScan {st : List (ℕ × ℕ)} (ps : List (ℕ × ℕ)) {u v : ℕ}
    (hu : u ∈ st.map Prod.fst) (hv : v ∈ st.map Prod.fst) (h : label u st = label v st) :
    label u (mergeScan st ps).1 = label v (mergeScan st ps).1 := by
  induction ps generalizing st with
  | nil => exact h
  | cons p ps ih =>
    rw [mergeScan_cons]
    exact ih (by simpa using hu) (by simpa using hv) (label_eq_label_mergeStep p hu hv h)

/-- **The ends of every pair end up in the same class.** -/
theorem label_fst_eq_snd_mergeScan {st : List (ℕ × ℕ)} {ps : List (ℕ × ℕ)}
    (hps : ∀ p ∈ ps, p.1 ∈ st.map Prod.fst ∧ p.2 ∈ st.map Prod.fst) {p : ℕ × ℕ} (hp : p ∈ ps) :
    label p.1 (mergeScan st ps).1 = label p.2 (mergeScan st ps).1 := by
  induction ps generalizing st with
  | nil => simp at hp
  | cons q ps ih =>
    rw [mergeScan_cons]
    have hq := hps q List.mem_cons_self
    rcases List.mem_cons.1 hp with rfl | hp
    · exact label_eq_label_mergeScan ps (by simpa using hq.1) (by simpa using hq.2)
        (label_fst_eq_snd_mergeStep hq.1 hq.2)
    · exact ih (fun r hr ↦ by simpa using hps r (List.mem_cons_of_mem _ hr)) hp

/-- A pair whose ends (keys) already have the same label is not joining. -/
theorem getD_mergeScan_eq_false {st : List (ℕ × ℕ)} {ps : List (ℕ × ℕ)} {i : ℕ}
    (hi : i < ps.length) (h₁ : ps[i].1 ∈ st.map Prod.fst) (h₂ : ps[i].2 ∈ st.map Prod.fst)
    (h : label ps[i].1 st = label ps[i].2 st) : (mergeScan st ps).2.getD i false = false := by
  induction ps generalizing st i with
  | nil => simp at hi
  | cons p ps ih =>
    rw [mergeScan_cons]
    cases i with
    | zero => simpa using h
    | succ i =>
      simp only [List.getD_cons_succ]
      simp only [List.getElem_cons_succ] at h₁ h₂ h
      exact ih (by simpa using hi) (by simpa using h₁) (by simpa using h₂)
        (label_eq_label_mergeStep p h₁ h₂ h)

/-- **Counting classes**: merging along `p` lowers the number of classes met by `K` by one if
the ends of `p` were in different classes, and keeps it otherwise. -/
theorem card_image_label_mergeStep {st : List (ℕ × ℕ)} {K : Finset ℕ}
    (hK : ∀ v ∈ K, v ∈ st.map Prod.fst) {p : ℕ × ℕ} (h₁ : p.1 ∈ K) (h₂ : p.2 ∈ K) :
    (K.image fun v ↦ label v st).card =
      (K.image fun v ↦ label v (mergeStep st p)).card +
        if (label p.1 st != label p.2 st) then 1 else 0 := by
  by_cases hab : label p.1 st = label p.2 st
  · simp [mergeStep, hab]
  · have hne : (label p.1 st != label p.2 st) = true := by simpa using hab
    rw [ite_eq_left hne]
    have himage : (K.image fun v ↦ label v (mergeStep st p)) =
        (K.image fun v ↦ label v st).erase (label p.1 st) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [label_mergeStep (hK w hw)]
        split_ifs with hw'
        · exact ⟨Ne.symm hab, p.2, h₂, rfl⟩
        · exact ⟨hw', w, hw, rfl⟩
      · rintro ⟨hx, w, hw, rfl⟩
        refine ⟨w, hw, ?_⟩
        rw [label_mergeStep (hK w hw), ite_eq_right hx]
    rw [himage, Finset.card_erase_add_one (Finset.mem_image_of_mem _ h₁)]

/-- **Counting classes along the scan**: the number of classes met by `K` (a set of keys
containing the ends of all pairs) drops by exactly the number of joining pairs. -/
theorem card_image_label_mergeScan {st : List (ℕ × ℕ)} {K : Finset ℕ}
    (hK : ∀ v ∈ K, v ∈ st.map Prod.fst) {ps : List (ℕ × ℕ)} (hps : ∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K) :
    (K.image fun v ↦ label v st).card =
      (K.image fun v ↦ label v (mergeScan st ps).1).card + (mergeScan st ps).2.count true := by
  induction ps generalizing st with
  | nil => simp
  | cons p ps ih =>
    have hp := hps p List.mem_cons_self
    rw [card_image_label_mergeStep hK hp.1 hp.2, mergeScan_cons,
      ih (fun v hv ↦ by simpa using hK v hv) (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.count_cons]
    cases label p.1 st != label p.2 st <;> simp; omega

/-- **Classes stay related**: if keys of `K` with equal labels are related by the equivalence
closure of `R`, and every joining pair is in `R`, then keys of `K` with equal labels are still
related at the end (`K` contains the ends of all pairs). -/
theorem eqvGen_of_label_eq_mergeScan {R : ℕ → ℕ → Prop} {st : List (ℕ × ℕ)} {K : Finset ℕ}
    (hK : ∀ v ∈ K, v ∈ st.map Prod.fst) {ps : List (ℕ × ℕ)} (hps : ∀ p ∈ ps, p.1 ∈ K ∧ p.2 ∈ K)
    (hst : ∀ u ∈ K, ∀ v ∈ K, label u st = label v st → Relation.EqvGen R u v)
    (hR : ∀ (i : ℕ) (hi : i < ps.length), (mergeScan st ps).2.getD i false = true →
      R ps[i].1 ps[i].2) :
    ∀ u ∈ K, ∀ v ∈ K, label u (mergeScan st ps).1 = label v (mergeScan st ps).1 →
      Relation.EqvGen R u v := by
  induction ps generalizing st with
  | nil => exact hst
  | cons p ps ih =>
    rw [mergeScan_cons]
    have hp := hps p List.mem_cons_self
    refine ih (fun v hv ↦ by simpa using hK v hv) (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq))
      ?_ fun i hi h ↦ ?_
    · intro u hu v hv huv
      rw [label_mergeStep (hK u hu), label_mergeStep (hK v hv)] at huv
      by_cases hab : label p.1 st = label p.2 st
      · rw [hab] at huv
        refine hst u hu v hv ?_
        split_ifs at huv with h₁ h₂ h₂ <;> simp_all
      · have hRp : R p.1 p.2 := by
          have := hR 0 (by simp)
          rw [mergeScan_cons] at this
          exact this (by simpa using hab)
        have h1 : ∀ w ∈ K, label w st = label p.1 st → Relation.EqvGen R w p.1 :=
          fun w hw hw' ↦ hst w hw p.1 hp.1 hw'
        have h2 : ∀ w ∈ K, label w st = label p.2 st → Relation.EqvGen R p.2 w :=
          fun w hw hw' ↦ hst p.2 hp.2 w hw hw'.symm
        have hpp : Relation.EqvGen R p.1 p.2 := Relation.EqvGen.rel _ _ hRp
        split_ifs at huv with hu' hv' hv'
        · exact hst u hu v hv (hu'.trans hv'.symm)
        · exact (h1 u hu hu').trans _ _ _ (hpp.trans _ _ _ (h2 v hv huv.symm))
        · exact ((h1 v hv hv').trans _ _ _ (hpp.trans _ _ _ (h2 u hu huv))).symm
        · exact hst u hu v hv huv
    · have := hR (i + 1) (by simpa using hi)
      rw [mergeScan_cons] at this
      exact this (by simpa using h)

/-! ### Selecting edges -/

/-- The entries of `selectEdges ps bs` are the entries of `ps` whose aligned entry of `bs` is
`true`. -/
theorem mem_selectEdges {ps : List (ℕ × ℕ)} {bs : List Bool} {p : ℕ × ℕ} :
    p ∈ selectEdges ps bs ↔ ∃ (i : ℕ) (hi : i < ps.length), ps[i] = p ∧ bs.getD i false = true := by
  induction ps generalizing bs with
  | nil => simp [selectEdges]
  | cons q ps ih =>
    cases bs with
    | nil => simp [selectEdges]
    | cons b bs =>
      constructor
      · intro h
        by_cases hb : b = true
        · simp only [selectEdges, hb, ite_true, List.mem_cons] at h
          rcases h with rfl | h
          · exact ⟨0, by simp, rfl, by simpa using hb⟩
          · obtain ⟨i, hi, hpi, hbi⟩ := ih.1 h
            exact ⟨i + 1, by simpa using hi, by simpa using hpi, by simpa using hbi⟩
        · simp only [selectEdges, hb, Bool.false_eq_true, ite_false] at h
          obtain ⟨i, hi, hpi, hbi⟩ := ih.1 h
          exact ⟨i + 1, by simpa using hi, by simpa using hpi, by simpa using hbi⟩
      · rintro ⟨i, hi, hpi, hbi⟩
        cases i with
        | zero =>
          simp only [List.getD_cons_zero] at hbi
          simp only [List.getElem_cons_zero] at hpi
          simp [selectEdges, hbi, hpi]
        | succ i =>
          have hmem : p ∈ selectEdges ps bs :=
            ih.2 ⟨i, by simpa using hi, by simpa using hpi, by simpa using hbi⟩
          by_cases hb : b = true
          · simp [selectEdges, hb, hmem]
          · simp [selectEdges, hb, hmem]

end MGraph

end GraphicTSP
