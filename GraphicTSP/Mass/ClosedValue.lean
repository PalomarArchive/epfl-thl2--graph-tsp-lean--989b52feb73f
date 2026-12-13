module

public import GraphicTSP.Mass.Repeated
public import GraphicTSP.Found.Join.TwoThirds

/-!
# The closed solution of an (A) network costs at most its value (Lemma 7.8)

For a well-formed network `N` whose auxiliary graph is bridgeless and whose incidence
coefficients are nonnegative, the selection of an even edge set of `N.H` (no incidence selected)
costs at most the value of `N`: by the 2/3 theorem (`twoThirdsSpec`) some even edge set `C` has
`cAux(C) ≤ 2/3 · cAux(E)`, and `value = c0 + 2/3 (Σ cAux + Σ cExt) ≥ c0 + 2/3 Σ cAux`.

* `auxSel N l`: the selection of the auxiliary names read from a Boolean list aligned with
  `N.H.edges` (incidence names unselected); `evenSel_auxSel` (an even edge set gives an even
  selection), `cost_auxSel` (its cost is `c0` plus the weight of the edge set).
* `exists_closed_le_value`: existence (from `twoThirdsSpec`).
* `closedQuery N`, `closedSel A N`: the **computable** selection, a minimum even edge set of `N.H`
  with the signed weights `cAux`, by any minimum-join algorithm `A` (`IsMinJoinAlg`);
  `closedSel_spec`.
* `closedRes A Gx N`: the (A) result of `N` with the realization of `closedSel A N` as closed
  solution; `valid_closedRes`, `closed_closedRes_le` (closed solution at most the value, the `hc`
  hypotheses of `reqTop_treeCredit`, `reqTop_exc_treeCredit`, `reqTop_split`), `beta_closedRes_le`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Finset

namespace Nets

theorem length_filter_zip_eq {α β : Type*} (A : List α) (B : List β) (a₀ : α) (b₀ : β)
    (q : α × β → Bool) (hAB : A.length = B.length) :
    ((A.zip B).filter q).length =
      ∑ i ∈ range A.length, if q (A.getD i a₀, B.getD i b₀) then 1 else 0 := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp at hAB
    | cons b B =>
      simp only [List.zip_cons_cons, List.filter_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih B (by simpa using hAB)]
      by_cases h : q (a, b) = true <;> simp [h]

theorem sum_map_zip_eq {α β : Type*} (A : List α) (B : List β) (a₀ : α) (b₀ : β)
    (f : α × β → ℚ) (hAB : A.length = B.length) :
    ((A.zip B).map f).sum = ∑ i ∈ range A.length, f (A.getD i a₀, B.getD i b₀) := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp at hAB
    | cons b B =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      rw [ih B (by simpa using hAB)]
      ring

theorem sum_range_getD_eq (l : List ℚ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

/-- The degree of `v` in the edge set read from `l`, as a sum over the edge positions. -/
theorem degOf_ind_bits (K : MGraph) (l : List Bool) (v : ℕ) :
    K.degOf (K.ind (K.bits l)) v = ∑ i ∈ range K.edges.length,
      if ((K.edges.getD i (0, 0)).1 == v || (K.edges.getD i (0, 0)).2 == v) && l.getD i false
      then 1 else 0 := by
  unfold MGraph.degOf
  have : ∀ e : K.Edge, (if K.Incident e v then K.ind (K.bits l) e else 0) =
      (fun i ↦ if ((K.edges.getD i (0, 0)).1 == v || (K.edges.getD i (0, 0)).2 == v) &&
        l.getD i false then 1 else 0) e.val := by
    intro e
    have he : K.ends e = K.edges.getD e.val (0, 0) := by
      rw [List.getD_eq_getElem _ _ e.isLt]; rfl
    simp only [MGraph.Incident, he, MGraph.ind, MGraph.bits]
    generalize K.edges.getD e.val (0, 0) = p
    by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun e _ ↦ this e]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if ((K.edges.getD i (0, 0)).1 == v ||
    (K.edges.getD i (0, 0)).2 == v) && l.getD i false then 1 else 0) K.edges.length

/-- The weight of the edge set read from `l`, as a sum over the edge positions. -/
theorem wsum_bits (K : MGraph) (w : List ℚ) (l : List Bool) :
    K.wsum (fun e ↦ w.getD e.val 0) (K.bits l) =
      ∑ i ∈ range K.edges.length, if l.getD i false then w.getD i 0 else 0 := by
  unfold MGraph.wsum MGraph.bits
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if l.getD i false then w.getD i 0 else 0) _

theorem wsum_true (K : MGraph) (w : List ℚ) (hw : w.length = K.edges.length) :
    K.wsum (fun e ↦ w.getD e.val 0) (fun _ ↦ true) = w.sum := by
  unfold MGraph.wsum
  simp only [ite_true]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ w.getD i 0), ← hw, sum_range_getD_eq]

/-- A bridgeless well-formed graph has no bridge in the sense of `NoBridge`. -/
theorem noBridge_of_isBridgeless {K : MGraph} (hK : K.WF) (hb : K.IsBridgeless) : K.NoBridge := by
  intro f
  have hm : K.ends f ∈ K.edges := List.get_mem _ _
  exact hb.2 f _ (hK.2 _ hm).1 _ (hK.2 _ hm).2.1

end Nets

open Nets

section AuxSel

variable {N : Net}

/-- The selection of the auxiliary names read from a Boolean list aligned with `N.H.edges`;
incidence names (and every other name) are unselected. -/
def auxSel (N : Net) (l : List Bool) (s : ℕ) : Bool :=
  if s ∈ N.aux then l.getD (N.aux.idxOf s) false else false

theorem auxSel_aux (hnd : N.aux.Nodup) (l : List Bool) {i : ℕ} (hi : i < N.aux.length) :
    auxSel N l (N.aux.getD i 0) = l.getD i false := by
  rw [List.getD_eq_getElem _ _ hi]
  simp [auxSel, hnd]

theorem auxSel_of_not_mem (l : List Bool) {s : ℕ} (hs : s ∉ N.aux) : auxSel N l s = false := by
  simp [auxSel, hs]

theorem auxSel_ext (hN : N.WF) (l : List Bool) {s : ℕ} (hs : s ∈ N.ext) : auxSel N l s = false :=
  auxSel_of_not_mem l fun h ↦ (List.nodup_append.1 hN.2.2.2.2.2.2.2).2.2 _ h _ hs rfl

/-- **An even edge set of `N.H` is an even selection** (no incidence selected). -/
theorem evenSel_auxSel (hN : N.WF) {l : List Bool}
    (hev : ∀ v ∈ N.H.verts, Even (N.H.degOf (N.H.ind (N.H.bits l)) v)) :
    N.EvenSel (auxSel N l) := by
  have haux : N.aux.length = N.H.edges.length := hN.2.1
  have hnd : N.aux.Nodup := (List.nodup_append.1 hN.2.2.2.2.2.2.2).1
  intro x hx
  have h := hev x hx
  rw [degOf_ind_bits] at h
  have h1 : ((N.H.edges.zip N.aux).filter fun p ↦ (p.1.1 == x || p.1.2 == x) &&
      auxSel N l p.2).length = ∑ i ∈ range N.H.edges.length,
        if ((N.H.edges.getD i (0, 0)).1 == x || (N.H.edges.getD i (0, 0)).2 == x) &&
          l.getD i false then 1 else 0 := by
    rw [length_filter_zip_eq _ _ (0, 0) 0 _ haux.symm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [auxSel_aux hnd l (by rw [haux]; exact Finset.mem_range.1 hi)]
  have h2 : ((N.att.zip N.ext).filter fun p ↦ p.1 == x && auxSel N l p.2).length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp
    rw [auxSel_ext hN l (List.of_mem_zip hp).2]
    simp
  rw [h1, h2, Nat.add_zero]
  exact h

/-- The cost of the selection of an edge set: `c0` plus its `cAux`-weight. -/
theorem cost_auxSel (hN : N.WF) (l : List Bool) :
    N.cost (auxSel N l) = N.c0 + N.H.wsum (fun e ↦ N.cAux.getD e.val 0) (N.H.bits l) := by
  have haux : N.aux.length = N.H.edges.length := hN.2.1
  have hcaux : N.cAux.length = N.H.edges.length := hN.2.2.1
  have hnd : N.aux.Nodup := (List.nodup_append.1 hN.2.2.2.2.2.2.2).1
  unfold Net.cost
  have h2 : ((N.ext.zip N.cExt).map fun p ↦ if auxSel N l p.1 then p.2 else 0).sum = 0 := by
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
    rw [auxSel_ext hN l (List.of_mem_zip hp).1]
    simp
  rw [h2, add_zero, wsum_bits, sum_map_zip_eq _ _ 0 0 _ (haux.trans hcaux.symm), haux]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [auxSel_aux hnd l (by rw [haux]; exact Finset.mem_range.1 hi)]

end AuxSel

/-! ### Existence: the 2/3 theorem -/

section Exists

variable {N : Net}

theorem two_thirds_sum_le (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    N.c0 + 2 / 3 * N.cAux.sum ≤ N.value := by
  have : 0 ≤ N.cExt.sum := List.sum_nonneg hc
  unfold Net.value
  linarith

/-- **Lemma 7.8, existence**: a well-formed network with bridgeless auxiliary graph and
nonnegative incidence coefficients has an even selection without incidences of cost at most its
value. -/
theorem exists_closed_le_value (hN : N.WF) (hb : N.H.IsBridgeless) (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    ∃ σ, N.EvenSel σ ∧ (∀ s ∈ N.ext, σ s = false) ∧ N.cost σ ≤ N.value := by
  obtain ⟨⟨C, hC, hCw⟩, -⟩ := twoThirdsSpec N.H (fun e ↦ N.cAux.getD e.val 0) [] hN.1
    (noBridge_of_isBridgeless hN.1 hb) (by simp)
  refine ⟨auxSel N (List.ofFn C), evenSel_auxSel hN ?_, fun s hs ↦ auxSel_ext hN _ hs, ?_⟩
  · rw [bits_ofFn]
    exact hC.1
  · rw [cost_auxSel hN, bits_ofFn]
    rw [wsum_true _ _ hN.2.2.1] at hCw
    have := two_thirds_sum_le hc
    linarith

end Exists

/-! ### The computable version: a minimum even edge set -/

section Computable

/-- The query of a minimum even edge set of `N.H` with the signed weights `cAux`. -/
def closedQuery (N : Net) : JoinQuery := ⟨N.H, [], N.cAux, []⟩

/-- **The computable closed selection**: a minimum even edge set of `N.H` (weights `cAux`) by the
minimum-join algorithm `A`, read as a selection of auxiliary names. -/
def closedSel (A : JoinQuery → Option (List Bool)) (N : Net) : ℕ → Bool :=
  auxSel N ((A (closedQuery N)).getD [])

variable {A : JoinQuery → Option (List Bool)} {N : Net}

theorem feasible_closedQuery {J : N.H.Edge → Bool} :
    (closedQuery N).Feasible J ↔ ∀ v ∈ N.H.verts, Even (N.H.degOf (N.H.ind J) v) := by
  unfold JoinQuery.Feasible closedQuery
  simp only [List.not_mem_nil, iff_false, Nat.even_iff, IsEmpty.forall_iff, implies_true,
    and_true]
  exact forall₂_congr fun v _ ↦ by omega

theorem cost_closedQuery (J : N.H.Edge → Bool) :
    (closedQuery N).cost J = N.H.wsum (fun e ↦ N.cAux.getD e.val 0) J := rfl

/-- The minimum even edge set: an even selection without incidences, of cost at most that of
the selection of any even edge set. -/
theorem closedSel_le (hA : IsMinJoinAlg A) (hN : N.WF) :
    N.EvenSel (closedSel A N) ∧ (∀ s ∈ N.ext, closedSel A N s = false) ∧
      ∀ J : N.H.Edge → Bool, (∀ v ∈ N.H.verts, Even (N.H.degOf (N.H.ind J) v)) →
        N.cost (closedSel A N) ≤ N.c0 + N.H.wsum (fun e ↦ N.cAux.getD e.val 0) J := by
  have hspec := hA.2 (closedQuery N) hN.1 hN.2.2.1
  have hfe : (closedQuery N).Feasible (fun _ ↦ false) :=
    feasible_closedQuery.2 fun v _ ↦ by simp [MGraph.degOf, MGraph.ind]
  cases hq : A (closedQuery N) with
  | none =>
    rw [hq] at hspec
    exact absurd hfe (hspec _)
  | some l =>
    rw [hq] at hspec
    obtain ⟨hfeas, hmin⟩ := hspec
    have hsel : closedSel A N = auxSel N l := by simp [closedSel, hq]
    rw [hsel]
    refine ⟨evenSel_auxSel hN (feasible_closedQuery.1 hfeas), fun s hs ↦ auxSel_ext hN l hs,
      fun J hJ ↦ ?_⟩
    rw [cost_auxSel hN, ← cost_closedQuery, ← cost_closedQuery]
    have h := hmin J (feasible_closedQuery.2 hJ)
    have e : (closedQuery N).cost ((closedQuery N).G.bits l) = (closedQuery N).cost (N.H.bits l) :=
      rfl
    linarith

/-- **Lemma 7.8, computable**: the minimum even edge set of a bridgeless auxiliary graph is an
even selection without incidences of cost at most the value. -/
theorem closedSel_spec (hA : IsMinJoinAlg A) (hN : N.WF) (hb : N.H.IsBridgeless)
    (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    N.EvenSel (closedSel A N) ∧ (∀ s ∈ N.ext, closedSel A N s = false) ∧
      N.cost (closedSel A N) ≤ N.value := by
  obtain ⟨h1, h2, h3⟩ := closedSel_le hA hN
  refine ⟨h1, h2, ?_⟩
  obtain ⟨⟨C, hC, hCw⟩, -⟩ := twoThirdsSpec N.H (fun e ↦ N.cAux.getD e.val 0) [] hN.1
    (noBridge_of_isBridgeless hN.1 hb) (by simp)
  have := h3 C hC.1
  rw [wsum_true _ _ hN.2.2.1] at hCw
  have := two_thirds_sum_le hc
  linarith

/-- The (A) result of the network `N` with the realization of its computed closed selection as
closed solution. -/
def closedRes (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (N : Net) : Res :=
  ⟨.A, N, closedOf N Gx (closedSel A N), [], []⟩

variable {Gx : MGraph} {W : List ℕ}

/-- **The closed result is valid** for a valid bridgeless network. -/
theorem valid_closedRes (hA : IsMinJoinAlg A) (hN : N.WF) (hS : N.Sound Gx W)
    (hinc : IncOK Gx W N.inc) (hc : ∀ c ∈ N.cExt, 0 ≤ c) (hb : N.H.IsBridgeless) :
    (closedRes A Gx N).Valid Gx W := by
  obtain ⟨hσ, hext, -⟩ := closedSel_le hA hN
  obtain ⟨h1, h2, h3, h4, -⟩ := closedOf_spec hS hσ hext hN.2.2.2.2.2.2.1
  exact ⟨hN, hS, hinc, hc, hb, h1, h2, h3, h4⟩

/-- **The closed solution costs at most the value** (the `hc` of `reqTop_treeCredit`,
`reqTop_exc_treeCredit`, `reqTop_split`). -/
theorem closed_closedRes_le (hA : IsMinJoinAlg A) (hN : N.WF) (hS : N.Sound Gx W)
    (hb : N.H.IsBridgeless) (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    ((closedRes A Gx N).closed.sum : ℚ) ≤ (closedRes A Gx N).net.value := by
  obtain ⟨hσ, hext, hcost⟩ := closedSel_spec hA hN hb hc
  have := (closedOf_spec hS hσ hext hN.2.2.2.2.2.2.1).2.2.2.2
  exact this.trans hcost

theorem net_closedRes (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (N : Net) :
    (closedRes A Gx N).net = N := rfl

theorem ty_closedRes (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (N : Net) :
    (closedRes A Gx N).ty = .A := rfl

/-- The budget of the closed result: at most the value plus two. -/
theorem beta_closedRes_le (hA : IsMinJoinAlg A) (hN : N.WF) (hS : N.Sound Gx W)
    (hb : N.H.IsBridgeless) (hc : ∀ c ∈ N.cExt, 0 ≤ c) :
    (closedRes A Gx N).beta ≤ N.value + 2 :=
  beta_le_value_add_two rfl (closed_closedRes_le hA hN hS hb hc)

end Computable

end GraphicTSP.Mass
