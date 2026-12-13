module

public import GraphicTSP.Six.Prize.Defs
public import GraphicTSP.Found.Graph.Euler

/-!
# Walks as replacements: price and odd vertices (Lemma 10.16)

The multisets of edges built by the algorithm of Theorem 10.1 (`Six/Prize/Defs.lean`) are
the step multisets of lists of walks. This file bounds their price and their odd vertices.

* `adjB_iff`, `chainB_iff`: the computable adjacency and chain tests decide `G.Adj` and
  `IsChain G.Adj`.
* `edgeIdx_spec`: for adjacent `x, y`, `edgeIdx G x y` is an edge joining them;
  `exists_isWalk_stepIdx`: a nonempty chain is a walk whose edges are its `stepIdx`.
* `wsMult G ws`: the multiplicity vector of the steps of the walks `ws`; `mult_walksSol`:
  it is what the converter `walksSol` produces.
* `size_wsMult`: the size is the number of steps, `∑ (|w| − 1)`.
* `numComponents_le`: a list of representatives (every vertex linked to one) bounds the number of
  components.
* **The price of pieces** (`price_wsMult_le`, Lemma 10.16): if every vertex of `G` lies
  on a walk, the price is at most `chi ws = ∑ (|w| + 1)`; the heads of the walks are
  representatives of the components.
* **Odd vertices** (`oddCount_wsMult_le`): only the two ends of an open walk can be odd, so there
  are at most two odd vertices per open walk.
* `solSize_eq`: the computable size used by `sixAlg` is `G.size (G.mult m)`.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph}

/-! ### Adjacency, chains and edge indices -/

/-- `adjB` decides adjacency. -/
theorem adjB_iff {x y : ℕ} : adjB G x y = true ↔ G.Adj x y := by
  rw [MGraph.adj_iff_mem]
  simp [adjB]

/-- `chainB` decides `IsChain G.Adj`. -/
theorem chainB_iff {w : List ℕ} : chainB G w = true ↔ w.IsChain G.Adj := by
  induction w with
  | nil => simp [chainB]
  | cons x t ih =>
    cases t with
    | nil => simp [chainB]
    | cons y t =>
      simp only [chainB, List.tail_cons, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true] at ih ⊢
      rw [List.isChain_cons_cons, adjB_iff, ih]

/-- For adjacent `x` and `y`, `edgeIdx G x y` is (the index of) an edge joining them. -/
theorem edgeIdx_spec {x y : ℕ} (h : G.Adj x y) :
    ∃ hlt : edgeIdx G x y < G.edges.length, G.Joins ⟨edgeIdx G x y, hlt⟩ x y := by
  have hex : ∃ p ∈ G.edges, (p == (x, y) || p == (y, x)) = true := by
    rcases MGraph.adj_iff_mem.1 h with h | h
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  unfold Joins
  rw [ends_eq_getElem]
  exact this

/-- The steps of `x :: y :: t`. -/
theorem stepIdx_cons_cons (x y : ℕ) (t : List ℕ) :
    stepIdx G (x :: y :: t) = edgeIdx G x y :: stepIdx G (y :: t) := by
  simp [stepIdx]

/-- A nonempty chain of adjacent vertices is a walk whose edges are its steps `stepIdx`. -/
theorem exists_isWalk_stepIdx {w : List ℕ} (hne : w ≠ []) (h : w.IsChain G.Adj) :
    ∃ es : List G.Edge, G.IsWalk w es ∧ es.map Fin.val = stepIdx G w := by
  induction h with
  | nil => exact absurd rfl hne
  | singleton v => exact ⟨[], .single v, by simp [stepIdx]⟩
  | @cons_cons a b l hr _ ih =>
    obtain ⟨es, hes, hmap⟩ := ih (List.cons_ne_nil _ _)
    obtain ⟨hlt, hj⟩ := edgeIdx_spec hr
    exact ⟨⟨_, hlt⟩ :: es, .cons hj hes, by rw [stepIdx_cons_cons, List.map_cons, hmap]⟩

/-! ### The multiset of steps of a list of walks -/

/-- The multiplicity vector of the steps of the walks `ws`. -/
def wsMult (G : MGraph) (ws : List (List ℕ)) : G.Edge → ℕ :=
  fun e ↦ (ws.flatMap (stepIdx G)).count e.val

/-- The converter produces `wsMult`. -/
theorem mult_walksSol (ws : List (List ℕ)) : G.mult (walksSol G ws) = wsMult G ws := by
  funext e
  simp [MGraph.mult, walksSol, solOfIdx, wsMult, List.getD_eq_getElem?_getD, e.isLt]

/-- No walk, no step. -/
@[simp] theorem wsMult_nil : wsMult G [] = 0 := by
  funext e
  simp [wsMult]

/-- The steps of `w :: ws` are those of `w` and those of `ws`. -/
theorem wsMult_cons (w : List ℕ) (ws : List (List ℕ)) :
    wsMult G (w :: ws) = wsMult G [w] + wsMult G ws := by
  funext e
  simp [wsMult, List.count_append]

/-- The steps of `ws ++ ws'` are those of `ws` and those of `ws'`. -/
theorem wsMult_append (ws ws' : List (List ℕ)) :
    wsMult G (ws ++ ws') = wsMult G ws + wsMult G ws' := by
  funext e
  simp [wsMult, List.count_append]

/-- A nonempty chain: its steps are the edges of a walk. -/
theorem exists_isWalk_wsMult {w : List ℕ} (hne : w ≠ []) (h : w.IsChain G.Adj) :
    ∃ es : List G.Edge, G.IsWalk w es ∧ wsMult G [w] = edgeCount es := by
  obtain ⟨es, hes, hmap⟩ := exists_isWalk_stepIdx hne h
  refine ⟨es, hes, ?_⟩
  funext e
  simp only [wsMult, List.flatMap_cons, List.flatMap_nil, List.append_nil, edgeCount, ← hmap]
  exact List.count_map_of_injective _ _ Fin.val_injective _

/-- Walks of a list: nonempty chains of adjacent vertices. -/
def AreWalks (G : MGraph) (ws : List (List ℕ)) : Prop := ∀ w ∈ ws, w ≠ [] ∧ w.IsChain G.Adj

theorem AreWalks.cons {w : List ℕ} {ws : List (List ℕ)} (h : AreWalks G (w :: ws)) :
    w ≠ [] ∧ w.IsChain G.Adj := h w List.mem_cons_self

theorem AreWalks.tail {w : List ℕ} {ws : List (List ℕ)} (h : AreWalks G (w :: ws)) :
    AreWalks G ws := fun w' hw' ↦ h w' (List.mem_cons_of_mem _ hw')

theorem AreWalks.append {ws ws' : List (List ℕ)} (h : AreWalks G ws) (h' : AreWalks G ws') :
    AreWalks G (ws ++ ws') := by
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · exact h w hw
  · exact h' w hw

/-- The size of the steps of a list of walks: `size + |ws| = ∑ |w|`. -/
theorem size_wsMult {ws : List (List ℕ)} (hws : AreWalks G ws) :
    G.size (wsMult G ws) + ws.length = (ws.map List.length).sum := by
  induction ws with
  | nil => simp [size]
  | cons w ws ih =>
    obtain ⟨hne, hc⟩ := hws.cons
    obtain ⟨es, hes, heq⟩ := exists_isWalk_wsMult hne hc
    rw [wsMult_cons, size_add, heq, size_edgeCount, List.length_cons, List.map_cons,
      List.sum_cons, ← ih hws.tail, hes.length_eq]
    ring

/-- The charge of a list of walks is the sum of lengths plus the number of walks. -/
theorem chi_eq (ws : List (List ℕ)) : chi ws = (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => simp [chi]
  | cons w ws ih =>
    simp only [chi, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    ring

/-- The charge of a concatenation. -/
theorem chi_append (ws ws' : List (List ℕ)) : chi (ws ++ ws') = chi ws + chi ws' := by
  simp [chi]

/-- A step of a walk of `ws` is used by `wsMult G ws`. -/
theorem wsMult_pos_of_mem {w : List ℕ} {ws : List (List ℕ)} (hw : w ∈ ws) {e : G.Edge}
    (he : 0 < wsMult G [w] e) : 0 < wsMult G ws e := by
  simp only [wsMult, List.count_pos_iff, List.mem_flatMap] at he ⊢
  obtain ⟨w', hw', he⟩ := he
  rw [List.mem_singleton] at hw'
  exact ⟨w, hw, hw' ▸ he⟩

/-- Every vertex of a walk of `ws` is linked to its head by the steps of `ws`. -/
theorem linked_headD {ws : List (List ℕ)} (hws : AreWalks G ws) {w : List ℕ} (hw : w ∈ ws)
    {v : ℕ} (hv : v ∈ w) : G.Linked (fun e ↦ 0 < wsMult G ws e) v (w.headD 0) := by
  obtain ⟨hne, hc⟩ := hws w hw
  obtain ⟨es, hes, heq⟩ := exists_isWalk_wsMult hne hc
  have hhd : w.headD 0 ∈ w := by
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp
  refine (hes.linked hv hhd).mono fun e he ↦ wsMult_pos_of_mem hw ?_
  rw [heq]
  exact List.count_pos_iff.2 he

/-! ### Components -/

/-- **Representatives bound the components**: if every vertex is linked to an entry of `X`, there
are at most `|X|` components. -/
theorem numComponents_le (S : G.Edge → Prop) (X : List ℕ)
    (h : ∀ v ∈ G.verts, ∃ x ∈ X, G.Linked S v x) : G.numComponents S ≤ X.length := by
  classical
  unfold numComponents
  refine le_trans (Finset.card_le_card (t := X.toFinset.image
    fun x ↦ G.verts.toFinset.filter (G.Linked S x)) ?_) (le_trans Finset.card_image_le
      (List.toFinset_card_le X))
  intro A hA
  simp only [Finset.mem_image, List.mem_toFinset] at hA ⊢
  obtain ⟨v, hv, rfl⟩ := hA
  obtain ⟨x, hx, hvx⟩ := h v hv
  refine ⟨x, hx, ?_⟩
  ext y
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ hvx.trans h, fun h ↦ hvx.symm.trans h⟩

/-- **The price of pieces** (Lemma 10.16): if every vertex of `G` lies on one of the walks, the
price of their steps is at most their charge `∑ (|w| + 1)`. -/
theorem price_wsMult_le {ws : List (List ℕ)} (hws : AreWalks G ws)
    (hcov : ∀ v ∈ G.verts, ∃ w ∈ ws, v ∈ w) : G.price (wsMult G ws) ≤ chi ws := by
  have hcomp : G.numComponents (fun e ↦ 0 < wsMult G ws e) ≤ (ws.map fun w ↦ w.headD 0).length
      := by
    refine numComponents_le _ _ fun v hv ↦ ?_
    obtain ⟨w, hw, hvw⟩ := hcov v hv
    exact ⟨w.headD 0, List.mem_map_of_mem hw, linked_headD hws hw hvw⟩
  rw [List.length_map] at hcomp
  have hsize := size_wsMult hws
  rw [chi_eq]
  unfold price
  omega

/-! ### Odd vertices -/

/-- The walk `w` is open: its two ends differ. -/
def isOpen (w : List ℕ) : Bool := w.head? != w.getLast?

/-- A vertex of odd degree in the steps of `ws` is an end of an open walk of `ws`. -/
theorem exists_open_of_odd (hG : G.WF) {ws : List (List ℕ)} (hws : AreWalks G ws) {v : ℕ}
    (hodd : G.degOf (wsMult G ws) v % 2 = 1) :
    ∃ w ∈ ws, isOpen w = true ∧ (w.head? = some v ∨ w.getLast? = some v) := by
  induction ws with
  | nil => simp [degOf] at hodd
  | cons w ws ih =>
    rw [wsMult_cons, degOf_add] at hodd
    rcases Nat.even_or_odd (G.degOf (wsMult G [w]) v) with he | ho
    · obtain ⟨w', hw', h⟩ := ih hws.tail (by rw [Nat.even_iff] at he; omega)
      exact ⟨w', List.mem_cons_of_mem _ hw', h⟩
    · obtain ⟨hne, hc⟩ := hws.cons
      obtain ⟨es, hes, heq⟩ := exists_isWalk_wsMult hne hc
      have hdeg := hes.degOf_edgeCount hG v
      rw [← heq] at hdeg
      rw [Nat.odd_iff] at ho
      refine ⟨w, List.mem_cons_self, ?_⟩
      by_cases hh : w.head? = some v <;> by_cases hl : w.getLast? = some v
      · rw [ite_eq_left hh, ite_eq_left hl] at hdeg
        omega
      · exact ⟨by simp [isOpen, hh, Ne.symm hl], Or.inl hh⟩
      · exact ⟨by simp [isOpen, hl, hh], Or.inr hl⟩
      · rw [ite_eq_right hh, ite_eq_right hl] at hdeg
        omega

/-- **Odd vertices**: at most two per open walk. -/
theorem oddCount_wsMult_le (hG : G.WF) {ws : List (List ℕ)} (hws : AreWalks G ws) :
    G.oddCount (wsMult G ws) ≤ 2 * (ws.filter isOpen).length := by
  set E := (ws.filter isOpen).flatMap fun w ↦ [w.headD 0, w.getLastD 0] with hE
  have hsub : G.oddSet (wsMult G ws) ⊆ E := by
    intro v hv
    simp only [oddSet, List.mem_filter, decide_eq_true_eq] at hv
    obtain ⟨w, hw, hop, hend⟩ := exists_open_of_odd hG hws hv.2
    rw [hE, List.mem_flatMap]
    refine ⟨w, List.mem_filter.2 ⟨hw, hop⟩, ?_⟩
    rcases hend with h | h
    · simp [List.headD_eq_head?_getD, h]
    · simp [h]
  have hnd : (G.oddSet (wsMult G ws)).Nodup := hG.nodup.filter _
  have := (hnd.subperm hsub).length_le
  have hlen : E.length = 2 * (ws.filter isOpen).length := by
    rw [hE, List.length_flatMap]
    simp [mul_comm]
  unfold oddCount
  omega

/-- Closed walks do not count among the open walks. -/
theorem filter_isOpen_append_closed (ws ws' : List (List ℕ))
    (h : ∀ w ∈ ws', isOpen w = false) :
    (ws ++ ws').filter isOpen = ws.filter isOpen := by
  rw [List.filter_append, (List.filter_eq_nil_iff (l := ws')).2 (fun w hw ↦ by simp [h w hw]),
    List.append_nil]

/-! ### Sizes of solutions -/

/-- The computable size `solSize` is the size of the multiplicity vector. -/
theorem solSize_eq (m : List ℕ) : solSize G m = G.size (G.mult m) := by
  unfold solSize size MGraph.mult
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ m.getD i 0)]
  generalize G.edges.length = n
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

end SixPrize

end GraphicTSP
