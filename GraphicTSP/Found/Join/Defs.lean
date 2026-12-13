module

public import GraphicTSP.Found.Spec
public import GraphicTSP.Found.Graph.Read

/-!
# Minimum `T`-joins: the reduction to nonnegative weights on the free edges

The first half of the general minimum `T`-join algorithm of Theorem 2.10 (Lemma 2.11), which is
used for the parity networks (Lemma 5.3) and in §9: a query `q : JoinQuery` with signed rational
weights and fixed bits is reduced to a `T'`-join problem with nonnegative weights on the
subgraph of the edges whose bit is not fixed. The second half (the gadget whose perfect matchings
are the `T'`-joins) is `Found/Join/Gadget.lean`, and the algorithm is `Found/Join/MinJoin.lean`.

## The reduction

Write `w` for the weights of the query.

* **Base set.** `baseB q i` is the fixed bit of the edge `i` if it has one (`true` if some fixed
  pair of `i` says `true`), and otherwise `w i < 0`. A feasible join `J` agrees with `baseB` on
  every fixed edge (`eq_baseB_of_feasible`), so `K = J xor baseB` lives on the **free edges**
  `freeIdx q` (the edges without a fixed pair).
* **Parity.** Symmetric differences add degrees modulo two (`degOf_ind_xor_mod`), so `J` is odd
  exactly at `T` iff `K` is odd exactly at `target q`: the vertices where `[v ∈ T]` differs from
  the parity of the degree of `baseB`.
* **Weights.** `w(J) = w(baseB) + ∑_{i ∈ K} |w i|`: on a free edge the base bit is the sign of
  its weight (`sum_ite_xor`, `coeff_free`).
* **The free subgraph** `freeGraph q = q.G.sub q.G.verts (freeIdx q)`: its edge `j` is the edge
  `subEdge (freeIdx_lt q) j` of `q.G`. Degrees and weights of an edge set `K` of the subgraph equal
  those of its image `liftE` in `q.G` (`degOf_liftE`, `sum_liftE`), and an edge set of `q.G` on
  the free edges is the image of its restriction (`liftE_restrict`).
* **Natural costs.** `costs q`: the weight `|w i|` of each free edge times the product of all
  denominators `denProd q`, a natural number in binary (`cast_scaleQ`).

## Main results

* `tJoin_restrictJ`, `cost_eq_restrictJ`: a feasible join gives a `target q`-join of the free
  subgraph, `restrictJ q J`, whose weight under `|w|` is `w(J) − w(baseB)`;
* `feasible_outList`, `cost_outList`: conversely, from a `target q`-join of the free subgraph
  given as a list `kl`, the list `outList q kl` is a feasible join (when some feasible join
  exists, which settles the fixed bits) of weight `w(baseB) + ∑_{kl} |w|`;
* `feasibleB_iff`: the runtime check `feasibleB q l` decides `q.Feasible (q.G.bits l)`.
-/

@[expose] public section

namespace GraphicTSP

namespace TJoin

open Finset Matching

/-! ### Degrees of edge sets -/

section Degrees

variable {G : MGraph}

/-- The degree of an edge set counts its edges at the vertex. -/
theorem degOf_ind_eq_card (F : G.Edge → Bool) (v : ℕ) :
    G.degOf (G.ind F) v = (univ.filter fun e ↦ F e = true ∧ G.Incident e v).card := by
  unfold MGraph.degOf MGraph.ind
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases hF : F e = true <;> by_cases hI : G.Incident e v <;> simp [hF, hI]

/-- The degree of an edge set is its `degIn`. -/
theorem degOf_ind_eq_degIn (F : G.Edge → Bool) (v : ℕ) :
    G.degOf (G.ind F) v = degIn G (fun e ↦ F e = true) v := by
  rw [degOf_ind_eq_card, degIn]
  congr 1
  ext e
  simp

/-- **Symmetric differences** add degrees: `A Δ B` plus twice `A ∩ B` is `A + B`. -/
theorem degOf_ind_xor (A B : G.Edge → Bool) (v : ℕ) :
    G.degOf (G.ind fun e ↦ xor (A e) (B e)) v + 2 * G.degOf (G.ind fun e ↦ A e && B e) v =
      G.degOf (G.ind A) v + G.degOf (G.ind B) v := by
  have h : ((G.ind fun e ↦ xor (A e) (B e)) + 2 • G.ind fun e ↦ A e && B e) =
      G.ind A + G.ind B := by
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, MGraph.ind]
    rcases Bool.eq_false_or_eq_true (A e) with h | h <;>
      rcases Bool.eq_false_or_eq_true (B e) with h' | h' <;> simp [h, h']
  have := congrArg (G.degOf · v) h
  simpa only [MGraph.degOf_add, MGraph.degOf_smul] using this

/-- Symmetric differences add degrees modulo two. -/
theorem degOf_ind_xor_mod (A B : G.Edge → Bool) (v : ℕ) :
    G.degOf (G.ind fun e ↦ xor (A e) (B e)) v % 2 =
      (G.degOf (G.ind A) v + G.degOf (G.ind B) v) % 2 := by
  have := degOf_ind_xor A B v
  omega

/-- Weights of a symmetric difference: `w(A Δ K) = w(A) + ∑_{e ∈ K} ±w(e)`, with the sign `−`
on the edges of `A`. -/
theorem sum_ite_xor (f : G.Edge → ℚ) (A K : G.Edge → Bool) :
    (∑ e, if xor (A e) (K e) then f e else 0) =
      (∑ e, if A e then f e else 0) + ∑ e, if K e then (if A e then -f e else f e) else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  cases hA : A e <;> cases hK : K e <;> simp

/-- The parity bookkeeping of the reduction, from a join to its symmetric difference. -/
theorem parity_of_xor {a b c : ℕ} {P Q : Prop} (h : c % 2 = (a + b) % 2) (hc : c % 2 = 1 ↔ P)
    (hQ : Q ↔ (P ↔ a % 2 = 0)) : b % 2 = 1 ↔ Q := by
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb := Nat.mod_two_eq_zero_or_one b
  by_cases hP : P <;> by_cases hQ' : Q <;>
    simp only [hP, hQ', true_iff, false_iff, iff_true, iff_false] at hc hQ ⊢ <;> omega

/-- The parity bookkeeping of the reduction, back from the symmetric difference to a join. -/
theorem parity_of_xor' {a b c : ℕ} {P Q : Prop} (h : c % 2 = (a + b) % 2) (hb : b % 2 = 1 ↔ Q)
    (hQ : Q ↔ (P ↔ a % 2 = 0)) : c % 2 = 1 ↔ P := by
  have ha := Nat.mod_two_eq_zero_or_one a
  have hb' := Nat.mod_two_eq_zero_or_one b
  by_cases hP : P <;> by_cases hQ' : Q <;>
    simp only [hP, hQ', true_iff, false_iff, iff_true, iff_false] at hb hQ ⊢ <;> omega

end Degrees

/-! ### Degrees read from lists -/

/-- The degree at `v` of the edge set `l` (a list aligned with `G.edges`), computed from the
lists. -/
def degL (G : MGraph) (l : List Bool) (v : ℕ) : ℕ :=
  ((List.range G.edges.length).filter fun i ↦ l.getD i false && G.incN i v).length

/-- The degree computed from the lists is the degree. -/
theorem degL_eq (G : MGraph) (l : List Bool) (v : ℕ) :
    degL G l v = G.degOf (G.ind (G.bits l)) v := by
  rw [degOf_ind_eq_card, degL, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Bool.and_eq_true]
  constructor
  · rintro ⟨hn, hb, hi⟩
    exact ⟨⟨n, hn⟩, ⟨hb, (MGraph.incN_iff hn).1 hi⟩, rfl⟩
  · rintro ⟨e, ⟨hb, hi⟩, rfl⟩
    exact ⟨e.isLt, hb, (MGraph.incN_iff e.isLt).2 hi⟩

/-! ### The subgraph on a list of edge indices -/

section Sub

variable {G : MGraph} {fr : List ℕ}

@[simp] theorem length_sub_edges (vs : List ℕ) : (G.sub vs fr).edges.length = fr.length := by
  simp [MGraph.sub]

/-- The edge of `G` behind the edge `j` of the subgraph with the edges `fr`. -/
def subEdge (hfr : ∀ i ∈ fr, i < G.edges.length) (j : (G.sub G.verts fr).Edge) : G.Edge :=
  ⟨fr[j.val]'(by simpa using j.isLt), hfr _ (List.getElem_mem _)⟩

variable (hfr : ∀ i ∈ fr, i < G.edges.length)

@[simp] theorem subEdge_val (j : (G.sub G.verts fr).Edge) :
    (subEdge hfr j).val = fr[j.val]'(by simpa using j.isLt) := rfl

theorem ends_sub (j : (G.sub G.verts fr).Edge) :
    (G.sub G.verts fr).ends j = G.ends (subEdge hfr j) := by
  have h1 : (G.sub G.verts fr).ends j =
      G.edges.getD (fr[j.val]'(by simpa using j.isLt)) (0, 0) := by
    change (fr.map fun i ↦ G.edges.getD i (0, 0))[j.val] = _
    rw [List.getElem_map]
  rw [h1, List.getD_eq_getElem _ _ (hfr _ (List.getElem_mem _))]
  rfl

theorem incident_sub (j : (G.sub G.verts fr).Edge) (v : ℕ) :
    (G.sub G.verts fr).Incident j v ↔ G.Incident (subEdge hfr j) v := by
  simp only [MGraph.Incident, ends_sub hfr]

theorem subEdge_injective (hnd : fr.Nodup) : Function.Injective (subEdge hfr) := by
  intro i j h
  have h' := congrArg Fin.val h
  simp only [subEdge_val] at h'
  exact Fin.ext ((hnd.getElem_inj_iff).1 h')

include hfr in
/-- The subgraph of a well-formed graph with some of its edges is well formed. -/
theorem sub_wf (hG : G.WF) : (G.sub G.verts fr).WF := by
  refine ⟨hG.1, fun p hp ↦ ?_⟩
  simp only [MGraph.sub, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  rw [List.getD_eq_getElem _ _ (hfr i hi)]
  exact hG.2 _ (List.getElem_mem _)

/-- An edge set of the subgraph as an edge set of `G`. -/
def liftE (K : (G.sub G.verts fr).Edge → Bool) (e : G.Edge) : Bool :=
  decide (∃ j, subEdge hfr j = e ∧ K j = true)

theorem liftE_eq_true {K : (G.sub G.verts fr).Edge → Bool} {e : G.Edge} :
    liftE hfr K e = true ↔ ∃ j, subEdge hfr j = e ∧ K j = true := by
  simp [liftE]

theorem val_mem_of_liftE {K : (G.sub G.verts fr).Edge → Bool} {e : G.Edge}
    (h : liftE hfr K e = true) : e.val ∈ fr := by
  obtain ⟨j, rfl, -⟩ := (liftE_eq_true hfr).1 h
  exact List.getElem_mem _

/-- The image of an edge set of the subgraph has the same degrees. -/
theorem degOf_liftE (hnd : fr.Nodup) (K : (G.sub G.verts fr).Edge → Bool) (v : ℕ) :
    G.degOf (G.ind (liftE hfr K)) v = (G.sub G.verts fr).degOf ((G.sub G.verts fr).ind K) v := by
  rw [degOf_ind_eq_card, degOf_ind_eq_card,
    ← Finset.card_map ⟨subEdge hfr, subEdge_injective hfr hnd⟩]
  congr 1
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, liftE_eq_true]
  constructor
  · rintro ⟨⟨j, rfl, hj⟩, hi⟩
    exact ⟨j, ⟨hj, (incident_sub hfr j v).2 hi⟩, rfl⟩
  · rintro ⟨j, ⟨hj, hi⟩, rfl⟩
    exact ⟨⟨j, rfl, hj⟩, (incident_sub hfr j v).1 hi⟩

/-- The image of an edge set of the subgraph has the same weights. -/
theorem sum_liftE (hnd : fr.Nodup) (K : (G.sub G.verts fr).Edge → Bool) (f : G.Edge → ℚ) :
    (∑ e, if liftE hfr K e then f e else 0) = ∑ j, if K j then f (subEdge hfr j) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hmap := Finset.sum_map (univ.filter fun j ↦ K j = true)
    ⟨subEdge hfr, subEdge_injective hfr hnd⟩ f
  simp only [Function.Embedding.coeFn_mk] at hmap
  rw [← hmap]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.coeFn_mk, liftE_eq_true]
  constructor
  · rintro ⟨j, rfl, hj⟩
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, rfl, hj⟩

/-- An edge set of `G` on the edges `fr` is the image of its restriction to the subgraph. -/
theorem liftE_restrict (J : G.Edge → Bool) (hJ : ∀ e, J e = true → e.val ∈ fr) :
    liftE hfr (fun j ↦ J (subEdge hfr j)) = J := by
  funext e
  by_cases he : J e = true
  · rw [he, liftE_eq_true]
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem (hJ e he)
    refine ⟨⟨k, by simpa using hk⟩, Fin.ext ?_, ?_⟩
    · simpa using hke
    · have : subEdge hfr ⟨k, by simpa using hk⟩ = e := Fin.ext (by simpa using hke)
      rw [this, he]
  · rw [Bool.not_eq_true] at he
    rw [he]
    by_contra hl
    rw [Bool.not_eq_false, liftE_eq_true] at hl
    obtain ⟨j, rfl, hj⟩ := hl
    rw [he] at hj
    exact Bool.false_ne_true hj

/-- The image of an edge set of the subgraph, as a list aligned with `G.edges`. -/
def liftList (fr : List ℕ) (m : ℕ) (kl : List Bool) : List Bool :=
  (List.range m).map fun i ↦ fr.contains i && kl.getD (fr.idxOf i) false

theorem bits_liftList (hnd : fr.Nodup) (kl : List Bool) :
    G.bits (liftList fr G.edges.length kl) = liftE hfr ((G.sub G.verts fr).bits kl) := by
  funext e
  simp only [MGraph.bits, liftList]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  by_cases he : e.val ∈ fr
  · have hlt : fr.idxOf e.val < fr.length := List.idxOf_lt_length_of_mem he
    have hj : subEdge hfr ⟨fr.idxOf e.val, by simpa using hlt⟩ = e :=
      Fin.ext (by simp [List.getElem_idxOf hlt])
    rw [List.contains_iff_mem.2 he, Bool.true_and]
    apply Eq.symm
    by_cases hk : kl.getD (fr.idxOf e.val) false = true
    · rw [hk, liftE_eq_true]
      exact ⟨_, hj, hk⟩
    · rw [Bool.not_eq_true] at hk
      rw [hk]
      by_contra hl
      rw [Bool.not_eq_false, liftE_eq_true] at hl
      obtain ⟨j, hje, hjk⟩ := hl
      have hjj : j = ⟨fr.idxOf e.val, by simpa using hlt⟩ :=
        subEdge_injective hfr hnd (hje.trans hj.symm)
      rw [hjj] at hjk
      simp only [MGraph.bits] at hjk
      rw [hk] at hjk
      exact Bool.false_ne_true hjk
  · have : fr.contains e.val = false := by simpa using he
    rw [this, Bool.false_and]
    apply Eq.symm
    by_contra hl
    rw [Bool.not_eq_false] at hl
    exact he (val_mem_of_liftE hfr hl)

end Sub

/-! ### The reduction -/

variable (q : JoinQuery)

/-- The edge `i` has a fixed bit. -/
def fixedAny (i : ℕ) : Bool := q.fix.any fun p ↦ p.1 == i

/-- Some fixed bit of the edge `i` is `true`. -/
def fixedTrue (i : ℕ) : Bool := q.fix.any fun p ↦ p.1 == i && p.2

/-- The **base set**: the fixed bit on a fixed edge, the sign of the weight on a free edge. -/
def baseB (i : ℕ) : Bool := if fixedAny q i then fixedTrue q i else decide (q.w.getD i 0 < 0)

/-- The base set as a list aligned with the edges. -/
def baseList : List Bool := (List.range q.G.edges.length).map (baseB q)

/-- The **free edges**: the indices of the edges without a fixed bit. -/
def freeIdx : List ℕ := (List.range q.G.edges.length).filter fun i ↦ !fixedAny q i

/-- The subgraph of the free edges. -/
abbrev freeGraph : MGraph := q.G.sub q.G.verts (freeIdx q)

/-- The **target set**: the vertices where membership in `T` differs from the parity of the degree
of the base set. -/
def target : List ℕ :=
  q.G.verts.filter fun v ↦ xor (q.T.contains v) (degL q.G (baseList q) v % 2 == 1)

/-- The product of the denominators of the weights. -/
def denProd : ℕ := (q.w.map Rat.den).prod

/-- `|x|` times `D`, a natural number when the denominator of `x` divides `D`. -/
def scaleQ (D : ℕ) (x : ℚ) : ℕ := x.num.natAbs * (D / x.den)

/-- The natural costs of the free edges: `|w i| · denProd q`. -/
def costs : List ℕ := (freeIdx q).map fun i ↦ scaleQ (denProd q) (q.w.getD i 0)

/-- The output: the base set, toggled on the free edges selected by `kl` (a list aligned with the
edges of the free subgraph). -/
def outList (kl : List Bool) : List Bool :=
  (List.range q.G.edges.length).map fun i ↦
    xor (baseB q i) ((freeIdx q).contains i && kl.getD ((freeIdx q).idxOf i) false)

/-- The **runtime check**: the edge set `l` is a feasible join of `q` (`feasibleB_iff`). -/
def feasibleB (l : List Bool) : Bool :=
  q.G.verts.all (fun v ↦ (degL q.G l v % 2 == 1) == q.T.contains v) &&
    q.fix.all fun p ↦ !decide (p.1 < q.G.edges.length) || l.getD p.1 false == p.2

/-! ### Fixed bits and free edges -/

theorem fixedAny_iff (i : ℕ) : fixedAny q i = true ↔ ∃ p ∈ q.fix, p.1 = i := by
  simp [fixedAny]

theorem fixedTrue_iff (i : ℕ) : fixedTrue q i = true ↔ ∃ p ∈ q.fix, p.1 = i ∧ p.2 = true := by
  simp [fixedTrue]

theorem mem_freeIdx {i : ℕ} : i ∈ freeIdx q ↔ i < q.G.edges.length ∧ fixedAny q i = false := by
  simp [freeIdx]

theorem freeIdx_nodup : (freeIdx q).Nodup := List.nodup_range.filter _

theorem freeIdx_lt : ∀ i ∈ freeIdx q, i < q.G.edges.length := fun _ hi ↦ ((mem_freeIdx q).1 hi).1

theorem fixedAny_subEdge (j : (freeGraph q).Edge) :
    fixedAny q (subEdge (freeIdx_lt q) j) = false :=
  ((mem_freeIdx q).1 (List.getElem_mem _)).2

theorem freeGraph_wf (hG : q.G.WF) : (freeGraph q).WF := sub_wf (freeIdx_lt q) hG

@[simp] theorem freeGraph_verts : (freeGraph q).verts = q.G.verts := rfl

/-- A feasible join agrees with the base set on the fixed edges. -/
theorem eq_baseB_of_feasible {J : q.G.Edge → Bool} (hJ : q.Feasible J) (e : q.G.Edge)
    (he : fixedAny q e = true) : J e = baseB q e := by
  obtain ⟨p, hp, hpe⟩ := (fixedAny_iff q e).1 he
  have hJe : J e = p.2 := hJ.2 p hp e hpe.symm
  simp only [baseB, he, ite_true]
  cases h : J e
  · symm
    rw [Bool.eq_false_iff]
    intro ht
    obtain ⟨p', hp', hp'e, hp't⟩ := (fixedTrue_iff q e).1 ht
    have := hJ.2 p' hp' e hp'e.symm
    rw [h, hp't] at this
    exact Bool.false_ne_true this
  · exact ((fixedTrue_iff q e).2 ⟨p, hp, hpe, hJe ▸ h⟩).symm

/-- On a free edge the signed coefficient `±w` of the reduction is `|w|`. -/
theorem coeff_free {i : ℕ} (hi : fixedAny q i = false) :
    (if baseB q i then -q.w.getD i 0 else q.w.getD i 0) = |q.w.getD i 0| := by
  simp only [baseB, hi, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  by_cases hw : q.w.getD i 0 < 0
  · simp only [hw, ↓reduceIte, abs_of_neg hw]
  · simp only [hw, ↓reduceIte, abs_of_nonneg (not_lt.1 hw)]

theorem bits_baseList : q.G.bits (baseList q) = fun e : q.G.Edge ↦ baseB q e := by
  funext e
  simp only [MGraph.bits, baseList]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

/-- Membership in the target set. -/
theorem mem_target_iff {v : ℕ} (hv : v ∈ q.G.verts) :
    v ∈ target q ↔
      (v ∈ q.T ↔ q.G.degOf (q.G.ind fun e ↦ baseB q e) v % 2 = 0) := by
  simp only [target, List.mem_filter, hv, true_and, degL_eq, bits_baseList]
  rcases Nat.mod_two_eq_zero_or_one (q.G.degOf (q.G.ind fun e ↦ baseB q e) v) with h | h <;>
    by_cases hT : v ∈ q.T <;> simp [h, hT]

/-! ### From feasible joins to joins of the free subgraph -/

/-- The restriction of `J Δ baseB` to the free subgraph. -/
def restrictJ (J : q.G.Edge → Bool) (j : (freeGraph q).Edge) : Bool :=
  xor (J (subEdge (freeIdx_lt q) j)) (baseB q (subEdge (freeIdx_lt q) j))

/-- For a feasible join `J`, the edge set `J Δ baseB` lives on the free edges and is the image
of its restriction. -/
theorem liftE_restrictJ {J : q.G.Edge → Bool} (hJ : q.Feasible J) :
    liftE (freeIdx_lt q) (restrictJ q J) = fun e : q.G.Edge ↦ xor (J e) (baseB q e) := by
  refine liftE_restrict (freeIdx_lt q) (fun e : q.G.Edge ↦ xor (J e) (baseB q e))
    fun e he ↦ ?_
  refine (mem_freeIdx q).2 ⟨e.isLt, ?_⟩
  by_contra hf
  rw [Bool.not_eq_false] at hf
  rw [eq_baseB_of_feasible q hJ e hf, Bool.xor_self] at he
  exact Bool.false_ne_true he

/-- **A feasible join gives a `target`-join of the free subgraph.** -/
theorem tJoin_restrictJ {J : q.G.Edge → Bool} (hJ : q.Feasible J) :
    ∀ v ∈ (freeGraph q).verts,
      ((freeGraph q).degOf ((freeGraph q).ind (restrictJ q J)) v % 2 = 1 ↔ v ∈ target q) := by
  intro v hv
  rw [freeGraph_verts] at hv
  rw [← degOf_liftE (freeIdx_lt q) (freeIdx_nodup q), liftE_restrictJ q hJ]
  have hxor := degOf_ind_xor_mod (fun e ↦ baseB q e) (fun e ↦ xor (J e) (baseB q e)) v
  have hJJ : (fun e : q.G.Edge ↦ xor (baseB q e) (xor (J e) (baseB q e))) = J := by
    funext e
    cases hJ : J e <;> cases hB : baseB q e <;> rfl
  rw [hJJ] at hxor
  exact parity_of_xor hxor (hJ.1 v hv) (mem_target_iff q hv)

/-- The weight of a feasible join: the base weight plus the `|w|`-weight of its restriction. -/
theorem cost_eq_restrictJ {J : q.G.Edge → Bool} (hJ : q.Feasible J) :
    q.cost J = q.cost (fun e ↦ baseB q e) +
      ∑ j, if restrictJ q J j then |q.w.getD (subEdge (freeIdx_lt q) j) 0| else 0 := by
  have hJJ : J = fun e : q.G.Edge ↦
      xor (baseB q e) (liftE (freeIdx_lt q) (restrictJ q J) e) := by
    rw [liftE_restrictJ q hJ]
    funext e
    beta_reduce
    cases hJ : J e <;> cases hB : baseB q e <;> rfl
  conv_lhs => rw [JoinQuery.cost, hJJ]
  rw [sum_ite_xor, sum_liftE (freeIdx_lt q) (freeIdx_nodup q)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_free q (fixedAny_subEdge q j)]

/-! ### From joins of the free subgraph to feasible joins -/

theorem bits_outList (kl : List Bool) :
    q.G.bits (outList q kl) =
      fun e : q.G.Edge ↦ xor (baseB q e) (liftE (freeIdx_lt q) ((freeGraph q).bits kl) e) := by
  have h := bits_liftList (freeIdx_lt q) (freeIdx_nodup q) kl
  funext e
  have he := congrFun h e
  simp only [MGraph.bits, liftList, outList] at he ⊢
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range] at he ⊢
  rw [← he]

/-- **A `target`-join of the free subgraph gives a feasible join**, provided some feasible join
exists (which makes the fixed bits consistent). -/
theorem feasible_outList {kl : List Bool}
    (hK : ∀ v ∈ (freeGraph q).verts, ((freeGraph q).degOf
      ((freeGraph q).ind ((freeGraph q).bits kl)) v % 2 = 1 ↔ v ∈ target q))
    (hex : ∃ J, q.Feasible J) : q.Feasible (q.G.bits (outList q kl)) := by
  rw [bits_outList]
  refine ⟨fun v hv ↦ ?_, fun p hp e hpe ↦ ?_⟩
  · have hxor := degOf_ind_xor_mod (fun e ↦ baseB q e)
      (liftE (freeIdx_lt q) ((freeGraph q).bits kl)) v
    rw [degOf_liftE (freeIdx_lt q) (freeIdx_nodup q)] at hxor
    exact parity_of_xor' hxor (hK v hv) (mem_target_iff q hv)
  · obtain ⟨J, hJ⟩ := hex
    have hfix : fixedAny q e = true := (fixedAny_iff q e).2 ⟨p, hp, hpe.symm⟩
    have hl : liftE (freeIdx_lt q) ((freeGraph q).bits kl) e = false := by
      by_contra hl
      rw [Bool.not_eq_false] at hl
      have := ((mem_freeIdx q).1 (val_mem_of_liftE (freeIdx_lt q) hl)).2
      rw [hfix] at this
      exact Bool.noConfusion this
    beta_reduce
    rw [hl, Bool.xor_false, ← eq_baseB_of_feasible q hJ e hfix]
    exact hJ.2 p hp e hpe

/-- The weight of the output: the base weight plus the `|w|`-weight of `kl`. -/
theorem cost_outList (kl : List Bool) :
    q.cost (q.G.bits (outList q kl)) = q.cost (fun e ↦ baseB q e) +
      ∑ j, if (freeGraph q).bits kl j then |q.w.getD (subEdge (freeIdx_lt q) j) 0| else 0 := by
  rw [JoinQuery.cost, bits_outList, sum_ite_xor, sum_liftE (freeIdx_lt q) (freeIdx_nodup q)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_free q (fixedAny_subEdge q j)]

/-! ### The runtime check -/

/-- The runtime check decides feasibility. -/
theorem feasibleB_iff (l : List Bool) : feasibleB q l = true ↔ q.Feasible (q.G.bits l) := by
  unfold feasibleB JoinQuery.Feasible
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine and_congr (forall_congr' fun v ↦ forall_congr' fun _ ↦ ?_)
    (forall_congr' fun p ↦ forall_congr' fun _ ↦ ?_)
  · rw [degL_eq]
    rcases Nat.mod_two_eq_zero_or_one (q.G.degOf (q.G.ind (q.G.bits l)) v) with h | h <;>
      by_cases hT : v ∈ q.T <;> simp [h, hT]
  · constructor
    · intro h e he
      have hlt : p.1 < q.G.edges.length := he ▸ e.isLt
      simp only [hlt, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
      simp only [MGraph.bits, he, h]
    · intro h
      by_cases hlt : p.1 < q.G.edges.length
      · have := h ⟨p.1, hlt⟩ rfl
        simp only [MGraph.bits] at this
        simp only [hlt, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq]
        exact this
      · simp [hlt]

/-! ### Natural costs -/

theorem denProd_pos : 0 < denProd q :=
  List.prod_pos fun d hd ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hd
    exact x.den_pos

theorem den_dvd_denProd (i : ℕ) : (q.w.getD i 0).den ∣ denProd q := by
  rw [List.getD_eq_getElem?_getD]
  cases h : q.w[i]? with
  | none => simp
  | some x =>
    exact List.dvd_prod (List.mem_map.2 ⟨x, List.mem_of_getElem? h, rfl⟩)

/-- `scaleQ D x` is `|x| · D` when the denominator of `x` divides `D`. -/
theorem cast_scaleQ {D : ℕ} {x : ℚ} (h : x.den ∣ D) : (scaleQ D x : ℚ) = |x| * D := by
  obtain ⟨k, rfl⟩ := h
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have hk : x.den * k / x.den = k := Nat.mul_div_cancel_left k x.den_pos
  have hx : |x| = (x.num.natAbs : ℚ) / x.den := by
    conv_lhs => rw [← Rat.num_div_den x]
    rw [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  rw [scaleQ, hk, hx, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem length_costs : (costs q).length = (freeGraph q).edges.length := by
  simp [costs, freeGraph]

theorem getD_costs (j : (freeGraph q).Edge) :
    (costs q).getD j 0 = scaleQ (denProd q) (q.w.getD (subEdge (freeIdx_lt q) j) 0) := by
  have hj : (j : ℕ) < (freeIdx q).length := by simpa [freeGraph] using j.isLt
  rw [costs, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rfl

/-- The natural cost of a free edge is `|w| · denProd q`. -/
theorem cast_getD_costs (j : (freeGraph q).Edge) :
    ((costs q).getD j 0 : ℚ) = |q.w.getD (subEdge (freeIdx_lt q) j) 0| * denProd q := by
  rw [getD_costs, cast_scaleQ (den_dvd_denProd q _)]

end TJoin

end GraphicTSP
