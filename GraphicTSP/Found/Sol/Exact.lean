module

public import GraphicTSP.Found.PolyTime.Search
public import GraphicTSP.Found.Graph.Ops
public import GraphicTSP.Found.Graph.Reduce

/-!
# The capped exact solver

The exact cost `c_W(X)` of Definition 2.7 (`MGraph.cW`): the least size of a multiset of edges
inside `W` that connects `W` and has odd set `X` on `W` (`MGraph.IsConnOdd`). For `W` with few
edges inside, it is found by brute force over the multiplicity vectors `{0, 1, 2}` on the edges
inside `W`, capped inside the solver (Lemma 2.21).

* **Multiplicities at most two suffice** (`Exact.isConnOdd_reduce`): `reduce m` (multiplicities
  at most two, `Found/Graph/Reduce.lean`) keeps the support, hence the edges inside `W` and the
  linkage, and the parities of the degrees, and is not larger. So a least solution with
  multiplicities at most two exists (`Exact.exists_isConnOdd_size_eq_cW`); `Exact.cW_le_size`.
* **Decision procedures on lists** (namespace `Exact`), for a list `l` aligned with the edges:
  `suppIdx` (the used edges), `labels` (component labels of the used edges, by Kruskal's greedy
  `MGraph.kruskal` of `Found/Graph/Forest.lean`; `isLabeling_labels`), `connOnB` (`connOnB_iff`:
  the used edges link every two vertices of `W`), `degL` (`degL_eq`: the degree), `parityB`
  (`parityB_iff`: the odd vertices of `W` are those of `X`), `connOddB` (`connOddB_iff`: all of
  `IsConnOdd` for a solution inside `W`).
* **The solver** `exactConn cap (G, W, X)`: `Search.capMin cap` over the vectors on the
  `(G.insideIdx W).length` edges inside `W`, lifted to `G` by `liftSol`, with test `connOddB`
  and cost the sum; `none` beyond the cap. Correct when `G` is well formed, `W ⊆ V(G)` and at
  most `cap` edges lie inside `W` (`exactConn_some`, `exactConn_none`,
  `size_exactConn_eq_cW`); polynomial on every input for every fixed `cap` (`exactConn_polytime`,
  composable form `exactConn'`: the enumeration has at most `4^cap` vectors whatever the input).
  Certificates of the pieces: `Exact.insideIdx'`, `Exact.liftSol'`, `Exact.connOddB'`.
* **The contract**: `isExactConnAlg_exactConn cap : IsExactConnAlg cap (exactConn cap)`
  (`Found/Spec.lean`).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime

namespace Exact

open MGraph

variable {G : MGraph}

/-! ### Multiplicities at most two -/

/-- **Reducing multiplicities keeps a solution**: `reduce m` lives inside `W`, connects `W` and has
the odd vertices of `m`. -/
theorem isConnOdd_reduce {m : G.Edge → ℕ} {W X : List ℕ} (h : G.IsConnOdd m W X) :
    G.IsConnOdd (MGraph.reduce m) W X := by
  obtain ⟨hin, hconn, hodd⟩ := h
  refine ⟨fun e he ↦ hin e (reduce_pos_iff.1 he), fun u hu v hv ↦ ?_, fun v hv ↦ ?_⟩
  · exact (hconn u hu v hv).mono fun e he ↦ reduce_pos_iff.2 he
  · have h := even_degOf_reduce_iff m v
    rw [Nat.even_iff, Nat.even_iff] at h
    rw [← hodd v hv]
    omega

/-- **An optimal solution with multiplicities at most two**: if some solution exists, one with
multiplicities at most two has size `c_W(X)`. -/
theorem exists_isConnOdd_size_eq_cW {W X : List ℕ} (h : ∃ m, G.IsConnOdd m W X) :
    ∃ m, G.IsConnOdd m W X ∧ G.size m = G.cW W X ∧ ∀ e, m e ≤ 2 := by
  have hne : {k | ∃ m : G.Edge → ℕ, G.IsConnOdd m W X ∧ G.size m = k}.Nonempty :=
    let ⟨m, hm⟩ := h; ⟨_, m, hm, rfl⟩
  obtain ⟨m, hm, hsize⟩ := Nat.sInf_mem hne
  refine ⟨MGraph.reduce m, isConnOdd_reduce hm, le_antisymm ?_
    (Nat.sInf_le ⟨_, isConnOdd_reduce hm, rfl⟩), reduce_le_two m⟩
  rw [cW, ← hsize]
  exact size_reduce_le m

/-- The exact cost is at most the size of any solution. -/
theorem cW_le_size {W X : List ℕ} {m : G.Edge → ℕ} (h : G.IsConnOdd m W X) :
    G.cW W X ≤ G.size m :=
  Nat.sInf_le ⟨m, h, rfl⟩

/-- The size of a list as a multiset is its sum, when it is aligned with the edges. -/
theorem size_mult_eq_sum {l : List ℕ} (hl : l.length = G.edges.length) :
    G.size (G.mult l) = l.sum := by
  have h : List.ofFn (G.mult l) = l := by
    refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ ↦ ?_
    rw [List.getElem_ofFn]
    simp [mult, List.getD_eq_getElem?_getD, h₂]
  unfold size
  rw [← List.sum_ofFn, h]

/-! ### Decision procedures on lists -/

variable (G)

/-- The indices of the edges used by the list `l` (aligned with the edges). -/
def suppIdx (l : List ℕ) : List ℕ :=
  (List.range G.edges.length).filter fun i ↦ decide (0 < l.getD i 0)

/-- Component labels (aligned with the vertices) of the edges used by `l`: Kruskal's greedy over
them, from the vertices as labels. -/
def labels (l : List ℕ) : List ℕ := (G.kruskal G.verts (suppIdx G l)).1

/-- The edges used by `l` link every two vertices of `W` (`connOnB_iff`). -/
def connOnB (W l : List ℕ) : Bool :=
  W.all fun u ↦ W.all fun v ↦ G.labelOf (labels G l) u == G.labelOf (labels G l) v

/-- The degree of `v` in the multiset `l` (`degL_eq`). -/
def degL (l : List ℕ) (v : ℕ) : ℕ := ((G.edgesAtN v).map fun i ↦ l.getD i 0).sum

/-- The odd vertices of `l` in `W` are those of `X` (`parityB_iff`). -/
def parityB (W X l : List ℕ) : Bool :=
  W.all fun v ↦ (degL G l v % 2 == 1) == X.contains v

/-- `l` connects `W` and has odd set `X` on `W` (`connOddB_iff`). -/
def connOddB (W X l : List ℕ) : Bool := connOnB G W l && parityB G W X l

variable {G}

theorem mem_suppIdx {l : List ℕ} {i : ℕ} :
    i ∈ suppIdx G l ↔ i < G.edges.length ∧ 0 < l.getD i 0 := by
  simp [suppIdx]

theorem val_mem_suppIdx {l : List ℕ} (e : G.Edge) : e.val ∈ suppIdx G l ↔ 0 < G.mult l e := by
  rw [mem_suppIdx]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨e.isLt, h⟩⟩

/-- **The labels label the components of the used edges.** -/
theorem isLabeling_labels (hG : G.WF) (l : List ℕ) :
    G.IsLabeling (labels G l) fun e ↦ 0 < G.mult l e := by
  have hks : ∀ k ∈ suppIdx G l, k < G.edges.length := fun k hk ↦ (mem_suppIdx.1 hk).1
  obtain ⟨h₁, h₂, -⟩ := G.kruskal_spec hG (suppIdx G l) hks G.verts (fun _ ↦ False)
    G.isLabeling_verts
  refine h₁.of_linked_iff fun u v ↦ ⟨fun h ↦ h.mono ?_, fun h ↦ MGraph.Linked.of_forall ?_ h⟩
  · rintro e (he | he)
    · exact he.elim
    · exact (val_mem_suppIdx e).1 ((G.kruskal_sublist _ _).subset he)
  · intro e he
    exact h₂ e ((val_mem_suppIdx e).2 he)

/-- **Connectivity test.** -/
theorem connOnB_iff (hG : G.WF) {W : List ℕ} (hW : W ⊆ G.verts) (l : List ℕ) :
    connOnB G W l = true ↔ G.ConnOn (G.mult l) W := by
  simp only [connOnB, List.all_eq_true, beq_iff_eq, MGraph.ConnOn]
  have h := isLabeling_labels hG l
  exact forall₂_congr fun u hu ↦ forall₂_congr fun v hv ↦ h.2 u (hW hu) v (hW hv)

/-- **The degree read from the lists.** -/
theorem degL_eq (l : List ℕ) (v : ℕ) : degL G l v = G.degOf (G.mult l) v := by
  unfold degL MGraph.degOf
  rw [← Finset.sum_filter, ← List.sum_toFinset _ (G.nodup_edgesAtN v)]
  have hs : (Finset.univ.filter fun e : G.Edge ↦ G.Incident e v).map Fin.valEmbedding =
      (G.edgesAtN v).toFinset := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact MGraph.val_mem_edgesAtN_iff.2 he
    · intro h
      exact ⟨⟨n, MGraph.lt_of_mem_edgesAtN h⟩, MGraph.val_mem_edgesAtN_iff.1 h, rfl⟩
  rw [← hs, Finset.sum_map]
  rfl

/-- **Parity test.** -/
theorem parityB_iff {W X : List ℕ} (l : List ℕ) :
    parityB G W X l = true ↔ ∀ v ∈ W, (G.degOf (G.mult l) v % 2 = 1 ↔ v ∈ X) := by
  simp only [parityB, List.all_eq_true]
  refine forall₂_congr fun v _ ↦ ?_
  rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, List.contains_iff_mem, degL_eq]

/-- **The full test**, for a solution inside `W`. -/
theorem connOddB_iff (hG : G.WF) {W X : List ℕ} (hW : W ⊆ G.verts) {l : List ℕ}
    (hin : G.InsideOn (G.mult l) W) : connOddB G W X l = true ↔ G.IsConnOdd (G.mult l) W X := by
  rw [connOddB, Bool.and_eq_true, connOnB_iff hG hW, parityB_iff]
  exact ⟨fun h ↦ ⟨hin, h⟩, fun h ↦ h.2⟩

end Exact

/-! ### The solver -/

/-- **The capped exact solver**: on `(G, W, X)`, the least multiset (multiplicities at most two)
of the edges inside `W` that connects `W` and has odd set `X` on `W`, by brute force over the
vectors `{0, 1, 2}` on the edges inside `W`; `none` if there is none, or if more than `cap` edges
lie inside `W`. -/
def exactConn (cap : ℕ) (x : MGraph × List ℕ × List ℕ) : Option (List ℕ) :=
  (Search.capMin cap (fun v ↦ Exact.connOddB x.1 x.2.1 x.2.2 (x.1.liftSol x.2.1 v))
    (fun v ↦ v.sum) (x.1.insideIdx x.2.1).length).map (x.1.liftSol x.2.1)

section Correct

variable {G : MGraph} {W X : List ℕ} {cap : ℕ}

/-- A solution as a vector on the edges inside `W`: the restriction of `reduce m`. -/
theorem exists_vec_of_isConnOdd (hG : G.WF) (hW : W ⊆ G.verts) {m : G.Edge → ℕ}
    (hm : G.IsConnOdd m W X) :
    ∃ v : List ℕ, v.length = (G.insideIdx W).length ∧ (∀ a ∈ v, a ≤ 2) ∧
      Exact.connOddB G W X (G.liftSol W v) = true ∧ v.sum ≤ G.size m := by
  set l := List.ofFn (MGraph.reduce m)
  have hml : G.mult l = MGraph.reduce m := MGraph.mult_ofFn _
  have hin : G.InsideOn (G.mult l) W := hml ▸ (Exact.isConnOdd_reduce hm).1
  have hlen : (G.restrictSol W l).length = (G.insideIdx W).length := by
    rw [MGraph.length_restrictSol, MGraph.length_induce_edges]
  have hlift : G.mult (G.liftSol W (G.restrictSol W l)) = MGraph.reduce m := by
    rw [MGraph.mult_liftSol_restrictSol hin, hml]
  refine ⟨G.restrictSol W l, hlen, fun a ha ↦ ?_, ?_, ?_⟩
  · simp only [MGraph.restrictSol, List.mem_map] at ha
    obtain ⟨i, -, rfl⟩ := ha
    refine PolyTime.getD_le (fun z hz ↦ ?_) i
    obtain ⟨e, rfl⟩ := List.mem_ofFn.1 hz
    exact MGraph.reduce_le_two m e
  · rw [Exact.connOddB_iff hG hW (hlift ▸ (Exact.isConnOdd_reduce hm).1), hlift]
    exact Exact.isConnOdd_reduce hm
  · have hl' : (G.restrictSol W l).length ≤ (G.induce W).edges.length := by simp
    rw [← Exact.size_mult_eq_sum (G := G.induce W) (by simp), ← MGraph.size_liftSol hl',
      hlift]
    exact MGraph.size_reduce_le m

/-- **The solver's answer**: a list aligned with the edges, entries at most two, a solution, and
of least size among all solutions. -/
theorem exactConn_some (hG : G.WF) (hW : W ⊆ G.verts) {l : List ℕ}
    (h : exactConn cap (G, W, X) = some l) :
    l.length = G.edges.length ∧ (∀ k ∈ l, k ≤ 2) ∧ G.IsConnOdd (G.mult l) W X ∧
      ∀ m, G.IsConnOdd m W X → G.size (G.mult l) ≤ G.size m := by
  unfold exactConn at h
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, hlen, h2, hP, hmin⟩ := Search.capMin_spec hv
  have hl' : v.length ≤ (G.induce W).edges.length := by
    rw [MGraph.length_induce_edges, hlen]
  have hin := MGraph.insideOn_liftSol hl'
  have hsize : G.size (G.mult (G.liftSol W v)) = v.sum := by
    rw [MGraph.size_liftSol hl', Exact.size_mult_eq_sum (by rw [MGraph.length_induce_edges, hlen])]
  refine ⟨MGraph.length_liftSol _, fun k hk ↦ ?_, (Exact.connOddB_iff hG hW hin).1 hP,
    fun m hm ↦ ?_⟩
  · simp only [MGraph.liftSol, List.mem_map] at hk
    obtain ⟨i, -, rfl⟩ := hk
    exact PolyTime.getD_le h2 _
  · obtain ⟨w, hw, hw2, hPw, hsum⟩ := exists_vec_of_isConnOdd hG hW hm
    rw [hsize]
    exact (hmin w hw hw2 hPw).trans hsum

/-- **No answer below the cap**: no solution exists. -/
theorem exactConn_none (hG : G.WF) (hW : W ⊆ G.verts) (hcap : (G.insideIdx W).length ≤ cap)
    (h : exactConn cap (G, W, X) = none) : ∀ m, ¬ G.IsConnOdd m W X := by
  intro m hm
  unfold exactConn at h
  rw [Option.map_eq_none_iff, Search.capMin_eq_none_iff hcap] at h
  obtain ⟨w, hw, hw2, hPw, -⟩ := exists_vec_of_isConnOdd hG hW hm
  rw [h w hw hw2] at hPw
  exact Bool.false_ne_true hPw

/-- The answer has size `c_W(X)`. -/
theorem size_exactConn_eq_cW (hG : G.WF) (hW : W ⊆ G.verts) {l : List ℕ}
    (h : exactConn cap (G, W, X) = some l) : G.size (G.mult l) = G.cW W X := by
  obtain ⟨-, -, hc, hmin⟩ := exactConn_some hG hW h
  exact le_antisymm (by
    obtain ⟨m, hm, hsize, -⟩ := Exact.exists_isConnOdd_size_eq_cW ⟨_, hc⟩
    exact hsize ▸ hmin m hm) (Exact.cW_le_size hc)

end Correct

/-! ### Polynomial time -/

namespace Exact

variable {α : Type} {input : α ↪ List Bool}

/-- One step of Kruskal's greedy on the labels. -/
def kStep (G : MGraph) (lab : List ℕ) (k : ℕ) : List ℕ :=
  if G.labelOf lab (G.endsN k).1 = G.labelOf lab (G.endsN k).2 then lab
  else MGraph.relabel lab (G.labelOf lab (G.endsN k).1) (G.labelOf lab (G.endsN k).2)

theorem kruskal_fst (G : MGraph) (lab ks : List ℕ) :
    (G.kruskal lab ks).1 = ks.foldl (kStep G) lab := by
  induction ks generalizing lab with
  | nil => rfl
  | cons k ks ih =>
    simp only [MGraph.kruskal, List.foldl_cons]
    unfold kStep MGraph.endsN
    split_ifs <;> exact ih _

theorem kStep_polytime : ComputableInPolyTime (fun p : (MGraph × List ℕ) × ℕ ↦
    kStep p.1.1 p.1.2 p.2) (encPair (encPair encMGraph (encList encUnary)) encUnary)
    (encList encUnary) := by
  unfold kStep MGraph.labelOf MGraph.relabel
  polytime

/-- The labels stay as many as the vertices, with entries bounded by `M`. -/
theorem kStep_inv {G : MGraph} {lab : List ℕ} {M : ℕ} (hlen : lab.length = G.verts.length)
    (hle : ∀ z ∈ lab, z ≤ M) (k : ℕ) :
    (kStep G lab k).length = G.verts.length ∧ ∀ z ∈ kStep G lab k, z ≤ M := by
  unfold kStep
  split_ifs
  · exact ⟨hlen, hle⟩
  · refine ⟨by simp [MGraph.relabel, hlen], fun z hz ↦ ?_⟩
    simp only [MGraph.relabel, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    split_ifs
    · exact PolyTime.getD_le hle _
    · exact hle y hy

theorem kruskalLabels_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦
    p.2.foldl (kStep p.1) p.1.verts) (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  refine (foldlWith_spec (fst _ _) (snd _ _) (Matching.verts' (fst _ _)) kStep_polytime
    (fun p _ lab ↦ lab.length = p.1.verts.length ∧
      ∀ z ∈ lab, z ≤ (encPair encMGraph (encList encUnary) p).length)
    (fun p ↦ ⟨rfl, fun z hz ↦ ?_⟩) (fun p _ lab k _ h ↦ kStep_inv h.1 h.2 k)
    (size := fun p ↦ (encPair encMGraph (encList encUnary) p).length *
      (2 * (encPair encMGraph (encList encUnary) p).length + 1))
    (.mul .self (.add (.mul (.const 2) .self) (.const 1))) fun p _ lab _ h ↦ ?_).1
  · have h1 := PolyTime.le_length_of_mem_verts hz
    have h2 := length_le_encPair_left encMGraph (encList encUnary) p
    omega
  · refine (PolyTime.length_encList_unary_le lab h.2 le_rfl).trans ?_
    rw [h.1]
    have h1 := PolyTime.length_verts_le p.1
    have h2 := length_le_encPair_left encMGraph (encList encUnary) p
    exact Nat.mul_le_mul_right _ (h1.trans h2)

theorem suppIdx_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ suppIdx p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold suppIdx
  fun_prop

theorem labels_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ labels p.1 p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  have h := kruskalLabels_polytime.comp ((fst _ _).prod suppIdx_polytime)
  simp only [Function.comp_def] at h
  simpa only [labels, kruskal_fst] using h

theorem connOnB_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ × List ℕ ↦
    connOnB p.1 p.2.1 p.2.2) (encPair encMGraph (encPair (encList encUnary) (encList encUnary)))
    encBool := by
  unfold connOnB
  refine allWithInput (snd _ _).fst' (allWithInput ((snd _ _).fst'.comp (fst _ _)) ?_)
  have hG : ComputableInPolyTime (fun q : ((MGraph × List ℕ × List ℕ) × ℕ) × ℕ ↦ q.1.1.1)
      (encPair (encPair (encPair encMGraph (encPair (encList encUnary) (encList encUnary)))
        encUnary) encUnary) encMGraph := (fst _ _).fst'.fst'
  have hl : ComputableInPolyTime (fun q : ((MGraph × List ℕ × List ℕ) × ℕ) × ℕ ↦
      labels q.1.1.1 q.1.1.2.2)
      (encPair (encPair (encPair encMGraph (encPair (encList encUnary) (encList encUnary)))
        encUnary) encUnary) (encList encUnary) :=
    labels_polytime.comp (hG.prod (fst _ _).fst'.snd'.snd')
  unfold MGraph.labelOf
  exact beq (listGetDWithInput hl (idxOfWithInput (Matching.verts' hG) (fst _ _).snd') 0)
    (listGetDWithInput hl (idxOfWithInput (Matching.verts' hG) (snd _ _)) 0)

theorem parityB_polytime : ComputableInPolyTime (fun p : MGraph × (List ℕ × List ℕ) × List ℕ ↦
    parityB p.1 p.2.1.1 p.2.1.2 p.2.2)
    (encPair encMGraph (encPair (encPair (encList encUnary) (encList encUnary))
      (encList encUnary))) encBool := by
  unfold parityB degL
  fun_prop

theorem connOddB_polytime : ComputableInPolyTime (fun p : MGraph × (List ℕ × List ℕ) × List ℕ ↦
    connOddB p.1 p.2.1.1 p.2.1.2 p.2.2)
    (encPair encMGraph (encPair (encPair (encList encUnary) (encList encUnary))
      (encList encUnary))) encBool := by
  unfold connOddB
  exact bool_and' (connOnB_polytime.comp ((fst _ _).prod ((snd _ _).fst'.fst'.prod
    (snd _ _).snd'))) parityB_polytime

theorem insideIdx_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ p.1.insideIdx p.2)
    (encPair encMGraph (encList encUnary)) (encList encUnary) := by
  unfold MGraph.insideIdx
  simp only [show ∀ (G : MGraph) (i : ℕ), G.edges.getD i (0, 0) = G.endsN i from fun _ _ ↦ rfl]
  fun_prop

theorem liftSol_polytime : ComputableInPolyTime (fun p : (MGraph × List ℕ) × List ℕ ↦
    p.1.1.liftSol p.1.2 p.2) (encPair (encPair encMGraph (encList encUnary)) (encList encUnary))
    (encList encUnary) := by
  have hi : ComputableInPolyTime (fun p : (MGraph × List ℕ) × List ℕ ↦ p.1.1.insideIdx p.1.2)
      (encPair (encPair encMGraph (encList encUnary)) (encList encUnary)) (encList encUnary) :=
    insideIdx_polytime.comp (fst _ _)
  unfold MGraph.liftSol
  refine mapWithInput (range.comp (length_list PolyTime.encDart |>.comp
    (Matching.edges' (fst _ _).fst'))) ?_
  exact listGetDWithInput (fst _ _).snd' (idxOfWithInput (hi.comp (fst _ _)) (snd _ _)) 0

@[fun_prop]
theorem insideIdx' {f : α → MGraph} {g : α → List ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).insideIdx (g a)) input (encList encUnary) :=
  insideIdx_polytime.comp (hf.prod hg)

@[fun_prop]
theorem liftSol' {f : α → MGraph} {g h : α → List ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).liftSol (g a) (h a)) input (encList encUnary) :=
  liftSol_polytime.comp ((hf.prod hg).prod hh)

@[fun_prop]
theorem connOddB' {f : α → MGraph} {g h k : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary))
    (hh : ComputableInPolyTime h input (encList encUnary))
    (hk : ComputableInPolyTime k input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ connOddB (f a) (g a) (h a) (k a)) input encBool :=
  connOddB_polytime.comp (hf.prod ((hg.prod hh).prod hk))

end Exact

/-- **The solver is polynomial-time** for every fixed cap, on every input. -/
theorem exactConn_polytime (cap : ℕ) :
    ComputableInPolyTime (exactConn cap) encPathsIn (encOption encSol) := by
  change ComputableInPolyTime (exactConn cap)
    (encPair encMGraph (encPair (encList encUnary) (encList encUnary)))
    (encOption (encList encUnary))
  unfold exactConn
  have hlift : ComputableInPolyTime (fun q : (MGraph × List ℕ × List ℕ) × List ℕ ↦
      q.1.1.liftSol q.1.2.1 q.2)
      (encPair (encPair encMGraph (encPair (encList encUnary) (encList encUnary)))
        (encList encUnary)) (encList encUnary) :=
    Exact.liftSol_polytime.comp (((fst _ _).fst'.prod (fst _ _).snd'.fst').prod (snd _ _))
  have hP : ComputableInPolyTime (fun q : (MGraph × List ℕ × List ℕ) × List ℕ ↦
      Exact.connOddB q.1.1 q.1.2.1 q.1.2.2 (q.1.1.liftSol q.1.2.1 q.2))
      (encPair (encPair encMGraph (encPair (encList encUnary) (encList encUnary)))
        (encList encUnary)) encBool :=
    Exact.connOddB_polytime.comp ((fst _ _).fst'.prod
      (((fst _ _).snd'.fst'.prod (fst _ _).snd'.snd').prod hlift))
  have hn : ComputableInPolyTime (fun x : MGraph × List ℕ × List ℕ ↦ (x.1.insideIdx x.2.1).length)
      (encPair encMGraph (encPair (encList encUnary) (encList encUnary))) encUnary :=
    (length_list encUnary).comp (Exact.insideIdx_polytime.comp ((fst _ _).prod (snd _ _).fst'))
  exact optionMapWithInput (Search.capMin' cap hP (Matching.sum' (snd _ _)) unary_lt hn) hlift

/-- The solver on a computed query. -/
@[fun_prop]
theorem exactConn' (cap : ℕ) {α : Type} {input : α ↪ List Bool}
    {f : α → MGraph × List ℕ × List ℕ} (hf : ComputableInPolyTime f input encPathsIn) :
    ComputableInPolyTime (fun a ↦ exactConn cap (f a)) input (encOption encSol) :=
  (exactConn_polytime cap).comp hf

/-- **The capped exact solver meets its contract** (`Found/Spec.lean`). -/
theorem isExactConnAlg_exactConn (cap : ℕ) : IsExactConnAlg cap (exactConn cap) := by
  refine ⟨exactConn_polytime cap, fun G W X hG _ hW hcap ↦ ?_⟩
  match h : exactConn cap (G, W, X) with
  | some l => exact exactConn_some hG hW h
  | none => exact exactConn_none hG hW hcap h

end GraphicTSP
