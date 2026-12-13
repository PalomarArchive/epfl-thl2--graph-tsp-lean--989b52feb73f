module

public import GraphicTSP.Reduce.Solve
public import GraphicTSP.Reduce.OpsPolyTime
public import GraphicTSP.Reduce.TestsPolyTime
public import GraphicTSP.Found.Tree.PolyTime

/-!
# The reduction runs in polynomial time

`reduceSolve K S` is the tree evaluator `Tree.evalTree` run on the expansion `redExpand K` and the
combination `redApply K S`, so its certificate is `Tree.evalTree_polytime'`. Its hypotheses are:

* certificates for one expansion (`redExpand_polytime`: the two searches of
  `Reduce/TestsPolyTime.lean`, the contraction and the induced subgraphs) and one combination
  (`redApply_polytime`: the exact solver, the call to `S` with the price connection, and the lifts
  of `Reduce/OpsPolyTime.lean`);
* the node bound: with the measure `|V(H)|²` every child is smaller and the children's measures
  add up to at most the parent's (Lemma 3.15, `contract_sq_lt`, `split_sq_lt`), so the tree
  has at most `|V(G)|⁴` nodes (`Tree.nodes_le_sq`);
* the size bounds: every node of the tree has its vertices among those of the root (in order) and
  at most as many edges, so its encoding is at most quadratic in the root's
  (`length_encMGraph_le`); every value is a normalized multiplicity list, with entries at most two
  and one entry per edge (`length_value_le`).

## Main results

* `reduceSolve_polytime`: for a polynomial-time `S`, `reduceSolve K S` runs in polynomial time.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open Turing.MultiTapeTM ComputableInPolyTime PolyTime MGraph

/-! ### One expansion and one combination -/

/-- Recipes: the kind of node, the node, and up to three vertex lists. -/
abbrev encRecipe : Recipe ↪ List Bool :=
  encPair encUnary (encPair encMGraph (encPair (encList encUnary)
    (encPair (encList encUnary) (encList encUnary))))

/-- **One expansion runs in polynomial time** (the parameter is ignored). -/
theorem redExpand_polytime (K : ℕ) : ComputableInPolyTime (fun p : ℕ × MGraph ↦ redExpand K p.2)
    (encPair encUnary encMGraph) (encPair (encList encMGraph) encRecipe) := by
  unfold redExpand MGraph.card
  polytime

/-- **One combination runs in polynomial time**, for a polynomial-time `S`. -/
theorem redApply_polytime (K : ℕ) {S : MGraph → List ℕ}
    (hS : ComputableInPolyTime S encMGraph (encList encUnary)) :
    ComputableInPolyTime (fun p : Recipe × List (List ℕ) ↦ redApply K S p.1 p.2)
      (encPair encRecipe (encList (encList encUnary))) (encList encUnary) := by
  have hS' : ComputableInPolyTime (fun p : Recipe × List (List ℕ) ↦ S p.1.2.1)
      (encPair encRecipe (encList (encList encUnary))) (encList encUnary) :=
    hS.comp (by polytime)
  unfold redApply rawApply
  simp only [getD_eq_getDL]
  polytime

theorem sanitize_polytime : ComputableInPolyTime sanitize encMGraph encMGraph := by
  unfold sanitize
  polytime

theorem fuel_polytime : ComputableInPolyTime (fun G ↦ (sanitize G).card + 1) encMGraph
    encUnary := by
  unfold sanitize MGraph.card
  polytime

theorem count_polytime : ComputableInPolyTime (fun G ↦ 2 * (sanitize G).card ^ 4) encMGraph
    encUnary := by
  unfold sanitize MGraph.card
  polytime

/-! ### The shape of the tree -/

variable {K : ℕ}

/-- The recipe of a node records the node. -/
theorem redExpand_node (K : ℕ) (H : MGraph) : (redExpand K H).2.2.1 = H := by
  unfold redExpand
  split_ifs
  · rfl
  · cases findContraction K H with
    | some W => rfl
    | none => cases findSeparator K H <;> rfl

/-- The children of a node have their vertices among the node's (in order) and at most as many
edges. -/
theorem redExpand_child (K : ℕ) (H : MGraph) : ∀ c ∈ (redExpand K H).1,
    c.verts.Sublist H.verts ∧ c.edges.length ≤ H.edges.length := by
  unfold redExpand
  split_ifs
  · simp
  · cases findContraction K H with
    | some W =>
      simp only [Option.elim, List.mem_singleton]
      rintro c rfl
      refine ⟨List.filter_sublist, ?_⟩
      simp only [MGraph.contract, MGraph.contractIdx, List.length_map]
      exact (List.length_filter_le _ _).trans (List.length_range ▸ le_rfl)
    | none =>
      cases findSeparator K H with
      | none => simp
      | some SAB =>
        simp only [Option.elim, List.mem_cons, List.not_mem_nil, or_false]
        rintro c (rfl | rfl) <;>
          exact ⟨List.filter_sublist, by simpa [MGraph.induce] using MGraph.length_insideIdx_le⟩

/-- **The measure `|V(H)|²` decreases**: the children of a simple connected node are simple,
connected, of smaller measure, and of total measure at most the node's. -/
theorem redExpand_sq (hK : 30 ≤ K) {H : MGraph} (hH : H.IsSimpleConn) :
    (∀ c ∈ (redExpand K H).1, c.IsSimpleConn ∧ 1 ≤ c.card ^ 2 ∧ c.card ^ 2 < H.card ^ 2) ∧
      ((redExpand K H).1.map fun c ↦ c.card ^ 2).sum ≤ H.card ^ 2 := by
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := expand_inv hK hH c hc
    exact ⟨h1, Nat.one_le_pow _ _ (by have := h1.2.2; omega), Nat.pow_lt_pow_left h2 (by omega)⟩
  by_cases h0 : H.card ≤ N₀ K
  · simp [redExpand_exact h0]
  match hW : findContraction K H with
  | some W =>
    have hc := expand_inv hK hH
    rw [redExpand_contract h0 hW] at hc ⊢
    have := (hc _ (List.mem_singleton_self _)).2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact (Nat.pow_lt_pow_left this (by omega)).le
  | none =>
    match hS : findSeparator K H with
    | some (S, A, B) =>
      obtain ⟨hsplit, hS1, hS5, hA, hB⟩ := findSeparator_some hH.wf (by omega) hS
      rw [redExpand_split h0 hW hS]
      have hlen := hsplit.length_add hH.wf.1
      have h1 := card_induce_split hH.wf.1 hsplit
      have h2 := card_induce_split hH.wf.1 hsplit.symm
      have hsq := split_sq_lt (a := A.length) (b := B.length) hS1 (by omega) (by omega)
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h2]
      have e1 : H.card - B.length = A.length + S.length := by omega
      have e2 : H.card - A.length = B.length + S.length := by omega
      rw [e1, e2, ← hlen]
      have : S.length + A.length + B.length = A.length + B.length + S.length := by omega
      rw [this]
      exact hsq.le
    | none => simp [redExpand_solve h0 hW hS]

/-- **The node bound**: the tree of a simple connected graph has at most `|V(G)|⁴` nodes. -/
theorem nodes_le (hK : 30 ≤ K) {H : MGraph} (hH : H.IsSimpleConn) (f : ℕ) :
    Tree.nodes (redExpand K) f H ≤ H.card ^ 4 := by
  have := Tree.nodes_le_sq (expand := redExpand K) (fun H ↦ H.card ^ 2) MGraph.IsSimpleConn
    (fun H hH ↦ ⟨fun c hc ↦ ⟨((redExpand_sq hK hH).1 c hc).1, ((redExpand_sq hK hH).1 c hc).2⟩,
      (redExpand_sq hK hH).2⟩) hH (Nat.one_le_pow _ _ (by have := hH.2.2; omega)) (f := f)
  calc _ ≤ (H.card ^ 2) ^ 2 := this
    _ = H.card ^ 4 := by rw [← pow_mul]

/-! ### Sizes -/

/-- A list of elements with encodings of length at most `b`. -/
theorem length_encList_le' {β : Type} (enc : β ↪ List Bool) (l : List β) (b : ℕ)
    (h : ∀ x ∈ l, (enc x).length ≤ b) : (encList enc l).length ≤ l.length * (2 * b + 1) := by
  rw [length_encList]
  have := List.sum_le_length_nsmul (l.map fun a ↦ 2 * (enc a).length + 1) (2 * b + 1)
    (fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := h a ha
      omega)
  simpa using this

theorem length_encMGraph (H : MGraph) : (encMGraph H).length =
    2 * (encList encUnary H.verts).length + 1 + (encList encDart H.edges).length := by
  change (encPair encUnaryList (encList encDart) H.toPair).length = _
  rw [length_encPair]
  rfl

theorem card_le_length_encMGraph (H : MGraph) : H.card ≤ (encMGraph H).length := by
  have := length_le_length_encList encUnary H.verts
  rw [length_encMGraph]
  unfold MGraph.card
  omega

/-- **The encoding of a node is at most quadratic in the root's.** -/
theorem length_encMGraph_le {H R : MGraph} (hH : H.WF) (hV : H.verts.Sublist R.verts)
    (hE : H.edges.length ≤ R.edges.length) :
    (encMGraph H).length ≤ 10 * ((encMGraph R).length + 1) ^ 2 := by
  set r := (encMGraph R).length with hr
  have hR := length_encMGraph R
  have hv : ∀ v ∈ H.verts, v ≤ r := fun v hv ↦ by
    have := length_le_encList_of_mem encUnary (hV.subset hv)
    simp only [encUnary_apply, List.length_replicate] at this
    omega
  have hVl : H.verts.length ≤ r := by
    have := length_le_length_encList encUnary R.verts
    have := hV.length_le
    omega
  have hEl : H.edges.length ≤ r := by
    have := length_le_length_encList encDart R.edges
    omega
  have hA : (encList encUnary H.verts).length ≤ r * (2 * r + 1) := by
    refine (length_encList_le' encUnary H.verts r fun v hv' ↦ ?_).trans
      (Nat.mul_le_mul_right _ hVl)
    simpa [encUnary_apply] using hv v hv'
  have hB : (encList encDart H.edges).length ≤ r * (2 * (3 * r + 1) + 1) := by
    refine (length_encList_le' encDart H.edges (3 * r + 1) fun e he ↦ ?_).trans
      (Nat.mul_le_mul_right _ hEl)
    obtain ⟨h1, h2, -⟩ := hH.2 e he
    have := hv _ h1
    have := hv _ h2
    simp only [length_encPair, encUnary_apply, List.length_replicate]
    omega
  rw [length_encMGraph]
  nlinarith

/-- **The value of a node** is the empty list (no fuel) or a normalized multiplicity list. -/
theorem length_value_le (S : MGraph → List ℕ) (f : ℕ) (H : MGraph) :
    (encList encUnary (Tree.evalTree (redExpand K) (redApply K S) f H)).length ≤
      5 * H.edges.length := by
  cases f with
  | zero =>
    change (encList encUnary ([] : List ℕ)).length ≤ _
    simp
  | succ f =>
    rw [Tree.evalTree_succ, redApply, redExpand_node]
    refine (length_encList_le' encUnary _ 2 fun k hk ↦ ?_).trans (by simp; omega)
    simpa [encUnary_apply] using le_two_of_mem_normL hk

/-- The root is the input when the input is simple and connected, a fixed graph otherwise. -/
theorem length_encMGraph_sanitize (G : MGraph) :
    (encMGraph (sanitize G)).length ≤ (encMGraph G).length + (encMGraph edgeGraph).length := by
  unfold sanitize
  split_ifs <;> omega

/-! ### The certificate -/

/-- **The reduction runs in polynomial time** for a polynomial-time `S` (and fixed `K ≥ 30`). -/
theorem reduceSolve_polytime (hK : 30 ≤ K) {S : MGraph → List ℕ}
    (hS : ComputableInPolyTime S encMGraph encSol) :
    ComputableInPolyTime (reduceSolve K S) encMGraph encSol := by
  set c₀ := (encMGraph edgeGraph).length
  have hS' : ComputableInPolyTime S encMGraph (encList encUnary) := hS
  -- the invariant of the nodes of the tree of the root `R`
  let Q : MGraph → MGraph → Prop := fun R H ↦
    H.IsSimpleConn ∧ H.verts.Sublist R.verts ∧ H.edges.length ≤ R.edges.length
  have hQ : ∀ R, ∀ y, Q R y → ∀ c ∈ (redExpand K y).1, Q R c := fun R y hy c hc ↦
    ⟨(expand_inv hK hy.1 c hc).1, (redExpand_child K y c hc).1.trans hy.2.1,
      (redExpand_child K y c hc).2.trans hy.2.2⟩
  have hsize : ∀ G : MGraph, (encMGraph (sanitize G)).length + 1 ≤ (encMGraph G).length + c₀ + 1 :=
    fun G ↦ by have := length_encMGraph_sanitize G; omega
  have hpow : ∀ G : MGraph, ∀ k ≤ 4, ((encMGraph (sanitize G)).length + 1) ^ k ≤
      ((encMGraph G).length + c₀ + 1) ^ 4 := fun G k hk ↦
    (Nat.pow_le_pow_left (hsize G) k).trans (Nat.pow_le_pow_right (by omega) hk)
  have key := Tree.evalTree_polytime' (expand := fun (_ : ℕ) H ↦ redExpand K H)
    (apply := redApply K S) (encπ := encUnary) (encα := encMGraph) (encρ := encRecipe)
    (encβ := encList encUnary) (redExpand_polytime K) (redApply_polytime K hS')
    (par := fun _ ↦ 0) (fuel := fun G ↦ (sanitize G).card + 1) (root := sanitize)
    (count := fun G ↦ 2 * (sanitize G).card ^ 4) (const 0) fuel_polytime sanitize_polytime
    count_polytime
    (fun G ↦ (Tree.steps_le_two_mul_nodes _ _).trans
      (Nat.mul_le_mul_left _ (nodes_le hK (isSimpleConn_sanitize G) _)))
    (size := fun G ↦ 10 * ((encMGraph G).length + c₀ + 1) ^ 4)
    ((PolyBounded.const 10).mul (((PolyBounded.self.add (.const c₀)).add (.const 1)).pow 4))
    (fun G ↦ by
      refine (nodes_le hK (isSimpleConn_sanitize G) _).trans ?_
      have h1 := card_le_length_encMGraph (sanitize G)
      have h2 := Nat.pow_le_pow_left (h1.trans (Nat.le_add_right _ 1)) 4
      have := hpow G 4 le_rfl
      omega)
    (fun G p hp ↦ by
      obtain ⟨⟨hp1, hp2, hp3⟩, hpf⟩ := Tree.mem_nodeList_of_inv (Q (sanitize G)) (hQ (sanitize G))
        ⟨isSimpleConn_sanitize G, List.Sublist.refl _, le_rfl⟩ hp
      have hc := card_le_length_encMGraph (sanitize G)
      have hR := length_encMGraph (sanitize G)
      have hEl := length_le_length_encList encDart (sanitize G).edges
      have h1 := hpow G 1 (by omega)
      have h2 := hpow G 2 (by omega)
      simp only [pow_one] at h1
      refine ⟨by omega, (length_encMGraph_le hp1.wf hp2 hp3).trans (by omega), ?_⟩
      exact (length_value_le S p.1 p.2).trans (by omega))
  exact key

end GraphicTSP.Reduce
