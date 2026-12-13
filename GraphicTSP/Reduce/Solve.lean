module

public import GraphicTSP.Reduce.Expand
public import GraphicTSP.Reduce.Lemma21

/-!
# Correctness of the reduction (Lemmas 3.16 and 3.5)

The reduction `reduceSolve K S` satisfies the local invariant of Lemma 3.16 at every node `H`
of its tree (`NodeSpec`): the value is partial on `H`, has at most `τ (2m − K)₊` odd vertices and
size at most `α tsp H + β (2m − K)₊`, where `m = |V(H)|` and `β = max(τ, 32/(K − 10))`
(`Lemma21.lean`). The proof is `Tree.evalTree_spec` with the invariant "simple and connected" on
the nodes and the measure `|V(H)|`:

* `expand_inv`: the children of a simple connected node are simple, connected and smaller;
* `apply_spec`: the value of a node satisfies `NodeSpec` when those of its children do, one case
  per kind of node, with the graph facts (`exactConn_tour`, `reducedProps_of`,
  `lift_contract_of_le`, `tsp_contract_le`, `union_split`, `tsp_split_le`) and node inequalities
  (`exact_leaf`, `reduced_leaf`, `contract_node`, `split_node`);
* **`boxGuarantee_reduceSolve`** (Lemma 3.5(b)): on a simple connected graph, the box guarantee
  with the constants of `ReduceSpec` (`final_bound`).
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

/-- **The local invariant** of Lemma 3.16 at a node `H` with value `F`. -/
def NodeSpec (K : ℕ) (α τ : ℚ) (H : MGraph) (F : List ℕ) : Prop :=
  H.IsPartial (H.mult F) ∧ (H.oddCount (H.mult F) : ℚ) ≤ τ * pot K H.card ∧
    (H.size (H.mult F) : ℚ) ≤ α * H.tsp + beta K τ * pot K H.card

variable {K : ℕ} {α τ : ℚ} {H : MGraph}

/-- Normalizing keeps the invariant. -/
theorem NodeSpec.normL {F : List ℕ} (h : NodeSpec K α τ H F) : NodeSpec K α τ H (normL H F) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [NodeSpec, mult_normL, isPartial_reduce_iff, oddCount_reduce]
  refine ⟨h1, h2, le_trans ?_ h3⟩
  exact_mod_cast size_reduce_le _

/-- **The children of a simple connected node** are simple, connected and smaller. -/
theorem expand_inv (hK : 30 ≤ K) (hH : H.IsSimpleConn) :
    ∀ c ∈ (redExpand K H).1, c.IsSimpleConn ∧ c.card < H.card := by
  by_cases h0 : H.card ≤ N₀ K
  · simp [redExpand_exact h0]
  match hW : findContraction K H with
  | some W =>
    obtain ⟨hWn, hWV, -, h2, -, ⟨v, hv, hvW⟩, -⟩ := findContraction_some hH.isSimple hW
    have hw : W.headD 0 ∈ W := by
      cases W with
      | nil => simp at h2
      | cons a t => simp
    rw [redExpand_contract h0 hW]
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    have := card_contract hH.wf.1 hWn hWV hw
    exact ⟨isSimpleConn_contract hH hw (hWV hw) hv hvW, by omega⟩
  | none =>
    match hS : findSeparator K H with
    | some (S, A, B) =>
      obtain ⟨hsplit, -, -, -, -⟩ := findSeparator_some hH.wf (by omega) hS
      rw [redExpand_split h0 hW hS]
      have hlen := hsplit.length_add hH.wf.1
      have hA := List.length_pos_of_ne_nil hsplit.neA
      have hB := List.length_pos_of_ne_nil hsplit.neB
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine ⟨isSimpleConn_induce_split hH.isSimple hH.isConnected hsplit, ?_⟩
        rw [card_induce_split hH.wf.1 hsplit]
        omega
      · refine ⟨isSimpleConn_induce_split hH.isSimple hH.isConnected hsplit.symm, ?_⟩
        rw [card_induce_split hH.wf.1 hsplit.symm]
        omega
    | none => simp [redExpand_solve h0 hW hS]

/-- **The value of a node satisfies the invariant** when the values of its children do. -/
theorem apply_spec (hK : 30 ≤ K) (hα : 131 / 100 ≤ α) (hα2 : α ≤ 2) (hτ : 0 ≤ τ)
    {S : MGraph → List ℕ} (hS : ∀ G, ReducedProps K G → BoxGuarantee α τ G (G.mult (S G)))
    (hH : H.IsSimpleConn) (Fs : List (List ℕ))
    (hF : List.Forall₂ (NodeSpec K α τ) (redExpand K H).1 Fs) :
    NodeSpec K α τ H (redApply K S (redExpand K H).2 Fs) := by
  have hK10 : 10 < K := by omega
  have hα1 : (1 : ℚ) ≤ α := le_trans (by norm_num) hα
  have hT0 : (0 : ℚ) ≤ H.tsp := Nat.cast_nonneg _
  by_cases h0 : H.card ≤ N₀ K
  · -- an exact leaf
    rw [redExpand_exact h0] at hF ⊢
    refine NodeSpec.normL ?_
    simp only [rawApply, ↓reduceIte]
    obtain ⟨ht, hsize⟩ := exactConn_tour hH.wf hH.isConnected
      (length_insideIdx_verts_le hH.isSimple h0)
    obtain ⟨e1, e2⟩ := exact_leaf (K := K) (m := H.card) hα1 hτ hT0
    refine ⟨ht.isPartial, ?_, ?_⟩
    · rw [ht.oddCount_eq_zero, Nat.cast_zero]
      exact e1
    · rw [hsize]
      exact e2
  match hW : findContraction K H with
  | some W =>
    -- a contraction
    obtain ⟨hWn, hWV, hc, h2, hWK, ⟨v, hv, hvW⟩, hcheap⟩ := findContraction_some hH.isSimple hW
    have hw : W.headD 0 ∈ W := by
      cases W with
      | nil => simp at h2
      | cons a t => simp
    rw [redExpand_contract h0 hW] at hF ⊢
    refine NodeSpec.normL ?_
    obtain ⟨F', hF', rfl⟩ : ∃ F', NodeSpec K α τ (H.contract W (W.headD 0)) F' ∧ Fs = [F'] := by
      rcases hF with _ | ⟨hF', hnil⟩
      cases hnil
      exact ⟨_, hF', rfl⟩
    simp only [rawApply, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte,
      List.headD_cons]
    obtain ⟨hp', ho', hz'⟩ := hF'
    obtain ⟨hp, ho, hz⟩ := lift_contract_of_le (isExactConnAlg_exactConn (capC K)) le_rfl
      hH.isSimple hWn hWV hc hw hWK hp'
    have hcard := card_contract hH.wf.1 hWn hWV hw
    have hT := tsp_contract_le hH.wf hH.isConnected hWV hw hv hvW
    have hℓ : (0 : ℚ) ≤ H.ellW W := Nat.cast_nonneg _
    refine ⟨hp, contract_node (m' := (H.contract W (W.headD 0)).card) (u := (H.uW W : ℚ))
      (ℓ := (H.ellW W : ℚ)) (by omega) hτ hα hℓ (by exact_mod_cast ho) ho'
      (by exact_mod_cast hz) hz' (by exact_mod_cast hcheap) (by exact_mod_cast hT)⟩
  | none =>
    match hSp : findSeparator K H with
    | some (S', A, B) =>
      -- a split
      obtain ⟨hsplit, hs1, hs5, hA, hB⟩ := findSeparator_some hH.wf (by omega) hSp
      rw [redExpand_split h0 hW hSp] at hF ⊢
      refine NodeSpec.normL ?_
      obtain ⟨F₁, F₂, hF₁, hF₂, rfl⟩ : ∃ F₁ F₂, NodeSpec K α τ (H.induce (A ++ S')) F₁ ∧
          NodeSpec K α τ (H.induce (B ++ S')) F₂ ∧ Fs = [F₁, F₂] := by
        rcases hF with _ | ⟨hF₁, _ | ⟨hF₂, hnil⟩⟩
        cases hnil
        exact ⟨_, _, hF₁, hF₂, rfl⟩
      simp only [rawApply, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
        show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, List.headD_cons, List.getD_cons_succ,
        List.getD_cons_zero]
      obtain ⟨hp₁, ho₁, hz₁⟩ := hF₁
      obtain ⟨hp₂, ho₂, hz₂⟩ := hF₂
      obtain ⟨hp, ho, hz⟩ := union_split hsplit hp₁ hp₂
      have hlen := hsplit.length_add hH.wf.1
      have hc₁ : (H.induce (A ++ S')).card = A.length + S'.length := by
        rw [card_induce_split hH.wf.1 hsplit]
        omega
      have hc₂ : (H.induce (B ++ S')).card = B.length + S'.length := by
        rw [card_induce_split hH.wf.1 hsplit.symm]
        omega
      have hcH : H.card = A.length + B.length + S'.length := by omega
      rw [hc₁] at ho₁ hz₁
      rw [hc₂] at ho₂ hz₂
      have hT := tsp_split_le hH.wf hH.isConnected hsplit
      have hT' : ((H.induce (A ++ S')).tsp : ℚ) + (H.induce (B ++ S')).tsp ≤
          H.tsp + 4 * ((S'.length : ℚ) - 1) := by
        have : ((S'.length - 1 : ℕ) : ℚ) = (S'.length : ℚ) - 1 := by
          rw [Nat.cast_sub hs1, Nat.cast_one]
        rw [← this]
        exact_mod_cast hT
      refine ⟨hp, ?_⟩
      rw [hcH]
      exact split_node hK10 hA hB hs1 hs5 hτ (by linarith) hα2 (by exact_mod_cast ho) ho₁ ho₂
        (by exact_mod_cast hz.le) hz₁ hz₂ hT'
    | none =>
      -- a reduced leaf
      rw [redExpand_solve h0 hW hSp] at hF ⊢
      refine NodeSpec.normL ?_
      simp only [rawApply, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
      have hn : 3 * K + 10 < H.card := by unfold N₀ at h0; omega
      have hred : ReducedProps K H := reducedProps_of hK hH hn
        (findSeparator_none hH.wf (by omega) hSp) (findContraction_none hH.isSimple hW)
      have hbox := (hS H hred).connectAtPrice hH.wf hH.isConnected
      have hp := isPartial_connectAtPrice hH.wf hH.isConnected (S H)
      rw [BoxGuarantee, hp.price_eq_size] at hbox
      obtain ⟨e1, e2⟩ := reduced_leaf (K := K) (by unfold N₀ at h0; omega) hτ hbox.1 hbox.2
      exact ⟨hp, e1, e2⟩

/-- **Correctness of the reduction** at every simple connected graph: the local invariant. -/
theorem nodeSpec_reduceSolve (hK : 30 ≤ K) (hα : 131 / 100 ≤ α) (hα2 : α ≤ 2) (hτ : 0 ≤ τ)
    {S : MGraph → List ℕ} (hS : ∀ G, ReducedProps K G → BoxGuarantee α τ G (G.mult (S G)))
    {G : MGraph} (hG : G.IsSimpleConn) : NodeSpec K α τ G (reduceSolve K S G) := by
  rw [reduceSolve, sanitize_of_isSimpleConn hG]
  exact Tree.evalTree_spec MGraph.card MGraph.IsSimpleConn (NodeSpec K α τ)
    (fun H hH ↦ ⟨expand_inv hK hH, apply_spec hK hα hα2 hτ hS hH⟩) hG (Nat.lt_succ_self _)

/-- **Lemma 3.5(b)**: on a simple connected graph, the reduction has the box guarantee
`(α, 2τ + 64/(K − 10))`. -/
theorem boxGuarantee_reduceSolve (hK : 30 ≤ K) (hα : 131 / 100 ≤ α) (hα2 : α ≤ 2) (hτ : 0 ≤ τ)
    {S : MGraph → List ℕ} (hS : ∀ G, ReducedProps K G → BoxGuarantee α τ G (G.mult (S G)))
    {G : MGraph} (hG : G.IsSimpleConn) :
    BoxGuarantee α (2 * τ + 64 / ((K : ℚ) - 10)) G (G.mult (reduceSolve K S G)) := by
  obtain ⟨hp, ho, hz⟩ := nodeSpec_reduceSolve hK hα hα2 hτ hS hG
  obtain ⟨e1, e2⟩ := final_bound (by omega) hτ ho hz
  refine ⟨e1, ?_⟩
  rw [hp.price_eq_size]
  exact e2

end GraphicTSP.Reduce
