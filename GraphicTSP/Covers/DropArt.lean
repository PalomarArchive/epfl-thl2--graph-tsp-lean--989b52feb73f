module

public import GraphicTSP.Covers.Spec
public import GraphicTSP.Found.Sol.Price

/-!
# Removing artificial edges (Lemma 4.3)

A partial solution `m` of the host graph `G.addEdges A` (the graph `G` plus the artificial edges
`A`, listed after the edges of `G`) becomes a partial solution of `G` by deleting every copy of
the artificial edges and reconnecting the components by a doubled spanning forest of the quotient
(`connectAtPrice`, `Found/Sol/Price.lean`). No reduction of multiplicities is needed.

* `CoverUnits.dropArt (G, A, m)`: the restriction `m.take |G.edges|`, connected at its price.
* `CoverUnits.dropArt_spec`: on a connected well-formed `G`, the result is partial, has at most
  `2|A|` more edges and at most `2|A|` more odd vertices than `m` (the correctness half of
  `IsDropArtAlg`). Deleting the artificial edges raises the number of components by at most
  `|A|` (`numComponents_le_add`), and changes degree parities only at their ends.
-/

@[expose] public section

namespace GraphicTSP

namespace CoverUnits

open MGraph

/-- **Removing artificial edges** (Lemma 4.3): the solution `m` of `G.addEdges A`, restricted to the
edges of `G` and reconnected by a doubled spanning forest of the quotient by its components. -/
def dropArt (x : MGraph × List (ℕ × ℕ) × List ℕ) : List ℕ :=
  connectAtPrice (x.1, x.2.2.take x.1.edges.length)

section Spec

variable {G : MGraph} {A : List (ℕ × ℕ)}

/-- The added edges of `G.addEdges A`, those with an index at least `|G.edges|`, number `|A|`. -/
theorem card_filter_added :
    (Finset.univ.filter fun e : (G.addEdges A).Edge ↦ G.edges.length ≤ e.val).card ≤ A.length := by
  calc (Finset.univ.filter fun e : (G.addEdges A).Edge ↦ G.edges.length ≤ e.val).card
      = ((Finset.univ.filter fun e : (G.addEdges A).Edge ↦ G.edges.length ≤ e.val).map
          Fin.valEmbedding).card := (Finset.card_map _).symm
    _ ≤ (Finset.Ico G.edges.length (G.edges.length + A.length)).card := by
        refine Finset.card_le_card fun x hx ↦ ?_
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.valEmbedding_apply] at hx
        obtain ⟨e, he, rfl⟩ := hx
        have := e.isLt
        simp only [addEdges_edges, List.length_append] at this
        simp only [Finset.mem_Ico]
        omega
    _ = A.length := by simp

/-- The ends of an added edge of `G.addEdges A` are an entry of `A`. -/
theorem ends_mem_of_added {e : (G.addEdges A).Edge} (he : G.edges.length ≤ e.val) :
    (G.addEdges A).ends e ∈ A := by
  have hlt := e.isLt
  simp only [addEdges_edges, List.length_append] at hlt
  rw [ends_eq_getElem]
  simp only [addEdges_edges]
  rw [List.getElem_append_right he]
  exact List.getElem_mem _

/-- A multiset supported on the added edges has at most `2|A|` odd vertices. -/
theorem oddCount_le_of_added (hnd : G.verts.Nodup) {a : (G.addEdges A).Edge → ℕ}
    (ha : ∀ e : (G.addEdges A).Edge, e.val < G.edges.length → a e = 0) :
    (G.addEdges A).oddCount a ≤ 2 * A.length := by
  have hsub : (G.addEdges A).oddSet a ⊆ A.flatMap fun p ↦ [p.1, p.2] := by
    intro v hv
    have hodd := (mem_oddSet.1 hv).2
    have hne : (G.addEdges A).degOf a v ≠ 0 := by omega
    rw [Ne, degOf_eq_zero_iff] at hne
    push Not at hne
    obtain ⟨e, hinc, hpos⟩ := hne
    have he : G.edges.length ≤ e.val := by
      by_contra hlt
      exact hpos (ha e (by omega))
    refine List.mem_flatMap.2 ⟨_, ends_mem_of_added he, ?_⟩
    rw [incident_iff] at hinc
    rcases hinc with h | h <;> simp [h]
  have := (nodup_oddSet (G := G.addEdges A) hnd a).length_le_of_subset hsub
  simp only [List.length_flatMap, List.length_cons, List.length_nil, Nat.zero_add,
    List.map_const', List.sum_replicate, smul_eq_mul] at this
  unfold oddCount
  omega

/-- **Removing artificial edges** (Lemma 4.3; the correctness half of `IsDropArtAlg`): on a
connected well-formed graph, from a partial solution `m` of `G.addEdges A`, `dropArt` gives a
partial solution of `G` with at most `2|A|` more edges and at most `2|A|` more odd vertices. -/
theorem dropArt_spec (hG : G.WF) (hc : G.IsConnected) (m : List ℕ)
    (hm : (G.addEdges A).IsPartial ((G.addEdges A).mult m)) :
    G.IsPartial (G.mult (dropArt (G, A, m))) ∧
      G.size (G.mult (dropArt (G, A, m))) ≤
        (G.addEdges A).size ((G.addEdges A).mult m) + 2 * A.length ∧
      G.oddCount (G.mult (dropArt (G, A, m))) ≤
        (G.addEdges A).oddCount ((G.addEdges A).mult m) + 2 * A.length := by
  set l := m.take G.edges.length with hl
  set H := G.addEdges A with hH
  -- the multiset of `H` splits into the part on `G` and the part on the added edges
  set a : H.Edge → ℕ := fun e ↦ if e.val < G.edges.length then 0 else H.mult m e with ha
  have hsplit : H.mult m = G.extendMult A (G.mult l) + a := by
    funext e
    simp only [Pi.add_apply, ha, extendMult, MGraph.mult, hl]
    by_cases he : e.val < G.edges.length
    · simp only [he, ↓reduceDIte, ↓reduceIte, Nat.add_zero]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
      simp [he]
    · simp [he]
  have ha0 : ∀ e : H.Edge, e.val < G.edges.length → a e = 0 := fun e he ↦ by simp [ha, he]
  have hd : dropArt (G, A, m) = connectAtPrice (G, l) := rfl
  rw [hd]
  refine ⟨isPartial_connectAtPrice hG hc l, ?_, ?_⟩
  · -- size: the price of the restriction
    rw [size_connectAtPrice hG hc l, price_def]
    have hsize : G.size (G.mult l) ≤ H.size (H.mult m) := by
      rw [hsplit, size_add, size_extendMult]
      exact Nat.le_add_right _ _
    -- deleting the added edges creates at most `|A|` new components
    set F := Finset.univ.filter fun e : H.Edge ↦ G.edges.length ≤ e.val
    have hcomp : G.numComponents (fun e ↦ 0 < G.mult l e) ≤ 1 + A.length := by
      have h0 : H.numComponents (fun e ↦ 0 < G.extendMult A (G.mult l) e) =
          G.numComponents fun e ↦ 0 < G.mult l e := numComponents_extendMult _
      have h1 := numComponents_le_add (G := H) (fun e ↦ 0 < G.extendMult A (G.mult l) e) F
      have h2 : H.numComponents (fun e ↦ 0 < G.extendMult A (G.mult l) e ∨ e ∈ F) ≤
          H.numComponents fun e ↦ 0 < H.mult m e := by
        refine numComponents_anti fun e he ↦ ?_
        by_cases hlt : e.val < G.edges.length
        · left
          rw [hsplit, Pi.add_apply, ha0 e hlt, Nat.add_zero] at he
          exact he
        · right
          simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      have h3 := ConnectedBy.numComponents_le_one hm
      have h4 : F.card ≤ A.length := card_filter_added
      omega
    omega
  · -- odd vertices: parities change only at the ends of the added edges
    rw [oddCount_connectAtPrice, ← oddCount_extendMult (A := A),
      ← oddCount_add_two_smul (G.extendMult A (G.mult l)) a]
    have heq : G.extendMult A (G.mult l) + 2 • a = H.mult m + a := by
      rw [hsplit]
      funext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      omega
    rw [heq]
    exact (oddCount_add_le _ _).trans
      (Nat.add_le_add_left (oddCount_le_of_added hG.nodup ha0) _)

/-- `dropArt` satisfies the correctness half of `IsDropArtAlg`. -/
theorem dropArt_correct :
    ∀ (G : MGraph) (A : List (ℕ × ℕ)) (m : List ℕ), G.WF → G.IsConnected →
      (G.addEdges A).WF → (G.addEdges A).IsPartial ((G.addEdges A).mult m) →
      let m' := G.mult (dropArt (G, A, m))
      G.IsPartial m' ∧ G.size m' ≤ (G.addEdges A).size ((G.addEdges A).mult m) + 2 * A.length ∧
        G.oddCount m' ≤ (G.addEdges A).oddCount ((G.addEdges A).mult m) + 2 * A.length :=
  fun _ _ m hG hc _ hm ↦ dropArt_spec hG hc m hm

end Spec

end CoverUnits

end GraphicTSP
