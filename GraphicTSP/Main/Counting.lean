module

public import GraphicTSP.Covers.Spec
public import GraphicTSP.Six.Spec

/-!
# Counting the cycles of a 2-matching (Lemma 11.5)

The quantities of a 2-matching `M` that the case analysis of Proposition 11.6 uses, and the
identities between them (Lemma 11.5). For a 2-matching whose cycles have length at least five:

* `pent M`: the number `p` of cycles of length five; `hexes M`: the cycles of length six;
  `excess M`: `Y = Σ (|C| − 6)₊` over the cycles; `pathVerts M`: the number `v₀` of vertices on
  paths.
* `cycleVerts_add_pent`: the cycles have `6c − p + Y` vertices, `c` the number of cycles
  (each cycle has length at least five).
* `cycleVerts_le`: the cycles have at most `6 s + 5 p + 7 Y` vertices, `s` the number of
  six-cycles (`j ≤ 7 (j − 6)` for `j ≥ 7`).
* `cycleVerts_add_pathVerts`: on a valid 2-matching, cycles and paths have `n` vertices in all.
* `isSixFamily_hexes`: the six-cycles of a valid 2-matching are vertex-disjoint six-cycles
  (`IsSixFamily`, the input of Theorem 10.1).
-/

@[expose] public section

namespace GraphicTSP

namespace Main

variable (M : TwoMatching)

/-! ### The quantities -/

/-- `p`: the number of cycles of length five (as in `CoversSpec`). -/
def pent : ℕ := (M.cycles.filter (·.length = 5)).length

/-- The cycles of length six. -/
def hexes : List (List ℕ) := M.cycles.filter (·.length = 6)

/-- `Y = Σ (|C| − 6)₊`, over the cycles. -/
def excess : ℕ := (M.cycles.map fun c ↦ c.length - 6).sum

/-- The number of vertices on cycles. -/
def cycleVerts : ℕ := (M.cycles.map List.length).sum

/-- `v₀`: the number of vertices on paths. -/
def pathVerts : ℕ := (M.paths.map List.length).sum

/-! ### Identities -/

variable {M}

theorem cycleVerts_add_pent_aux (cs : List (List ℕ)) (h : ∀ c ∈ cs, 5 ≤ c.length) :
    (cs.map List.length).sum + (cs.filter (·.length = 5)).length =
      6 * cs.length + (cs.map fun c ↦ c.length - 6).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have ih' := ih fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    by_cases h5 : c.length = 5
    · rw [List.filter_cons_of_pos (by simp [h5]), List.length_cons]
      omega
    · rw [List.filter_cons_of_neg (by simp [h5])]
      omega

/-- **The cycles have `6c − p + Y` vertices**: `Σ |C| + p = 6 c + Y`. -/
theorem cycleVerts_add_pent (h : ∀ c ∈ M.cycles, 5 ≤ c.length) :
    cycleVerts M + pent M = 6 * M.cycles.length + excess M :=
  cycleVerts_add_pent_aux M.cycles h

theorem cycleVerts_le_aux (cs : List (List ℕ)) (h : ∀ c ∈ cs, 5 ≤ c.length) :
    (cs.map List.length).sum ≤ 6 * (cs.filter (·.length = 6)).length +
      5 * (cs.filter (·.length = 5)).length + 7 * (cs.map fun c ↦ c.length - 6).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := h c List.mem_cons_self
    have ih' := ih fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    simp only [List.map_cons, List.sum_cons]
    by_cases h5 : c.length = 5
    · have e6 : (c :: cs).filter (·.length = 6) = cs.filter (·.length = 6) :=
        List.filter_cons_of_neg (by simp [h5])
      have e5 : (c :: cs).filter (·.length = 5) = c :: cs.filter (·.length = 5) :=
        List.filter_cons_of_pos (by simp [h5])
      rw [e5, e6, List.length_cons]
      omega
    · by_cases h6 : c.length = 6
      · have e6 : (c :: cs).filter (·.length = 6) = c :: cs.filter (·.length = 6) :=
          List.filter_cons_of_pos (by simp [h6])
        have e5 : (c :: cs).filter (·.length = 5) = cs.filter (·.length = 5) :=
          List.filter_cons_of_neg (by simp [h5])
        rw [e5, e6, List.length_cons]
        omega
      · have e6 : (c :: cs).filter (·.length = 6) = cs.filter (·.length = 6) :=
          List.filter_cons_of_neg (by simp [h6])
        have e5 : (c :: cs).filter (·.length = 5) = cs.filter (·.length = 5) :=
          List.filter_cons_of_neg (by simp [h5])
        rw [e5, e6]
        omega

/-- **The cycles have at most `6 s + 5 p + 7 Y` vertices**, `s` the number of six-cycles. -/
theorem cycleVerts_le (h : ∀ c ∈ M.cycles, 5 ≤ c.length) :
    cycleVerts M ≤ 6 * (hexes M).length + 5 * pent M + 7 * excess M :=
  cycleVerts_le_aux M.cycles h

/-- On a valid 2-matching of a graph without repeated vertices, the cycles and the paths have `n`
vertices in all. -/
theorem cycleVerts_add_pathVerts {G : MGraph} (hM : M.Valid G) :
    cycleVerts M + pathVerts M = G.card := by
  have h := hM.1.length_eq
  rw [List.length_flatten, List.map_append, List.sum_append] at h
  exact h

/-- On a valid 2-matching, the cycles have length at least five. -/
theorem five_le_length {G : MGraph} (hM : M.Valid G) : ∀ c ∈ M.cycles, 5 ≤ c.length :=
  fun c hc ↦ (hM.2.1 c hc).1

/-- **The six-cycles of a valid 2-matching** of a graph without repeated vertices are
vertex-disjoint six-cycles of the graph. -/
theorem isSixFamily_hexes {G : MGraph} (hnd : G.verts.Nodup) (hM : M.Valid G) :
    IsSixFamily G (hexes M) := by
  have hsub : (hexes M).flatten.Sublist (M.cycles ++ M.paths).flatten := by
    rw [List.flatten_append]
    exact (List.filter_sublist.flatten).trans (List.sublist_append_left _ _)
  refine ⟨fun c hc ↦ ?_, (hM.1.nodup_iff.2 hnd).sublist hsub, fun x hx ↦ ?_⟩
  · obtain ⟨hc, h6⟩ := List.mem_filter.1 hc
    exact ⟨of_decide_eq_true h6, (hM.2.1 c hc).2⟩
  · exact hM.1.subset (hsub.subset hx)

end Main

end GraphicTSP
