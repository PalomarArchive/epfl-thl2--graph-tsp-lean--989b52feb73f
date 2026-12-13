module

public import GraphicTSP.Six.Prize.Walks

/-!
# Port walks and the walk of a path of six-cycles (Lemma 10.17)

* `portWalk_spec` (by `decide`): `portWalk k` starts at `0`, ends at `k`, visits the six
  positions, moves along the six-cycle, and has `7, 6, 7, 8, 7, 6` entries; at most `7` unless
  `k = 3` (a bad turn). `piece_*`: the same for a rotation on a cycle of `G`.
* Cycles of a valid family (`IsSixFamily`): the vertices at cyclically consecutive positions are
  adjacent (`adj_cyc_succ`).
* The graph `Γ`: `repPair_spec` (a representative edge joins the two cycles), `repPair_swap`
  (both ends read the same edge), `adjCyc_of_adj` (two cycles joined by an edge are adjacent in
  `Γ`), `labIdx_lt`.
* **Path walks** (Lemma 10.17): for a `Γ`-path `p` of `s ≥ 2` cycles of a valid family, `pathWalk p`
  is a walk of `G` (`pathWalk_isChain`) through every vertex of its cycles (`mem_pathWalk`), with
  `|pathWalk p| + 4 + gtCount p ≤ 8 s` (`length_pathWalk_le`): five steps at each end cycle, at most
  seven at an internal cycle, six at a good turn, plus the joining edges.
-/

@[expose] public section

namespace GraphicTSP

namespace SixPrize

open MGraph

variable {G : MGraph}

/-! ### Port walks -/

/-- Adjacent positions on a six-cycle. -/
def Near6 (x y : ℕ) : Prop := (x + 1) % 6 = y ∨ (y + 1) % 6 = x

instance : DecidableRel Near6 := fun x y ↦ by unfold Near6; infer_instance

/-- **Port walks**, for `k < 6`. -/
theorem portWalk_spec {k : ℕ} (hk : k < 6) :
    (portWalk k).head? = some 0 ∧ (portWalk k).getLast? = some k ∧
      (∀ i < 6, i ∈ portWalk k) ∧ (∀ i ∈ portWalk k, i < 6) ∧ (portWalk k).IsChain Near6 ∧
      (portWalk k).length ≤ 8 ∧ (k ≠ 3 → (portWalk k).length ≤ 7) ∧
      (k = 1 → (portWalk k).length = 6) := by
  interval_cases k <;> refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-! ### Cycles of a valid family -/

/-- A list of length six as its six entries. -/
theorem exists_six {c : List ℕ} (h : c.length = 6) :
    ∃ a b d e f g, c = [a, b, d, e, f, g] := by
  match c, h with
  | [a, b, d, e, f, g], _ => exact ⟨a, b, d, e, f, g, rfl⟩

/-- On a closed six-cycle, the vertices at cyclically consecutive positions are adjacent. -/
theorem adj_cyc_succ {c : List ℕ} (hlen : c.length = 6) (hc : (closedCyc c).IsChain G.Adj)
    {m : ℕ} (hm : m < 6) : G.Adj (c.getD m 0) (c.getD ((m + 1) % 6) 0) := by
  obtain ⟨a, b, d, e, f, g, rfl⟩ := exists_six hlen
  simp only [closedCyc, List.take, List.cons_append, List.nil_append,
    List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
  interval_cases m <;> simp [hc]

/-- On a closed six-cycle, the vertices at positions `x`, `y` adjacent on the cycle are adjacent
in `G`. -/
theorem adj_cyc_near {c : List ℕ} (hlen : c.length = 6) (hc : (closedCyc c).IsChain G.Adj)
    {x y : ℕ} (hx : x < 6) (hy : y < 6) (hxy : Near6 x y) : G.Adj (c.getD x 0) (c.getD y 0) := by
  rcases hxy with h | h
  · rw [← h]
    exact adj_cyc_succ hlen hc hx
  · rw [← h]
    exact (adj_cyc_succ hlen hc hy).symm

/-- Every vertex of a six-cycle is at some position. -/
theorem exists_pos_of_mem {c : List ℕ} (hlen : c.length = 6) {v : ℕ} (hv : v ∈ c) :
    ∃ m < 6, c.getD m 0 = v := by
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hv
  exact ⟨m, hlen ▸ hm, by simp [List.getD_eq_getElem?_getD, hm]⟩

/-! ### Pieces -/

/-- A piece starts at its entry port. -/
theorem piece_head? (c : List ℕ) {a : ℕ} (ha : a < 6) (b : ℕ) :
    (piece c a b).head? = some (c.getD a 0) := by
  unfold piece
  rw [List.head?_map, (portWalk_spec (by omega)).1]
  simp [Nat.mod_eq_of_lt ha]

/-- A piece ends at its exit port. -/
theorem piece_getLast? (c : List ℕ) {a b : ℕ} (ha : a < 6) (hb : b < 6) :
    (piece c a b).getLast? = some (c.getD b 0) := by
  unfold piece
  rw [List.getLast?_map, (portWalk_spec (by omega)).2.1]
  simp only [Option.map_some]
  congr 2
  omega

/-- A piece is nonempty. -/
theorem piece_ne_nil (c : List ℕ) (a b : ℕ) : piece c a b ≠ [] := by
  unfold piece
  rw [Ne, List.map_eq_nil_iff]
  intro h
  have := (portWalk_spec (k := (b + 6 - a) % 6) (by omega)).1
  rw [h] at this
  simp at this

/-- A piece visits every vertex of its cycle. -/
theorem mem_piece {c : List ℕ} (hlen : c.length = 6) {a : ℕ} (ha : a < 6) (b : ℕ) {v : ℕ}
    (hv : v ∈ c) : v ∈ piece c a b := by
  obtain ⟨m, hm, rfl⟩ := exists_pos_of_mem hlen hv
  unfold piece
  refine List.mem_map.2 ⟨(m + 6 - a) % 6, (portWalk_spec (by omega)).2.2.1 _ (by omega), ?_⟩
  congr 1
  omega

/-- A piece of a cycle of a valid family is a walk. -/
theorem piece_isChain {c : List ℕ} (hlen : c.length = 6) (hc : (closedCyc c).IsChain G.Adj)
    (a b : ℕ) : (piece c a b).IsChain G.Adj := by
  unfold piece
  rw [List.isChain_map]
  have hspec := portWalk_spec (k := (b + 6 - a) % 6) (by omega)
  refine hspec.2.2.2.2.1.imp_of_mem_imp fun x y hx hy hxy ↦ ?_
  have hx6 := hspec.2.2.2.1 x hx
  have hy6 := hspec.2.2.2.1 y hy
  refine adj_cyc_near hlen hc (by omega) (by omega) ?_
  rcases hxy with h | h
  · left; omega
  · right; omega

/-- The length of a piece. -/
theorem length_piece (c : List ℕ) (a b : ℕ) :
    (piece c a b).length = (portWalk ((b + 6 - a) % 6)).length := by
  simp [piece]

/-! ### The graph `Γ` on the cycles -/

section Gamma

variable {cyc : List (List ℕ)}

/-- The first adjacent pair of positions is adjacent. -/
theorem firstAdj_spec {c d : List ℕ} {a b : ℕ} (h : firstAdj G c d = some (a, b)) :
    a < 6 ∧ b < 6 ∧ G.Adj (c.getD a 0) (d.getD b 0) := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [pairs6, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at hm
  obtain ⟨a', ha', b', hb', rfl, rfl⟩ := hm
  exact ⟨ha', hb', adjB_iff.1 hp⟩

/-- Two cycles joined at two positions have a first adjacent pair. -/
theorem firstAdj_isSome {c d : List ℕ} {a b : ℕ} (ha : a < 6) (hb : b < 6)
    (h : G.Adj (c.getD a 0) (d.getD b 0)) : (firstAdj G c d).isSome := by
  unfold firstAdj
  rw [List.find?_isSome]
  exact ⟨(a, b), by simp [pairs6, ha, hb], adjB_iff.2 h⟩

/-- Both ends read the same representative edge. -/
theorem repPair_swap (i j : ℕ) : repPair G cyc j i = (repPair G cyc i j).map Prod.swap := by
  unfold repPair
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp
  · simp [h, not_lt.2 h.le, Option.map_map]

/-- A representative edge joins the two cycles. -/
theorem repPair_spec {i j a b : ℕ} (h : repPair G cyc i j = some (a, b)) :
    a < 6 ∧ b < 6 ∧ G.Adj ((cycAt cyc i).getD a 0) ((cycAt cyc j).getD b 0) := by
  unfold repPair at h
  split_ifs at h with h1 h2
  · exact firstAdj_spec h
  · obtain ⟨⟨b', a'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨hb, ha, hadj⟩ := firstAdj_spec h'
    exact ⟨ha, hb, hadj.symm⟩

/-- Labels are positions. -/
theorem labIdx_lt (i j : ℕ) : labIdx G cyc i j < 6 := by
  unfold labIdx
  rcases h : repPair G cyc i j with _ | ⟨a, b⟩
  · simp
  · simpa using (repPair_spec h).1

/-- Two distinct cycles of length six joined by an edge are adjacent in `Γ`. -/
theorem adjCyc_of_adj {i j x y : ℕ} (hij : i ≠ j) (hi : (cycAt cyc i).length = 6)
    (hj : (cycAt cyc j).length = 6) (hx : x ∈ cycAt cyc i) (hy : y ∈ cycAt cyc j)
    (hxy : G.Adj x y) : adjCyc G cyc i j = true := by
  obtain ⟨a, ha, rfl⟩ := exists_pos_of_mem hi hx
  obtain ⟨b, hb, rfl⟩ := exists_pos_of_mem hj hy
  unfold adjCyc repPair
  rcases lt_or_gt_of_ne hij with h | h
  · simpa [h] using firstAdj_isSome ha hb hxy
  · simpa [h, not_lt.2 h.le] using firstAdj_isSome hb ha hxy.symm

/-- Adjacent cycles: the ports given by the labels at the two ends are adjacent. -/
theorem adjCyc_ports {i j : ℕ} (h : adjCyc G cyc i j = true) :
    G.Adj ((cycAt cyc i).getD (labIdx G cyc i j) 0) ((cycAt cyc j).getD (labIdx G cyc j i) 0) := by
  obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.1 h
  have hba : repPair G cyc j i = some (b, a) := by rw [repPair_swap, hab]; rfl
  have h1 : labIdx G cyc i j = a := by simp [labIdx, hab]
  have h2 : labIdx G cyc j i = b := by simp [labIdx, hba]
  rw [h1, h2]
  exact (repPair_spec hab).2.2

end Gamma

/-! ### Counting helpers -/

/-- A sum over `List.range` is a sum over `Finset.range`. -/
theorem sum_map_range (f : ℕ → ℕ) (s : ℕ) :
    ((List.range s).map f).sum = ∑ i ∈ Finset.range s, f i := by
  induction s with
  | zero => simp
  | succ s ih => rw [List.range_succ, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]; simp

/-- The length of a filter is a sum of indicators. -/
theorem length_filter_eq_sum {α : Type} (l : List α) (q : α → Bool) :
    (l.filter q).length = (l.map fun a ↦ if q a then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filter_cons]
    split_ifs with h
    · simp [h, ih]
      ring
    · simp [h, ih]

/-! ### Path walks -/

section PathWalk

variable {cyc : List (List ℕ)} {p : List ℕ}

/-- Entry ports are positions. -/
theorem entryPort_lt (k : ℕ) : entryPort G cyc p k < 6 := by
  unfold entryPort
  split_ifs
  · omega
  · exact labIdx_lt _ _

/-- Exit ports are positions. -/
theorem exitPort_lt (k : ℕ) : exitPort G cyc p k < 6 := by
  unfold exitPort
  split_ifs
  · exact labIdx_lt _ _
  · omega

/-- The cycles of the path are valid six-cycles. -/
def PathCycOK (G : MGraph) (cyc : List (List ℕ)) (p : List ℕ) : Prop :=
  ∀ i ∈ p, (cycAt cyc i).length = 6 ∧ (closedCyc (cycAt cyc i)).IsChain G.Adj

/-- Consecutive cycles of the path are adjacent in `Γ`. -/
def PathAdj (G : MGraph) (cyc : List (List ℕ)) (p : List ℕ) : Prop :=
  ∀ k, k + 1 < p.length → adjCyc G cyc (p.getD k 0) (p.getD (k + 1) 0) = true

theorem getD_mem_of_lt {k : ℕ} (hk : k < p.length) : p.getD k 0 ∈ p := by
  rw [List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

/-- **The path walk is a walk** (Lemma 10.17). -/
theorem pathWalk_isChain (hcyc : PathCycOK G cyc p) (hp : PathAdj G cyc p) :
    (pathWalk G cyc p).IsChain G.Adj := by
  unfold pathWalk
  rw [List.isChain_flatten (by simp [pieces, piece_ne_nil])]
  refine ⟨fun l hl ↦ ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    obtain ⟨h1, h2⟩ := hcyc _ (getD_mem_of_lt (List.mem_range.1 hk))
    exact piece_isChain h1 h2 _ _
  · rw [pieces, List.isChain_map, List.isChain_range]
    intro m hm
    rw [piece_getLast? _ (entryPort_lt _) (exitPort_lt _), piece_head? _ (entryPort_lt _)]
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    have h1 : exitPort G cyc p m = labIdx G cyc (p.getD m 0) (p.getD (m + 1) 0) := by
      simp [exitPort, show m + 1 < p.length by omega]
    have h2 : entryPort G cyc p m.succ = labIdx G cyc (p.getD (m + 1) 0) (p.getD m 0) := by
      simp [entryPort]
    rw [h1, h2]
    exact adjCyc_ports (hp m (by omega))

/-- **The path walk visits every vertex of its cycles.** -/
theorem mem_pathWalk (hcyc : PathCycOK G cyc p) {i : ℕ} (hi : i ∈ p) {v : ℕ}
    (hv : v ∈ cycAt cyc i) : v ∈ pathWalk G cyc p := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hi
  unfold pathWalk
  refine List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩, ?_⟩
  have hk' : p.getD k 0 = p[k] := List.getD_eq_getElem _ _ hk
  rw [hk']
  exact mem_piece (hcyc _ hi).1 (entryPort_lt _) _ hv

/-- The cost of the piece at position `k`: six at an end cycle, at most seven inside, at most
six at a good turn. -/
theorem piece_bound (hs : 2 ≤ p.length) {k : ℕ} (hk : k < p.length) :
    (piece (cycAt cyc (p.getD k 0)) (entryPort G cyc p k) (exitPort G cyc p k)).length +
      (if (0 < k && k + 1 < p.length && goodB (labIdx G cyc (p.getD k 0) (p.getD (k - 1) 0))
        (labIdx G cyc (p.getD k 0) (p.getD (k + 1) 0))) = true then 1 else 0) +
      (if k = 0 ∨ k + 1 = p.length then 2 else 0) ≤ 8 := by
  rw [length_piece]
  have hlab := labIdx_lt (G := G) (cyc := cyc)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have hex : exitPort G cyc p 0 = labIdx G cyc (p.getD 0 0) (p.getD 1 0) := by
      simp [exitPort, show 1 < p.length by omega]
    have hen : entryPort G cyc p 0 = (labIdx G cyc (p.getD 0 0) (p.getD 1 0) + 5) % 6 := by
      simp [entryPort]
    have h1 := hlab (p.getD 0 0) (p.getD 1 0)
    have hoff : (exitPort G cyc p 0 + 6 - entryPort G cyc p 0) % 6 = 1 := by
      rw [hex, hen]; omega
    rw [hoff, (portWalk_spec (by omega)).2.2.2.2.2.2.2 rfl]
    simp
  · have hen : entryPort G cyc p k = labIdx G cyc (p.getD k 0) (p.getD (k - 1) 0) := by
      simp [entryPort, show k ≠ 0 by omega]
    by_cases hlast : k + 1 = p.length
    · have hex : exitPort G cyc p k = (entryPort G cyc p k + 1) % 6 := by
        simp [exitPort, show ¬ k + 1 < p.length by omega]
      have h1 := hlab (p.getD k 0) (p.getD (k - 1) 0)
      have hoff : (exitPort G cyc p k + 6 - entryPort G cyc p k) % 6 = 1 := by
        rw [hex, hen]; omega
      rw [hoff, (portWalk_spec (by omega)).2.2.2.2.2.2.2 rfl]
      simp [hlast]
    · have hex : exitPort G cyc p k = labIdx G cyc (p.getD k 0) (p.getD (k + 1) 0) := by
        simp [exitPort, show k + 1 < p.length by omega]
      have h1 := hlab (p.getD k 0) (p.getD (k - 1) 0)
      have h2 := hlab (p.getD k 0) (p.getD (k + 1) 0)
      rw [hex, hen]
      set a := labIdx G cyc (p.getD k 0) (p.getD (k - 1) 0) with ha
      set b := labIdx G cyc (p.getD k 0) (p.getD (k + 1) 0) with hb
      have hspec := portWalk_spec (k := (b + 6 - a) % 6) (by omega)
      have hcond : (0 < k && k + 1 < p.length && goodB a b) = decide ((a + 6 - b) % 6 ≠ 3) := by
        rw [Bool.eq_iff_iff]
        simp [goodB, hk0, show k + 1 < p.length by omega]
      rw [hcond, ite_eq_right (show ¬ (k = 0 ∨ k + 1 = p.length) by omega)]
      by_cases h3 : (a + 6 - b) % 6 = 3
      · simp only [h3, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ite_false, add_zero]
        exact hspec.2.2.2.2.2.1
      · have := hspec.2.2.2.2.2.2.1 (by omega)
        simp only [h3, ne_eq, not_false_eq_true, decide_true, ite_true, add_zero]
        omega

/-- **The length of a path walk** (Lemma 10.17): `|pathWalk p| + 4 + gtCount p ≤ 8 |p|` for a path
of at least two cycles. -/
theorem length_pathWalk_le (hs : 2 ≤ p.length) :
    (pathWalk G cyc p).length + 4 + gtCount G cyc p ≤ 8 * p.length := by
  set s := p.length with hsdef
  set f : ℕ → ℕ := fun k ↦
    (piece (cycAt cyc (p.getD k 0)) (entryPort G cyc p k) (exitPort G cyc p k)).length with hf
  set g : ℕ → ℕ := fun k ↦
    if (0 < k && k + 1 < s && goodB (labIdx G cyc (p.getD k 0) (p.getD (k - 1) 0))
        (labIdx G cyc (p.getD k 0) (p.getD (k + 1) 0))) = true then 1 else 0 with hg
  set e : ℕ → ℕ := fun k ↦ if k = 0 ∨ k + 1 = s then 2 else 0 with he
  have hlen : (pathWalk G cyc p).length = ∑ k ∈ Finset.range s, f k := by
    rw [pathWalk, List.length_flatten, pieces, List.map_map, ← sum_map_range]
    rfl
  have hgt : gtCount G cyc p = ∑ k ∈ Finset.range s, g k := by
    rw [gtCount, length_filter_eq_sum, ← sum_map_range]
  have hend : 4 ≤ ∑ k ∈ Finset.range s, e k := by
    have hsub : ({0, s - 1} : Finset ℕ) ⊆ Finset.range s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp <;> omega
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_pair (by omega)]
    simp [he, show s - 1 + 1 = s by omega]
  have hall : ∑ k ∈ Finset.range s, (f k + g k + e k) ≤ ∑ k ∈ Finset.range s, 8 :=
    Finset.sum_le_sum fun k hk ↦ piece_bound hs (Finset.mem_range.1 hk)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul] at hall
  rw [hlen, hgt]
  omega

end PathWalk

end SixPrize

end GraphicTSP
