module

public import GraphicTSP.Found.Encodings
public import GraphicTSP.Found.Graph.Basic

/-!
# Perfect matchings, cuts and odd sets

Basic notions for the weighted matching development, on the multigraphs of `Found/Graph/Defs.lean`
(`MGraph`; edges are the positions in the edge list).

* `degIn G F v`: the number of edges of the edge set `F` at `v`.
* `IsPerfectMatching G M`: every vertex has exactly one edge of `M`.
* `Crosses G S e`: exactly one end of `e` lies in the vertex set `S` (a list), i.e. `e ∈ δ(S)`.
* `IsOddSet G S`: `S` is a repetition-free list of an odd number of vertices of `G`.

Main facts.

* **Double counting** (`sum_degIn`): for a loopless graph, an edge set `F` and a finite set `S`,
  `∑_{v ∈ S} degIn F v = 2 |F ∩ E(S)| + |F ∩ δ(S)|`.
* **Parity**: a perfect matching meets every odd cut an odd number of times
  (`odd_card_crosses_of_isPerfectMatching`), and in a cubic graph every odd set has an odd cut
  (`odd_card_crosses_of_isCubic`).
* A singleton is crossed exactly by the edges at its vertex (`crosses_singleton`).
* `card_filter_get`: counting positions of a list by a property of the entries is `countP`.
-/

@[expose] public section

namespace GraphicTSP.Matching

open Finset

variable {G : MGraph}

open Classical in
/-- The number of edges of the edge set `F` at `v`. -/
noncomputable def degIn (G : MGraph) (F : G.Edge → Prop) (v : ℕ) : ℕ :=
  (univ.filter fun e ↦ F e ∧ G.Incident e v).card

/-- `M` is a **perfect matching** of `G`: every vertex of `G` is incident with exactly one edge
of `M`. -/
def IsPerfectMatching (G : MGraph) (M : G.Edge → Prop) : Prop :=
  ∀ v ∈ G.verts, degIn G M v = 1

/-- The edge `e` **crosses** the vertex set `S`: exactly one of its ends lies in `S`
(`e ∈ δ(S)`). -/
def Crosses (G : MGraph) (S : List ℕ) (e : G.Edge) : Prop :=
  ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∉ S)

instance (S : List ℕ) (e : G.Edge) : Decidable (Crosses G S e) := by
  unfold Crosses; infer_instance

/-- `S` is an **odd set** of `G`: a list of an odd number of distinct vertices of `G`. -/
def IsOddSet (G : MGraph) (S : List ℕ) : Prop :=
  S.Nodup ∧ (∀ v ∈ S, v ∈ G.verts) ∧ Odd S.length

/-! ### Counting positions of a list -/

/-- Counting the positions of a list whose entries have a property is `countP`. -/
theorem card_filter_get {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (univ.filter fun e : Fin l.length ↦ P (l.get e)).card = l.countP fun x ↦ decide (P x) := by
  rw [Finset.card_filter]
  have h := Fin.sum_univ_fun_getElem l (fun x ↦ if P x then 1 else 0)
  simp only [List.get_eq_getElem] at h ⊢
  rw [h]
  clear h
  induction l with
  | nil => simp
  | cons a l ih => by_cases ha : P a <;> simp [ha, ih, add_comm]

/-- Counting the edges of `G` by a property of their ends is `countP` on the edge list. -/
theorem card_filter_ends (P : ℕ × ℕ → Prop) [DecidablePred P] :
    (univ.filter fun e : G.Edge ↦ P (G.ends e)).card = G.edges.countP fun x ↦ decide (P x) :=
  card_filter_get G.edges P

/-! ### Double counting -/

open Classical in
/-- **Double counting** the edge ends of an edge set `F` in a vertex set `S`: edges with both ends
in `S` are counted twice, edges crossing `S` once. -/
theorem sum_degIn (hloop : ∀ e : G.Edge, (G.ends e).1 ≠ (G.ends e).2) (F : G.Edge → Prop)
    (S : Finset ℕ) :
    ∑ v ∈ S, degIn G F v =
      2 * (univ.filter fun e ↦ F e ∧ (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S).card +
        (univ.filter fun e ↦ F e ∧ ((G.ends e).1 ∈ S ↔ (G.ends e).2 ∉ S)).card := by
  classical
  simp only [degIn, Finset.card_filter]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hne := hloop e
  have hsplit : ∀ v, (if F e ∧ G.Incident e v then 1 else 0) =
      (if F e ∧ (G.ends e).1 = v then 1 else 0) + (if F e ∧ (G.ends e).2 = v then 1 else 0) := by
    intro v
    simp only [MGraph.Incident]
    by_cases h1 : (G.ends e).1 = v <;> by_cases h2 : (G.ends e).2 = v
    · exact absurd (h1.trans h2.symm) hne
    all_goals by_cases hF : F e <;> simp [h1, h2, hF]
  simp only [hsplit, Finset.sum_add_distrib]
  by_cases hF : F e
  · simp only [hF, true_and, Finset.sum_ite_eq]
    by_cases h1 : (G.ends e).1 ∈ S <;> by_cases h2 : (G.ends e).2 ∈ S <;> simp [h1, h2]
  · simp [hF]

open Classical in
/-- **Handshake identity** for an edge set: in a well-formed graph the degrees in `F` add up to
twice the number of edges of `F`. -/
theorem sum_degIn_verts (hG : G.WF) (F : G.Edge → Prop) :
    ∑ v ∈ G.verts.toFinset, degIn G F v = 2 * (univ.filter F).card := by
  rw [sum_degIn hG.fst_ne_snd]
  have h1 : (univ.filter fun e ↦ F e ∧ (G.ends e).1 ∈ G.verts.toFinset ∧
      (G.ends e).2 ∈ G.verts.toFinset) = univ.filter F :=
    Finset.filter_congr fun e _ ↦ by simp [hG.fst_mem e, hG.snd_mem e]
  have h2 : (univ.filter fun e ↦ F e ∧ ((G.ends e).1 ∈ G.verts.toFinset ↔
      (G.ends e).2 ∉ G.verts.toFinset)) = ∅ :=
    Finset.filter_false_of_mem fun e _ ↦ by simp [hG.fst_mem e, hG.snd_mem e]
  rw [h1, h2, Finset.card_empty, add_zero]

/-- The degree in the set of all edges is the degree. -/
theorem degIn_true (v : ℕ) : degIn G (fun _ ↦ True) v = G.deg v := by
  simp only [degIn, MGraph.deg, true_and]

/-- A singleton `[u]` is crossed exactly by the edges at `u`. -/
theorem crosses_singleton (hloop : ∀ e : G.Edge, (G.ends e).1 ≠ (G.ends e).2) (u : ℕ)
    (e : G.Edge) : Crosses G [u] e ↔ G.Incident e u := by
  have := hloop e
  simp only [Crosses, MGraph.Incident, List.mem_singleton]
  by_cases h1 : (G.ends e).1 = u <;> by_cases h2 : (G.ends e).2 = u <;> simp_all

open Classical in
/-- Cut form of the double counting for a list of distinct vertices. -/
theorem sum_degIn_list (hloop : ∀ e : G.Edge, (G.ends e).1 ≠ (G.ends e).2) (F : G.Edge → Prop)
    (S : List ℕ) :
    ∑ v ∈ S.toFinset, degIn G F v =
      2 * (univ.filter fun e ↦ F e ∧ (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S).card +
        (univ.filter fun e ↦ F e ∧ Crosses G S e).card := by
  rw [sum_degIn hloop]
  have h1 : (univ.filter fun e ↦ F e ∧ (G.ends e).1 ∈ S.toFinset ∧ (G.ends e).2 ∈ S.toFinset) =
      univ.filter fun e ↦ F e ∧ (G.ends e).1 ∈ S ∧ (G.ends e).2 ∈ S :=
    Finset.filter_congr fun e _ ↦ by simp
  have h2 : (univ.filter fun e ↦ F e ∧ ((G.ends e).1 ∈ S.toFinset ↔
      (G.ends e).2 ∉ S.toFinset)) = univ.filter fun e ↦ F e ∧ Crosses G S e :=
    Finset.filter_congr fun e _ ↦ by simp [Crosses]
  rw [h1, h2]

open Classical in
/-- **Parity**: a perfect matching meets the cut of an odd set an odd number of times. -/
theorem odd_card_crosses_of_isPerfectMatching (hG : G.WF) {M : G.Edge → Prop}
    (hM : IsPerfectMatching G M) {S : List ℕ} (hS : IsOddSet G S) :
    Odd (univ.filter fun e ↦ M e ∧ Crosses G S e).card := by
  have h := sum_degIn_list hG.fst_ne_snd M S
  rw [Finset.sum_congr rfl fun v hv ↦ hM v (hS.2.1 v (List.mem_toFinset.1 hv)),
    Finset.sum_const, smul_eq_mul, mul_one, List.toFinset_card_of_nodup hS.1] at h
  have hodd := hS.2.2
  rw [Nat.odd_iff] at hodd ⊢
  omega

open Classical in
/-- **Parity in a cubic graph**: the cut of an odd set has an odd number of edges. -/
theorem odd_card_crosses_of_isCubic (hG : G.WF) (hcub : G.IsCubic) {S : List ℕ}
    (hS : IsOddSet G S) : Odd (univ.filter fun e ↦ Crosses G S e).card := by
  have h := sum_degIn_list hG.fst_ne_snd (fun _ ↦ True) S
  rw [Finset.sum_congr rfl fun v hv ↦ (degIn_true v).trans
      (hcub v (hS.2.1 v (List.mem_toFinset.1 hv))),
    Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hS.1] at h
  simp only [true_and] at h
  have hodd := hS.2.2
  rw [Nat.odd_iff] at hodd ⊢
  omega

end GraphicTSP.Matching
