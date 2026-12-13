module

public import GraphicTSP.Found.ListGraph.Reach

/-!
# Simple graphs as edge lists: walks, degrees in vertex lists, congruence

Basic facts about the graphs `hg Γ W F` and `gg Γ W a b F` of a vertex list `W` (with root ends
`a`, `b`) in a simple graph `Γ` given as an edge list (`Found/ListGraph/Defs.lean`).

* Walks: `reachable_closed` (a set closed under the edges contains everything reachable),
  `exists_exit_of_reachable` (a walk leaving a set has a first exit edge, reached inside the set),
  `exists_adj_of_reachable`, `reachable_hub` and `reachable_of_hub` (the transfer principle: if
  every edge leaving a set `P` starts at a vertex joined to a hub `t` in a second graph, and every
  edge inside `P` is realized there, walks of the first graph between vertices of `P` give walks
  of the second). These are stated for any `SimpleGraph ℕ`. `rooted_reachable_of_eq`,
  `root_ends_of_eq`: the ends of the root edge.
* Vertex lists: `degIn` along appends and permutations, `degIn_eq_add_delVerts` (the neighbors of
  `x` in `W` split into those in `V ⊆ W` and those outside), counting lemmas `one_le_degIn`,
  `two_le_degIn`, `four_le_length` (distinct members), `degIn_eq_length_of_mem_iff`,
  `exists_second_nbr`.
* Congruence: `hg_reachable_congr`, `gg_reachable_congr`, `mem_reach_congr`, `connB_congr`,
  `mem_compOf_congr`, `bridgeB_congr`, `bridgesIn_congr`: the decision procedures and the
  connectivity predicates depend on `W` only through its members.
-/

@[expose] public section

namespace GraphicTSP.ListGraph

/-! ### Walks -/

/-- A predicate closed under the edges of `G` holds on everything reachable from where it
holds. -/
theorem reachable_closed {G : SimpleGraph ℕ} {P : ℕ → Prop} (hP : ∀ u w, P u → G.Adj u w → P w)
    {x y : ℕ} (h : G.Reachable x y) (hx : P x) : P y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hyz ih => exact hP _ _ ih hyz

/-- **First exit.** A walk of `G` from inside `P` to outside `P` leaves `P` by an edge `pq`
(`p ∈ P`, `q ∉ P`), and `p` is reached from the start inside `P`: in any graph `G'` that has all
edges of `G` inside `P`. -/
theorem exists_exit_of_reachable {G G' : SimpleGraph ℕ} {P : ℕ → Prop}
    (hG : ∀ u w, P u → P w → G.Adj u w → G'.Adj u w) {x y : ℕ} (h : G.Reachable x y)
    (hx : P x) (hy : ¬ P y) : ∃ p q, P p ∧ ¬ P q ∧ G.Adj p q ∧ G'.Reachable x p := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd hx hy
  | @head x z hxz _ ih =>
    by_cases hz : P z
    · obtain ⟨p, q, hp, hq, hpq, hr⟩ := ih hz
      exact ⟨p, q, hp, hq, hpq, (hG _ _ hx hz hxz).reachable.trans hr⟩
    · exact ⟨x, z, hx, hz, hxz, .refl _⟩

/-- A vertex that reaches a different vertex has a neighbor. -/
theorem exists_adj_of_reachable {G : SimpleGraph ℕ} {x y : ℕ} (h : G.Reachable x y)
    (hne : x ≠ y) : ∃ z, G.Adj x z := by
  obtain ⟨p, q, rfl, -, hpq, -⟩ :=
    exists_exit_of_reachable (P := (· = x)) (G' := G) (fun _ _ _ _ h ↦ h) h rfl (Ne.symm hne)
  exact ⟨q, hpq⟩

/-- **The hub principle.** Let every edge of `G` inside `P` be realized by a walk of `G'`, and let
every edge of `G` leaving `P` start at a vertex joined to the hub `t` in `G'`. Then a walk of `G`
from `x ∈ P` ends at a vertex joined to `x` in `G'` if it ends in `P`, and `x` is joined to `t`
otherwise. (Leaving and re-entering `P` both go through vertices joined to `t`.) -/
theorem reachable_hub {G G' : SimpleGraph ℕ} {P : ℕ → Prop} {t : ℕ}
    (hin : ∀ u w, P u → P w → G.Adj u w → G'.Reachable u w)
    (hout : ∀ u w, P u → ¬ P w → G.Adj u w → G'.Reachable u t)
    {x y : ℕ} (hx : P x) (h : G.Reachable x y) :
    (P y → G'.Reachable x y) ∧ (¬ P y → G'.Reachable x t) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨fun _ ↦ .refl _, fun h ↦ absurd hx h⟩
  | @tail y z _ hyz ih =>
    by_cases hy : P y <;> by_cases hz : P z
    · exact ⟨fun _ ↦ (ih.1 hy).trans (hin y z hy hz hyz), fun h ↦ absurd hz h⟩
    · exact ⟨fun h ↦ absurd h hz, fun _ ↦ (ih.1 hy).trans (hout y z hy hz hyz)⟩
    · exact ⟨fun _ ↦ (ih.2 hy).trans (hout z y hz hy hyz.symm).symm, fun h ↦ absurd hz h⟩
    · exact ⟨fun h ↦ absurd h hz, fun _ ↦ ih.2 hy⟩

/-- The hub principle between two vertices of `P`. -/
theorem reachable_of_hub {G G' : SimpleGraph ℕ} {P : ℕ → Prop} {t : ℕ}
    (hin : ∀ u w, P u → P w → G.Adj u w → G'.Reachable u w)
    (hout : ∀ u w, P u → ¬ P w → G.Adj u w → G'.Reachable u t)
    {x y : ℕ} (hx : P x) (hy : P y) (h : G.Reachable x y) : G'.Reachable x y :=
  (reachable_hub hin hout hx h).1 hy

/-- An end of the root reaches the first end in `G + ab`. -/
theorem rooted_reachable_of_eq {G : SimpleGraph ℕ} {a b u : ℕ} (hu : u = a ∨ u = b) :
    (rooted G a b).Reachable u a := by
  rcases hu with rfl | rfl
  · exact .refl _
  · exact (rooted_reachable G a _).symm

/-- The root edge `s(x, y) = s(a, b)` has both ends among the root ends. -/
theorem root_ends_of_eq {x y a b : ℕ} (h : s(x, y) = s(a, b)) :
    (x = a ∨ x = b) ∧ (y = a ∨ y = b) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · exact ⟨Or.inr rfl, Or.inl rfl⟩

/-! ### Degrees in vertex lists -/

variable {Γ : EdgeList}

theorem degIn_append (Γ : EdgeList) (V W : List ℕ) (x : ℕ) :
    degIn Γ (V ++ W) x = degIn Γ V x + degIn Γ W x := by
  simp [degIn, nbrsIn, List.filter_append]

theorem degIn_perm (Γ : EdgeList) {V W : List ℕ} (h : V.Perm W) (x : ℕ) :
    degIn Γ V x = degIn Γ W x :=
  (h.filter _).length_eq

@[simp] theorem degIn_nil (Γ : EdgeList) (x : ℕ) : degIn Γ [] x = 0 := rfl

/-- A duplicate-free part `V` of a duplicate-free `W` and the rest of `W` partition `W`. -/
theorem perm_append_delVerts {V W : List ℕ} (hW : W.Nodup) (hV : V.Nodup)
    (hVW : ∀ x ∈ V, x ∈ W) : (V ++ delVerts W V).Perm W := by
  have h1 : (W.filter fun y ↦ V.contains y).Perm V :=
    (List.perm_ext_iff_of_nodup (hW.filter _) hV).2 fun y ↦ by
      simp only [List.mem_filter, List.contains_iff_mem]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hVW y h, h⟩⟩
  exact (h1.symm.append_right _).trans (List.filter_append_perm _ W)

/-- The neighbors of `x` in `W` are those in a part `V` and those in the rest of `W`. -/
theorem degIn_eq_add_delVerts {V W : List ℕ} (hW : W.Nodup) (hV : V.Nodup)
    (hVW : ∀ x ∈ V, x ∈ W) (x : ℕ) :
    degIn Γ W x = degIn Γ V x + degIn Γ (delVerts W V) x := by
  rw [← degIn_append, degIn_perm Γ (perm_append_delVerts hW hV hVW)]

theorem one_le_degIn {W : List ℕ} {x y : ℕ} (hy : y ∈ W) (hxy : (toGraph Γ).Adj x y) :
    1 ≤ degIn Γ W x :=
  List.length_pos_of_mem (mem_nbrsIn.2 ⟨hy, hxy⟩)

/-- Two distinct members make a list of length at least two. -/
theorem two_le_length_of_ne {l : List ℕ} {y z : ℕ} (hy : y ∈ l) (hz : z ∈ l) (hne : y ≠ z) :
    2 ≤ l.length := by
  have h1 := List.length_erase_of_mem hy
  have h2 := List.length_pos_of_mem ((List.mem_erase_of_ne (Ne.symm hne)).2 hz)
  omega

/-- Four distinct members make a list of length at least four. -/
theorem four_le_length {l : List ℕ} {y₁ y₂ y₃ y₄ : ℕ} (h₁ : y₁ ∈ l) (h₂ : y₂ ∈ l) (h₃ : y₃ ∈ l)
    (h₄ : y₄ ∈ l) (h₁₂ : y₁ ≠ y₂) (h₁₃ : y₁ ≠ y₃) (h₁₄ : y₁ ≠ y₄) (h₂₃ : y₂ ≠ y₃)
    (h₂₄ : y₂ ≠ y₄) (h₃₄ : y₃ ≠ y₄) : 4 ≤ l.length := by
  have e₁ := List.length_erase_of_mem h₁
  have h₂' : y₂ ∈ l.erase y₁ := (List.mem_erase_of_ne (Ne.symm h₁₂)).2 h₂
  have e₂ := List.length_erase_of_mem h₂'
  have h₃' : y₃ ∈ (l.erase y₁).erase y₂ :=
    (List.mem_erase_of_ne (Ne.symm h₂₃)).2 ((List.mem_erase_of_ne (Ne.symm h₁₃)).2 h₃)
  have h₄' : y₄ ∈ (l.erase y₁).erase y₂ :=
    (List.mem_erase_of_ne (Ne.symm h₂₄)).2 ((List.mem_erase_of_ne (Ne.symm h₁₄)).2 h₄)
  have := two_le_length_of_ne h₃' h₄' h₃₄
  omega

theorem two_le_degIn {W : List ℕ} {x y z : ℕ} (hy : y ∈ W) (hz : z ∈ W)
    (hxy : (toGraph Γ).Adj x y) (hxz : (toGraph Γ).Adj x z) (hne : y ≠ z) : 2 ≤ degIn Γ W x :=
  two_le_length_of_ne (mem_nbrsIn.2 ⟨hy, hxy⟩) (mem_nbrsIn.2 ⟨hz, hxz⟩) hne

/-- `degIn` is at most one: all neighbors are equal. -/
theorem eq_of_degIn_le_one {W : List ℕ} {x y z : ℕ} (h : degIn Γ W x ≤ 1) (hy : y ∈ W)
    (hz : z ∈ W) (hxy : (toGraph Γ).Adj x y) (hxz : (toGraph Γ).Adj x z) : y = z := by
  by_contra hne
  have := two_le_degIn hy hz hxy hxz hne
  omega

/-- `degIn` counts the neighbors: in a duplicate-free list, it is the length of any
duplicate-free list of the neighbors. -/
theorem degIn_eq_length_of_mem_iff {W L : List ℕ} {x : ℕ} (hW : W.Nodup) (hL : L.Nodup)
    (h : ∀ y, y ∈ W ∧ (toGraph Γ).Adj x y ↔ y ∈ L) : degIn Γ W x = L.length :=
  ((List.perm_ext_iff_of_nodup (Nodup.nbrsIn hW Γ x) hL).2 fun y ↦
    (mem_nbrsIn.trans (h y))).length_eq

/-- A vertex with a neighbor `u` for which `xu` is no bridge of `H` has a second neighbor. -/
theorem exists_second_nbr {W : List ℕ} {x u : ℕ} (h : (hg Γ W {s(x, u)}).Reachable x u)
    (hxu : (toGraph Γ).Adj x u) : ∃ v ∈ W, (toGraph Γ).Adj x v ∧ v ≠ u := by
  obtain ⟨v, -, hv, hxv, hne⟩ := exists_adj_of_reachable h hxu.ne
  refine ⟨v, hv, hxv, fun hvu ↦ hne ?_⟩
  simp [hvu]

/-! ### Congruence: only the members of `W` matter -/

section Congr

variable {W W' : List ℕ} (h : ∀ x, x ∈ W ↔ x ∈ W')
include h

theorem hg_reachable_congr (F : Set (Sym2 ℕ)) {x y : ℕ} :
    (hg Γ W F).Reachable x y ↔ (hg Γ W' F).Reachable x y := by
  rw [hg_congr h]

theorem gg_reachable_congr (a b : ℕ) (F : Set (Sym2 ℕ)) {x y : ℕ} :
    (gg Γ W a b F).Reachable x y ↔ (gg Γ W' a b F).Reachable x y := by
  rw [gg, gg, hg_congr h]

theorem mem_reach_congr (F : EdgeList) (S : List ℕ) {y : ℕ} :
    y ∈ reach Γ W F S ↔ y ∈ reach Γ W' F S := by
  simp only [mem_reach, h, hg_congr h]

theorem connB_congr (F : EdgeList) : connB Γ W F = connB Γ W' F := by
  rw [Bool.eq_iff_iff, connB_eq_true, connB_eq_true, hg_congr h]
  simp only [h]

theorem mem_compOf_congr (F : EdgeList) (x : ℕ) {y : ℕ} :
    y ∈ compOf Γ W F x ↔ y ∈ compOf Γ W' F x :=
  mem_reach_congr h F [x]

theorem bridgeB_congr (x y : ℕ) : bridgeB Γ W x y = bridgeB Γ W' x y := by
  unfold bridgeB
  congr 1
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
  exact mem_reach_congr h _ _

theorem bridgesIn_congr : bridgesIn Γ W = bridgesIn Γ W' := by
  unfold bridgesIn
  refine List.filter_congr fun p _ ↦ ?_
  have hc : ∀ x, W.contains x = W'.contains x := fun x ↦ by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
    exact h x
  rw [hc, hc, bridgeB_congr h]

end Congr

end GraphicTSP.ListGraph
