module

public import GraphicTSP.Reduce.Lift
public import GraphicTSP.Found.Graph.Ops

/-!
# Splits at a small connected set (§3.4, Lemma 3.9)

A **split** of `G` at a connected set `S` is a partition of the vertices outside `S` into two
nonempty lists `A` and `B` with no edge between them (`IsSplit G S A B`). The reduction solves the
two sides `G.induce (A ++ S)` and `G.induce (B ++ S)` and glues the solutions. The sides are
unions of components of `G − S` (`IsSplit.mem_of_linked`).

* `tsp_split_le` (Lemma 3.9(b)): `tsp G[A ∪ S] + tsp G[B ∪ S] ≤ tsp G + 4(|S| − 1)`. An optimal
  tour of `G` splits into its part inside `A ∪ S` and its part inside `B ∪ S` off `S`; each part
  is even outside `S`, every vertex is linked to `S`, and a join of size at most `2(|S| − 1)`
  inside `S` fixes the parities in `S` and connects `S` (`tsp_side_le`).
* `isSimpleConn_induce_split`: both sides are simple and connected; `card_induce_split`: the first
  side has `card G − |B|` vertices (the measure of `Tree.evalTree`).
* `unionLift G U₁ U₂ l₁ l₂`: the union of two solutions of `G.induce U₁` and `G.induce U₂`, lifted
  to `G` (through `liftSol`, after cutting each list to the edge count of its side), and
  `union_split`: for a split, the union of two partial solutions of the sides is partial, its odd
  count is at most the sum of the odd counts, and its size is the sum of the sizes.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

variable {G : MGraph}

/-! ### Splits -/

/-- **A split of `G` at `S`**: `S` is connected, `A` and `B` partition the vertices outside `S`,
both are nonempty, and no edge joins `A` and `B`. -/
structure IsSplit (G : MGraph) (S A B : List ℕ) : Prop where
  nodupS : S.Nodup
  nodupA : A.Nodup
  nodupB : B.Nodup
  subS : S ⊆ G.verts
  subA : A ⊆ G.verts
  subB : B ⊆ G.verts
  connS : G.ConnSet S
  cover : ∀ v ∈ G.verts, v ∈ S ∨ v ∈ A ∨ v ∈ B
  disjAS : ∀ v ∈ A, v ∉ S
  disjBS : ∀ v ∈ B, v ∉ S
  disjAB : ∀ v ∈ A, v ∉ B
  noEdge : ∀ e : G.Edge, ¬ ((G.ends e).1 ∈ A ∧ (G.ends e).2 ∈ B) ∧
    ¬ ((G.ends e).1 ∈ B ∧ (G.ends e).2 ∈ A)
  neA : A ≠ []
  neB : B ≠ []

variable {S A B : List ℕ}

/-- A split with the sides exchanged. -/
theorem IsSplit.symm (h : IsSplit G S A B) : IsSplit G S B A where
  nodupS := h.nodupS
  nodupA := h.nodupB
  nodupB := h.nodupA
  subS := h.subS
  subA := h.subB
  subB := h.subA
  connS := h.connS
  cover := fun v hv ↦ by
    rcases h.cover v hv with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)
  disjAS := h.disjBS
  disjBS := h.disjAS
  disjAB := fun v hvB hvA ↦ h.disjAB v hvA hvB
  noEdge := fun e ↦ ⟨(h.noEdge e).2, (h.noEdge e).1⟩
  neA := h.neB
  neB := h.neA

theorem IsSplit.nodup_append (h : IsSplit G S A B) : (A ++ S).Nodup :=
  List.nodup_append.2 ⟨h.nodupA, h.nodupS, fun a ha _ hs has ↦ h.disjAS a ha (has ▸ hs)⟩

theorem IsSplit.append_subset (h : IsSplit G S A B) : A ++ S ⊆ G.verts :=
  List.append_subset.2 ⟨h.subA, h.subS⟩

/-- An edge with an end in `A` lies inside `A ∪ S`. -/
theorem IsSplit.inside_of_mem (hG : G.WF) (h : IsSplit G S A B) {e : G.Edge}
    (he : (G.ends e).1 ∈ A ∨ (G.ends e).2 ∈ A) : Inside G (A ++ S) e := by
  have h1 := h.cover _ (hG.fst_mem e)
  have h2 := h.cover _ (hG.snd_mem e)
  have hn := h.noEdge e
  simp only [Inside, List.mem_append]
  rcases he with he | he
  · refine ⟨Or.inl he, ?_⟩
    rcases h2 with h2 | h2 | h2
    · exact Or.inr h2
    · exact Or.inl h2
    · exact absurd ⟨he, h2⟩ hn.1
  · refine ⟨?_, Or.inl he⟩
    rcases h1 with h1 | h1 | h1
    · exact Or.inr h1
    · exact Or.inl h1
    · exact absurd ⟨h1, he⟩ hn.2

/-- Every edge lies inside one of the two sides. -/
theorem IsSplit.inside_or (hG : G.WF) (h : IsSplit G S A B) (e : G.Edge) :
    Inside G (A ++ S) e ∨ Inside G (B ++ S) e := by
  by_cases hA : (G.ends e).1 ∈ A ∨ (G.ends e).2 ∈ A
  · exact Or.inl (h.inside_of_mem hG hA)
  by_cases hB : (G.ends e).1 ∈ B ∨ (G.ends e).2 ∈ B
  · exact Or.inr (h.symm.inside_of_mem hG hB)
  simp only [not_or] at hA hB
  have h1 := h.cover _ (hG.fst_mem e)
  have h2 := h.cover _ (hG.snd_mem e)
  simp only [hA, hB, or_false] at h1 h2
  exact Or.inl ⟨List.mem_append_right _ h1, List.mem_append_right _ h2⟩

/-- An edge inside both sides lies inside `S`. -/
theorem IsSplit.inside_of_inside_both (h : IsSplit G S A B) {e : G.Edge}
    (h1 : Inside G (A ++ S) e) (h2 : Inside G (B ++ S) e) : Inside G S e := by
  have key : ∀ x, x ∈ A ++ S → x ∈ B ++ S → x ∈ S := by
    intro x hA hB
    rcases List.mem_append.1 hA with hA | hA
    · rcases List.mem_append.1 hB with hB | hB
      · exact absurd hB (h.disjAB x hA)
      · exact hB
    · exact hA
  exact ⟨key _ h1.1 h2.1, key _ h1.2 h2.2⟩

/-- **The sides of a split are unions of components of `G − S`**: linkage by edges avoiding `S`
does not leave `A`. -/
theorem IsSplit.mem_of_linked (hG : G.WF) (h : IsSplit G S A B) {T : G.Edge → Prop}
    (hT : ∀ e, T e → (G.ends e).1 ∉ S ∧ (G.ends e).2 ∉ S) {a x : ℕ} (hax : G.Linked T a x)
    (ha : a ∈ A) : x ∈ A := by
  refine linked_of_preserved (P := (· ∈ A)) (fun e he h1 ↦ ?_) (fun e he h2 ↦ ?_) hax ha
  · rcases h.cover _ (hG.snd_mem e) with h3 | h3 | h3
    · exact absurd h3 (hT e he).2
    · exact h3
    · exact absurd ⟨h1, h3⟩ (h.noEdge e).1
  · rcases h.cover _ (hG.fst_mem e) with h3 | h3 | h3
    · exact absurd h3 (hT e he).1
    · exact h3
    · exact absurd ⟨h3, h2⟩ (h.noEdge e).2

/-- The vertex count of a split. -/
theorem IsSplit.length_add (hG : G.verts.Nodup) (h : IsSplit G S A B) :
    S.length + A.length + B.length = G.card := by
  have hnd : (S ++ A ++ B).Nodup := by
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h.nodupS, h.nodupA, ?_⟩, h.nodupB, ?_⟩
    · intro s hs a ha hsa
      exact h.disjAS a ha (hsa ▸ hs)
    · intro x hx b hb hxb
      subst hxb
      rcases List.mem_append.1 hx with hx | hx
      · exact h.disjBS x hb hx
      · exact h.disjAB x hx hb
  have hp : (S ++ A ++ B).Perm G.verts := by
    refine (List.perm_ext_iff_of_nodup hnd hG).2 fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · simp only [List.mem_append] at hv
      rcases hv with (hv | hv) | hv
      · exact h.subS hv
      · exact h.subA hv
      · exact h.subB hv
    · simp only [List.mem_append]
      rcases h.cover v hv with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
  have := hp.length_eq
  simp only [List.length_append] at this
  unfold card
  omega

/-- The first side of a split has `card G − |B|` vertices. -/
theorem card_induce_split (hG : G.verts.Nodup) (h : IsSplit G S A B) :
    (G.induce (A ++ S)).card = G.card - B.length := by
  rw [card_induce hG h.nodup_append h.append_subset, List.length_append]
  have := h.length_add hG
  omega

/-! ### Linkage on one side -/

/-- **Closure of a class**: if no `S`-edge outside `T` touches the `T`-class of `v`, then every
vertex `S`-linked to `v` is `T`-linked to `v`. -/
theorem linked_class_closed {S T : G.Edge → Prop} {v u : ℕ} (huv : G.Linked S v u)
    (h : ∀ e, S e → ¬ T e → ¬ G.Linked T v (G.ends e).1 ∧ ¬ G.Linked T v (G.ends e).2) :
    G.Linked T v u := by
  refine linked_of_preserved (P := G.Linked T v) (fun e he h1 ↦ ?_) (fun e he h2 ↦ ?_) huv
    (Linked.refl _ _)
  · by_cases hT : T e
    · exact h1.trans (linked_ends hT)
    · exact absurd h1 (h e he hT).1
  · by_cases hT : T e
    · exact h2.trans (linked_ends' hT)
    · exact absurd h2 (h e he hT).2

/-- **One side of a split.** Let `F` connect `G`, and let `F'` live inside `A ∪ S` and agree with
`F` on the edges at `A`. If some vertex lies outside `A ∪ S`, every vertex of `A` is linked to `S`
by the support of `F'`. -/
theorem exists_linked_side {F F' : G.Edge → ℕ} (hF : G.ConnectedBy fun e ↦ 0 < F e)
    (hAV : A ⊆ G.verts) {b : ℕ} (hb : b ∈ G.verts) (hbA : b ∉ A)
    (hin : G.InsideOn F' (A ++ S))
    (heq : ∀ e : G.Edge, (G.ends e).1 ∈ A ∨ (G.ends e).2 ∈ A → F' e = F e) :
    ∀ v ∈ A, ∃ s ∈ S, G.Linked (fun e ↦ 0 < F' e) v s := by
  intro v hv
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hPA : ∀ x, G.Linked (fun e ↦ 0 < F' e) v x → x ∈ A := by
    intro x hx
    rcases List.mem_append.1 (linked_mem_of_inside hin hx (List.mem_append_left _ hv)) with h | h
    · exact h
    · exact absurd hx (hno x h)
  have hcl : G.Linked (fun e ↦ 0 < F' e) v b := by
    refine linked_class_closed (hF v (hAV hv) b hb) fun e he hne ↦ ?_
    have hnA : ¬ ((G.ends e).1 ∈ A ∨ (G.ends e).2 ∈ A) := by
      intro hA
      rw [heq e hA] at hne
      exact hne he
    simp only [not_or] at hnA
    exact ⟨fun h1 ↦ hnA.1 (hPA _ h1), fun h2 ↦ hnA.2 (hPA _ h2)⟩
  exact hbA (hPA b hcl)

/-- **The tour bound on one side of a split.** Let `F` be a tour of `G`, and let `F'` live inside
`A ∪ S` and agree with `F` on the edges at `A`. If some vertex lies outside `A ∪ S`, then
`tsp G[A ∪ S] ≤ |F'| + 2(|S| − 1)`: a join inside `S` fixes the parities in `S` and connects
`S`. -/
theorem tsp_side_le (hG : G.WF) {F F' : G.Edge → ℕ} (hF : G.IsTour F)
    (hA : A.Nodup) (hAV : A ⊆ G.verts) (hS : S.Nodup) (hSV : S ⊆ G.verts) (hcS : G.ConnSet S)
    (hAS : ∀ v ∈ A, v ∉ S) {b : ℕ} (hb : b ∈ G.verts) (hbA : b ∉ A)
    (hin : G.InsideOn F' (A ++ S))
    (heq : ∀ e : G.Edge, (G.ends e).1 ∈ A ∨ (G.ends e).2 ∈ A → F' e = F e) :
    (G.induce (A ++ S)).tsp ≤ G.size F' + 2 * (S.length - 1) := by
  classical
  have hUnd : (A ++ S).Nodup :=
    List.nodup_append.2 ⟨hA, hS, fun a ha _ hs has ↦ hAS a ha (has ▸ hs)⟩
  have hUV : A ++ S ⊆ G.verts := List.append_subset.2 ⟨hAV, hSV⟩
  -- degrees at `A` are those of the tour
  have hdegA : ∀ v ∈ A, G.degOf F' v = G.degOf F v := by
    intro v hv
    unfold degOf
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs with hinc
    · exact heq e (by rcases hinc with h | h <;> [left; right] <;> rw [h] <;> exact hv)
    · rfl
  have hlink := exists_linked_side hF.2 hAV hb hbA hin heq
  -- the odd vertices of `F'` lie in `S`, an even number of them
  set X := S.filter fun v ↦ G.degOf F' v % 2 = 1 with hX
  have hXev : Even X.length := by
    have h := even_length_filter_odd_of_insideOn hG hin hUnd hUV
    have hAf : (A.filter fun v ↦ G.degOf F' v % 2 = 1) = [] := by
      refine List.filter_eq_nil_iff.2 fun v hv ↦ ?_
      rw [hdegA v hv]
      obtain ⟨k, hk⟩ := hF.1 v (hAV hv)
      simp only [decide_eq_true_eq]
      omega
    rwa [List.filter_append, hAf, List.nil_append] at h
  obtain ⟨t, ht, htsize⟩ := exists_isConnOdd_le hG hS hSV hcS (hS.filter _)
    (fun x hx ↦ (List.mem_filter.1 hx).1) hXev
  set F'' := F' + t with hF''
  have hin'' : G.InsideOn F'' (A ++ S) := by
    intro e he
    simp only [hF'', Pi.add_apply] at he
    by_cases h1 : 0 < F' e
    · exact hin e h1
    · have h2 : 0 < t e := by omega
      exact ⟨List.mem_append_right _ (ht.1 e h2).1, List.mem_append_right _ (ht.1 e h2).2⟩
  have heven : ∀ v ∈ A ++ S, Even (G.degOf F'' v) := by
    intro v hv
    rw [hF'', degOf_add, Nat.even_iff]
    rcases List.mem_append.1 hv with hv | hv
    · rw [degOf_eq_zero_of_insideOn ht.1 (hAS v hv), hdegA v hv]
      obtain ⟨k, hk⟩ := hF.1 v (hAV hv)
      omega
    · have h1 := ht.2.2 v hv
      have h2 : v ∈ X ↔ G.degOf F' v % 2 = 1 := by
        simp [hX, List.mem_filter, hv]
      rw [h2] at h1
      omega
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ hcS.1
  have hconn : ∀ u ∈ A ++ S, G.Linked (fun e ↦ 0 < F'' e) u s₀ := by
    have hmono₁ : ∀ e, 0 < F' e → 0 < F'' e := fun e he ↦ by simp [hF'']; omega
    have hmono₂ : ∀ e, 0 < t e → 0 < F'' e := fun e he ↦ by simp [hF'']; omega
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · obtain ⟨s, hs, hus⟩ := hlink u hu
      exact (hus.mono hmono₁).trans ((ht.2.1 s hs s₀ hs₀).mono hmono₂)
    · exact (ht.2.1 u hu s₀ hs₀).mono hmono₂
  have htour : (G.induce (A ++ S)).IsTour (restr (A ++ S) F'') := by
    refine ⟨fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
    · rw [degOf_restr hin'']
      exact heven v (mem_induce_verts.1 hv).2
    · rw [linked_restr_iff hin'']
      exact (hconn u (mem_induce_verts.1 hu).2).trans (hconn v (mem_induce_verts.1 hv).2).symm
  have hle := tsp_le htour
  rw [size_restr hin'', hF'', size_add] at hle
  omega

/-! ### The tour bound of a split -/

/-- **Splitting costs at most `4(|S| − 1)`** (Lemma 3.9(b)): for a split of a connected
well-formed graph, `tsp G[A ∪ S] + tsp G[B ∪ S] ≤ tsp G + 4(|S| − 1)`. -/
theorem tsp_split_le (hG : G.WF) (hc : G.IsConnected) (h : IsSplit G S A B) :
    (G.induce (A ++ S)).tsp + (G.induce (B ++ S)).tsp ≤ G.tsp + 4 * (S.length - 1) := by
  classical
  obtain ⟨F, hF, hsize⟩ := exists_isTour_size_eq (exists_isTour hc)
  set F₁ : G.Edge → ℕ := fun e ↦ if Inside G (A ++ S) e then F e else 0 with hF₁
  set F₂ : G.Edge → ℕ := fun e ↦ if Inside G (B ++ S) e ∧ ¬ Inside G S e then F e else 0
    with hF₂
  have hsum : G.size F = G.size F₁ + G.size F₂ := by
    unfold size
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [hF₁, hF₂]
    by_cases h1 : Inside G (A ++ S) e
    · have : ¬ (Inside G (B ++ S) e ∧ ¬ Inside G S e) :=
        fun h2 ↦ h2.2 (h.inside_of_inside_both h1 h2.1)
      simp [h1, this]
    · have h2 : Inside G (B ++ S) e := (h.inside_or hG e).resolve_left h1
      have h3 : ¬ Inside G S e := fun h3 ↦
        h1 ⟨List.mem_append_right _ h3.1, List.mem_append_right _ h3.2⟩
      simp [h1, h2, h3]
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h.neB
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ h.neA
  have h1 : (G.induce (A ++ S)).tsp ≤ G.size F₁ + 2 * (S.length - 1) := by
    refine tsp_side_le hG hF h.nodupA h.subA h.nodupS h.subS h.connS h.disjAS (h.subB hb)
      (fun hbA ↦ h.disjAB b hbA hb) (fun e he ↦ ?_) fun e he ↦ ?_
    · by_contra hne
      have : ¬ Inside G (A ++ S) e := hne
      simp [hF₁, this] at he
    · simp [hF₁, h.inside_of_mem hG he]
  have h2 : (G.induce (B ++ S)).tsp ≤ G.size F₂ + 2 * (S.length - 1) := by
    refine tsp_side_le hG hF h.nodupB h.subB h.nodupS h.subS h.connS h.disjBS (h.subA ha)
      (h.disjAB a ha) (fun e he ↦ ?_) fun e he ↦ ?_
    · by_contra hne
      have : ¬ Inside G (B ++ S) e := hne
      simp [hF₂, this] at he
    · have hS : ¬ Inside G S e := by
        rintro ⟨h1, h2⟩
        rcases he with he | he
        · exact h.disjBS _ he h1
        · exact h.disjBS _ he h2
      simp [hF₂, h.symm.inside_of_mem hG he, hS]
  omega

/-- **Both sides of a split are simple and connected** (Lemma 3.9(a); the sides are induced). -/
theorem isSimpleConn_induce_split (hG : G.IsSimple) (hc : G.IsConnected)
    (h : IsSplit G S A B) : (G.induce (A ++ S)).IsSimpleConn := by
  classical
  have hW : G.WF := hG.1
  refine ⟨hG.induce _, ?_, ?_⟩
  · -- every vertex of `A` is linked to `S` inside `A ∪ S`, and `S` is connected
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ h.neB
    have hlink := exists_linked_side (F := fun _ ↦ 1)
      (F' := fun e ↦ if Inside G (A ++ S) e then 1 else 0) (S := S)
      (hc.mono fun _ _ ↦ Nat.one_pos) h.subA (h.subB hb) (fun hbA ↦ h.disjAB b hbA hb)
      (fun e he ↦ by
        by_contra hne
        have : ¬ Inside G (A ++ S) e := hne
        simp [this] at he)
      (fun e he ↦ by simp [h.inside_of_mem hW he])
    have hmono : ∀ e : G.Edge, 0 < (if Inside G (A ++ S) e then 1 else 0) →
        Inside G (A ++ S) e := fun e he ↦ by
      by_contra hne
      simp [hne] at he
    have hS := (connSet_iff h.subS).1 h.connS
    have hSmono : ∀ e : G.Edge, Inside G S e → Inside G (A ++ S) e :=
      fun e he ↦ ⟨List.mem_append_right _ he.1, List.mem_append_right _ he.2⟩
    obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ h.connS.1
    have hto : ∀ u ∈ A ++ S, G.Linked (Inside G (A ++ S)) u s₀ := by
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨s, hs, hus⟩ := hlink u hu
        exact (hus.mono hmono).trans ((hS.2 s hs s₀ hs₀).mono hSmono)
      · exact (hS.2 u hu s₀ hs₀).mono hSmono
    have hconn : G.ConnSet (A ++ S) := (connSet_iff h.append_subset).2
      ⟨by simp [h.neA], fun u hu v hv ↦ (hto u hu).trans (hto v hv).symm⟩
    exact hconn.2
  · rw [card_induce hW.nodup h.nodup_append h.append_subset, List.length_append]
    have h1 := List.length_pos_of_ne_nil h.neA
    have h2 := List.length_pos_of_ne_nil h.connS.1
    omega

/-! ### The union of the two sides -/

/-- Cutting a solution of `G.induce U` to the edge count of `G.induce U` does not change it. -/
theorem mult_take_insideIdx (U l : List ℕ) :
    (G.induce U).mult (l.take (G.insideIdx U).length) = (G.induce U).mult l := by
  funext j
  have hj : j.val < (G.insideIdx U).length := by simpa using j.isLt
  simp [mult, List.getD_eq_getElem?_getD, hj]

/-- **The union of two solutions** of `G.induce U₁` and `G.induce U₂`, lifted to `G`: each list is
cut to the edge count of its side, lifted through `liftSol`, and the two are added. -/
def unionLift (G : MGraph) (U₁ U₂ l₁ l₂ : List ℕ) : List ℕ :=
  addL G (G.liftSol U₁ (l₁.take (G.insideIdx U₁).length))
    (G.liftSol U₂ (l₂.take (G.insideIdx U₂).length))

@[simp] theorem length_unionLift (U₁ U₂ l₁ l₂ : List ℕ) :
    (unionLift G U₁ U₂ l₁ l₂).length = G.edges.length :=
  length_addL _ _ _

/-- The multiset of the union: the sum of the pushforwards of the two sides. -/
theorem mult_unionLift (U₁ U₂ l₁ l₂ : List ℕ) :
    G.mult (unionLift G U₁ U₂ l₁ l₂) = pushE (indE U₁) ((G.induce U₁).mult l₁) +
      pushE (indE U₂) ((G.induce U₂).mult l₂) := by
  rw [unionLift, mult_addL, mult_liftSol (List.length_take_le _ _),
    mult_liftSol (List.length_take_le _ _), mult_take_insideIdx, mult_take_insideIdx]

/-- The odd count of a pushforward from `G.induce U`. -/
theorem oddCount_pushE_indE {U : List ℕ} (m : (G.induce U).Edge → ℕ) :
    G.oddCount (pushE (indE U) m) = (G.induce U).oddCount m := by
  unfold oddCount oddSet
  rw [induce_verts, List.filter_filter]
  congr 1
  refine List.filter_congr fun v _ ↦ ?_
  rw [degOf_pushE_indE]
  by_cases hv : v ∈ U
  · simp [hv]
  · have := degOf_eq_zero_of_insideOn (insideOn_pushE (U := U) m) hv
    rw [degOf_pushE_indE] at this
    simp [hv, this]

/-- A filter by a predicate implied by `p ∨ q` is at most the two filters together. -/
theorem length_filter_le_add (l : List ℕ) {p q r : ℕ → Bool}
    (h : ∀ v, r v = true → p v = true ∨ q v = true) :
    (l.filter r).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases hr : r a = true
    · rcases h a hr with hp | hq
      · by_cases hq : q a = true
        · simp [hr, hp, hq]; omega
        · simp [hr, hp, hq]; omega
      · by_cases hp : p a = true
        · simp [hr, hp, hq]; omega
        · simp [hr, hp, hq]; omega
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      exact ih.trans (Nat.add_le_add (by split <;> simp) (by split <;> simp))

/-- **The union of two partial solutions of the sides of a split** (Lemma 3.9(c)) is a partial
solution of `G`; its odd count is at most the sum of the odd counts, and its size is the sum of
the sizes. -/
theorem union_split (h : IsSplit G S A B) {l₁ l₂ : List ℕ}
    (h₁ : (G.induce (A ++ S)).IsPartial ((G.induce (A ++ S)).mult l₁))
    (h₂ : (G.induce (B ++ S)).IsPartial ((G.induce (B ++ S)).mult l₂)) :
    G.IsPartial (G.mult (unionLift G (A ++ S) (B ++ S) l₁ l₂)) ∧
      G.oddCount (G.mult (unionLift G (A ++ S) (B ++ S) l₁ l₂)) ≤
        (G.induce (A ++ S)).oddCount ((G.induce (A ++ S)).mult l₁) +
          (G.induce (B ++ S)).oddCount ((G.induce (B ++ S)).mult l₂) ∧
      G.size (G.mult (unionLift G (A ++ S) (B ++ S) l₁ l₂)) =
        (G.induce (A ++ S)).size ((G.induce (A ++ S)).mult l₁) +
          (G.induce (B ++ S)).size ((G.induce (B ++ S)).mult l₂) := by
  rw [mult_unionLift]
  set M₁ := (G.induce (A ++ S)).mult l₁
  set M₂ := (G.induce (B ++ S)).mult l₂
  set m₁ := pushE (indE (A ++ S)) M₁ with hm₁
  set m₂ := pushE (indE (B ++ S)) M₂ with hm₂
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil _ h.connS.1
    have hto : ∀ u ∈ G.verts, G.Linked (fun e ↦ 0 < (m₁ + m₂) e) u s₀ := by
      intro u hu
      have hmono₁ : ∀ e, 0 < m₁ e → 0 < (m₁ + m₂) e := fun e he ↦ by simp; omega
      have hmono₂ : ∀ e, 0 < m₂ e → 0 < (m₁ + m₂) e := fun e he ↦ by simp; omega
      rcases h.cover u hu with hu' | hu' | hu'
      · refine Linked.mono hmono₁ ((linked_pushE_iff M₁).2 (h₁ u ?_ s₀ ?_))
        · exact mem_induce_verts.2 ⟨hu, List.mem_append_right _ hu'⟩
        · exact mem_induce_verts.2 ⟨h.subS hs₀, List.mem_append_right _ hs₀⟩
      · refine Linked.mono hmono₁ ((linked_pushE_iff M₁).2 (h₁ u ?_ s₀ ?_))
        · exact mem_induce_verts.2 ⟨hu, List.mem_append_left _ hu'⟩
        · exact mem_induce_verts.2 ⟨h.subS hs₀, List.mem_append_right _ hs₀⟩
      · refine Linked.mono hmono₂ ((linked_pushE_iff M₂).2 (h₂ u ?_ s₀ ?_))
        · exact mem_induce_verts.2 ⟨hu, List.mem_append_left _ hu'⟩
        · exact mem_induce_verts.2 ⟨h.subS hs₀, List.mem_append_right _ hs₀⟩
    exact fun u hu v hv ↦ (hto u hu).trans (hto v hv).symm
  · rw [← oddCount_pushE_indE, ← oddCount_pushE_indE]
    unfold oddCount oddSet
    refine length_filter_le_add _ fun v hv ↦ ?_
    simp only [decide_eq_true_eq] at hv ⊢
    rw [degOf_add] at hv
    change G.degOf m₁ v % 2 = 1 ∨ G.degOf m₂ v % 2 = 1
    omega
  · rw [size_add, size_pushE, size_pushE]

end GraphicTSP.Reduce
