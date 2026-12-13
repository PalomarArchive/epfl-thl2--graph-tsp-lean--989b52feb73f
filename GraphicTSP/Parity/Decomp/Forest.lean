module

public import GraphicTSP.Parity.Decomp.Rounds

/-!
# The forest `J`, ordinary vertices and `Y` (Lemma 9.9)

The first part of the validity proof of the decomposition (Lemma 9.4): the forest of far vertices
of §9.1 and Lemma 9.9, about the final round `R` of `rounds q G` (`FinalSpec`).

* Helpers: first minimizers (`argminBy_mem`, `argminBy_le`), minima (`le_foldl_min_iff`), the
  distance `gdist` of `G` (symmetry, triangle, distance zero, adjacent vertices) and from a set
  (`exists_gdist_le_gdistS`), and a bound on the number of components by representatives
  (`numComponents_le_reps`).
* The projections `z` (`zOf`) and `y` (`yOf`): nearest vertices of `S` and of `T`.
* **The forest `J`** (Lemma 9.9(a)). The depth `jdepth` is the distance from `jRoots = V(T) ∩ V(S)`
  along the edges of `T` with an end outside `V(S)`; every vertex of `T` outside `S` (`outS`) has a
  depth in `[1, n)` (`jdepth_outS`), its parent `jpar` is a neighbor one level up (`jpar_spec`), and
  `jroot` is a root (`jroot_mem`). The parent edges are distinct edges of `T` outside `S`, so
  `|V(T) \ V(S)| ≤ |E(T) \ E(S)| ≤ 2δn` (`length_outS_le`). Marked roots have at least `r` vertices
  each in their trees, so `r · #marked ≤ |V(T) \ V(S)|` (`markedRoots_mul_le`).
* **Ordinary vertices and `Y`** (Lemma 9.9(b)–(d)). A non-ordinary vertex `v` has `y(v) ∉ V(S)` in a
  tree of `J` with a marked root (`jroot_yOf_marked`); `Y` is a nodup set of such vertices, pairwise
  more than `r` apart in `T`, covering every `y(v)` within `r` (`Yset_spec`), and its tree balls of
  radius `⌊r/2⌋` lie outside `S` and are disjoint, so `|Y| (⌊r/2⌋ + 1) ≤ |V(T) \ V(S)|`
  (`Yset_packing`). An ordinary vertex with a non-ordinary neighbor projects within `5r` of `Y`
  (`near_Y_of_nonordinary_nbr`).
-/

@[expose] public section

namespace GraphicTSP.Decomp

open ListGraph

/-! ### First minimizers and minima -/

theorem argminBy_foldl (f : ℕ → ℕ) : ∀ (l : List ℕ) (b : ℕ),
    (l.foldl (fun b x ↦ if f x < f b then x else b) b = b ∨
      l.foldl (fun b x ↦ if f x < f b then x else b) b ∈ l) ∧
    f (l.foldl (fun b x ↦ if f x < f b then x else b) b) ≤ f b ∧
    ∀ x ∈ l, f (l.foldl (fun b x ↦ if f x < f b then x else b) b) ≤ f x
  | [], b => by simp
  | a :: l, b => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := argminBy_foldl f l (if f a < f b then a else b)
    refine ⟨?_, ?_, ?_⟩
    · rcases h1 with h | h
      · rw [h]
        split_ifs
        · exact Or.inr List.mem_cons_self
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · refine h2.trans ?_
      split_ifs <;> omega
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · refine h2.trans ?_
        split_ifs <;> omega
      · exact h3 x hx

/-- The first minimizer of a nonempty list is in the list. -/
theorem argminBy_mem (f : ℕ → ℕ) {l : List ℕ} (hl : l ≠ []) : argminBy f l ∈ l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    rcases (argminBy_foldl f l a).1 with h | h
    · unfold argminBy
      rw [List.headD_cons, List.foldl_cons]
      have : (if f a < f a then a else a) = a := by simp
      rw [this, h]
      exact List.mem_cons_self
    · unfold argminBy
      rw [List.headD_cons, List.foldl_cons]
      have : (if f a < f a then a else a) = a := by simp
      rw [this]
      exact List.mem_cons_of_mem _ h

/-- The first minimizer minimizes. -/
theorem argminBy_le (f : ℕ → ℕ) {l : List ℕ} {x : ℕ} (hx : x ∈ l) : f (argminBy f l) ≤ f x := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    unfold argminBy
    rw [List.headD_cons, List.foldl_cons]
    have : (if f a < f a then a else a) = a := by simp
    rw [this]
    obtain ⟨-, h2, h3⟩ := argminBy_foldl f l a
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2
    · exact h3 x hx

/-- A lower bound of a minimum by `foldl`. -/
theorem le_foldl_min_iff {m : ℕ} : ∀ (l : List ℕ) (a : ℕ),
    m ≤ l.foldl min a ↔ m ≤ a ∧ ∀ y ∈ l, m ≤ y
  | [], a => by simp
  | b :: l, a => by
    rw [List.foldl_cons, le_foldl_min_iff l (min a b), le_min_iff]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem foldl_min_le_init (l : List ℕ) (a : ℕ) : l.foldl min a ≤ a :=
  ((le_foldl_min_iff l a).1 le_rfl).1

theorem foldl_min_le_of_mem {l : List ℕ} (a : ℕ) {y : ℕ} (hy : y ∈ l) : l.foldl min a ≤ y :=
  ((le_foldl_min_iff l a).1 le_rfl).2 y hy

/-! ### Distances in `G` -/

section Dist

variable {G : MGraph}

theorem gdist_comm (G : MGraph) (x y : ℕ) : gdist G x y = gdist G y x := ldist_comm _ _ _ _

theorem gdist_self {x : ℕ} (hx : x ∈ G.verts) : gdist G x x = 0 := ldist_self hx

theorem gdist_triangle (G : MGraph) (x y z : ℕ) : gdist G x z ≤ gdist G x y + gdist G y z :=
  ldist_triangle G.edges G.verts [x] y z

theorem gdist_le_one (hG : G.WF) {u v : ℕ} (h : G.Adj u v) : gdist G u v ≤ 1 := by
  unfold gdist
  apply ldist_le_one_of_adj
  rw [gr_eq_of_wf hG, toGraph_adj_iff hG]
  exact ⟨_, (h.choose_spec).symm⟩

/-- Distance zero to a vertex of `G` means equality. -/
theorem eq_of_gdist_eq_zero {x y : ℕ} (hy : y ∈ G.verts) (h : gdist G x y = 0) : x = y := by
  have hpos : 0 < G.verts.length := List.length_pos_of_mem hy
  have h0 := (ldist_le_iff (Γ := G.edges) (S := [x]) (y := y) hpos).1 (by unfold gdist at h; omega)
  rw [ball_zero] at h0
  simp only [List.mem_filter, List.contains_eq_mem, List.mem_singleton, decide_eq_true_eq] at h0
  exact h0.2.symm

/-- The distance from a set is at most that from any of its vertices. -/
theorem gdistS_le {S : List ℕ} {x y : ℕ} (hx : x ∈ S) : gdistS G S y ≤ gdist G x y :=
  ldist_le_of_mem hx

theorem gdistS_triangle (G : MGraph) (S : List ℕ) (y z : ℕ) :
    gdistS G S z ≤ gdistS G S y + gdist G y z :=
  ldist_triangle G.edges G.verts S y z

/-- Some vertex of a nonempty set is at most the distance from the set away. -/
theorem exists_gdist_le_gdistS {S : List ℕ} (hS : S ≠ []) (y : ℕ) :
    ∃ x ∈ S, gdist G x y ≤ gdistS G S y := by
  by_cases h : gdistS G S y < G.verts.length
  · obtain ⟨x, hx, -, hxe⟩ := exists_ldist_eq h
    exact ⟨x, hx, hxe.le⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hS
    exact ⟨x, hx, (ldist_le_length _ _ _ _).trans (by unfold gdistS at h ⊢; omega)⟩

/-- The search distance can only drop from a larger set of sources. -/
theorem ldist_anti_src {Γ : EdgeList} {W S S' : List ℕ} {y : ℕ} (h : ∀ x ∈ S, x ∈ S') :
    ldist Γ W S' y ≤ ldist Γ W S y := by
  by_cases hk : ldist Γ W S y < W.length
  · obtain ⟨hy, x, hx, -, p, hp⟩ := (ldist_le_iff_walk hk).1 le_rfl
    exact (ldist_le_of_walk hy (h x hx) p).trans hp
  · exact (ldist_le_length _ _ _ _).trans (by omega)

end Dist

/-! ### Components counted by representatives -/

/-- **Representatives bound the components**: if every vertex is linked to an entry of `X`,
there are at most `|X|` components. -/
theorem numComponents_le_reps {H : MGraph} (S : H.Edge → Prop) (X : List ℕ)
    (h : ∀ v ∈ H.verts, ∃ x ∈ X, H.Linked S v x) : H.numComponents S ≤ X.length := by
  classical
  unfold MGraph.numComponents
  refine le_trans (Finset.card_le_card (t := X.toFinset.image
    fun x ↦ H.verts.toFinset.filter (H.Linked S x)) ?_) (le_trans Finset.card_image_le
      (List.toFinset_card_le X))
  intro A hA
  simp only [Finset.mem_image, List.mem_toFinset] at hA ⊢
  obtain ⟨v, hv, rfl⟩ := hA
  obtain ⟨x, hx, hvx⟩ := h v hv
  refine ⟨x, hx, ?_⟩
  ext y
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ hvx.trans h, fun h ↦ hvx.symm.trans h⟩

/-! ### Counting with disjoint lists -/

/-- Pairwise disjoint duplicate-free lists inside `l` have at most `|l|` entries in total. -/
theorem sum_length_le_of_disjoint {L : List (List ℕ)} {l : List ℕ} (hn : ∀ x ∈ L, x.Nodup)
    (hd : L.Pairwise List.Disjoint) (hs : ∀ x ∈ L, ∀ v ∈ x, v ∈ l) :
    (L.map List.length).sum ≤ l.length := by
  rw [← List.length_flatten]
  refine (List.Nodup.subperm (List.nodup_flatten.2 ⟨hn, hd⟩) fun v hv ↦ ?_).length_le
  obtain ⟨x, hx, hvx⟩ := List.mem_flatten.1 hv
  exact hs x hx v hvx

/-- A sum of terms each at least `c`. -/
theorem mul_le_sum_map {β : Type*} {f : β → ℕ} {c : ℕ} :
    ∀ {l : List β}, (∀ x ∈ l, c ≤ f x) → l.length * c ≤ (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    have ih := mul_le_sum_map (l := l) fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    omega

/-! ### The projections `z` and `y` -/

section Proj

variable {G : MGraph} {R : Round}

theorem zOf_mem (hS : R.S.V ≠ []) (v : ℕ) : zOf G R v ∈ R.S.V := argminBy_mem _ hS

theorem zOf_le {v x : ℕ} (hx : x ∈ R.S.V) : gdist G (zOf G R v) v ≤ gdist G x v :=
  argminBy_le (fun x ↦ gdist G x v) hx

theorem gdist_zOf_le (hS : R.S.V ≠ []) (v : ℕ) : gdist G (zOf G R v) v ≤ gdistS G R.S.V v := by
  obtain ⟨x, hx, hxv⟩ := exists_gdist_le_gdistS hS v
  exact (zOf_le hx).trans hxv

/-- A vertex of `S` projects to itself. -/
theorem zOf_self {x : ℕ} (hx : x ∈ R.S.V) (hxG : x ∈ G.verts) : zOf G R x = x := by
  have h := zOf_le (G := G) (R := R) (v := x) hx
  rw [gdist_self hxG] at h
  exact eq_of_gdist_eq_zero hxG (by omega)

theorem yOf_mem (hT : R.T.V ≠ []) (v : ℕ) : yOf G R v ∈ R.T.V := argminBy_mem _ hT

theorem yOf_le {v x : ℕ} (hx : x ∈ R.T.V) : gdist G (yOf G R v) v ≤ gdist G x v :=
  argminBy_le (fun x ↦ gdist G x v) hx

theorem gdist_yOf_le (hT : R.T.V ≠ []) (v : ℕ) : gdist G (yOf G R v) v ≤ gdistS G R.T.V v := by
  obtain ⟨x, hx, hxv⟩ := exists_gdist_le_gdistS hT v
  exact (yOf_le hx).trans hxv

theorem ordinary_iff {v : ℕ} : ordinary G R v = true ↔ gdistS G R.S.V v ≤ 2 * R.r := by
  simp [ordinary]

theorem ordinary_eq_false_iff {v : ℕ} : ordinary G R v = false ↔ 2 * R.r < gdistS G R.S.V v := by
  simp [ordinary]

/-- A vertex of `S` is ordinary. -/
theorem ordinary_of_mem {x : ℕ} (hx : x ∈ R.S.V) (hxG : x ∈ G.verts) : ordinary G R x = true := by
  rw [ordinary_iff]
  have h1 := gdistS_le (G := G) (y := x) hx
  rw [gdist_self hxG] at h1
  omega

/-- An ordinary vertex is within `2r` of its projection. -/
theorem gdist_zOf_of_ordinary (hS : R.S.V ≠ []) {v : ℕ} (hv : ordinary G R v = true) :
    gdist G (zOf G R v) v ≤ 2 * R.r :=
  (gdist_zOf_le hS v).trans (ordinary_iff.1 hv)

end Proj

/-! ### The forest `J` -/

section J

variable {q : ℚ} {G : MGraph} {R : Round}

theorem mem_jE {e : ℕ × ℕ} : e ∈ jE R ↔ e ∈ R.T.E ∧ (e.1 ∉ R.S.V ∨ e.2 ∉ R.S.V) := by
  simp only [jE, List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff,
    List.contains_eq_mem, decide_eq_false_iff_not]

theorem mem_jRoots {v : ℕ} : v ∈ jRoots R ↔ v ∈ R.T.V ∧ v ∈ R.S.V := by
  simp [jRoots]

theorem mem_outS {v : ℕ} : v ∈ outS R ↔ v ∈ R.T.V ∧ v ∉ R.S.V := by
  simp [outS]

theorem outS_nodup (hT : IsTr G R.T) : (outS R).Nodup := hT.nodup.filter _

theorem jRoots_nodup (hT : IsTr G R.T) : (jRoots R).Nodup := hT.nodup.filter _

theorem jE_ein (hT : IsTr G R.T) : EIn (jE R) G.verts :=
  fun p hp ↦ hT.ein_verts p (mem_jE.1 hp).1

theorem gr_jE (hT : IsTr G R.T) : gr (jE R) G.verts = toGraph (jE R) := gr_eq (jE_ein hT)

theorem toGraph_jE_le : toGraph (jE R) ≤ toGraph R.T.E :=
  toGraph_mono fun _ hp ↦ (mem_jE.1 hp).1

/-- The roots are exactly the vertices of depth zero. -/
theorem jdepth_eq_zero_iff {v : ℕ} (hv : v ∈ G.verts) : jdepth G R v = 0 ↔ v ∈ jRoots R := by
  have hpos : 0 < G.verts.length := List.length_pos_of_mem hv
  constructor
  · intro h
    have h0 := (ldist_le_iff (Γ := jE R) (S := jRoots R) (y := v) hpos).1 (by
      unfold jdepth at h; omega)
    rw [ball_zero] at h0
    simpa using (List.mem_filter.1 h0).2
  · intro h
    have := ldist_le_of_walk (Γ := jE R) hv h SimpleGraph.Walk.nil
    unfold jdepth
    simpa using this

/-- **The parent step** of a multi-source search: from depth `k + 1`, the first neighbor of depth
`k` exists and is a neighbor. -/
theorem par_spec {Γ : EdgeList} {W S : List ℕ} {c k : ℕ} (hc : ldist Γ W S c = k + 1)
    (hlt : k + 1 < W.length) :
    (gr Γ W).Adj c
        (((nbrsIn Γ W c).find? fun u ↦ ldist Γ W S u + 1 == ldist Γ W S c).getD c) ∧
      ldist Γ W S
        (((nbrsIn Γ W c).find? fun u ↦ ldist Γ W S u + 1 == ldist Γ W S c).getD c) = k := by
  obtain ⟨hcW, s, hs, hsW, p, hp⟩ := (ldist_le_iff_walk hlt).1 hc.le
  cases p with
  | nil =>
    have := ldist_le_of_walk (Γ := Γ) hcW hs SimpleGraph.Walk.nil
    simp only [SimpleGraph.Walk.length_nil] at this
    omega
  | cons h p =>
    rename_i w
    have hw : ldist Γ W S w ≤ k := by
      have := ldist_le_of_walk (mem_of_gr_adj_right h) hs p
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
    have key : ∀ u, (gr Γ W).Adj c u → k ≤ ldist Γ W S u := by
      intro u hu
      have h1 := ldist_triangle Γ W S u c
      have h2 := ldist_le_one_of_adj hu
      omega
    have hex : ∃ u ∈ nbrsIn Γ W c, (ldist Γ W S u + 1 == ldist Γ W S c) = true := by
      refine ⟨w, mem_nbrsIn.2 ⟨mem_of_gr_adj_right h, (gr_adj.1 h).2.2⟩, ?_⟩
      have := key w h
      simp only [beq_iff_eq]
      omega
    obtain ⟨u, hu⟩ : ∃ u, (nbrsIn Γ W c).find?
        (fun w ↦ ldist Γ W S w + 1 == ldist Γ W S c) = some u := by
      cases hf : (nbrsIn Γ W c).find? (fun w ↦ ldist Γ W S w + 1 == ldist Γ W S c) with
      | none =>
        rw [List.find?_eq_none] at hf
        obtain ⟨u, hu, hu'⟩ := hex
        exact absurd hu' (hf u hu)
      | some u => exact ⟨u, rfl⟩
    have hmem := List.mem_of_find?_eq_some hu
    have hval := List.find?_some hu
    rw [hu, Option.getD_some]
    rw [mem_nbrsIn] at hmem
    refine ⟨gr_adj.2 ⟨hcW, hmem.1, hmem.2⟩, ?_⟩
    simp only [beq_iff_eq] at hval
    omega

/-- **The parent in `J`** of a vertex at depth `k + 1 < n` is a `J`-neighbor at depth `k`. -/
theorem jpar_spec (hT : IsTr G R.T) {v k : ℕ} (hv : jdepth G R v = k + 1)
    (hlt : k + 1 < G.verts.length) :
    (toGraph (jE R)).Adj v (jpar G R v) ∧ jdepth G R (jpar G R v) = k := by
  have := par_spec (Γ := jE R) (W := G.verts) (S := jRoots R) hv hlt
  rw [gr_jE hT] at this
  exact this

/-- Along a chain of `T` ending in `S`, the first vertex reaches a root inside `J`. -/
theorem reach_jRoots (hT : IsTr G R.T) :
    ∀ (l : List ℕ), l.IsChain (toGraph R.T.E).Adj → (∀ v ∈ l, v ∈ R.T.V) →
      (∃ w ∈ l, w ∈ R.S.V) → ∀ x, l.head? = some x →
        ∃ ρ ∈ jRoots R, (toGraph (jE R)).Reachable x ρ
  | [], _, _, _, x, hx => by simp at hx
  | a :: l, hch, hT', hS, x, hx => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    by_cases ha : a ∈ R.S.V
    · exact ⟨a, mem_jRoots.2 ⟨hT' a List.mem_cons_self, ha⟩, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨w, hw, hwS⟩ := hS
      have hwl : w ∈ l := by
        rcases List.mem_cons.1 hw with rfl | h
        · exact absurd hwS ha
        · exact h
      cases l with
      | nil => simp at hwl
      | cons b l =>
        have hab := List.isChain_cons_cons.1 hch
        obtain ⟨ρ, hρ, hr⟩ := reach_jRoots hT (b :: l) hab.2
          (fun v hv ↦ hT' v (List.mem_cons_of_mem _ hv)) ⟨w, hwl, hwS⟩ b rfl
        refine ⟨ρ, hρ, SimpleGraph.Reachable.trans ?_ hr⟩
        refine SimpleGraph.Adj.reachable ?_
        obtain ⟨hne, hm | hm⟩ := toGraph_adj.1 hab.1
        · exact toGraph_adj.2 ⟨hne, Or.inl (mem_jE.2 ⟨hm, Or.inl ha⟩)⟩
        · exact toGraph_adj.2 ⟨hne, Or.inr (mem_jE.2 ⟨hm, Or.inr ha⟩)⟩

/-- Every vertex of `T` has a depth below `n`. -/
theorem jdepth_lt (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ R.T.V) :
    jdepth G R u < G.verts.length := by
  have hT := hF.tree
  have hz := root_mem hF.inv
  obtain ⟨h1, h2, h3, -, h5, -⟩ := hT.tpath_spec hu (hF.zSub _ hz)
  obtain ⟨ρ, hρ, hr⟩ := reach_jRoots hT _ h3 h5
    ⟨root R, List.mem_of_mem_getLast? h2, hF.inv.zsub _ hz⟩ u h1
  unfold jdepth
  refine ldist_lt_length_iff.2 ⟨hT.sub u hu, ρ, hρ, hT.sub ρ (mem_jRoots.1 hρ).1, ?_⟩
  rw [gr_jE hT]
  exact hr

/-- The vertices of `T` outside `S` have depth at least one. -/
theorem jdepth_pos (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ outS R) : 1 ≤ jdepth G R u := by
  by_contra h
  have h0 : jdepth G R u = 0 := by omega
  rw [jdepth_eq_zero_iff (hF.tree.sub u (mem_outS.1 hu).1)] at h0
  exact (mem_outS.1 hu).2 (mem_jRoots.1 h0).2

/-- **The parent of a vertex outside `S`**: a `J`-neighbor in `T`, one level up. -/
theorem jpar_outS (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ outS R) :
    (toGraph (jE R)).Adj u (jpar G R u) ∧ jdepth G R (jpar G R u) + 1 = jdepth G R u ∧
      jpar G R u ∈ R.T.V := by
  have h1 := jdepth_pos hF hu
  have h2 := jdepth_lt hF (mem_outS.1 hu).1
  obtain ⟨hadj, hd⟩ := jpar_spec (v := u) (k := jdepth G R u - 1) hF.tree (by omega) (by omega)
  refine ⟨hadj, by omega, ?_⟩
  obtain ⟨-, hm | hm⟩ := toGraph_adj.1 (toGraph_jE_le hadj)
  · exact (hF.tree.ein _ hm).2
  · exact (hF.tree.ein _ hm).1

/-- The parent edge is an edge of `G`. -/
theorem jpar_gadj (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ outS R) :
    (toGraph G.edges).Adj u (jpar G R u) :=
  toGraph_le_of hF.tree.gadj (toGraph_jE_le (jpar_outS hF hu).1)

theorem jroot_of_mem_jRoots {v : ℕ} (hv : v ∈ jRoots R) (hvG : v ∈ G.verts) :
    jroot G R v = v := by
  unfold jroot
  rw [(jdepth_eq_zero_iff hvG).2 hv]
  rfl

theorem jroot_jpar (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ outS R) :
    jroot G R u = jroot G R (jpar G R u) := by
  unfold jroot
  rw [← (jpar_outS hF hu).2.1, Function.iterate_succ_apply]

/-- The parent of a vertex outside `S` is a root, or again outside `S`. -/
theorem jpar_cases (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ outS R) :
    jpar G R u ∈ jRoots R ∨ jpar G R u ∈ outS R := by
  have h := (jpar_outS hF hu).2.2
  by_cases hs : jpar G R u ∈ R.S.V
  · exact Or.inl (mem_jRoots.2 ⟨h, hs⟩)
  · exact Or.inr (mem_outS.2 ⟨h, hs⟩)

/-- **Induction along `J`** towards the roots. -/
theorem outS_induction (hF : FinalSpec q G R) {P : ℕ → Prop}
    (h0 : ∀ u ∈ outS R, jpar G R u ∈ jRoots R → P u)
    (h1 : ∀ u ∈ outS R, jpar G R u ∈ outS R → P (jpar G R u) → P u) :
    ∀ u ∈ outS R, P u := by
  intro u hu
  induction hk : jdepth G R u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rcases jpar_cases hF hu with h | h
    · exact h0 u hu h
    · exact h1 u hu h (ih _ (by rw [← hk, ← (jpar_outS hF hu).2.1]; omega) _ h rfl)

/-- **The root of `J`** of a vertex of `T` is a root. -/
theorem jroot_mem (hF : FinalSpec q G R) {u : ℕ} (hu : u ∈ R.T.V) : jroot G R u ∈ jRoots R := by
  by_cases hs : u ∈ R.S.V
  · rw [jroot_of_mem_jRoots (mem_jRoots.2 ⟨hu, hs⟩) (hF.tree.sub u hu)]
    exact mem_jRoots.2 ⟨hu, hs⟩
  · refine outS_induction hF (P := fun u ↦ jroot G R u ∈ jRoots R) ?_ ?_ u (mem_outS.2 ⟨hu, hs⟩)
    · intro w hw h
      rw [jroot_jpar hF hw, jroot_of_mem_jRoots h (hF.tree.sub _ (mem_jRoots.1 h).1)]
      exact h
    · intro w hw _ h
      rw [jroot_jpar hF hw]
      exact h

/-- `|V(T) \ V(S)| ≤ |E(T) \ E(S)|`, by the parent edges. -/
theorem length_outS_le (hF : FinalSpec q G R) :
    (outS R).length ≤ (eset R.T.E \ eset R.S.E).card := by
  rw [← List.toFinset_card_of_nodup (outS_nodup hF.tree)]
  refine Finset.card_le_card_of_injOn (fun u ↦ s(u, jpar G R u)) ?_ ?_
  · intro u hu
    rw [Finset.mem_coe, List.mem_toFinset] at hu
    rw [Finset.mem_coe, Finset.mem_sdiff, mk_mem_eset, mk_mem_eset]
    refine ⟨toGraph_jE_le (jpar_outS hF hu).1, fun h ↦ (mem_outS.1 hu).2 ?_⟩
    exact mem_of_adj hF.inv h.symm
  · intro u hu u' hu' he
    rw [Finset.mem_coe, List.mem_toFinset] at hu hu'
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact h
    · have a := (jpar_outS hF hu).2.1
      have b := (jpar_outS hF hu').2.1
      rw [h2] at a
      rw [← h1] at b
      omega

/-- **Lemma 9.9(a)**: `|V(T) \ V(S)| ≤ 2 δ n`. -/
theorem length_outS_le_delta (hF : FinalSpec q G R) :
    ((outS R).length : ℚ) ≤ 2 * cδ q * G.card := by
  have h : ((outS R).length : ℚ) ≤ (eset R.T.E \ eset R.S.E).card := by
    exact_mod_cast length_outS_le hF
  exact h.trans hF.lost

theorem markedRoots_nodup (hT : IsTr G R.T) : (markedRoots G R).Nodup :=
  (jRoots_nodup hT).filter _

theorem mem_markedRoots {x : ℕ} :
    x ∈ markedRoots G R ↔
      x ∈ jRoots R ∧ R.r ≤ ((outS R).filter fun v ↦ jroot G R v == x).length := by
  simp [markedRoots]

/-- **Marked roots** (Lemma 9.9(a)): their trees are disjoint and have at least `r` vertices outside
`S`, so `r · #marked ≤ |V(T) \ V(S)|`. -/
theorem markedRoots_mul_le (hT : IsTr G R.T) :
    (markedRoots G R).length * R.r ≤ (outS R).length := by
  set L := (markedRoots G R).map fun x ↦ (outS R).filter fun v ↦ jroot G R v == x
  have h1 : (markedRoots G R).length * R.r ≤ (L.map List.length).sum := by
    rw [List.map_map]
    exact mul_le_sum_map fun x hx ↦ (mem_markedRoots.1 hx).2
  refine h1.trans (sum_length_le_of_disjoint ?_ ?_ ?_)
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (outS_nodup hT).filter _
  · refine List.pairwise_map.2 ((markedRoots_nodup hT).imp fun {a b} hab ↦ ?_)
    intro v hva hvb
    simp only [List.mem_filter, beq_iff_eq] at hva hvb
    exact hab (hva.2.symm.trans hvb.2)
  · intro x hx v hv
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (List.mem_filter.1 hv).1

theorem mem_jMarkedE {e : ℕ × ℕ} :
    e ∈ jMarkedE G R ↔
      ∃ u ∈ outS R, jroot G R u ∈ markedRoots G R ∧ e = (jpar G R u, u) := by
  simp only [jMarkedE, List.mem_map, List.mem_filter, List.contains_eq_mem, decide_eq_true_eq]
  constructor
  · rintro ⟨u, ⟨hu, hm⟩, rfl⟩
    exact ⟨u, hu, hm, rfl⟩
  · rintro ⟨u, hu, hm, rfl⟩
    exact ⟨u, ⟨hu, hm⟩, rfl⟩

theorem length_jMarkedE_le : (jMarkedE G R).length ≤ (outS R).length := by
  unfold jMarkedE
  rw [List.length_map]
  exact List.filter_sublist.length_le

/-- **The chain to the root**: the iterated parents of a vertex outside `S` stay outside `S`
until the root, with the same root. -/
theorem iterate_jpar (hF : FinalSpec q G R) {y : ℕ} (hy : y ∈ outS R) :
    ∀ i, i < jdepth G R y → (jpar G R)^[i] y ∈ outS R ∧
      jdepth G R ((jpar G R)^[i] y) + i = jdepth G R y ∧
      jroot G R ((jpar G R)^[i] y) = jroot G R y
  | 0, _ => ⟨hy, by simp, rfl⟩
  | i + 1, hi => by
    obtain ⟨h1, h2, h3⟩ := iterate_jpar hF hy i (by omega)
    obtain ⟨-, hd, hT⟩ := jpar_outS hF h1
    rw [Function.iterate_succ_apply']
    have hpos : jdepth G R (jpar G R ((jpar G R)^[i] y)) ≠ 0 := by omega
    refine ⟨mem_outS.2 ⟨hT, fun hs ↦ hpos ?_⟩, by omega, ?_⟩
    · exact (jdepth_eq_zero_iff (hF.tree.sub _ hT)).2 (mem_jRoots.2 ⟨hT, hs⟩)
    · rw [← jroot_jpar hF h1, h3]

/-- A vertex outside `S` whose tree in `J` has depth more than `r` there has a marked root. -/
theorem jroot_marked_of_deep (hF : FinalSpec q G R) {y : ℕ} (hy : y ∈ outS R)
    (hd : R.r < jdepth G R y) : jroot G R y ∈ markedRoots G R := by
  refine mem_markedRoots.2 ⟨jroot_mem hF (mem_outS.1 hy).1, ?_⟩
  have hsub : (Finset.range (jdepth G R y)).image (fun i ↦ (jpar G R)^[i] y) ⊆
      ((outS R).filter fun v ↦ jroot G R v == jroot G R y).toFinset := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_range] at hi
    obtain ⟨h1, -, h3⟩ := iterate_jpar hF hy i hi
    rw [List.mem_toFinset, List.mem_filter, beq_iff_eq]
    exact ⟨h1, h3⟩
  have hinj : Set.InjOn (fun i ↦ (jpar G R)^[i] y) (Finset.range (jdepth G R y) : Set ℕ) := by
    intro i hi j hj he
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have a := (iterate_jpar hF hy i hi).2.1
    have b := (iterate_jpar hF hy j hj).2.1
    simp only at he
    rw [he] at a
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  have := List.toFinset_card_le ((outS R).filter fun v ↦ jroot G R v == jroot G R y)
  omega

/-- The depth in `J` is at least the distance to `S` in `G`. -/
theorem gdistS_le_jdepth (hF : FinalSpec q G R) (y : ℕ) : gdistS G R.S.V y ≤ jdepth G R y := by
  unfold gdistS jdepth
  refine le_trans ?_ (ldist_anti_src (S := jRoots R) (S' := R.S.V) fun x hx ↦
    (mem_jRoots.1 hx).2)
  exact ldist_anti (gr_mono (toGraph_jE_le.trans (toGraph_le_of hF.tree.gadj)))

end J

/-! ### Ordinary vertices and `Y` -/

section Y

variable {q : ℚ} {G : MGraph} {R : Round}

theorem Yset_eq : Yset G R =
    ((G.verts.filter fun v ↦ !ordinary G R v).map (yOf G R)).foldl (gstep G R.T.E R.r) [] :=
  rfl

/-- **The set `Y`**: vertices `y(v)` of non-ordinary `v`, without repetition, pairwise more than
`r` apart in `T`, and covering every such `y(v)` within tree distance `r`. -/
theorem Yset_spec (hT : IsTr G R.T) :
    (∀ y ∈ Yset G R, ∃ v ∈ G.verts, ordinary G R v = false ∧ y = yOf G R v) ∧
      (Yset G R).Nodup ∧
      (∀ a ∈ Yset G R, ∀ b ∈ Yset G R, a ≠ b → R.r < tdist G R.T.E a b) ∧
      ∀ v ∈ G.verts, ordinary G R v = false →
        ∃ w ∈ Yset G R, tdist G R.T.E w (yOf G R v) ≤ R.r := by
  rw [Yset_eq]
  have hL : ∀ y ∈ (G.verts.filter fun v ↦ !ordinary G R v).map (yOf G R), y ∈ G.verts := by
    intro y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
    exact hT.sub _ (yOf_mem hT.ne v)
  obtain ⟨h1, -, h3, h4, h5⟩ := greedy_foldl _ [] hL List.nodup_nil (by simp)
  refine ⟨fun y hy ↦ ?_, h3, h4, fun v hv hvo ↦ h5 _ (List.mem_map.2 ⟨v,
    List.mem_filter.2 ⟨hv, by simp [hvo]⟩, rfl⟩)⟩
  rcases h1 y hy with h | h
  · simp at h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h
    rw [List.mem_filter] at hv
    exact ⟨v, hv.1, by simpa using hv.2, rfl⟩

/-- Every vertex is within `r` of its `y`. -/
theorem gdist_yOf (hF : FinalSpec q G R) {v : ℕ} (hv : v ∈ G.verts) :
    gdist G (yOf G R v) v ≤ R.r :=
  (gdist_yOf_le hF.tree.ne v).trans (hF.near v hv)

/-- **Lemma 9.9(b)**: the `y` of a non-ordinary vertex is more than `r` from `S`. -/
theorem gdistS_yOf (hF : FinalSpec q G R) {v : ℕ} (hv : v ∈ G.verts)
    (hvo : ordinary G R v = false) : R.r < gdistS G R.S.V (yOf G R v) := by
  have h1 := ordinary_eq_false_iff.1 hvo
  have h2 := gdistS_triangle G R.S.V (yOf G R v) v
  have h3 := gdist_yOf hF hv
  omega

theorem outS_of_far (hF : FinalSpec q G R) {y : ℕ} (hy : y ∈ R.T.V)
    (hfar : R.r < gdistS G R.S.V y) : y ∈ outS R := by
  refine mem_outS.2 ⟨hy, fun hs ↦ ?_⟩
  have := gdistS_le (G := G) (y := y) hs
  rw [gdist_self (hF.tree.sub y hy)] at this
  omega

/-- **Lemma 9.9(b)**: a vertex of `T` more than `r` from `S` lies in a tree of `J` with a marked
root, and its parent edge is in `D`. -/
theorem marked_of_far (hF : FinalSpec q G R) {y : ℕ} (hy : y ∈ R.T.V)
    (hfar : R.r < gdistS G R.S.V y) :
    y ∈ outS R ∧ jroot G R y ∈ markedRoots G R ∧ (jpar G R y, y) ∈ jMarkedE G R := by
  have ho := outS_of_far hF hy hfar
  have hm := jroot_marked_of_deep hF ho (hfar.trans_le (gdistS_le_jdepth hF y))
  exact ⟨ho, hm, mem_jMarkedE.2 ⟨y, ho, hm, rfl⟩⟩

theorem Yset_far (hF : FinalSpec q G R) {y : ℕ} (hy : y ∈ Yset G R) :
    y ∈ R.T.V ∧ R.r < gdistS G R.S.V y := by
  obtain ⟨v, hv, hvo, rfl⟩ := (Yset_spec hF.tree).1 y hy
  exact ⟨yOf_mem hF.tree.ne v, gdistS_yOf hF hv hvo⟩

/-- **The packing of `Y`** (Lemma 9.9(c)): the tree balls of radius `⌊r/2⌋` around the vertices of
`Y` lie outside `S`, are disjoint, and have `⌊r/2⌋ + 1` vertices each. -/
theorem Yset_packing (hF : FinalSpec q G R) :
    (Yset G R).length * (R.r / 2 + 1) ≤ (outS R).length := by
  have hT := hF.tree
  obtain ⟨-, hn, hfar, -⟩ := Yset_spec hT
  have hz0T : root R ∈ R.T.V := hF.zSub _ (root_mem hF.inv)
  have hz0S : root R ∈ R.S.V := root_memV hF.inv
  have hball : ∀ y ∈ Yset G R, ∃ B : Finset ℕ, B.card = R.r / 2 + 1 ∧
      B ⊆ (outS R).toFinset ∧ ∀ w ∈ B, tdist G R.T.E y w ≤ R.r / 2 := by
    intro y hy
    obtain ⟨hyT, hyfar⟩ := Yset_far hF hy
    obtain ⟨h0, -, hch, hlen, hsub, hnd⟩ := hT.tpath_spec hyT hz0T
    have hd : R.r < tdist G R.T.E y (root R) := by
      have h1 := gdistS_le (G := G) (y := y) hz0S
      have h2 := hT.gdist_le_tdist y (root R)
      rw [gdist_comm] at h1
      omega
    have hwT : ∀ w ∈ (tpath G R.T.E y (root R)).take (R.r / 2 + 1),
        tdist G R.T.E y w ≤ R.r / 2 := by
      intro w hw
      obtain ⟨t, ht⟩ := List.mem_iff_getElem?.1 hw
      have htl := (List.getElem?_eq_some_iff.1 ht).1
      rw [List.length_take] at htl
      rw [List.getElem?_take_of_lt (by omega)] at ht
      have := tdist_chain_le hT hch (getElem?_zero_of_head? h0) (hT.sub y hyT) t w ht
      omega
    refine ⟨((tpath G R.T.E y (root R)).take (R.r / 2 + 1)).toFinset, ?_, ?_,
      fun w hw ↦ hwT w (List.mem_toFinset.1 hw)⟩
    · rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take]
      omega
    · intro w hw
      rw [List.mem_toFinset] at hw ⊢
      refine mem_outS.2 ⟨hsub w (List.mem_of_mem_take hw), fun hs ↦ ?_⟩
      have h1 := gdistS_le (G := G) (y := y) hs
      have h2 := hT.gdist_le_tdist y w
      have h3 := hwT w hw
      rw [gdist_comm] at h1
      omega
  choose! B hB using hball
  have hdisj : (↑(Yset G R).toFinset : Set ℕ).PairwiseDisjoint B := by
    intro z1 hz1 z2 hz2 hne
    simp only [Finset.mem_coe, List.mem_toFinset] at hz1 hz2
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    have h1 := (hB z1 hz1).2.2 w hw1
    have h2 := (hB z2 hz2).2.2 w hw2
    have h3 := ldist_triangle R.T.E G.verts [z1] w z2
    have h4 := hfar z1 hz1 z2 hz2 hne
    rw [tdist_comm] at h2
    unfold tdist at h1 h2 h4
    omega
  have hcard := Finset.card_biUnion hdisj
  rw [Finset.sum_congr rfl fun z hz ↦ (hB z (List.mem_toFinset.1 hz)).1, Finset.sum_const,
    smul_eq_mul, List.toFinset_card_of_nodup hn] at hcard
  have hsub : (Yset G R).toFinset.biUnion B ⊆ (outS R).toFinset := by
    intro w hw
    obtain ⟨z, hz, hwz⟩ := Finset.mem_biUnion.1 hw
    exact (hB z (List.mem_toFinset.1 hz)).2.1 hwz
  have := Finset.card_le_card hsub
  have := List.toFinset_card_le (outS R)
  omega

/-- **Lemma 9.9(d)**: an ordinary vertex with a non-ordinary neighbor projects within `5r` of
`Y`. -/
theorem near_Y_of_nonordinary_nbr (hG : G.WF) (hF : FinalSpec q G R) {v w : ℕ}
    (hvo : ordinary G R v = true) (hw : w ∈ G.verts) (hwo : ordinary G R w = false)
    (hadj : G.Adj v w) : ∃ y ∈ Yset G R, gdist G y (zOf G R v) ≤ 5 * R.r := by
  obtain ⟨y, hy, hyd⟩ := (Yset_spec hF.tree).2.2.2 w hw hwo
  refine ⟨y, hy, ?_⟩
  have h1 := gdist_zOf_of_ordinary hF.inv.tree.ne hvo
  have h2 := gdist_le_one hG hadj
  have h3 := gdist_yOf hF hw
  have h4 := hF.tree.gdist_le_tdist y (yOf G R w)
  have t1 := gdist_triangle G y (yOf G R w) (zOf G R v)
  have t2 := gdist_triangle G (yOf G R w) w (zOf G R v)
  have t3 := gdist_triangle G w v (zOf G R v)
  have c1 := gdist_comm G w v
  have c2 := gdist_comm G v (zOf G R v)
  have r1 := hF.r_pos
  omega

end Y

end GraphicTSP.Decomp
