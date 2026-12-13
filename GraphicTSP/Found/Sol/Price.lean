module

public import GraphicTSP.Found.Graph.Ops

/-!
# The price layer: components, odd sets, prices, connecting at price

The algebra of the price `size + 2 (components − 1)` and of odd sets (`Found/Spec.lean`), and
`connectAtPrice`, which makes a multiset of edges connected at exactly its price without changing
its odd set (Definition 2.5, Lemma 2.6: the price `π(F)` is what an Eulerian tour costs once the
odd vertices are fixed).

## Components

`G.numComponents S` (`Found/Graph/Forest.lean`) counts the classes of `G.Linked S`, isolated
vertices included.

* `numComponents_le_one_iff`: at most one class exactly when `S` connects all vertices;
  `numComponents_eq_one_iff`, `numComponents_eq_zero_iff`, `one_le_numComponents`,
  `numComponents_le_card`, `numComponents_false` (no edges: one class per vertex).
* `numComponents_anti`: more edges, fewer classes; `numComponents_congr`.
* `numComponents_le_add_one`: adding one edge merges at most two classes; `numComponents_le_add`:
  adding a set `F` of edges removes at most `|F|` classes. Hence `card_le_numComponents_add`
  (`n ≤ c(S) + |S|`) and `card_le_numComponents_add_size` (`n ≤ c(m) + size m`).

## Odd sets

* `mem_oddSet`, `oddSet_sublist`, `nodup_oddSet`, `oddCount_le_card`; `oddSet_congr` (same degree
  parities, same odd set); `oddCount_eq_zero_iff` (all degrees even).
* Under sums: `mem_oddSet_add` (the odd set of a sum is the symmetric difference),
  `oddCount_add_le`; adding a doubled multiset or edge keeps the odd set (`oddSet_add_two_smul`,
  `oddSet_add_double`); `oddSet_two_smul`, `oddSet_zero`.
* Handshake: `even_oddCount`, a well-formed graph has an even number of odd vertices.

## Prices

* `size_le_price`, `price_eq_size_of_isPartial` (`IsPartial.price_eq_size`), `price_eq_size_iff`,
  `isPartial_iff_numComponents_le_one`, `price_zero`.
* `price_add_le_add_size_of_support`: a multiset whose support contains that of `m` has price at
  most `price m` plus the difference of sizes; `price_add_le` (`price (m + x) ≤ price m + size x`).
* `card_le_price_add_one`: every multiset has price at least `n − 1`.
* `IsPartial.mono`, `IsPartial.add_left`, `IsPartial.add_right`.

## Connecting at price

`connectAtPrice (G, l)` adds to the multiset `l` (aligned with `G.edges`), doubled, the edges of a
spanning tree of the quotient of `G` by the components of the support of `l` (`joinFlags` of
`Found/Graph/EvenCover.lean`, on `supportBits`). On a connected well-formed `G`:

* `isPartial_connectAtPrice`: the result is partial;
* `oddSet_connectAtPrice`: with the same odd set (in fact degrees change by even numbers,
  `mult_connectAtPrice`);
* `size_connectAtPrice`: of size the price of `l`;
* `isTour_connectAtPrice`: a tour if all degrees of `l` are even, so `tsp_le_price`;
* `mult_connectAtPrice_of_isPartial`: a partial multiset is unchanged;
* `connectAtPrice_le_two`: multiplicities at most two stay at most two.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

variable {G : MGraph}

/-! ### Components -/

/-- If `g` factors through `f` on `s`, the image of `g` is not larger than that of `f`. -/
theorem card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    {s : Finset α} {f : α → β} {g : α → γ} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h' : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y := fun x hx y hy ↦
      h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    rw [Finset.image_insert, Finset.image_insert]
    by_cases hf : f a ∈ s.image f
    · obtain ⟨y, hy, hfy⟩ := Finset.mem_image.1 hf
      have hg : g a ∈ s.image g := Finset.mem_image.2
        ⟨y, hy, h y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _) hfy⟩
      rw [Finset.insert_eq_of_mem hf, Finset.insert_eq_of_mem hg]
      exact ih h'
    · rw [Finset.card_insert_of_notMem hf]
      exact (Finset.card_insert_le _ _).trans (by have := ih h'; omega)

section Components

variable {S T : G.Edge → Prop}

open Classical in
/-- Two vertices have the same class exactly when they are linked. -/
theorem filter_linked_eq_iff {u v : ℕ} (hv : v ∈ G.verts) :
    G.verts.toFinset.filter (G.Linked S u) = G.verts.toFinset.filter (G.Linked S v) ↔
      G.Linked S u v := by
  constructor
  · intro h
    have hmem : v ∈ G.verts.toFinset.filter (G.Linked S v) :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, Linked.refl _ _⟩
    rw [← h] at hmem
    exact (Finset.mem_filter.1 hmem).2
  · intro h
    ext w
    simp only [Finset.mem_filter]
    exact and_congr_right fun _ ↦ ⟨fun h' ↦ h.symm.trans h', fun h' ↦ h.trans h'⟩

/-- **At most one component** exactly when `S` connects all vertices. -/
theorem numComponents_le_one_iff : G.numComponents S ≤ 1 ↔ G.ConnectedBy S := by
  classical
  unfold numComponents ConnectedBy
  rw [Finset.card_le_one]
  simp only [Finset.mem_image, List.mem_toFinset, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact forall₂_congr fun u _ ↦ forall₂_congr fun v hv ↦ filter_linked_eq_iff hv

theorem ConnectedBy.numComponents_le_one (h : G.ConnectedBy S) : G.numComponents S ≤ 1 :=
  numComponents_le_one_iff.2 h

theorem numComponents_eq_zero_iff : G.numComponents S = 0 ↔ G.verts = [] := by
  classical
  unfold numComponents
  rw [Finset.card_eq_zero, Finset.image_eq_empty, List.toFinset_eq_empty_iff]

theorem one_le_numComponents (hne : G.verts ≠ []) : 1 ≤ G.numComponents S := by
  by_contra h
  exact hne ((numComponents_eq_zero_iff (S := S)).1 (by omega))

theorem numComponents_eq_one_iff (hne : G.verts ≠ []) :
    G.numComponents S = 1 ↔ G.ConnectedBy S := by
  rw [← numComponents_le_one_iff]
  have := one_le_numComponents (S := S) hne
  omega

theorem numComponents_le_card : G.numComponents S ≤ G.card := by
  classical
  exact Finset.card_image_le.trans (List.toFinset_card_le _)

/-- **More edges, fewer components.** -/
theorem numComponents_anti (hST : ∀ e, S e → T e) : G.numComponents T ≤ G.numComponents S := by
  classical
  unfold numComponents
  refine card_image_le_of_factor fun x _ y hy hxy ↦ ?_
  rw [List.mem_toFinset] at hy
  exact (filter_linked_eq_iff hy).2 (((filter_linked_eq_iff hy).1 hxy).mono hST)

theorem numComponents_congr (h : ∀ e, S e ↔ T e) : G.numComponents S = G.numComponents T :=
  le_antisymm (numComponents_anti fun e he ↦ (h e).2 he)
    (numComponents_anti fun e he ↦ (h e).1 he)

/-- Without edges, every vertex is its own component. -/
theorem numComponents_false (hnd : G.verts.Nodup) :
    G.numComponents (fun _ ↦ False) = G.card := by
  classical
  unfold numComponents card
  rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hnd]
  intro x _ y hy hxy
  simp only [Finset.mem_coe, List.mem_toFinset] at hy
  exact linked_false_iff.1 ((filter_linked_eq_iff hy).1 hxy)

/-- **Adding one edge** merges at most two components. -/
theorem numComponents_le_add_one (S : G.Edge → Prop) (k : G.Edge) :
    G.numComponents S ≤ G.numComponents (fun e ↦ S e ∨ e = k) + 1 := by
  classical
  unfold numComponents
  set a := (G.ends k).1
  set t := G.verts.toFinset.filter fun x ↦ ¬ G.Linked S a x
  have h1 : (G.verts.toFinset.image fun v ↦ G.verts.toFinset.filter (G.Linked S v)).card ≤
      (t.image fun v ↦ G.verts.toFinset.filter (G.Linked S v)).card + 1 := by
    refine (Finset.card_le_card (t := insert (G.verts.toFinset.filter (G.Linked S a))
      (t.image fun v ↦ G.verts.toFinset.filter (G.Linked S v))) ?_).trans
      (Finset.card_insert_le _ _)
    intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    by_cases hax : G.Linked S a x
    · refine Finset.mem_insert.2 (Or.inl ?_)
      ext w
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ hax.trans h, fun h ↦ hax.symm.trans h⟩
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_image.2
        ⟨x, Finset.mem_filter.2 ⟨hx, hax⟩, rfl⟩))
  have h2 : (t.image fun v ↦ G.verts.toFinset.filter (G.Linked S v)).card ≤
      (t.image fun v ↦ G.verts.toFinset.filter
        (G.Linked (fun e ↦ S e ∨ e = k) v)).card := by
    refine card_image_le_of_factor fun x hx y hy hxy ↦ ?_
    obtain ⟨hx, hxa⟩ := Finset.mem_filter.1 hx
    obtain ⟨hy, hya⟩ := Finset.mem_filter.1 hy
    rw [List.mem_toFinset] at hx hy
    refine (filter_linked_eq_iff hy).2 ?_
    rcases linked_or_eq_iff.1 ((filter_linked_eq_iff hy).1 hxy) with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h.symm hxa
    · exact absurd h hya
  have h3 : (t.image fun v ↦ G.verts.toFinset.filter
        (G.Linked (fun e ↦ S e ∨ e = k) v)).card ≤
      (G.verts.toFinset.image fun v ↦ G.verts.toFinset.filter
        (G.Linked (fun e ↦ S e ∨ e = k) v)).card :=
    Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))
  omega

/-- **Adding a set of edges** `F` removes at most `|F|` components. -/
theorem numComponents_le_add (S : G.Edge → Prop) (F : Finset G.Edge) :
    G.numComponents S ≤ G.numComponents (fun e ↦ S e ∨ e ∈ F) + F.card := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (numComponents_congr fun e ↦ by simp).le
  | insert k F hk ih =>
    have h := numComponents_le_add_one (fun e ↦ S e ∨ e ∈ F) k
    have hc : G.numComponents (fun e ↦ (S e ∨ e ∈ F) ∨ e = k) =
        G.numComponents (fun e ↦ S e ∨ e ∈ insert k F) :=
      numComponents_congr fun e ↦ by rw [Finset.mem_insert]; tauto
    rw [Finset.card_insert_of_notMem hk]
    omega

/-- The vertices are at most the components plus the edges. -/
theorem card_le_numComponents_add (hnd : G.verts.Nodup) (S : G.Edge → Prop) [DecidablePred S] :
    G.card ≤ G.numComponents S + (Finset.univ.filter S).card := by
  have h := numComponents_le_add (G := G) (fun _ ↦ False) (Finset.univ.filter S)
  rw [numComponents_false hnd] at h
  rwa [numComponents_congr (T := S) fun e ↦ by simp] at h

/-- The number of edges in the support of a multiset is at most its size. -/
theorem card_support_le_size (m : G.Edge → ℕ) :
    (Finset.univ.filter fun e ↦ 0 < m e).card ≤ G.size m := by
  rw [Finset.card_eq_sum_ones, size]
  calc ∑ e ∈ Finset.univ.filter (fun e ↦ 0 < m e), 1
      ≤ ∑ e ∈ Finset.univ.filter (fun e ↦ 0 < m e), m e :=
        Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.1 he).2
    _ ≤ ∑ e, m e := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- The vertices are at most the components of the support of `m` plus its size. -/
theorem card_le_numComponents_add_size (hnd : G.verts.Nodup) (m : G.Edge → ℕ) :
    G.card ≤ G.numComponents (fun e ↦ 0 < m e) + G.size m :=
  (card_le_numComponents_add hnd _).trans (Nat.add_le_add_left (card_support_le_size m) _)

end Components

/-! ### Odd sets -/

section OddSet

variable {m m₁ m₂ : G.Edge → ℕ}

theorem mem_oddSet {v : ℕ} : v ∈ G.oddSet m ↔ v ∈ G.verts ∧ G.degOf m v % 2 = 1 := by
  simp [oddSet]

theorem oddSet_sublist (m : G.Edge → ℕ) : (G.oddSet m).Sublist G.verts := List.filter_sublist

theorem nodup_oddSet (hnd : G.verts.Nodup) (m : G.Edge → ℕ) : (G.oddSet m).Nodup :=
  hnd.sublist (oddSet_sublist m)

theorem oddCount_le_card (m : G.Edge → ℕ) : G.oddCount m ≤ G.card :=
  (oddSet_sublist m).length_le

/-- Multisets with the same degree parities have the same odd set. -/
theorem oddSet_congr (h : ∀ v ∈ G.verts, G.degOf m₁ v % 2 = G.degOf m₂ v % 2) :
    G.oddSet m₁ = G.oddSet m₂ :=
  List.filter_congr fun v hv ↦ by rw [h v hv]

theorem oddCount_congr (h : ∀ v ∈ G.verts, G.degOf m₁ v % 2 = G.degOf m₂ v % 2) :
    G.oddCount m₁ = G.oddCount m₂ := by
  rw [oddCount, oddCount, oddSet_congr h]

/-- No odd vertex exactly when all degrees are even. -/
theorem oddSet_eq_nil_iff : G.oddSet m = [] ↔ ∀ v ∈ G.verts, Even (G.degOf m v) := by
  rw [oddSet, List.filter_eq_nil_iff]
  refine forall₂_congr fun v _ ↦ ?_
  rw [Nat.even_iff]
  simp only [decide_eq_true_eq]
  omega

theorem oddCount_eq_zero_iff : G.oddCount m = 0 ↔ ∀ v ∈ G.verts, Even (G.degOf m v) := by
  rw [oddCount, List.length_eq_zero_iff, oddSet_eq_nil_iff]

@[simp] theorem oddSet_zero : G.oddSet 0 = [] :=
  oddSet_eq_nil_iff.2 fun v _ ↦ by simp

/-- **Adding a doubled multiset** keeps the odd set. -/
theorem oddSet_add_two_smul (m x : G.Edge → ℕ) : G.oddSet (m + 2 • x) = G.oddSet m :=
  oddSet_congr fun v _ ↦ by rw [degOf_add, degOf_smul]; omega

theorem oddCount_add_two_smul (m x : G.Edge → ℕ) : G.oddCount (m + 2 • x) = G.oddCount m := by
  rw [oddCount, oddCount, oddSet_add_two_smul]

/-- **Adding a doubled edge** keeps the odd set. -/
theorem oddSet_add_double (m : G.Edge → ℕ) (e₀ : G.Edge) :
    G.oddSet (fun e ↦ m e + if e = e₀ then 2 else 0) = G.oddSet m := by
  have : (fun e ↦ m e + if e = e₀ then 2 else 0) =
      m + 2 • (fun e ↦ if e = e₀ then 1 else 0) := by
    funext e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> rfl
  rw [this, oddSet_add_two_smul]

@[simp] theorem oddSet_two_smul (x : G.Edge → ℕ) : G.oddSet (2 • x) = [] := by
  have := oddSet_add_two_smul (G := G) 0 x
  rwa [zero_add, oddSet_zero] at this

/-- **The odd set of a sum** is the symmetric difference of the odd sets. -/
theorem mem_oddSet_add {v : ℕ} :
    v ∈ G.oddSet (m₁ + m₂) ↔ v ∈ G.verts ∧ (v ∈ G.oddSet m₁ ↔ v ∉ G.oddSet m₂) := by
  simp only [mem_oddSet, degOf_add]
  constructor
  · rintro ⟨hv, h⟩
    refine ⟨hv, ?_⟩
    simp only [hv, true_and]
    omega
  · rintro ⟨hv, h⟩
    simp only [hv, true_and] at h
    refine ⟨hv, ?_⟩
    omega

private theorem length_filter_le_add {l : List ℕ} {p q r : ℕ → Bool}
    (h : ∀ x ∈ l, p x = true → q x = true ∨ r x = true) :
    (l.filter p).length ≤ (l.filter q).length + (l.filter r).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    split_ifs <;> simp_all <;> omega

/-- The odd vertices of a sum are among those of the summands. -/
theorem oddCount_add_le (m₁ m₂ : G.Edge → ℕ) :
    G.oddCount (m₁ + m₂) ≤ G.oddCount m₁ + G.oddCount m₂ := by
  refine length_filter_le_add fun v _ hv ↦ ?_
  simp only [decide_eq_true_eq, degOf_add] at hv ⊢
  omega

private theorem length_filter_odd_mod_two (l : List ℕ) (d : ℕ → ℕ) :
    (l.filter fun v ↦ d v % 2 = 1).length % 2 = (l.map d).sum % 2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · simp only [List.length_cons]
      simp only [decide_eq_true_eq] at h
      omega
    · simp only [decide_eq_true_eq] at h
      omega

/-- **Handshake**: a well-formed graph has an even number of odd vertices. -/
theorem even_oddCount (hG : G.WF) (m : G.Edge → ℕ) : Even (G.oddCount m) := by
  rw [Nat.even_iff, oddCount, oddSet, length_filter_odd_mod_two, sum_map_degOf hG]
  omega

end OddSet

/-! ### Prices -/

section Price

variable {m m' : G.Edge → ℕ}

theorem price_def (m : G.Edge → ℕ) :
    G.price m = G.size m + 2 * (G.numComponents (fun e ↦ 0 < m e) - 1) := rfl

theorem size_le_price (m : G.Edge → ℕ) : G.size m ≤ G.price m := Nat.le_add_right _ _

theorem isPartial_iff_numComponents_le_one :
    G.IsPartial m ↔ G.numComponents (fun e ↦ 0 < m e) ≤ 1 :=
  numComponents_le_one_iff.symm

/-- **The price of a partial solution is its size.** -/
theorem price_eq_size_of_isPartial (h : G.IsPartial m) : G.price m = G.size m := by
  have := isPartial_iff_numComponents_le_one.1 h
  rw [price_def]
  omega

theorem IsPartial.price_eq_size (h : G.IsPartial m) : G.price m = G.size m :=
  price_eq_size_of_isPartial h

/-- The price is the size exactly for partial solutions. -/
theorem price_eq_size_iff : G.price m = G.size m ↔ G.IsPartial m := by
  refine ⟨fun h ↦ ?_, price_eq_size_of_isPartial⟩
  rw [isPartial_iff_numComponents_le_one]
  rw [price_def] at h
  omega

/-- The empty multiset costs `2 (n − 1)`. -/
theorem price_zero (hnd : G.verts.Nodup) : G.price 0 = 2 * (G.card - 1) := by
  rw [price_def, size_zero, numComponents_congr (T := fun _ ↦ False) fun e ↦ by simp,
    numComponents_false hnd, zero_add]

theorem IsPartial.mono (h : G.IsPartial m) (hm : ∀ e, 0 < m e → 0 < m' e) : G.IsPartial m' :=
  ConnectedBy.mono hm h

theorem IsPartial.add_right (h : G.IsPartial m) (x : G.Edge → ℕ) : G.IsPartial (m + x) :=
  h.mono fun e he ↦ by simp only [Pi.add_apply]; omega

theorem IsPartial.add_left (h : G.IsPartial m) (x : G.Edge → ℕ) : G.IsPartial (x + m) :=
  h.mono fun e he ↦ by simp only [Pi.add_apply]; omega

/-- A multiset whose support contains that of `m` costs at most the price of `m` plus the
difference of the sizes. -/
theorem price_add_le_add_size_of_support (hm : ∀ e, 0 < m e → 0 < m' e) :
    G.price m' + G.size m ≤ G.price m + G.size m' := by
  have := numComponents_anti (G := G) hm
  rw [price_def, price_def]
  have h2 : 2 * (G.numComponents (fun e ↦ 0 < m' e) - 1) ≤
      2 * (G.numComponents (fun e ↦ 0 < m e) - 1) := by omega
  omega

/-- **Adding edges** raises the price by at most their number. -/
theorem price_add_le (m x : G.Edge → ℕ) : G.price (m + x) ≤ G.price m + G.size x := by
  have h := price_add_le_add_size_of_support (G := G) (m := m) (m' := m + x)
    fun e he ↦ by simp only [Pi.add_apply]; omega
  rw [size_add] at h
  omega

/-- Every multiset costs at least `n − 1`. -/
theorem card_le_price_add_one (hnd : G.verts.Nodup) (m : G.Edge → ℕ) :
    G.card ≤ G.price m + 1 := by
  have h := card_le_numComponents_add_size hnd m
  rw [price_def]
  omega

end Price

/-! ### Connecting at price -/

variable (G) in
/-- The support of the multiset `l` (aligned with `G.edges`), as a list of booleans aligned with
`G.edges`. -/
def supportBits (l : List ℕ) : List Bool :=
  (List.range G.edges.length).map fun i ↦ decide (0 < l.getD i 0)

/-- **Connecting at price**: the multiset `l` (aligned with `G.edges`) plus, doubled, the edges
of a spanning tree of the quotient of `G` by the components of the support of `l` (`joinFlags`).
On a connected well-formed graph the result is partial (`isPartial_connectAtPrice`), has the odd
set of `l` (`oddSet_connectAtPrice`) and costs the price of `l` (`size_connectAtPrice`). -/
def connectAtPrice (p : MGraph × List ℕ) : List ℕ :=
  (List.range p.1.edges.length).map fun i ↦
    p.2.getD i 0 + if (p.1.joinFlags (p.1.supportBits p.2)).getD i false then 2 else 0

@[simp] theorem length_supportBits (l : List ℕ) :
    (G.supportBits l).length = G.edges.length := by
  simp [supportBits]

/-- The edges of `supportBits l` are those used by `l`. -/
theorem bits_supportBits (l : List ℕ) (e : G.Edge) :
    G.bits (G.supportBits l) e = decide (0 < G.mult l e) := by
  simp only [bits, supportBits, mult]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rfl

@[simp] theorem length_connectAtPrice (l : List ℕ) :
    (connectAtPrice (G, l)).length = G.edges.length := by
  simp [connectAtPrice]

/-- The multiplicities of `connectAtPrice`: `l` plus twice the joining edges. -/
theorem mult_connectAtPrice (l : List ℕ) :
    G.mult (connectAtPrice (G, l)) =
      G.mult l + 2 • G.ind (G.bits (G.joinFlags (G.supportBits l))) := by
  funext e
  simp only [mult, connectAtPrice, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind, bits]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  by_cases h : (G.joinFlags (G.supportBits l)).getD e false = true
  · simp only [h, ↓reduceIte, mul_one]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte, mul_zero]

theorem mult_le_connectAtPrice (l : List ℕ) : G.mult l ≤ G.mult (connectAtPrice (G, l)) :=
  fun e ↦ by rw [mult_connectAtPrice]; exact Nat.le_add_right _ _

/-- `connectAtPrice` only adds to unused edges, so it keeps multiplicities at most two. -/
theorem connectAtPrice_le_two (hG : G.WF) {l : List ℕ} (h : ∀ e, G.mult l e ≤ 2) (e : G.Edge) :
    G.mult (connectAtPrice (G, l)) e ≤ 2 := by
  rw [mult_connectAtPrice]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind]
  by_cases he : 0 < G.mult l e
  · have hb : G.bits (G.supportBits l) e = true := by
      rw [bits_supportBits, decide_eq_true_eq]
      exact he
    have hf : G.bits (G.joinFlags (G.supportBits l)) e = false := getD_joinFlags_eq_false hG hb
    simp only [hf, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
    exact h e
  · have : G.mult l e = 0 := by omega
    rw [this]
    split_ifs <;> omega

/-- `connectAtPrice` changes every degree by an even number. -/
theorem degOf_connectAtPrice (l : List ℕ) (v : ℕ) :
    G.degOf (G.mult (connectAtPrice (G, l))) v % 2 = G.degOf (G.mult l) v % 2 := by
  rw [mult_connectAtPrice, degOf_add, degOf_smul]
  omega

/-- `connectAtPrice` keeps the odd set. -/
theorem oddSet_connectAtPrice (l : List ℕ) :
    G.oddSet (G.mult (connectAtPrice (G, l))) = G.oddSet (G.mult l) := by
  rw [mult_connectAtPrice, oddSet_add_two_smul]

theorem oddCount_connectAtPrice (l : List ℕ) :
    G.oddCount (G.mult (connectAtPrice (G, l))) = G.oddCount (G.mult l) := by
  rw [oddCount, oddCount, oddSet_connectAtPrice]

/-- **`connectAtPrice` is partial** on a connected well-formed graph. -/
theorem isPartial_connectAtPrice (hG : G.WF) (hc : G.IsConnected) (l : List ℕ) :
    G.IsPartial (G.mult (connectAtPrice (G, l))) := by
  intro u hu v hv
  have hK : ∀ w ∈ G.verts.toFinset, w ∈ (G.coverLabels (G.supportBits l)).map Prod.fst := by
    simp
  have hps : ∀ p ∈ G.edges, p.1 ∈ G.verts.toFinset ∧ p.2 ∈ G.verts.toFinset :=
    fun p hp ↦ ⟨List.mem_toFinset.2 (hG.2 p hp).1, List.mem_toFinset.2 (hG.2 p hp).2.1⟩
  refine eqvGen_of_label_eq_mergeScan (R := fun x y ↦ ∃ e, 0 < G.mult (connectAtPrice (G, l)) e ∧
    G.ends e = (x, y)) hK hps ?_ ?_ u (List.mem_toFinset.2 hu) v (List.mem_toFinset.2 hv)
    (label_eq_label_joinScan hG hc (G.supportBits l) hu hv)
  · intro x hx y hy hxy
    rw [List.mem_toFinset] at hx hy
    refine ((label_coverLabels_eq_iff hG hx hy).1 hxy).mono fun e he ↦ ?_
    rw [bits_supportBits, decide_eq_true_eq] at he
    exact lt_of_lt_of_le he (mult_le_connectAtPrice l e)
  · intro i hi hflag
    refine ⟨⟨i, hi⟩, ?_, rfl⟩
    rw [mult_connectAtPrice]
    have : G.bits (G.joinFlags (G.supportBits l)) ⟨i, hi⟩ = true := hflag
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ind, this, ↓reduceIte]
    omega

/-- The number of components of the support of `l`, through the edge sets of
`Found/Graph/EvenCover.lean`. -/
theorem numClasses_supportBits (l : List ℕ) :
    G.numClasses (G.bits (G.supportBits l)) = G.numComponents fun e ↦ 0 < G.mult l e := by
  classical
  have h : G.numClasses (G.bits (G.supportBits l)) =
      G.numComponents fun e ↦ G.bits (G.supportBits l) e = true := rfl
  rw [h]
  exact numComponents_congr fun e ↦ by rw [bits_supportBits, decide_eq_true_eq]

/-- On a well-formed graph without vertices, every multiset has size `0`. -/
theorem size_eq_zero_of_verts_eq_nil (hG : G.WF) (hv : G.verts = []) (m : G.Edge → ℕ) :
    G.size m = 0 :=
  Finset.sum_eq_zero fun e _ ↦ absurd (hG.fst_mem e) (by rw [hv]; exact List.not_mem_nil)

/-- **`connectAtPrice` costs the price** on a connected well-formed graph. -/
theorem size_connectAtPrice (hG : G.WF) (hc : G.IsConnected) (l : List ℕ) :
    G.size (G.mult (connectAtPrice (G, l))) = G.price (G.mult l) := by
  by_cases hcard : 1 ≤ G.card
  · have h1 := size_tourOfCover_add_two hG hc hcard (G.supportBits l)
    rw [mult_tourOfCover, size_add, size_smul, numClasses_supportBits] at h1
    rw [mult_connectAtPrice, size_add, size_smul, price_def]
    omega
  · have hv : G.verts = [] := List.eq_nil_of_length_eq_zero (by unfold card at hcard; omega)
    rw [size_eq_zero_of_verts_eq_nil hG hv, price_def, size_eq_zero_of_verts_eq_nil hG hv,
      numComponents_eq_zero_iff.2 hv]

/-- A partial multiset is left unchanged by `connectAtPrice`. -/
theorem mult_connectAtPrice_of_isPartial (hG : G.WF) (hc : G.IsConnected) {l : List ℕ}
    (h : G.IsPartial (G.mult l)) : G.mult (connectAtPrice (G, l)) = G.mult l := by
  have hs := size_connectAtPrice hG hc l
  rw [h.price_eq_size, mult_connectAtPrice, size_add, size_smul] at hs
  have h0 : G.size (G.ind (G.bits (G.joinFlags (G.supportBits l)))) = 0 := by omega
  have h1 : G.ind (G.bits (G.joinFlags (G.supportBits l))) = 0 := funext (size_eq_zero_iff.1 h0)
  rw [mult_connectAtPrice, h1, smul_zero, add_zero]

/-- With even degrees, `connectAtPrice` is a tour. -/
theorem isTour_connectAtPrice (hG : G.WF) (hc : G.IsConnected) {l : List ℕ}
    (heven : ∀ v ∈ G.verts, Even (G.degOf (G.mult l) v)) :
    G.IsTour (G.mult (connectAtPrice (G, l))) := by
  refine ⟨fun v hv ↦ ?_, isPartial_connectAtPrice hG hc l⟩
  have h := degOf_connectAtPrice (G := G) l v
  have := heven v hv
  rw [Nat.even_iff] at this ⊢
  omega

/-- **A multiset with even degrees costs at least `tsp`**, at its price. -/
theorem tsp_le_price (hG : G.WF) (hc : G.IsConnected) {m : G.Edge → ℕ}
    (heven : ∀ v ∈ G.verts, Even (G.degOf m v)) : G.tsp ≤ G.price m := by
  have heven' : ∀ v ∈ G.verts, Even (G.degOf (G.mult (List.ofFn m)) v) := by
    rwa [mult_ofFn]
  have h := tsp_le (isTour_connectAtPrice hG hc heven')
  rwa [size_connectAtPrice hG hc, mult_ofFn] at h

end MGraph

end GraphicTSP
