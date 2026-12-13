module

public import GraphicTSP.Parity.Complete.Basic

/-!
# The completion: counting components, and joins inside an edge set

Counting tools for the price bookkeeping of the completion (§§9.2–9.4) and the existence of a
join inside an edge set (for Lemma 9.19).

* `cls H S v`: the class of `v` under `H.Linked S`, among the vertices of `H`; `ncls H S V0`: the
  number of classes met by the vertex set `V0`, so `H.numComponents S = ncls H S verts`.
* `ncls` grows with `V0` (`ncls_mono`), shrinks when `S` grows (`ncls_antitone`), drops to a set
  `A` linked to every vertex of `V0` (`ncls_le_of_forall_linked`), and only depends on the
  linkage on `V0` (`ncls_congr`, across two graphs).
* **Closed classes**: if every vertex of `V0` is linked by `S'` to a vertex of `A`, or
  has the same class under `S'` as under `S ⊇ S'`, then `ncls S' V0 ≤ |A| + ncls S V0`
  (`ncls_le_closed`). `linked_of_closed` gives the second alternative for a class that every
  edge of `S` leaving it belongs to `S'`.
* **Adding edges** lowers the number of components by at most the number of edges added
  (`numComponents_le_add_list`, through Kruskal's greedy); isolated vertices are classes of their
  own (`ncls_union_isolated`).
* **Joins** (for Lemma 9.19): two linked vertices are the odd vertices of a multiset inside the
  linking edges (`exists_parity_of_linked`); a set `T` meeting every class of `S` in an even
  number of vertices is the odd set of a multiset inside `S` (`exists_join`).
-/

@[expose] public section

namespace GraphicTSP.Parity.Tools

open MGraph

variable (H : MGraph)

open Classical in
/-- The class of `v` under `H.Linked S`, among the vertices of `H`. -/
noncomputable def cls (S : H.Edge → Prop) (v : ℕ) : Finset ℕ :=
  H.verts.toFinset.filter (H.Linked S v)

open Classical in
/-- The number of classes of `H.Linked S` met by the vertex set `V0`. -/
noncomputable def ncls (S : H.Edge → Prop) (V0 : Finset ℕ) : ℕ := (V0.image (cls H S)).card

/-- The number of components is the number of classes met by the vertices. -/
theorem numComponents_eq_ncls (S : H.Edge → Prop) :
    H.numComponents S = ncls H S H.verts.toFinset := by
  unfold numComponents ncls cls
  congr 1

variable {H}

theorem mem_cls {S : H.Edge → Prop} {v x : ℕ} : x ∈ cls H S v ↔ x ∈ H.verts ∧ H.Linked S v x := by
  classical
  simp [cls]

/-- Linked vertices have the same class. -/
theorem cls_eq_of_linked {S : H.Edge → Prop} {v w : ℕ} (h : H.Linked S v w) :
    cls H S v = cls H S w := by
  ext x
  rw [mem_cls, mem_cls]
  exact and_congr_right fun _ ↦ ⟨fun hx ↦ h.symm.trans hx, fun hx ↦ h.trans hx⟩

/-- Vertices with the same class are linked. -/
theorem cls_eq_iff {S : H.Edge → Prop} {v w : ℕ} (hv : v ∈ H.verts) :
    cls H S v = cls H S w ↔ H.Linked S v w := by
  refine ⟨fun h ↦ ?_, cls_eq_of_linked⟩
  have hmem : v ∈ cls H S v := mem_cls.2 ⟨hv, Linked.refl _ _⟩
  rw [h, mem_cls] at hmem
  exact hmem.2.symm

/-- Images of maps whose fibres refine: `f x = f y → g x = g y` on `s` gives fewer `g`-values. -/
theorem card_image_le_of_imp {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    {f : α → β} {g : α → γ} (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y) :
    (s.image g).card ≤ (s.image f).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h' : ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y := fun x hx y hy ↦
      h x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    rw [Finset.image_insert, Finset.image_insert]
    by_cases hg : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hg]
      exact (ih h').trans (Finset.card_le_card (Finset.subset_insert _ _))
    · have hf : f a ∉ s.image f := by
        intro hf
        obtain ⟨y, hy, hfy⟩ := Finset.mem_image.1 hf
        exact hg (Finset.mem_image.2 ⟨y, hy,
          h y (Finset.mem_insert_of_mem hy) a (Finset.mem_insert_self _ _) hfy⟩)
      rw [Finset.card_insert_of_notMem hg, Finset.card_insert_of_notMem hf]
      exact Nat.add_le_add_right (ih h') 1

theorem ncls_le_card (S : H.Edge → Prop) (V0 : Finset ℕ) : ncls H S V0 ≤ V0.card := by
  classical
  exact Finset.card_image_le

theorem ncls_mono (S : H.Edge → Prop) {V0 V1 : Finset ℕ} (h : V0 ⊆ V1) :
    ncls H S V0 ≤ ncls H S V1 := by
  classical
  exact Finset.card_le_card (Finset.image_subset_image h)

/-- **More edges, fewer classes.** -/
theorem ncls_antitone {S S' : H.Edge → Prop} (hS : ∀ e, S' e → S e) {V0 : Finset ℕ}
    (hV : ∀ v ∈ V0, v ∈ H.verts) : ncls H S V0 ≤ ncls H S' V0 := by
  classical
  refine card_image_le_of_imp fun x hx y _ hxy ↦ ?_
  exact cls_eq_of_linked (((cls_eq_iff (hV x hx)).1 hxy).mono hS)

/-- Classes met by `V0` are met by `A` when every vertex of `V0` is linked to `A`. -/
theorem ncls_le_of_forall_linked {S : H.Edge → Prop} {V0 A : Finset ℕ}
    (h : ∀ v ∈ V0, ∃ a ∈ A, H.Linked S v a) : ncls H S V0 ≤ ncls H S A := by
  classical
  refine Finset.card_le_card fun c hc ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
  obtain ⟨a, ha, hva⟩ := h v hv
  exact Finset.mem_image.2 ⟨a, ha, (cls_eq_of_linked hva).symm⟩

/-- **Closed classes**: if every vertex of `V0` is either linked by `S'` to a vertex of `A`,
or has the same `S`-class as `S'`-class, then deleting edges from `S` to `S'` creates at most
`|A|` new classes on `V0`. -/
theorem ncls_le_closed {S S' : H.Edge → Prop} (hS : ∀ e, S' e → S e) {V0 A : Finset ℕ}
    (h : ∀ v ∈ V0, (∃ a ∈ A, H.Linked S' v a) ∨ ∀ w, H.Linked S v w → H.Linked S' v w) :
    ncls H S' V0 ≤ A.card + ncls H S V0 := by
  classical
  have hsub : V0.image (cls H S') ⊆ A.image (cls H S') ∪ V0.image (cls H S) := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hc
    rcases h v hv with ⟨a, ha, hva⟩ | hcl
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, ha, (cls_eq_of_linked hva).symm⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, hv, ?_⟩)
      ext x
      rw [mem_cls, mem_cls]
      exact and_congr_right fun _ ↦ ⟨fun hx ↦ hcl x hx, fun hx ↦ hx.mono hS⟩
  unfold ncls
  calc (V0.image (cls H S')).card ≤ (A.image (cls H S') ∪ V0.image (cls H S)).card :=
        Finset.card_le_card hsub
    _ ≤ (A.image (cls H S')).card + (V0.image (cls H S)).card := Finset.card_union_le _ _
    _ ≤ A.card + (V0.image (cls H S)).card := Nat.add_le_add_right Finset.card_image_le _

/-- **Closed classes are classes**: if every edge of `S` with an end linked to `v` by `S'` is an
edge of `S'`, then `S` links `v` to no more than `S'` does. -/
theorem linked_of_closed {S S' : H.Edge → Prop} {v : ℕ}
    (h : ∀ e, S e → ∀ x, (x = (H.ends e).1 ∨ x = (H.ends e).2) → H.Linked S' v x → S' e)
    {w : ℕ} (hw : H.Linked S v w) : H.Linked S' v w := by
  have key := hw.iff_of_forall (P := fun x ↦ H.Linked S' v x) fun e he ↦ by
    constructor
    · intro hx
      exact hx.trans (linked_ends (h e he _ (Or.inl rfl) hx))
    · intro hx
      exact hx.trans (linked_ends' (h e he _ (Or.inr rfl) hx))
  exact key.1 (Linked.refl _ _)

/-- **Across two graphs**: the number of classes met by `V0` only depends on the linkage on
`V0`. -/
theorem ncls_congr {H₁ H₂ : MGraph} {S₁ : H₁.Edge → Prop} {S₂ : H₂.Edge → Prop} {V0 : Finset ℕ}
    (h₁ : ∀ v ∈ V0, v ∈ H₁.verts) (h₂ : ∀ v ∈ V0, v ∈ H₂.verts)
    (h : ∀ u ∈ V0, ∀ v ∈ V0, H₁.Linked S₁ u v ↔ H₂.Linked S₂ u v) :
    ncls H₁ S₁ V0 = ncls H₂ S₂ V0 := by
  classical
  unfold ncls
  refine card_image_eq_of_iff fun x hx y hy ↦ ?_
  rw [cls_eq_iff (h₁ x hx), cls_eq_iff (h₂ x hx)]
  exact h x hx y hy

/-- **Isolated vertices** are classes of their own: adding them to `V1` adds their number. -/
theorem ncls_union_isolated {S : H.Edge → Prop} {V1 V2 : Finset ℕ}
    (h1 : ∀ v ∈ V1, v ∈ H.verts) (h2 : ∀ v ∈ V2, v ∈ H.verts) (hdisj : Disjoint V1 V2)
    (hiso : ∀ v ∈ V2, ∀ e, S e → ¬ H.Incident e v) :
    ncls H S V1 + V2.card ≤ ncls H S (V1 ∪ V2) := by
  classical
  have hsingle : ∀ v ∈ V2, cls H S v = {v} := by
    intro v hv
    ext x
    rw [mem_cls, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hvx⟩
      by_contra hne
      obtain ⟨e, he, hinc⟩ := hvx.exists_incident_of_ne (Ne.symm hne)
      exact hiso v hv e he hinc
    · rintro rfl
      exact ⟨h2 _ hv, Linked.refl _ _⟩
  have hinj : (V2.image (cls H S)).card = V2.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    have hxy' : cls H S x = cls H S y := hxy
    rw [hsingle x hx, hsingle y hy] at hxy'
    exact Finset.singleton_injective hxy'
  have hd : Disjoint (V1.image (cls H S)) (V2.image (cls H S)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hc1
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.1 hc2
    rw [hsingle v hv] at hvu
    have : u ∈ cls H S u := mem_cls.2 ⟨h1 u hu, Linked.refl _ _⟩
    rw [← hvu, Finset.mem_singleton] at this
    exact Finset.disjoint_left.1 hdisj hu (this ▸ hv)
  unfold ncls
  rw [Finset.image_union, Finset.card_union_of_disjoint hd, hinj]

/-- **Adding edges** (Kruskal): adding the edges `ks` to `S` lowers the number of components by
at most `|ks|`. -/
theorem numComponents_le_add_list (hH : H.WF) (S : H.Edge → Prop) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k < H.edges.length) :
    H.numComponents S ≤ H.numComponents (fun e ↦ S e ∨ e.val ∈ ks) + ks.length := by
  classical
  let sl : List ℕ := (List.range H.edges.length).filter fun i ↦
    ∃ h : i < H.edges.length, S ⟨i, h⟩
  have hsl : ∀ k ∈ sl, k < H.edges.length := fun k hk ↦ List.mem_range.1 (List.mem_filter.1 hk).1
  have hmem : ∀ e : H.Edge, e.val ∈ sl ↔ S e := fun e ↦ by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨List.mem_range.2 e.isLt, e.isLt, h⟩⟩
  obtain ⟨h0, h0', -⟩ := kruskal_spec hH sl hsl H.verts (fun _ ↦ False) isLabeling_verts
  have hlab0 : H.IsLabeling (H.kruskal H.verts sl).1 S := by
    refine h0.of_linked_iff fun u v ↦ ⟨fun h ↦ h.mono ?_, fun h ↦ h.of_forall ?_⟩
    · rintro e (he | he)
      · exact he.elim
      · exact (hmem e).1 ((kruskal_sublist _ _).subset he)
    · intro e he
      exact h0' e ((hmem e).2 he)
  obtain ⟨h1, h1', h1''⟩ := kruskal_spec hH ks hks _ S hlab0
  have hlab1 : H.IsLabeling (H.kruskal (H.kruskal H.verts sl).1 ks).1
      (fun e ↦ S e ∨ e.val ∈ ks) := by
    refine h1.of_linked_iff fun u v ↦ ⟨fun h ↦ h.mono ?_, fun h ↦ h.of_forall ?_⟩
    · rintro e (he | he)
      · exact Or.inl he
      · exact Or.inr ((kruskal_sublist _ _).subset he)
    · rintro e (he | he)
      · exact linked_ends (Or.inl he)
      · exact h1' e he
  rw [numComponents_eq_numLabels hlab0, numComponents_eq_numLabels hlab1, h1'']
  exact Nat.add_le_add_left (kruskal_sublist _ _).length_le _

/-! ### Joins inside an edge set -/

/-- **Two linked vertices** are the odd vertices of a multiset of linking edges. -/
theorem exists_parity_of_linked (hH : H.WF) {S : H.Edge → Prop} {u w : ℕ}
    (h : H.Linked S u w) :
    ∃ m : H.Edge → ℕ, (∀ e, 0 < m e → S e) ∧
      ∀ x, H.degOf m x % 2 = ((if x = u then 1 else 0) + (if x = w then 1 else 0)) % 2 := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, hends⟩ := hab
    refine ⟨fun f ↦ if f = e then 1 else 0, fun f hf ↦ ?_, fun x ↦ ?_⟩
    · have : f = e := by by_contra hne; simp [hne] at hf
      exact this ▸ he
    · rw [degOf_indicator, hH.ite_incident, hends]
      simp only
      split_ifs <;> omega
  | refl a =>
    refine ⟨0, fun f hf ↦ absurd hf (lt_irrefl 0), fun x ↦ ?_⟩
    simp only [degOf_zero]
    split_ifs <;> omega
  | symm a b _ ih =>
    obtain ⟨m, hm, hdeg⟩ := ih
    exact ⟨m, hm, fun x ↦ by rw [hdeg x]; omega⟩
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, hd₁⟩ := ih₁
    obtain ⟨m₂, hm₂, hd₂⟩ := ih₂
    refine ⟨m₁ + m₂, fun f hf ↦ ?_, fun x ↦ ?_⟩
    · simp only [Pi.add_apply] at hf
      rcases Nat.eq_zero_or_pos (m₁ f) with h | h
      · exact hm₂ f (by omega)
      · exact hm₁ f h
    · have h1 := hd₁ x
      have h2 := hd₂ x
      rw [degOf_add]
      split_ifs at h1 h2 ⊢ <;> omega

open Classical in
/-- **Joins inside an edge set** (for Lemma 9.19): a vertex set `T` meeting every class of `S` in
an even number of vertices is the odd set of a multiset of edges of `S`. -/
theorem exists_join (hH : H.WF) (S : H.Edge → Prop) :
    ∀ (n : ℕ) (T : Finset ℕ), T.card = n → (∀ x, Even (T.filter (H.Linked S x)).card) →
      ∃ m : H.Edge → ℕ, (∀ e, 0 < m e → S e) ∧
        ∀ x, H.degOf m x % 2 = if x ∈ T then 1 else 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTn hT
  rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨0, fun e he ↦ absurd he (lt_irrefl 0), fun x ↦ by simp⟩
  -- a second vertex of `T` linked to `t`
  have hcls := hT t
  have htmem : t ∈ T.filter (H.Linked S t) := Finset.mem_filter.2 ⟨ht, Linked.refl _ _⟩
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ T.filter (H.Linked S t), s ≠ t := by
    by_contra hno
    have : T.filter (H.Linked S t) = {t} := Finset.eq_singleton_iff_unique_mem.2
      ⟨htmem, fun s hs ↦ by by_contra h; exact hno ⟨s, hs, h⟩⟩
    rw [this, Finset.card_singleton] at hcls
    exact Nat.not_even_one hcls
  rw [Finset.mem_filter] at hs
  set T' := (T.erase t).erase s with hT'
  have hs' : s ∈ T.erase t := Finset.mem_erase.2 ⟨hst, hs.1⟩
  have hcard : T'.card + 2 = n := by
    rw [hT', Finset.card_erase_of_mem hs', Finset.card_erase_of_mem ht, ← hTn]
    have : 2 ≤ T.card := by
      have := Finset.card_le_card (show {t, s} ⊆ T from by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ht
        · rw [Finset.mem_singleton.1 hx]; exact hs.1)
      rwa [Finset.card_pair hst.symm] at this
    omega
  have hT'even : ∀ x, Even (T'.filter (H.Linked S x)).card := by
    intro x
    by_cases hxt : H.Linked S x t
    · have hxs : H.Linked S x s := hxt.trans hs.2
      have : T'.filter (H.Linked S x) = ((T.filter (H.Linked S x)).erase t).erase s := by
        ext y
        simp [hT', Finset.mem_erase, Finset.mem_filter]
        tauto
      rw [this, Finset.card_erase_of_mem
          (Finset.mem_erase.2 ⟨hst, Finset.mem_filter.2 ⟨hs.1, hxs⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ht, hxt⟩)]
      have h2 : 2 ≤ (T.filter (H.Linked S x)).card := by
        have := Finset.card_le_card (show {t, s} ⊆ T.filter (H.Linked S x) from by
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy
          · exact Finset.mem_filter.2 ⟨ht, hxt⟩
          · rw [Finset.mem_singleton.1 hy]; exact Finset.mem_filter.2 ⟨hs.1, hxs⟩)
        rwa [Finset.card_pair hst.symm] at this
      have := hT x
      rw [Nat.even_iff] at this ⊢
      omega
    · have hxs : ¬ H.Linked S x s := fun h ↦ hxt (h.trans hs.2.symm)
      have : T'.filter (H.Linked S x) = T.filter (H.Linked S x) := by
        ext y
        simp only [hT', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨-, -, hy⟩, hl⟩; exact ⟨hy, hl⟩
        · rintro ⟨hy, hl⟩
          refine ⟨⟨?_, ?_, hy⟩, hl⟩
          · rintro rfl; exact hxs hl
          · rintro rfl; exact hxt hl
      rw [this]
      exact hT x
  obtain ⟨m', hm', hdeg'⟩ := ih T'.card (by omega) T' rfl hT'even
  obtain ⟨m₀, hm₀, hdeg₀⟩ := exists_parity_of_linked hH hs.2
  refine ⟨m' + m₀, fun e he ↦ ?_, fun x ↦ ?_⟩
  · simp only [Pi.add_apply] at he
    rcases Nat.eq_zero_or_pos (m' e) with h | h
    · exact hm₀ e (by omega)
    · exact hm' e h
  · rw [degOf_add, Nat.add_mod, hdeg' x, hdeg₀ x]
    have hmemT' : x ∈ T' ↔ x ∈ T ∧ x ≠ t ∧ x ≠ s := by
      simp only [hT', Finset.mem_erase]; tauto
    by_cases hxT : x ∈ T
    · by_cases hxt : x = t
      · subst hxt; simp [hmemT', hst.symm, hxT]
      · by_cases hxs : x = s
        · subst hxs; simp [hmemT', hst, hxT]
        · simp [hmemT', hxt, hxs, hxT]
    · have hxt : x ≠ t := fun h ↦ hxT (h ▸ ht)
      have hxs : x ≠ s := fun h ↦ hxT (h ▸ hs.1)
      simp [hmemT', hxt, hxs, hxT]

/-- The odd part of a multiset has the same degree parities. -/
theorem degOf_ind_oddPart_mod (m : H.Edge → ℕ) (x : ℕ) :
    H.degOf (H.ind (H.oddPart m)) x % 2 = H.degOf m x % 2 := by
  conv_rhs => rw [← ind_oddPart_add_two_smul (G := H) m]
  rw [degOf_add, degOf_smul]
  omega

end GraphicTSP.Parity.Tools
