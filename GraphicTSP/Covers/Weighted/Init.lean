module

public import GraphicTSP.Covers.Weighted.States

/-!
# The initial state of the reduction (Lemma 4.5)

The initial state has the common edges `F ∩ O` as common objects, the edges of `F ∆ O` as
colored objects with singleton bundles, no pairs, and all triangles of `F ∪ O` listed. A
configuration then *is* a switch set, the present set is the lift itself (`presSet_init`), and
`Inv` holds (`inv_init`).
-/

@[expose] public section

namespace GraphicTSP.Weighted

open Finset

/-- The triangles (vertex 3-sets) of the edge set `E` on the vertex set `W`. -/
def trisOf (E : Finset (Sym2 ℕ)) (W : Finset ℕ) : Finset (Finset ℕ) :=
  W.powerset.filter fun t ↦ t.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ E

/-- Singleton bundles: an edge represents itself. -/
def bun0 : Obj → Finset (Sym2 ℕ)
  | Sum.inl e => {e}
  | Sum.inr _ => ∅

/-- The initial state. -/
def init (Γ : Ctx) : St where
  C := (Γ.F ∩ Γ.O).image Sum.inl
  K := (symmDiff Γ.F Γ.O).image Sum.inl
  bun := bun0
  P := ∅
  L := trisOf (Γ.F ∪ Γ.O) Γ.V.toFinset

theorem deg_image_inl {Y : Finset (Sym2 ℕ)} (hY : ∀ e ∈ Y, ¬ e.IsDiag) (v : ℕ) :
    deg (Y.image Sum.inl) v = degE Y v := by
  unfold deg degE
  rw [sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h), card_filter]
  exact sum_congr rfl fun e he ↦ cnt_inl (hY e he)

theorem triIn_image_inl {Y : Finset (Sym2 ℕ)} {t : Finset ℕ} :
    TriIn (Y.image Sum.inl) t ↔ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → s(a, b) ∈ Y := by
  unfold TriIn
  simp [ed]

/-- An edge set with a present triangle on `{a, b, c}` contains its three edges. -/
theorem triple_of_triIn_image {Y : Finset (Sym2 ℕ)} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (∀ x ∈ ({a, b, c} : Finset ℕ), ∀ y ∈ ({a, b, c} : Finset ℕ), x ≠ y → s(x, y) ∈ Y) ↔
      s(a, b) ∈ Y ∧ s(b, c) ∈ Y ∧ s(a, c) ∈ Y := by
  rw [← triIn_image_inl, triIn_triple hab hac hbc]
  simp [ed]

theorem mem_union_of_ctx (Γ : Ctx) {e : Sym2 ℕ} (he : e ∈ Γ.F ∪ Γ.O) :
    ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ Γ.V := by
  rcases mem_union.1 he with h | h
  · exact Γ.hF.1 e h
  · exact Γ.hO.1 e h

theorem mem_biUnion_bun0 {σ : Finset Obj} {e : Sym2 ℕ} :
    e ∈ σ.biUnion bun0 ↔ Sum.inl e ∈ σ := by
  simp only [mem_biUnion]
  constructor
  · rintro ⟨o, ho, he⟩
    rcases o with e' | y
    · simp only [bun0, mem_singleton] at he
      rwa [he]
    · simp [bun0] at he
  · intro h
    exact ⟨Sum.inl e, h, by simp [bun0]⟩

theorem subset_symmDiff_of_subset {Γ : Ctx} {σ : Finset Obj} (hσ : σ ⊆ (init Γ).K) :
    σ.biUnion bun0 ⊆ symmDiff Γ.F Γ.O := by
  intro e he
  rw [mem_biUnion_bun0] at he
  have := hσ he
  simp only [init, mem_image, Sum.inl.injEq] at this
  obtain ⟨e', he', rfl⟩ := this
  exact he'

/-- In the initial state the present set of a configuration is its lift. -/
theorem presSet_init {Γ : Ctx} {σ : Finset Obj} (hσ : σ ⊆ (init Γ).K) :
    presSet Γ (init Γ) σ = (lift Γ (init Γ) σ).image Sum.inl := by
  have hsub := subset_symmDiff_of_subset hσ
  ext o
  rw [mem_presSet]
  rcases o with e | y
  · simp only [lift, init, mem_image, Sum.inl.injEq, exists_eq_right, col, mem_inter,
      decide_eq_true_eq]
    rw [← mem_biUnion_bun0]
    have h1 := @hsub e
    simp only [mem_symmDiff] at h1 ⊢
    by_cases hF : e ∈ Γ.F <;> by_cases hO : e ∈ Γ.O <;> by_cases hs : e ∈ σ.biUnion bun0 <;>
      simp_all
  · simp [init, lift]

/-- In the initial state the side of color `c` is `O` (blue) or `F` (red). -/
theorem sideSet_init (Γ : Ctx) (c : Bool) :
    sideSet Γ (init Γ) c = (if c then Γ.O else Γ.F).image Sum.inl := by
  ext o
  rw [mem_sideSet]
  rcases o with e | y
  · simp only [init, mem_image, Sum.inl.injEq, exists_eq_right, col, mem_inter, mem_symmDiff]
    by_cases hF : e ∈ Γ.F <;> by_cases hO : e ∈ Γ.O <;> cases c <;> simp_all
  · simp [init]

theorem okset_image_init {Γ : Ctx} {Y : Finset (Sym2 ℕ)} (hY : TF2M Γ.V Y) :
    OKset (init Γ) (Y.image Sum.inl) := by
  refine ⟨fun v ↦ ?_, fun t ht hin ↦ ?_, fun p hp ↦ by simp [init] at hp⟩
  · rw [deg_image_inl fun e he ↦ (hY.1 e he).1]
    exact hY.2.1 v
  · simp only [init, trisOf, mem_filter] at ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 ht.2.1
    rw [triIn_image_inl, triple_of_triIn_image hxy hxz hyz] at hin
    exact hY.2.2 x y z hin.1 hin.2.1 hin.2.2

theorem good_init (Γ : Ctx) : Good Γ (init Γ) := by
  intro σ hσ hok
  have hsub := subset_symmDiff_of_subset hσ
  have hY : lift Γ (init Γ) σ ⊆ Γ.F ∪ Γ.O := by
    intro e he
    simp only [lift, mem_symmDiff] at he
    rcases he with ⟨h, -⟩ | ⟨h, -⟩
    · exact mem_union_left _ h
    · exact symmDiff_subset_union (hsub h)
  rw [presSet_init hσ] at hok
  obtain ⟨hdeg, htri, -⟩ := hok
  refine ⟨fun e he ↦ mem_union_of_ctx Γ (hY he), fun v ↦ ?_, fun a b c hab hbc hac ↦ ?_⟩
  · rw [← deg_image_inl fun e he ↦ (mem_union_of_ctx Γ (hY he)).1]
    exact hdeg v
  · have nd : ∀ {x y : ℕ}, s(x, y) ∈ lift Γ (init Γ) σ → x ≠ y := fun h ↦ by
      simpa using (mem_union_of_ctx Γ (hY h)).1
    have hab' := nd hab
    have hbc' := nd hbc
    have hac' := nd hac
    have hV : ∀ {x y : ℕ}, s(x, y) ∈ lift Γ (init Γ) σ → x ∈ Γ.V :=
      fun h ↦ (mem_union_of_ctx Γ (hY h)).2 _ (Sym2.mem_mk_left _ _)
    have ht : ({a, b, c} : Finset ℕ) ∈ (init Γ).L := by
      simp only [init, trisOf, mem_filter, mem_powerset]
      refine ⟨?_, card_triple hab' hac' hbc', ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact List.mem_toFinset.2 (hV hab)
        · exact List.mem_toFinset.2 (hV hbc)
        · exact List.mem_toFinset.2 (hV (Sym2.eq_swap ▸ hac))
      · rw [triple_of_triIn_image hab' hac' hbc']
        exact ⟨hY hab, hY hbc, hY hac⟩
    apply htri _ ht
    rw [triIn_image_inl, triple_of_triIn_image hab' hac' hbc']
    exact ⟨hab, hbc, hac⟩

theorem inv_init (Γ : Ctx) : Inv Γ (init Γ) := by
  refine ⟨good_init Γ, fun c ↦ ?_, ?_, ⟨fun p hp ↦ by simp [init] at hp,
    fun p hp ↦ by simp [init] at hp⟩, ?_, ?_⟩
  · rw [sideSet_init]
    cases c
    · exact okset_image_init Γ.hF
    · exact okset_image_init Γ.hO
  · simp only [init]
    rw [disjoint_image Sum.inl_injective]
    rw [disjoint_left]
    intro e h1 h2
    simp only [mem_inter, mem_symmDiff] at h1 h2
    tauto
  · intro t ht
    have ht' := ht
    simp only [init, trisOf, mem_filter, mem_powerset] at ht'
    refine ⟨ht'.2.1, fun a ha b hb hab ↦ ⟨?_, fun p hp ↦ by simp [init] at hp⟩⟩
    have he := ht'.2.2 a ha b hb hab
    simp only [init, ed, mem_image, Sum.inl.injEq, exists_eq_right, mem_inter, mem_symmDiff]
    rw [mem_union] at he
    tauto
  · refine ⟨fun e _ ↦ rfl, fun o ho ↦ ?_, ?_, ?_, ?_⟩
    · simp only [init, mem_image] at ho
      obtain ⟨e, he, rfl⟩ := ho
      refine ⟨by simp [init, bun0], ?_⟩
      have hle := gainE_le Γ.hw Γ.F
        (mem_union_of_ctx Γ (symmDiff_subset_union he)).2
      simp only [init, bun0, gain, sum_singleton]
      omega
    · intro o₁ ho₁ o₂ ho₂ hne
      simp only [init, coe_image, Set.mem_image, mem_coe] at ho₁ ho₂
      obtain ⟨e₁, -, rfl⟩ := ho₁
      obtain ⟨e₂, -, rfl⟩ := ho₂
      change Disjoint (bun0 (Sum.inl e₁)) (bun0 (Sum.inl e₂))
      simp only [bun0, disjoint_singleton]
      exact fun h ↦ hne (by rw [h])
    · ext e
      simp only [init, mem_biUnion, mem_image]
      constructor
      · rintro ⟨_, ⟨e', he', rfl⟩, he⟩
        simp only [bun0, mem_singleton] at he
        rwa [he]
      · intro he
        exact ⟨Sum.inl e, ⟨e, he, rfl⟩, by simp [bun0]⟩
    · simp only [init]
      exact card_image_le

end GraphicTSP.Weighted
