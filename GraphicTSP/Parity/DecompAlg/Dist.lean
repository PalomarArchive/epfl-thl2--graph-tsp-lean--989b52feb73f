module

public import GraphicTSP.Parity.Decomp.Code
public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Polynomial time of the decomposition: distances

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
searches of `Parity/Decomp/Code.lean`. Vertex numbers are unary (as in `encMGraph`), edge lists
are `encE`, vertex lists `encVs`.

* `encTr`: trees as the pair of their vertex and edge lists (`enc_structure`).
* `ball`: `k` rounds of `reachStep`, whose states are sublists of `W` (`iterate_bounded`).
* `ldist`, `nextOn`: filters and searches over certified tests.
* `descend`: the iterate `descStep^[k + 1] ([], c)` of the step that appends the current vertex and
  moves one step towards `y` (`descend_eq`); its vertices are `c` or vertices of `W`.
* `spath`, `gdist`, `gdistS`, `gpath`, `tdist`, `tpath`, `deg`: compositions.

Each certificate has a composable `@[fun_prop]` form (`ball'`, `ldist'`, …).
-/

@[expose] public section

namespace GraphicTSP.Decomp.Alg

open Turing.MultiTapeTM ComputableInPolyTime ListGraph PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Encodings -/

/-- Encoding of a tree: its vertex list and its edge list. -/
enc_structure encTr : Tr where
  V : encVs, E : encE

/-- An edge list with a vertex list (the parameters of a search). -/
abbrev encGW : EdgeList × List ℕ ↪ List Bool := encPair encE encVs

/-! ### Size helpers -/

theorem length_le_left {β γ : Type} {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool} (p : β × γ) :
    (e₁ p.1).length ≤ (encPair e₁ e₂ p).length := length_le_encPair_left _ _ _

theorem length_le_right {β γ : Type} {e₁ : β ↪ List Bool} {e₂ : γ ↪ List Bool} (p : β × γ) :
    (e₂ p.2).length ≤ (encPair e₁ e₂ p).length := length_le_encPair_right _ _ _

/-! ### Balls -/

theorem reachStep0_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ) × List ℕ ↦ reachStep p.1.1 p.1.2 [] p.2)
    (encPair encGW encVs) encVs :=
  reachStep_polytime.comp (g := fun p : (EdgeList × List ℕ) × List ℕ ↦ ((p.1.1, p.1.2, []), p.2))
    (by polytime)

/-- The input of `ball`. -/
abbrev encBallQ : (EdgeList × List ℕ) × List ℕ × ℕ ↪ List Bool :=
  encPair encGW (encPair encVs encUnary)

theorem ball_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ) × List ℕ × ℕ ↦ ball p.1.1 p.1.2 p.2.1 p.2.2) encBallQ encVs := by
  unfold ball
  refine iterate_bounded (par := fun p : (EdgeList × List ℕ) × List ℕ × ℕ ↦ p.1)
    (count := fun p ↦ p.2.2) (init := fun p ↦ p.1.2.filter fun y ↦ p.2.1.contains y)
    (step := fun (g : EdgeList × List ℕ) R ↦ reachStep g.1 g.2 [] R) (fst _ _) (by polytime)
    (by polytime) reachStep0_polytime (fun p _ R ↦ R.Sublist p.1.2) (fun _ ↦ List.filter_sublist)
    (fun _ _ _ _ _ ↦ List.filter_sublist) 1 1 ?_
  intro p _ R _ hR
  have h1 := length_encVs_le_of_sublist hR
  have h2 : (encVs p.1.2).length ≤ (encGW p.1).length := length_le_right _
  have h3 : (encGW p.1).length ≤ (encBallQ p).length := length_le_left _
  simp only [pow_one, one_mul]
  omega

@[fun_prop] theorem ball' {Γ : α → EdgeList} {W S : α → List ℕ} {k : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hS : ComputableInPolyTime S input encVs) (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun a ↦ ball (Γ a) (W a) (S a) (k a)) input encVs :=
  ball_polytime.comp (g := fun a ↦ ((Γ a, W a), S a, k a)) ((hΓ.prod hW).prod (hS.prod hk))

/-! ### Distances -/

/-- The input of `ldist`. -/
abbrev encDistQ : (EdgeList × List ℕ) × List ℕ × ℕ ↪ List Bool :=
  encPair encGW (encPair encVs encUnary)

theorem ldist_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ) × List ℕ × ℕ ↦ ldist p.1.1 p.1.2 p.2.1 p.2.2) encDistQ
    encUnary := by
  unfold ldist
  polytime

@[fun_prop] theorem ldist' {Γ : α → EdgeList} {W S : α → List ℕ} {y : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hS : ComputableInPolyTime S input encVs) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ ldist (Γ a) (W a) (S a) (y a)) input encUnary :=
  ldist_polytime.comp (g := fun a ↦ ((Γ a, W a), S a, y a)) ((hΓ.prod hW).prod (hS.prod hy))

theorem ldist_le (Γ : EdgeList) (W S : List ℕ) (y : ℕ) : ldist Γ W S y ≤ W.length := by
  unfold ldist
  exact (List.length_filter_le _ _).trans (List.length_range ..).le

/-! ### One step towards `y` -/

/-- The input of `nextOn`. -/
abbrev encNextQ : (EdgeList × List ℕ) × ℕ × ℕ ↪ List Bool :=
  encPair encGW (encPair encUnary encUnary)

theorem nextOn_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ) × ℕ × ℕ ↦ nextOn p.1.1 p.1.2 p.2.1 p.2.2) encNextQ encUnary := by
  unfold nextOn
  polytime

@[fun_prop] theorem nextOn' {Γ : α → EdgeList} {W : α → List ℕ} {y c : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hy : ComputableInPolyTime y input encUnary) (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun a ↦ nextOn (Γ a) (W a) (y a) (c a)) input encUnary :=
  nextOn_polytime.comp (g := fun a ↦ ((Γ a, W a), y a, c a)) ((hΓ.prod hW).prod (hy.prod hc))

theorem nextOn_mem (Γ : EdgeList) (W : List ℕ) (y c : ℕ) :
    nextOn Γ W y c = c ∨ nextOn Γ W y c ∈ W := by
  unfold nextOn
  cases h : (nbrsIn Γ W c).find? fun w ↦ ldist Γ W [y] w + 1 == ldist Γ W [y] c with
  | none => simp
  | some w =>
    right
    exact (mem_nbrsIn.1 (List.mem_of_find?_eq_some h)).1

/-! ### Descending towards `y` -/

/-- One step of `descend`: record the current vertex and move one step towards `y`. -/
def descStep (Γ : EdgeList) (W : List ℕ) (y : ℕ) (s : List ℕ × ℕ) : List ℕ × ℕ :=
  (s.1 ++ [s.2], nextOn Γ W y s.2)

theorem descStep_iterate (Γ : EdgeList) (W : List ℕ) (y : ℕ) :
    ∀ (k : ℕ) (acc : List ℕ) (c : ℕ),
      ((descStep Γ W y)^[k + 1] (acc, c)).1 = acc ++ descend Γ W y k c
  | 0, acc, c => rfl
  | k + 1, acc, c => by
    rw [Function.iterate_succ_apply, descStep_iterate Γ W y k]
    simp [descStep, descend]

/-- `descend` as an iterate. -/
theorem descend_eq (Γ : EdgeList) (W : List ℕ) (y k c : ℕ) :
    descend Γ W y k c = ((descStep Γ W y)^[k + 1] ([], c)).1 := by
  rw [descStep_iterate]; rfl

theorem descStep_polytime : ComputableInPolyTime
    (fun p : ((EdgeList × List ℕ) × ℕ) × List ℕ × ℕ ↦ descStep p.1.1.1 p.1.1.2 p.1.2 p.2)
    (encPair (encPair encGW encUnary) (encPair encVs encUnary)) (encPair encVs encUnary) := by
  unfold descStep
  polytime

/-- The input of `descend`. -/
abbrev encDescQ : (EdgeList × List ℕ) × ℕ × ℕ × ℕ ↪ List Bool :=
  encPair encGW (encPair encUnary (encPair encUnary encUnary))

/-- A vertex list with entries at most `M` and length at most `L`. -/
theorem length_encVs_le' {l : List ℕ} {M L : ℕ} (h : ∀ v ∈ l, v ≤ M) (hl : l.length ≤ L) :
    (encVs l).length ≤ L * (2 * M + 1) :=
  (length_encVs_le l h).trans (Nat.mul_le_mul_right _ hl)

theorem descend_polytime : ComputableInPolyTime
    (fun p : (EdgeList × List ℕ) × ℕ × ℕ × ℕ ↦ descend p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
    encDescQ encVs := by
  simp only [descend_eq]
  refine (fst _ _).comp (iterate_bounded
    (par := fun p : (EdgeList × List ℕ) × ℕ × ℕ × ℕ ↦ (p.1, p.2.1))
    (count := fun p ↦ p.2.2.1 + 1) (init := fun p ↦ (([] : List ℕ), p.2.2.2))
    (step := fun (g : (EdgeList × List ℕ) × ℕ) s ↦ descStep g.1.1 g.1.2 g.2 s)
    (by polytime) (by polytime) (by polytime) descStep_polytime
    (fun p i s ↦ s.1.length = i ∧ (∀ v ∈ s.1, v = p.2.2.2 ∨ v ∈ p.1.2) ∧
      (s.2 = p.2.2.2 ∨ s.2 ∈ p.1.2)) (fun _ ↦ by simp) ?_ 8 2 ?_)
  · rintro p i s - ⟨h1, h2, h3⟩
    refine ⟨by simp [descStep, h1], fun v hv ↦ ?_, ?_⟩
    · simp only [descStep, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact h2 v hv
      · exact h3
    · rcases nextOn_mem p.1.1 p.1.2 p.2.1 s.2 with h | h
      · simpa [descStep, h] using h3
      · exact Or.inr h
  · rintro p i s hi ⟨h1, h2, h3⟩
    set N := (encDescQ p).length
    have hW : (encVs p.1.2).length ≤ N :=
      (length_le_right p.1).trans (length_le_left p)
    have hc : p.2.2.2 ≤ N := by
      have : (encUnary p.2.2.2).length ≤ N :=
        ((length_le_right p.2.2).trans (length_le_right p.2)).trans (length_le_right p)
      simpa using this
    have hk : p.2.2.1 ≤ N := by
      have : (encUnary p.2.2.1).length ≤ N :=
        ((length_le_left p.2.2).trans (length_le_right p.2)).trans (length_le_right p)
      simpa using this
    have hbd : ∀ v, (v = p.2.2.2 ∨ v ∈ p.1.2) → v ≤ N := by
      rintro v (rfl | hv)
      · exact hc
      · exact (le_length_encVs hv).trans hW
    have hl := length_encVs_le' (L := N + 1) (fun v hv ↦ hbd v (h2 v hv)) (by omega)
    have h2' := hbd _ h3
    rw [length_encPair, PolyTime.length_encUnary]
    nlinarith

@[fun_prop] theorem descend' {Γ : α → EdgeList} {W : α → List ℕ} {y k c : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hy : ComputableInPolyTime y input encUnary) (hk : ComputableInPolyTime k input encUnary)
    (hc : ComputableInPolyTime c input encUnary) :
    ComputableInPolyTime (fun a ↦ descend (Γ a) (W a) (y a) (k a) (c a)) input encVs :=
  descend_polytime.comp (g := fun a ↦ ((Γ a, W a), y a, k a, c a))
    ((hΓ.prod hW).prod (hy.prod (hk.prod hc)))

theorem mem_descend {Γ : EdgeList} {W : List ℕ} {y : ℕ} :
    ∀ {k c v : ℕ}, v ∈ descend Γ W y k c → v = c ∨ v ∈ W
  | 0, c, v, h => Or.inl (by simpa [descend] using h)
  | k + 1, c, v, h => by
    simp only [descend, List.mem_cons] at h
    rcases h with rfl | h
    · exact Or.inl rfl
    · rcases mem_descend h with rfl | h
      · exact nextOn_mem Γ W y c
      · exact Or.inr h

theorem length_descend (Γ : EdgeList) (W : List ℕ) (y : ℕ) :
    ∀ k c, (descend Γ W y k c).length = k + 1
  | 0, _ => rfl
  | k + 1, c => by simp [descend, length_descend Γ W y k]

/-! ### Shortest paths and the distances of `G` and of trees -/

@[fun_prop] theorem spath' {Γ : α → EdgeList} {W : α → List ℕ} {x y : α → ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ spath (Γ a) (W a) (x a) (y a)) input encVs := by
  unfold spath
  polytime

theorem mem_spath {Γ : EdgeList} {W : List ℕ} {x y v : ℕ} (h : v ∈ spath Γ W x y) :
    v = x ∨ v ∈ W :=
  mem_descend h

theorem length_spath (Γ : EdgeList) (W : List ℕ) (x y : ℕ) :
    (spath Γ W x y).length ≤ W.length + 1 := by
  unfold spath
  rw [length_descend]
  have := ldist_le Γ W [y] x
  omega

@[fun_prop] theorem gdist' {G : α → MGraph} {x y : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ gdist (G a) (x a) (y a)) input encUnary := by
  unfold gdist
  polytime

@[fun_prop] theorem gdistS' {G : α → MGraph} {S : α → List ℕ} {y : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hS : ComputableInPolyTime S input encVs)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ gdistS (G a) (S a) (y a)) input encUnary := by
  unfold gdistS
  polytime

@[fun_prop] theorem gpath' {G : α → MGraph} {x y : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hx : ComputableInPolyTime x input encUnary)
    (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ gpath (G a) (x a) (y a)) input encVs := by
  unfold gpath
  polytime

@[fun_prop] theorem tdist' {G : α → MGraph} {E : α → EdgeList} {x y : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hE : ComputableInPolyTime E input encE)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ tdist (G a) (E a) (x a) (y a)) input encUnary := by
  unfold tdist
  polytime

@[fun_prop] theorem tpath' {G : α → MGraph} {E : α → EdgeList} {x y : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hE : ComputableInPolyTime E input encE)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a ↦ tpath (G a) (E a) (x a) (y a)) input encVs := by
  unfold tpath
  polytime

@[fun_prop] theorem deg' {G : α → MGraph} {E : α → EdgeList} {v : α → ℕ}
    (hG : ComputableInPolyTime G input encMGraph) (hE : ComputableInPolyTime E input encE)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun a ↦ deg (G a) (E a) (v a)) input encUnary := by
  unfold deg
  polytime

end GraphicTSP.Decomp.Alg
