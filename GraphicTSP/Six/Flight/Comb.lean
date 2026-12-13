module

public import GraphicTSP.Six.Flight.Defs

/-!
# The path lemma: the comb measure (§10.3, Lemma 10.8)

Finite weighted sums over walks and comb maps, for a symmetric stochastic matrix `P` with
nonnegative entries (`SymStoch P`; the walk matrix `walkP` is one).

* Walk lemmas: `walkWt_cons`, `walkWt_snoc`; `sum_walkWt_cons_at` (the endpoint law of a walk
  from a fixed vertex is `P^t`), `sum_walkWt_cons_at₂` (two times on one walk);
  `sum_walkWt_two_sided`, the joint law of a vertex of a walk with uniform start and the two
  pieces of the walk around it (two independent walks from that vertex: no reversibility argument
  is needed since `P` is symmetric); `sum_walkWt_at₂`, the law of two times of such a walk.
* `sum_combWt` (Lemma 10.8(a)): the comb weights sum to one; `combWt_nonneg`.
* `sum_combWt_mul_mul` (Lemma 10.8(b)):
  `Σ_φ wt φ · g(φ a) h(φ b) = |V|⁻¹ Σ_{u,w} g u P^{d(a,b)}(u,w) h w`, and the pair marginal
  `sum_combWt_eq` (`Σ_φ wt φ [φ a = φ b] = |V|⁻¹ Σ_u P^{d(a,b)}(u,u)`).
* `sum_combWt_spider` (Lemma 10.8(c)): the marginal of a comb map on the spider around fork `k` has
  weight `spWt`.
* `spWt_perm`, `sum_spWt_perm` (Lemma 10.8(d)): the spider weight is symmetric in the legs.
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A symmetric stochastic matrix with nonnegative entries. -/
structure SymStoch (P : Matrix V V ℝ) : Prop where
  symm : ∀ x y, P x y = P y x
  row : ∀ x, ∑ y, P x y = 1
  nonneg : ∀ x y, 0 ≤ P x y

variable {P : Matrix V V ℝ}

namespace SymStoch

omit [DecidableEq V] in
lemma col (hP : SymStoch P) (y : V) : ∑ x, P x y = 1 := by
  simp_rw [hP.symm _ y]; exact hP.row y

lemma pow_symm (hP : SymStoch P) (j : ℕ) (x y : V) : (P ^ j) x y = (P ^ j) y x := by
  have : Pᵀ = P := by ext a b; exact hP.symm b a
  have h := congrFun (congrFun (Matrix.transpose_pow P j) x) y
  rw [this] at h
  simpa [Matrix.transpose_apply] using h.symm

lemma pow_row (hP : SymStoch P) (j : ℕ) (x : V) : ∑ y, (P ^ j) x y = 1 := by
  induction j with
  | zero => simp [Matrix.one_apply]
  | succ j ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP.row, mul_one]
    exact ih

lemma pow_col (hP : SymStoch P) (j : ℕ) (y : V) : ∑ x, (P ^ j) x y = 1 := by
  simp_rw [hP.pow_symm j _ y]; exact hP.pow_row j y

lemma pow_nonneg (hP : SymStoch P) (j : ℕ) (x y : V) : 0 ≤ (P ^ j) x y := by
  induction j generalizing y with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ j ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih z) (hP.nonneg z y)

end SymStoch

lemma pow_add_apply (a b : ℕ) (u w : V) :
    ∑ v, (P ^ a) u v * (P ^ b) v w = (P ^ (a + b)) u w := by
  rw [pow_add, Matrix.mul_apply]

/-! ### Walks -/

/-- The vertex at time `p` of a walk (its last vertex after the end). -/
def walkAt {n : ℕ} (x : Fin (n + 1) → V) (p : ℕ) : V := x ⟨min p n, by omega⟩

omit [Fintype V] [DecidableEq V] in
@[simp] lemma walkAt_cons_zero {n : ℕ} (a : V) (x : Fin (n + 1) → V) :
    walkAt (Fin.cons a x : Fin (n + 2) → V) 0 = a := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma walkAt_cons_succ {n : ℕ} (a : V) (x : Fin (n + 1) → V) (p : ℕ) :
    walkAt (Fin.cons a x : Fin (n + 2) → V) (p + 1) = walkAt x p := by
  have : min (p + 1) (n + 1) = min p n + 1 := by omega
  simp only [walkAt, this]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma walkAt_snoc {n : ℕ} (x : Fin (n + 1) → V) (a : V) {p : ℕ} (hp : p ≤ n) :
    walkAt (Fin.snoc x a : Fin (n + 2) → V) p = walkAt x p := by
  simp only [walkAt, Fin.snoc]
  have h1 : min p (n + 1) = p := by omega
  have h2 : min p n = p := by omega
  simp [h1, h2, show p < n + 1 by omega]

omit [Fintype V] [DecidableEq V] in
lemma walkAt_of_lt {n : ℕ} (x : Fin (n + 1) → V) (i : Fin (n + 1)) : walkAt x i = x i := by
  simp only [walkAt]
  congr
  omega

omit [Fintype V] [DecidableEq V] in
lemma walkAt_cons_fin {n : ℕ} (r : V) (c : Fin n → V) (s : Fin n) :
    walkAt (Fin.cons r c : Fin (n + 1) → V) (s + 1) = c s := by
  rcases n with _ | n
  · exact s.elim0
  · rw [walkAt_cons_succ, walkAt_of_lt]

omit [Fintype V] [DecidableEq V] in
lemma walkWt_cons {n : ℕ} (a : V) (w : Fin (n + 1) → V) :
    walkWt P (Fin.cons a w : Fin (n + 2) → V) = P a (w 0) * walkWt P w := by
  simp only [walkWt, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    ← Fin.succ_castSucc]

omit [Fintype V] [DecidableEq V] in
lemma walkWt_snoc {n : ℕ} (w : Fin (n + 1) → V) (a : V) :
    walkWt P (Fin.snoc w a : Fin (n + 2) → V) = walkWt P w * P (w (Fin.last n)) a := by
  simp only [walkWt, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last,
    Fin.snoc_last]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma walkWt_zero (w : Fin 1 → V) : walkWt P w = 1 := by
  simp [walkWt]

omit [DecidableEq V] in
lemma walkWt_nonneg (hP : SymStoch P) {n : ℕ} (w : Fin (n + 1) → V) : 0 ≤ walkWt P w :=
  Finset.prod_nonneg fun _ _ ↦ hP.nonneg _ _

/-- Sum over `Fin (n + 1) → β` by the first value. -/
lemma sum_cons {β : Type} [Fintype β] {n : ℕ} (F : (Fin (n + 1) → β) → ℝ) :
    ∑ x, F x = ∑ a, ∑ y : Fin n → β, F (Fin.cons a y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ β) _ _ fun _ ↦ rfl).symm

/-- Sum over `Fin (n + 1) → β` by the last value. -/
lemma sum_snoc {β : Type} [Fintype β] {n : ℕ} (F : (Fin (n + 1) → β) → ℝ) :
    ∑ x, F x = ∑ y : Fin n → β, ∑ a, F (Fin.snoc y a) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv fun _ ↦ β) _ _ fun _ ↦ rfl).symm

omit [DecidableEq V] in
/-- A walk from `r` has total weight one. -/
theorem sum_walkWt_cons (hP : SymStoch P) (r : V) :
    ∀ ℓ : ℕ, ∑ c : Fin ℓ → V, walkWt P (Fin.cons r c : Fin (ℓ + 1) → V) = 1 := by
  classical
  intro ℓ
  induction ℓ generalizing r with
  | zero => simp
  | succ ℓ ih =>
    rw [sum_cons]
    simp_rw [walkWt_cons, Fin.cons_zero, ← Finset.mul_sum, ih, mul_one]
    exact hP.row r

/-- **The law of a walk from `r`** at time `t`: `Σ_c wt(r c) h(c_t) = Σ_w P^t(r, w) h w`. -/
theorem sum_walkWt_cons_at (hP : SymStoch P) (r : V) (h : V → ℝ) :
    ∀ (ℓ t : ℕ), t ≤ ℓ → ∑ c : Fin ℓ → V, walkWt P (Fin.cons r c : Fin (ℓ + 1) → V) *
      h (walkAt (Fin.cons r c : Fin (ℓ + 1) → V) t) = ∑ w, (P ^ t) r w * h w := by
  intro ℓ
  induction ℓ generalizing r with
  | zero =>
    intro t ht
    obtain rfl : t = 0 := by omega
    simp [Matrix.one_apply, walkAt]
  | succ ℓ ih =>
    intro t ht
    rcases t with _ | t
    · simp only [walkAt_cons_zero, ← Finset.sum_mul, sum_walkWt_cons hP, one_mul, pow_zero,
        Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · rw [sum_cons]
      simp_rw [walkWt_cons, Fin.cons_zero, walkAt_cons_succ, mul_assoc, ← Finset.mul_sum]
      simp_rw [ih _ t (by omega), Finset.mul_sum, pow_succ', Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Two times `s ≤ t` of a walk from `r`. -/
theorem sum_walkWt_cons_at₂ (hP : SymStoch P) (g h : V → ℝ) :
    ∀ (ℓ s t : ℕ) (r : V), s ≤ t → t ≤ ℓ → ∑ c : Fin ℓ → V,
      walkWt P (Fin.cons r c : Fin (ℓ + 1) → V) *
        (g (walkAt (Fin.cons r c : Fin (ℓ + 1) → V) s) *
          h (walkAt (Fin.cons r c : Fin (ℓ + 1) → V) t)) =
      ∑ u, ∑ w, (P ^ s) r u * g u * (P ^ (t - s)) u w * h w := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro s t r hs ht
    obtain rfl : t = 0 := by omega
    obtain rfl : s = 0 := by omega
    simp [Matrix.one_apply, walkAt]
  | succ ℓ ih =>
    intro s t r hs ht
    rcases s with _ | s
    · simp only [walkAt_cons_zero, Nat.sub_zero]
      simp_rw [mul_left_comm _ (g r), ← Finset.mul_sum, sum_walkWt_cons_at hP r h (ℓ + 1) t ht]
      conv_rhs => rw [Finset.sum_eq_single r (fun u _ hu ↦ by simp [Ne.symm hu])
        (by simp)]
      simp [Finset.mul_sum, mul_assoc]
    · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [sum_cons]
      simp_rw [walkWt_cons, Fin.cons_zero, walkAt_cons_succ, mul_assoc, ← Finset.mul_sum]
      simp_rw [ih s t _ (by omega) (by omega), Nat.add_sub_add_right, Finset.mul_sum,
        pow_succ', Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Fintype V] [DecidableEq V] in
lemma cons_last_eq {n f : ℕ} (x : Fin (n + 1) → V) (hf : f ≤ n) :
    (Fin.cons (walkAt x f) (fun s : Fin f ↦ walkAt x (f - ((s : ℕ) + 1))) :
      Fin (f + 1) → V) (Fin.last f) = x 0 := by
  rcases f with _ | f
  · simp only [Fin.last_zero, Fin.cons_zero, walkAt]
    congr
  · rw [show (Fin.last (f + 1)) = (Fin.last f).succ from rfl, Fin.cons_succ]
    simp only [Fin.val_last, Nat.sub_self, walkAt]
    congr

omit [DecidableEq V] in
/-- **Two-sided marginal.** Summed over all walks (uniform start), the vertex at time `f`, the
`ℓ₁` vertices before it read backward, and the `ℓ₂` vertices after it have the law of a root and
two independent walks from it. -/
theorem sum_walkWt_two_sided (hP : SymStoch P) :
    ∀ (n f ℓ₁ ℓ₂ : ℕ), ℓ₁ ≤ f → f + ℓ₂ ≤ n → ∀ G : V → (Fin ℓ₁ → V) → (Fin ℓ₂ → V) → ℝ,
      ∑ x : Fin (n + 1) → V, walkWt P x * G (walkAt x f)
          (fun s ↦ walkAt x (f - ((s : ℕ) + 1))) (fun s ↦ walkAt x (f + ((s : ℕ) + 1))) =
        ∑ r, ∑ b : Fin ℓ₁ → V, ∑ c : Fin ℓ₂ → V,
          walkWt P (Fin.cons r b : Fin (ℓ₁ + 1) → V) *
            walkWt P (Fin.cons r c : Fin (ℓ₂ + 1) → V) * G r b c := by
  classical
  intro n
  induction n with
  | zero =>
    intro f ℓ₁ ℓ₂ h1 h2 G
    obtain rfl : f = 0 := by omega
    obtain rfl : ℓ₁ = 0 := by omega
    obtain rfl : ℓ₂ = 0 := by omega
    rw [sum_cons]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Fintype.sum_unique, walkWt_zero, one_mul]
    congr 1
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  | succ n ih =>
    intro f ℓ₁ ℓ₂ h1 h2 G
    by_cases hlt : f + ℓ₂ ≤ n
    · -- strip the last vertex
      rw [sum_snoc]
      have key : ∀ (x : Fin (n + 1) → V) (a : V),
          walkWt P (Fin.snoc x a : Fin (n + 2) → V) *
            G (walkAt (Fin.snoc x a : Fin (n + 2) → V) f)
              (fun s ↦ walkAt (Fin.snoc x a : Fin (n + 2) → V) (f - ((s : ℕ) + 1)))
              (fun s ↦ walkAt (Fin.snoc x a : Fin (n + 2) → V) (f + ((s : ℕ) + 1))) =
          P (x (Fin.last n)) a * (walkWt P x * G (walkAt x f)
            (fun s ↦ walkAt x (f - ((s : ℕ) + 1))) (fun s ↦ walkAt x (f + ((s : ℕ) + 1)))) := by
        intro x a
        rw [walkWt_snoc, walkAt_snoc x a (by omega)]
        have hb : (fun s : Fin ℓ₁ ↦ walkAt (Fin.snoc x a : Fin (n + 2) → V)
            (f - ((s : ℕ) + 1))) = fun s : Fin ℓ₁ ↦ walkAt x (f - ((s : ℕ) + 1)) :=
          funext fun s ↦ walkAt_snoc x a (by omega)
        have hc : (fun s : Fin ℓ₂ ↦ walkAt (Fin.snoc x a : Fin (n + 2) → V)
            (f + ((s : ℕ) + 1))) = fun s : Fin ℓ₂ ↦ walkAt x (f + ((s : ℕ) + 1)) :=
          funext fun s ↦ walkAt_snoc x a (by omega)
        rw [hb, hc]
        ring
      simp_rw [key, ← Finset.sum_mul, hP.row, one_mul]
      exact ih f ℓ₁ ℓ₂ h1 hlt G
    · by_cases hf : ℓ₁ < f
      · -- strip the first vertex
        obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
        rw [sum_cons]
        have key : ∀ (a : V) (x : Fin (n + 1) → V),
            walkWt P (Fin.cons a x : Fin (n + 2) → V) *
              G (walkAt (Fin.cons a x : Fin (n + 2) → V) (f + 1))
                (fun s ↦ walkAt (Fin.cons a x : Fin (n + 2) → V) (f + 1 - ((s : ℕ) + 1)))
                (fun s ↦ walkAt (Fin.cons a x : Fin (n + 2) → V) (f + 1 + ((s : ℕ) + 1))) =
            P a (x 0) * (walkWt P x * G (walkAt x f)
              (fun s ↦ walkAt x (f - ((s : ℕ) + 1))) (fun s ↦ walkAt x (f + ((s : ℕ) + 1)))) := by
          intro a x
          rw [walkWt_cons, walkAt_cons_succ]
          have hb : (fun s : Fin ℓ₁ ↦ walkAt (Fin.cons a x : Fin (n + 2) → V)
              (f + 1 - ((s : ℕ) + 1))) = fun s : Fin ℓ₁ ↦ walkAt x (f - ((s : ℕ) + 1)) :=
            funext fun s ↦ by
              rw [show f + 1 - ((s : ℕ) + 1) = f - ((s : ℕ) + 1) + 1 by omega, walkAt_cons_succ]
          have hc : (fun s : Fin ℓ₂ ↦ walkAt (Fin.cons a x : Fin (n + 2) → V)
              (f + 1 + ((s : ℕ) + 1))) = fun s : Fin ℓ₂ ↦ walkAt x (f + ((s : ℕ) + 1)) :=
            funext fun s ↦ by
              rw [show f + 1 + ((s : ℕ) + 1) = f + ((s : ℕ) + 1) + 1 by omega, walkAt_cons_succ]
          rw [hb, hc]
          ring
        simp_rw [key]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hP.col, one_mul]
        exact ih f ℓ₁ ℓ₂ (by omega) (by omega) G
      · obtain rfl : ℓ₁ = f := by omega
        rcases ℓ₁ with _ | f
        · -- no backward piece: the walk is the forward piece
          obtain rfl : ℓ₂ = n + 1 := by omega
          rw [sum_cons]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          conv_rhs => rw [Fintype.sum_unique]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [walkWt_zero, one_mul, walkAt_cons_zero]
          have e1 : (fun s : Fin 0 ↦ walkAt (Fin.cons r c : Fin (n + 2) → V)
              (0 - ((s : ℕ) + 1))) = default := Subsingleton.elim _ _
          have e2 : (fun s : Fin (n + 1) ↦ walkAt (Fin.cons r c : Fin (n + 2) → V)
              (0 + ((s : ℕ) + 1))) = c := funext fun s ↦ by rw [zero_add, walkAt_cons_fin]
          rw [e1, e2]
        · -- the backward piece grows by its first vertex
          rw [sum_cons]
          have key : ∀ (a : V) (x : Fin (n + 1) → V),
              walkWt P (Fin.cons a x : Fin (n + 2) → V) *
                G (walkAt (Fin.cons a x : Fin (n + 2) → V) (f + 1))
                  (fun s ↦ walkAt (Fin.cons a x : Fin (n + 2) → V) (f + 1 - ((s : ℕ) + 1)))
                  (fun s ↦ walkAt (Fin.cons a x : Fin (n + 2) → V) (f + 1 + ((s : ℕ) + 1))) =
              walkWt P x * (P a ((Fin.cons (walkAt x f)
                  (fun s : Fin f ↦ walkAt x (f - ((s : ℕ) + 1))) : Fin (f + 1) → V) (Fin.last f)) *
                G (walkAt x f) (Fin.snoc (fun s : Fin f ↦ walkAt x (f - ((s : ℕ) + 1))) a)
                  (fun s ↦ walkAt x (f + ((s : ℕ) + 1)))) := by
            intro a x
            rw [walkWt_cons, walkAt_cons_succ, cons_last_eq x (by omega)]
            have hb : (fun s : Fin (f + 1) ↦ walkAt (Fin.cons a x : Fin (n + 2) → V)
                (f + 1 - ((s : ℕ) + 1))) =
                Fin.snoc (fun s : Fin f ↦ walkAt x (f - ((s : ℕ) + 1))) a := by
              funext s
              rcases Fin.eq_castSucc_or_eq_last s with ⟨s, rfl⟩ | rfl
              · rw [Fin.snoc_castSucc, Fin.val_castSucc,
                  show f + 1 - ((s : ℕ) + 1) = f - ((s : ℕ) + 1) + 1 by omega, walkAt_cons_succ]
              · rw [Fin.snoc_last, Fin.val_last, Nat.sub_self, walkAt_cons_zero]
            have hc : (fun s : Fin ℓ₂ ↦ walkAt (Fin.cons a x : Fin (n + 2) → V)
                (f + 1 + ((s : ℕ) + 1))) = fun s : Fin ℓ₂ ↦ walkAt x (f + ((s : ℕ) + 1)) :=
              funext fun s ↦ by
                rw [show f + 1 + ((s : ℕ) + 1) = f + ((s : ℕ) + 1) + 1 by omega,
                  walkAt_cons_succ]
            rw [hb, hc]
            ring
          simp_rw [key]
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          rw [ih f f ℓ₂ le_rfl (by omega) (fun (r : V) (b : Fin f → V) (c : Fin ℓ₂ → V) ↦
            ∑ a, P a ((Fin.cons r b : Fin (f + 1) → V) (Fin.last f)) * G r (Fin.snoc b a) c)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [sum_snoc]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Fin.cons_snoc_eq_snoc_cons, walkWt_snoc, hP.symm a]
          ring

omit [Fintype V] [DecidableEq V] in
lemma walkAt_cons_eq {ℓ : ℕ} (r : V) (c : Fin ℓ → V) (x : ℕ → V) (hr : r = x 0)
    (hc : ∀ s : Fin ℓ, c s = x (s + 1)) {t : ℕ} (ht : t ≤ ℓ) :
    walkAt (Fin.cons r c : Fin (ℓ + 1) → V) t = x t := by
  rcases t with _ | t
  · simp [walkAt, hr]
  · rw [walkAt_cons_fin r c ⟨t, by omega⟩, hc]

lemma sum_pow_mul_sum (a b : ℕ) (u : V) (h : V → ℝ) :
    ∑ v, (P ^ a) u v * ∑ w, (P ^ b) v w * h w = ∑ w, (P ^ (a + b)) u w * h w := by
  simp_rw [Finset.mul_sum, ← pow_add_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Two times of a walk with uniform start**: `Σ_x wt x · g(x_i) h(x_j)` is the bilinear form of
`P^{|i − j|}`. -/
theorem sum_walkWt_at₂ (hP : SymStoch P) (g h : V → ℝ) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ∑ x : Fin (n + 1) → V, walkWt P x * (g (walkAt x i) * h (walkAt x j)) =
      ∑ u, ∑ w, g u * (P ^ Nat.dist i j) u w * h w := by
  wlog hij : i ≤ j generalizing g h i j
  · have := this h g hj hi (by omega)
    rw [Nat.dist_comm]
    simp_rw [mul_comm (g _) (h _)]
    rw [this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [hP.pow_symm]
    ring
  have key := sum_walkWt_two_sided hP n i 0 (j - i) (Nat.zero_le _) (by omega)
    (fun r _ c ↦ g r * h (walkAt (Fin.cons r c : Fin (j - i + 1) → V) (j - i)))
  have hx : ∀ x : Fin (n + 1) → V, walkAt (Fin.cons (walkAt x i)
      (fun s : Fin (j - i) ↦ walkAt x (i + ((s : ℕ) + 1))) : Fin (j - i + 1) → V) (j - i) =
      walkAt x j := by
    intro x
    rw [walkAt_cons_eq _ _ (fun t ↦ walkAt x (i + t)) (by simp) (fun s ↦ rfl) le_rfl]
    congr 1
    omega
  simp only [hx] at key
  rw [key, Nat.dist_eq_sub_of_le hij]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Fintype.sum_unique, walkWt_zero, one_mul]
  simp_rw [mul_left_comm _ (g r), ← Finset.mul_sum,
    sum_walkWt_cons_at hP r h (j - i) (j - i) le_rfl, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [DecidableEq V] in
/-- The vertex at a time `i` of a walk with uniform start is uniform. -/
theorem sum_walkWt_at (hP : SymStoch P) (g : V → ℝ) {n i : ℕ} (hi : i ≤ n) :
    ∑ x : Fin (n + 1) → V, walkWt P x * g (walkAt x i) = ∑ u, g u := by
  classical
  have := sum_walkWt_at₂ hP g (fun _ ↦ 1) hi hi
  simp only [mul_one, Nat.dist_self, pow_zero, Matrix.one_apply] at this
  rw [this]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

lemma sum_bil_symm (d : ℕ) (hP : SymStoch P) (g h : V → ℝ) :
    ∑ u, ∑ w, g u * (P ^ d) u w * h w = ∑ u, ∑ w, h u * (P ^ d) u w * g w := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [hP.pow_symm]
  ring

/-! ### The comb: decomposition into the main walk and the arms -/

section Comb

variable {T m : ℕ}

/-- The comb map with main walk `x` and arms `y`. -/
def combOf (x : Fin (combLen T m + 1) → V) (y : Fin m → Fin (2 * T) → V) : CombV T m → V :=
  Sum.elim x fun p ↦ y p.1 p.2

/-- The main walk of a comb map. -/
def mainOf (φ : CombV T m → V) : Fin (combLen T m + 1) → V := fun p ↦ φ (.inl p)

omit [Fintype V] [DecidableEq V] in
@[simp] lemma mainOf_combOf (x : Fin (combLen T m + 1) → V) (y : Fin m → Fin (2 * T) → V) :
    mainOf (combOf x y) = x := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma combOf_inr (x : Fin (combLen T m + 1) → V) (y : Fin m → Fin (2 * T) → V)
    (k : Fin m) (s : Fin (2 * T)) : combOf x y (.inr (k, s)) = y k s := rfl

omit [Fintype V] [DecidableEq V] in
lemma apply_main (φ : CombV T m → V) (p : ℕ) :
    φ (CombV.main p) = walkAt (mainOf φ) p := rfl

omit [Fintype V] [DecidableEq V] in
lemma apply_forkV (φ : CombV T m → V) (k : Fin m) :
    φ (CombV.forkV k) = walkAt (mainOf φ) (fork T k) := by
  simp only [walkAt, mainOf, CombV.forkV, min_eq_left (fork_le k)]

omit [Fintype V] [DecidableEq V] in
lemma forkV_eq_main (k : Fin m) : (CombV.forkV k : CombV T m) = CombV.main (fork T k) := by
  simp only [CombV.forkV, CombV.main, min_eq_left (fork_le k)]

omit [DecidableEq V] in
lemma sum_comb (F : (CombV T m → V) → ℝ) :
    ∑ φ, F φ = ∑ x : Fin (combLen T m + 1) → V, ∑ y : Fin m → Fin (2 * T) → V,
      F (combOf x y) := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin (combLen T m + 1) → V) × (Fin m → Fin (2 * T) → V) ≃ (CombV T m → V) :=
    ((Equiv.refl _).prodCongr (Equiv.curry _ _ _).symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm
  exact (Fintype.sum_equiv e _ _ fun p ↦ rfl).symm

/-- The weight of the arms of a comb map, from the vertices `r k` of the main walk. -/
noncomputable def armsWt {T m : ℕ} (P : Matrix V V ℝ) (r : Fin m → V)
    (y : Fin m → Fin (2 * T) → V) : ℝ :=
  ∏ k : Fin m, walkWt P (Fin.cons (r k) (y k) : Fin (2 * T + 1) → V)

omit [DecidableEq V] in
lemma combWt_combOf (x : Fin (combLen T m + 1) → V) (y : Fin m → Fin (2 * T) → V) :
    combWt P (combOf x y) = (Fintype.card V : ℝ)⁻¹ * walkWt P x *
      armsWt P (fun k ↦ walkAt x (fork T k)) y := by
  simp only [combWt, armsWt, apply_forkV]
  rfl

omit [DecidableEq V] in
lemma sum_armsWt_mul (r : Fin m → V) (h : Fin m → (Fin (2 * T) → V) → ℝ) :
    ∑ y : Fin m → Fin (2 * T) → V, ∏ k : Fin m,
      (walkWt P (Fin.cons (r k) (y k) : Fin (2 * T + 1) → V) * h k (y k)) =
      ∏ k : Fin m, ∑ z : Fin (2 * T) → V,
        walkWt P (Fin.cons (r k) z : Fin (2 * T + 1) → V) * h k z :=
  (Fintype.prod_sum (κ := fun _ ↦ Fin (2 * T) → V)
    (fun k z ↦ walkWt P (Fin.cons (r k) z : Fin (2 * T + 1) → V) * h k z)).symm

omit [DecidableEq V] in
lemma sum_armsWt (hP : SymStoch P) (r : Fin m → V) :
    ∑ y : Fin m → Fin (2 * T) → V, armsWt P r y = 1 := by
  classical
  have := sum_armsWt_mul (P := P) (T := T) r (fun _ _ ↦ 1)
  simp only [mul_one] at this
  simp only [armsWt]
  rw [this]
  simp [sum_walkWt_cons hP]

omit [DecidableEq V] in
lemma sum_armsWt_at (hP : SymStoch P) (r : Fin m → V) (k₀ : Fin m)
    (F : (Fin (2 * T) → V) → ℝ) :
    ∑ y : Fin m → Fin (2 * T) → V, armsWt P r y * F (y k₀) =
      ∑ z, walkWt P (Fin.cons (r k₀) z : Fin (2 * T + 1) → V) * F z := by
  classical
  have h1 : ∀ y : Fin m → Fin (2 * T) → V, armsWt P r y * F (y k₀) =
      ∏ k : Fin m, (walkWt P (Fin.cons (r k) (y k) : Fin (2 * T + 1) → V) *
        if k = k₀ then F (y k) else 1) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k₀]
    simp [armsWt]
  simp_rw [h1]
  rw [sum_armsWt_mul r (fun k z ↦ if k = k₀ then F z else 1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀)]
  rw [Finset.prod_eq_one fun k hk ↦ by simp [Finset.ne_of_mem_erase hk, sum_walkWt_cons hP]]
  simp

omit [DecidableEq V] in
lemma sum_armsWt_at₂ (hP : SymStoch P) (r : Fin m → V) {k₀ k₁ : Fin m} (hk : k₀ ≠ k₁)
    (F G : (Fin (2 * T) → V) → ℝ) :
    ∑ y : Fin m → Fin (2 * T) → V, armsWt P r y * (F (y k₀) * G (y k₁)) =
      (∑ z, walkWt P (Fin.cons (r k₀) z : Fin (2 * T + 1) → V) * F z) *
        ∑ z, walkWt P (Fin.cons (r k₁) z : Fin (2 * T + 1) → V) * G z := by
  classical
  have h1 : ∀ y : Fin m → Fin (2 * T) → V, armsWt P r y * (F (y k₀) * G (y k₁)) =
      ∏ k : Fin m, (walkWt P (Fin.cons (r k) (y k) : Fin (2 * T + 1) → V) *
        ((if k = k₀ then F (y k) else 1) * if k = k₁ then G (y k) else 1)) := by
    intro y
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ k₀,
      Finset.prod_ite_eq' Finset.univ k₁]
    simp [armsWt]
  simp_rw [h1]
  rw [sum_armsWt_mul r (fun k z ↦ (if k = k₀ then F z else 1) * if k = k₁ then G z else 1),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hk.symm, Finset.mem_univ k₁⟩)]
  rw [Finset.prod_eq_one fun k hk ↦ by
    simp [Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk),
      sum_walkWt_cons hP]]
  simp [hk, hk.symm]

omit [DecidableEq V] in
lemma sum_comb_main (hP : SymStoch P) (F : (Fin (combLen T m + 1) → V) → ℝ) :
    ∑ φ : CombV T m → V, combWt P φ * F (mainOf φ) =
      (Fintype.card V : ℝ)⁻¹ * ∑ x, walkWt P x * F x := by
  classical
  rw [sum_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [combWt_combOf]
  have : ∀ y : Fin m → Fin (2 * T) → V, (Fintype.card V : ℝ)⁻¹ * walkWt P x *
      armsWt P (fun k ↦ walkAt x (fork T k)) y * F (mainOf (combOf x y)) =
      ((Fintype.card V : ℝ)⁻¹ * (walkWt P x * F x)) *
        armsWt P (fun k ↦ walkAt x (fork T k)) y := fun y ↦ by
    rw [mainOf_combOf]; ring
  simp_rw [this, ← Finset.mul_sum, sum_armsWt hP, mul_one]

omit [DecidableEq V] in
lemma sum_comb_arm (hP : SymStoch P) (k : Fin m)
    (F : (Fin (combLen T m + 1) → V) → (Fin (2 * T) → V) → ℝ) :
    ∑ φ : CombV T m → V, combWt P φ * F (mainOf φ) (fun s ↦ φ (.inr (k, s))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ x, walkWt P x *
        ∑ z, walkWt P (Fin.cons (walkAt x (fork T k)) z : Fin (2 * T + 1) → V) * F x z := by
  classical
  rw [sum_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [combWt_combOf]
  rw [← sum_armsWt_at hP (fun k ↦ walkAt x (fork T k)) k (F x), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [mainOf_combOf, combOf_inr]
  ring

omit [DecidableEq V] in
lemma sum_comb_arm₂ (hP : SymStoch P) {k k' : Fin m} (hk : k ≠ k')
    (A : (Fin (combLen T m + 1) → V) → ℝ) (G H : (Fin (2 * T) → V) → ℝ) :
    ∑ φ : CombV T m → V, combWt P φ * (A (mainOf φ) *
      (G (fun s ↦ φ (.inr (k, s))) * H (fun s ↦ φ (.inr (k', s))))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ x, walkWt P x * (A x *
        ((∑ z, walkWt P (Fin.cons (walkAt x (fork T k)) z : Fin (2 * T + 1) → V) * G z) *
          ∑ z, walkWt P (Fin.cons (walkAt x (fork T k')) z : Fin (2 * T + 1) → V) * H z)) := by
  classical
  rw [sum_comb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [combWt_combOf]
  rw [← sum_armsWt_at₂ hP (fun k ↦ walkAt x (fork T k)) hk G H, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [mainOf_combOf, combOf_inr]
  ring

/-! ### Total weight and pair marginals (Lemma 10.8(a), (b)) -/

omit [Fintype V] [DecidableEq V] in
lemma apply_inl (φ : CombV T m → V) (i : Fin (combLen T m + 1)) :
    φ (.inl i) = walkAt (mainOf φ) i := (walkAt_of_lt (mainOf φ) i).symm

lemma combDist_comm (a b : CombV T m) : combDist a b = combDist b a := by
  unfold combDist
  split_ifs with h1 h2 h2
  · exact Nat.dist_comm _ _
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [Nat.dist_comm a.pos]; ring

lemma combDist_inl_inl (i j : Fin (combLen T m + 1)) :
    combDist (T := T) (m := m) (.inl i) (.inl j) = Nat.dist i j := by
  simp only [combDist, CombV.pos, CombV.dep]
  split_ifs with h <;> simp [h]

lemma combDist_inl_inr (i : Fin (combLen T m + 1)) (k : Fin m) (s : Fin (2 * T)) :
    combDist (.inl i) (.inr (k, s)) = Nat.dist i (fork T k) + (s + 1) := by
  by_cases h : (i : ℕ) = fork T k
  · simp [combDist, CombV.pos, CombV.dep, h, Nat.dist]
  · simp only [combDist, CombV.pos, CombV.dep, h, ite_false]
    ring

lemma combDist_inr_inr (k : Fin m) (s s' : Fin (2 * T)) :
    combDist (.inr (k, s)) (.inr (k, s')) = Nat.dist s s' := by
  simp only [combDist, CombV.pos, CombV.dep, ite_true]
  simp only [Nat.dist]
  omega

lemma fork_injective (hT : 0 < T) : Function.Injective (fork T) := by
  intro a b h
  simp only [fork] at h
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 4 * T) h
  omega

lemma combDist_inr_inr_ne {k k' : Fin m} (hk : k ≠ k') (s s' : Fin (2 * T)) :
    combDist (.inr (k, s)) (.inr (k', s')) =
      (s + 1) + (s' + 1) + Nat.dist (fork T k) (fork T k') := by
  have hT : 0 < T := by have := s.isLt; omega
  have hne : fork T k ≠ fork T k' := fun h ↦ hk (Fin.ext (fork_injective hT h))
  simp only [combDist, CombV.pos, CombV.dep, hne, ite_false]

lemma sum_combWt_inl_inl (hP : SymStoch P) (g h : V → ℝ) (i j : Fin (combLen T m + 1)) :
    ∑ φ : CombV T m → V, combWt P φ * (g (φ (.inl i)) * h (φ (.inl j))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u, ∑ w, g u * (P ^ combDist (T := T) (m := m) (.inl i) (.inl j))
        u w * h w := by
  have e : ∀ φ : CombV T m → V, φ (.inl i) = walkAt (mainOf φ) i := fun φ ↦ apply_inl φ i
  have e' : ∀ φ : CombV T m → V, φ (.inl j) = walkAt (mainOf φ) j := fun φ ↦ apply_inl φ j
  simp only [e, e']
  rw [sum_comb_main hP (fun x ↦ g (walkAt x i) * h (walkAt x j)),
    sum_walkWt_at₂ hP g h (by omega) (by omega), combDist_inl_inl]

lemma sum_combWt_inl_inr (hP : SymStoch P) (g h : V → ℝ) (i : Fin (combLen T m + 1)) (k : Fin m)
    (s : Fin (2 * T)) :
    ∑ φ : CombV T m → V, combWt P φ * (g (φ (.inl i)) * h (φ (.inr (k, s)))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u, ∑ w, g u * (P ^ combDist (.inl i) (.inr (k, s))) u w * h w := by
  have key := sum_comb_arm hP k (fun x z ↦ g (walkAt x i) * h (z s))
  beta_reduce at key
  have e : ∀ φ : CombV T m → V, φ (.inl i) = walkAt (mainOf φ) i := fun φ ↦ apply_inl φ i
  simp only [e]
  rw [key]
  congr 1
  have hin : ∀ x : Fin (combLen T m + 1) → V,
      ∑ z : Fin (2 * T) → V, walkWt P (Fin.cons (walkAt x (fork T k)) z : Fin (2 * T + 1) → V) *
        (g (walkAt x i) * h (z s)) =
      g (walkAt x i) * ∑ w, (P ^ (s + 1 : ℕ)) (walkAt x (fork T k)) w * h w := by
    intro x
    simp_rw [mul_left_comm _ (g _), ← Finset.mul_sum]
    congr 1
    simp_rw [← walkAt_cons_fin (walkAt x (fork T k)) _ s]
    exact sum_walkWt_cons_at hP _ h (2 * T) (s + 1) (by omega)
  simp_rw [hin]
  rw [sum_walkWt_at₂ hP g (fun v ↦ ∑ w, (P ^ (s + 1 : ℕ)) v w * h w) (by omega)
    (fork_le k), combDist_inl_inr]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← sum_pow_mul_sum]

lemma sum_combWt_inr_inr (hP : SymStoch P) (g h : V → ℝ) (k : Fin m) (s s' : Fin (2 * T))
    (hss : (s : ℕ) ≤ s') :
    ∑ φ : CombV T m → V, combWt P φ * (g (φ (.inr (k, s))) * h (φ (.inr (k, s')))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u, ∑ w, g u * (P ^ combDist (.inr (k, s)) (.inr (k, s'))) u w *
        h w := by
  have key := sum_comb_arm hP k (fun _ z ↦ g (z s) * h (z s'))
  beta_reduce at key
  rw [key]
  congr 1
  have hin : ∀ r : V,
      ∑ z : Fin (2 * T) → V, walkWt P (Fin.cons r z : Fin (2 * T + 1) → V) * (g (z s) * h (z s')) =
      ∑ u, ∑ w, (P ^ (s + 1 : ℕ)) r u * g u * (P ^ (s' - s : ℕ)) u w * h w := by
    intro r
    simp_rw [← walkAt_cons_fin r _ s, ← walkAt_cons_fin r _ s']
    rw [sum_walkWt_cons_at₂ hP g h (2 * T) (s + 1) (s' + 1) r (by omega) (by omega)]
    simp only [Nat.add_sub_add_right]
  simp_rw [hin]
  rw [sum_walkWt_at hP (fun r ↦ ∑ u, ∑ w, (P ^ (s + 1 : ℕ)) r u * g u * (P ^ (s' - s : ℕ)) u w *
    h w) (fork_le k), combDist_inr_inr, Nat.dist_eq_sub_of_le hss]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.sum_mul, hP.pow_col]
  ring

lemma sum_combWt_inr_inr_ne (hP : SymStoch P) (g h : V → ℝ) {k k' : Fin m} (hk : k ≠ k')
    (s s' : Fin (2 * T)) :
    ∑ φ : CombV T m → V, combWt P φ * (g (φ (.inr (k, s))) * h (φ (.inr (k', s')))) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u, ∑ w, g u * (P ^ combDist (.inr (k, s)) (.inr (k', s'))) u w *
        h w := by
  have key := sum_comb_arm₂ hP hk (fun _ ↦ 1) (fun z ↦ g (z s)) (fun z ↦ h (z s'))
  simp only [one_mul] at key
  rw [key]
  congr 1
  have hin : ∀ (r : V) (F : V → ℝ) (t : Fin (2 * T)),
      ∑ z : Fin (2 * T) → V, walkWt P (Fin.cons r z : Fin (2 * T + 1) → V) * F (z t) =
      ∑ w, (P ^ (t + 1 : ℕ)) r w * F w := by
    intro r F t
    simp_rw [← walkAt_cons_fin r _ t]
    exact sum_walkWt_cons_at hP r F (2 * T) (t + 1) (by omega)
  simp_rw [hin]
  rw [sum_walkWt_at₂ hP (fun v ↦ ∑ w, (P ^ (s + 1 : ℕ)) v w * g w)
    (fun v ↦ ∑ w, (P ^ (s' + 1 : ℕ)) v w * h w) (fork_le k) (fork_le k'),
    combDist_inr_inr_ne hk]
  have step1 : ∀ u, ∑ v, (∑ w', (P ^ (s + 1 : ℕ)) u w' * g w') *
      (P ^ Nat.dist (fork T k) (fork T k')) u v * (∑ w, (P ^ (s' + 1 : ℕ)) v w * h w) =
      ∑ w', g w' * ((P ^ (s + 1 : ℕ)) w' u * ∑ v, (P ^ Nat.dist (fork T k) (fork T k')) u v *
        (∑ w, (P ^ (s' + 1 : ℕ)) v w * h w)) := by
    intro u
    simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    rw [hP.pow_symm _ u w']
    ring
  simp_rw [step1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ ↦ ?_
  rw [← Finset.mul_sum, sum_pow_mul_sum, sum_pow_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [show (s : ℕ) + 1 + Nat.dist (fork T k) (fork T k') + ((s' : ℕ) + 1) =
    (s + 1) + (s' + 1) + Nat.dist (fork T k) (fork T k') by ring]
  ring

/-- **Lemma 10.8(b).** The bilinear marginal of two comb vertices: their images are a uniform vertex
and the end of a walk of length `d(a, b)` from it. -/
theorem sum_combWt_mul_mul (hP : SymStoch P) (g h : V → ℝ) (a b : CombV T m) :
    ∑ φ : CombV T m → V, combWt P φ * (g (φ a) * h (φ b)) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u, ∑ w, g u * (P ^ combDist a b) u w * h w := by
  rcases a with i | ⟨k, s⟩ <;> rcases b with j | ⟨k', s'⟩
  · exact sum_combWt_inl_inl hP g h i j
  · exact sum_combWt_inl_inr hP g h i k' s'
  · simp_rw [mul_comm (g _) (h _)]
    rw [sum_combWt_inl_inr hP h g j k s, combDist_comm, sum_bil_symm _ hP]
  · by_cases hk : k = k'
    · subst hk
      rcases le_total (s : ℕ) s' with hss | hss
      · exact sum_combWt_inr_inr hP g h k s s' hss
      · simp_rw [mul_comm (g _) (h _)]
        rw [sum_combWt_inr_inr hP h g k s' s hss, combDist_comm, sum_bil_symm _ hP]
    · exact sum_combWt_inr_inr_ne hP g h hk s s'

/-- **Lemma 10.8(b): the pair marginal.** -/
theorem sum_combWt_eq (hP : SymStoch P) (a b : CombV T m) :
    ∑ φ : CombV T m → V, combWt P φ * (if φ a = φ b then 1 else 0) =
      (Fintype.card V : ℝ)⁻¹ * ∑ u, (P ^ combDist a b) u u := by
  have h1 : ∀ φ : CombV T m → V, (if φ a = φ b then (1 : ℝ) else 0) =
      ∑ v, (if φ a = v then (1 : ℝ) else 0) * (if φ b = v then 1 else 0) := by
    intro φ
    rw [Finset.sum_eq_single (φ b) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
    simp
  have h2 : ∀ v, ∑ φ : CombV T m → V, combWt P φ *
      ((if φ a = v then (1 : ℝ) else 0) * (if φ b = v then 1 else 0)) =
      (Fintype.card V : ℝ)⁻¹ * (P ^ combDist a b) v v := by
    intro v
    rw [sum_combWt_mul_mul hP (fun x ↦ if x = v then (1 : ℝ) else 0)
      (fun x ↦ if x = v then (1 : ℝ) else 0) a b]
    congr 1
    rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [hu]) (by simp)]
    rw [Finset.sum_eq_single v (fun u _ hu ↦ by simp [hu]) (by simp)]
    simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h2]

omit [DecidableEq V] in
lemma combWt_nonneg (hP : SymStoch P) (φ : CombV T m → V) : 0 ≤ combWt P φ := by
  unfold combWt
  have := walkWt_nonneg hP (fun p ↦ φ (.inl p))
  have := Finset.prod_nonneg fun k (_ : k ∈ (univ : Finset (Fin m))) ↦
    walkWt_nonneg hP (Fin.cons (φ (CombV.forkV k)) (fun s ↦ φ (.inr (k, s))) :
      Fin (2 * T + 1) → V)
  positivity

omit [DecidableEq V] in
/-- **Lemma 10.8(a).** The comb weights sum to one. -/
theorem sum_combWt (hP : SymStoch P) [Nonempty V] : ∑ φ : CombV T m → V, combWt P φ = 1 := by
  classical
  have h := sum_comb_main (T := T) (m := m) hP (fun _ ↦ 1)
  simp only [mul_one] at h
  have h2 := sum_walkWt_at hP (n := combLen T m) (fun _ ↦ (1 : ℝ)) (Nat.zero_le _)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  rw [h, h2]
  have : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  field_simp

/-! ### Spiders (Lemma 10.8(c), (d)) -/

omit [Fintype V] [DecidableEq V] in
lemma fork_ge (k : Fin m) : 4 * T ≤ fork T k := by
  unfold fork
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)

omit [Fintype V] [DecidableEq V] in
lemma Spider.leg_eq_walkAt (ψ : Spider V T) (i : Fin 3) {s : ℕ} (hs : s ≤ 2 * T) :
    ψ.leg i s = walkAt (Fin.cons ψ.1 (ψ.2 i) : Fin (2 * T + 1) → V) s := by
  simp only [Spider.leg, walkAt, show s < 2 * T + 1 by omega, ↓reduceDIte, min_eq_left hs]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma Spider.leg_zero (ψ : Spider V T) (i : Fin 3) : ψ.leg i 0 = ψ.1 := by
  simp only [Spider.leg, Nat.succ_pos (2 * T), ↓reduceDIte]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma Spider.leg_succ (ψ : Spider V T) (i : Fin 3) (s : Fin (2 * T)) :
    ψ.leg i (s + 1) = ψ.2 i s := by
  rw [Spider.leg_eq_walkAt ψ i (by omega), walkAt_cons_fin]

omit [Fintype V] [DecidableEq V] in
@[simp] lemma Spider.perm_fst (ψ : Spider V T) (σ : Equiv.Perm (Fin 3)) : (ψ.perm σ).1 = ψ.1 :=
  rfl

omit [Fintype V] [DecidableEq V] in
@[simp] lemma Spider.leg_perm (ψ : Spider V T) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) (s : ℕ) :
    (ψ.perm σ).leg i s = ψ.leg (σ i) s := rfl

omit [Fintype V] [DecidableEq V] in
lemma spiderAt_fst (φ : CombV T m → V) (k : Fin m) :
    (spiderAt φ k).1 = walkAt (mainOf φ) (fork T k) := apply_forkV φ k

omit [Fintype V] [DecidableEq V] in
lemma spiderAt_leg0 (φ : CombV T m → V) (k : Fin m) {s : ℕ} (hs : s ≤ 2 * T) :
    (spiderAt φ k).leg 0 s = walkAt (mainOf φ) (fork T k - s) := by
  rcases s with _ | s
  · rw [Spider.leg_zero, spiderAt_fst, Nat.sub_zero]
  · rw [Spider.leg_succ (spiderAt φ k) 0 ⟨s, by omega⟩]
    rfl

omit [Fintype V] [DecidableEq V] in
lemma spiderAt_leg1 (φ : CombV T m → V) (k : Fin m) {s : ℕ} (hs : s ≤ 2 * T) :
    (spiderAt φ k).leg 1 s = walkAt (mainOf φ) (fork T k + s) := by
  rcases s with _ | s
  · rw [Spider.leg_zero, spiderAt_fst, Nat.add_zero]
  · rw [Spider.leg_succ (spiderAt φ k) 1 ⟨s, by omega⟩]
    rfl

omit [Fintype V] [DecidableEq V] in
lemma spiderAt_leg2 (φ : CombV T m → V) (k : Fin m) {s : ℕ} (hs : s ≤ 2 * T) :
    (spiderAt φ k).leg 2 s = walkAt (Fin.cons (φ (CombV.forkV k)) (fun s ↦ φ (.inr (k, s))) :
      Fin (2 * T + 1) → V) s := by
  rw [Spider.leg_eq_walkAt _ _ hs]
  rfl

omit [Fintype V] [DecidableEq V] in
lemma spiderAt_leg2_succ (φ : CombV T m → V) (k : Fin m) (s : Fin (2 * T)) :
    (spiderAt φ k).leg 2 (s + 1) = φ (.inr (k, s)) :=
  Spider.leg_succ _ 2 s

lemma sum_fin3 {β : Type} [Fintype β] (H : (Fin 3 → β) → ℝ) :
    ∑ l, H l = ∑ a, ∑ b, ∑ c, H ![a, b, c] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [sum_cons]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_unique]
  congr 1

omit [DecidableEq V] in
/-- **Lemma 10.8(c): the spider marginal.** The spider of a comb map around a fork has the spider
weight. -/
theorem sum_combWt_spider (hP : SymStoch P) (k : Fin m) (F : Spider V T → ℝ) :
    ∑ φ : CombV T m → V, combWt P φ * F (spiderAt φ k) = ∑ ψ, spWt P ψ * F ψ := by
  classical
  have e : ∀ φ : CombV T m → V, spiderAt φ k = (walkAt (mainOf φ) (fork T k),
      ![fun s : Fin (2 * T) ↦ walkAt (mainOf φ) (fork T k - ((s : ℕ) + 1)),
        fun s : Fin (2 * T) ↦ walkAt (mainOf φ) (fork T k + ((s : ℕ) + 1)),
        fun s ↦ φ (.inr (k, s))]) := by
    intro φ
    simp only [spiderAt, apply_forkV, apply_main]
  simp only [e]
  rw [sum_comb_arm hP k (fun x z ↦ F (walkAt x (fork T k),
    ![fun s : Fin (2 * T) ↦ walkAt x (fork T k - ((s : ℕ) + 1)),
      fun s : Fin (2 * T) ↦ walkAt x (fork T k + ((s : ℕ) + 1)), z]))]
  have h1 := fork_ge (T := T) k
  have h2 := fork_add_le (T := T) k
  rw [sum_walkWt_two_sided hP (combLen T m) (fork T k) (2 * T) (2 * T) (by omega) (by omega)
    (fun r b c ↦ ∑ z, walkWt P (Fin.cons r z : Fin (2 * T + 1) → V) * F (r, ![b, c, z]))]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_fin3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [spWt, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

omit [DecidableEq V] in
lemma spWt_perm (ψ : Spider V T) (σ : Equiv.Perm (Fin 3)) : spWt P (ψ.perm σ) = spWt P ψ := by
  simp only [spWt, Spider.perm]
  congr 1
  exact Equiv.prod_comp σ (fun i ↦ walkWt P (Fin.cons ψ.1 (ψ.2 i) : Fin (2 * T + 1) → V))

/-- Permuting the legs of spiders, as an equivalence. -/
def Spider.permEquiv (σ : Equiv.Perm (Fin 3)) : Spider V T ≃ Spider V T where
  toFun ψ := ψ.perm σ
  invFun ψ := ψ.perm σ⁻¹
  left_inv ψ := by simp [Spider.perm]
  right_inv ψ := by simp [Spider.perm]

omit [DecidableEq V] in
/-- **Lemma 10.8(d).** Summing against the spider weight is invariant under permuting the legs. -/
lemma sum_spWt_perm (σ : Equiv.Perm (Fin 3)) (F : Spider V T → ℝ) :
    ∑ ψ, spWt P ψ * F (ψ.perm σ) = ∑ ψ, spWt P ψ * F ψ :=
  Fintype.sum_equiv (Spider.permEquiv σ) _ _ fun ψ ↦ by
    simp [Spider.permEquiv, spWt_perm]

omit [DecidableEq V] in
lemma spWt_nonneg (hP : SymStoch P) (ψ : Spider V T) : 0 ≤ spWt P ψ := by
  unfold spWt
  have := Finset.prod_nonneg fun i (_ : i ∈ (univ : Finset (Fin 3))) ↦
    walkWt_nonneg hP (Fin.cons ψ.1 (ψ.2 i) : Fin (2 * T + 1) → V)
  positivity

/-! ### Comb maps of positive weight move along the support of `P` -/

omit [Fintype V] [DecidableEq V] in
lemma walkWt_step_ne_zero {n : ℕ} {w : Fin (n + 1) → V} (h : walkWt P w ≠ 0) {p : ℕ}
    (hp : p < n) : P (walkAt w p) (walkAt w (p + 1)) ≠ 0 := by
  have := Finset.prod_ne_zero_iff.1 h ⟨p, hp⟩ (Finset.mem_univ _)
  have e1 : walkAt w p = w (Fin.castSucc ⟨p, hp⟩) := by
    simp only [walkAt]; congr 2; simp; omega
  have e2 : walkAt w (p + 1) = w (Fin.succ ⟨p, hp⟩) := by
    simp only [walkAt]; congr 2; simp; omega
  rwa [e1, e2]

omit [DecidableEq V] in
lemma combWt_ne_zero_main {φ : CombV T m → V} (h : combWt P φ ≠ 0) :
    walkWt P (mainOf φ) ≠ 0 := by
  unfold combWt at h
  exact right_ne_zero_of_mul (left_ne_zero_of_mul h)

omit [DecidableEq V] in
lemma combWt_ne_zero_arm {φ : CombV T m → V} (h : combWt P φ ≠ 0) (k : Fin m) :
    walkWt P (Fin.cons (φ (CombV.forkV k)) (fun s ↦ φ (.inr (k, s))) :
      Fin (2 * T + 1) → V) ≠ 0 := by
  unfold combWt at h
  exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) k (Finset.mem_univ _)

omit [DecidableEq V] in
/-- In a comb map of nonzero weight, every step of every leg of a spider has a nonzero
transition. -/
theorem combWt_ne_zero_leg (hP : SymStoch P) {φ : CombV T m → V} (h : combWt P φ ≠ 0)
    (k : Fin m) (i : Fin 3) {s : ℕ} (hs : s < 2 * T) :
    P ((spiderAt φ k).leg i s) ((spiderAt φ k).leg i (s + 1)) ≠ 0 := by
  have h1 := fork_ge (T := T) k
  have h2 := fork_add_le (T := T) k
  have hm := combWt_ne_zero_main h
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [spiderAt_leg0 φ k (by omega), spiderAt_leg0 φ k (by omega), hP.symm]
    have := walkWt_step_ne_zero hm (p := fork T k - (s + 1)) (by omega)
    rwa [show fork T k - (s + 1) + 1 = fork T k - s by omega] at this
  · simp only [Fin.mk_one]
    rw [spiderAt_leg1 φ k (by omega), spiderAt_leg1 φ k (by omega), ← Nat.add_assoc]
    exact walkWt_step_ne_zero hm (by omega)
  · simp only [Fin.reduceFinMk]
    rw [spiderAt_leg2 φ k (by omega), spiderAt_leg2 φ k (by omega)]
    exact walkWt_step_ne_zero (combWt_ne_zero_arm h k) hs

end Comb

end GraphicTSP.Flight
