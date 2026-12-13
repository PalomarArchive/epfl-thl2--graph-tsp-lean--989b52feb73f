module

public import GraphicTSP.Found.Tree.Eval
public import CslibFrontier.Tactic.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Polynomial-time tree evaluation

Turing-machine polynomial-time certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the
generic tree evaluator `evalTree` of `Found/Tree/Eval.lean`, through its stack machine `stepM`.

* `encFrame`: frames as pairs of options (`Frame.toPair`), with the numbers in unary;
  `encState` the machine states. `stepT` is `stepM` with eliminators instead of `match`
  (`stepT_eq`), and `stepT_polytime` certifies it, with `expand` taking a parameter.
* **`evalTree_polytime`**: the evaluation is polynomial-time if `expand` and `apply` are, the
  machine runs for a computed unary number of steps at least `steps`, and the nodes of the tree
  (their number, fuel, encodings, recipes, numbers of children and values) are polynomially
  bounded: then every intermediate state is (`partial_runM`, `length_encState_le`), and
  `iterateWith_spec` applies. `evalTree_polytime'` bounds the recipes and the numbers of children
  through the certificate of `expand`.
* **Node bounds** for trees without strict decrease (for instances that are not valid):
  `nodes_le_of_sum` (the measures of the children sum to at most the parent's, with few children
  of measure `0`: linear in the measure, times the fuel) and `nodes_le_of_rank` (a rank that
  decreases at branching nodes).
-/

@[expose] public section

namespace GraphicTSP.Tree

open Turing.MultiTapeTM ComputableInPolyTime

variable {α ρ β : Type}

/-- A frame as a pair of options. -/
def Frame.toPair : Frame α ρ → Option (ℕ × α) × Option (ρ × ℕ)
  | .eval g x => (some (g, x), none)
  | .comb r k => (none, some (r, k))

theorem Frame.toPair_injective : Function.Injective (Frame.toPair (α := α) (ρ := ρ)) := by
  rintro (_ | _) (_ | _) h <;> simp_all [Frame.toPair]

/-- The encoding of the pair of options of a frame. -/
abbrev encFrameP (encα : α ↪ List Bool) (encρ : ρ ↪ List Bool) :
    Option (ℕ × α) × Option (ρ × ℕ) ↪ List Bool :=
  encPair (encOption (encPair encUnary encα)) (encOption (encPair encρ encUnary))

/-- Frames, through their pairs of options (`Frame.toPair`), with the fuel and the number of
values in unary. -/
def encFrame (encα : α ↪ List Bool) (encρ : ρ ↪ List Bool) : Frame α ρ ↪ List Bool :=
  ⟨fun fr ↦ encFrameP encα encρ fr.toPair,
    fun _ _ h ↦ Frame.toPair_injective ((encFrameP encα encρ).injective h)⟩

variable [Inhabited β]

/-- The step of the stack machine on the top frame `fr`, with the other frames `fs` and the values
`vs`, with eliminators instead of `match`. -/
def stepFrame (expand : α → List α × ρ) (apply : ρ → List β → β)
    (fr : Frame α ρ) (fs : List (Frame α ρ)) (vs : List β) : List (Frame α ρ) × List β :=
  fr.toPair.1.elim
    (fr.toPair.2.elim (fs, vs) fun rk ↦ (fs, apply rk.1 (vs.take rk.2).reverse :: vs.drop rk.2))
    fun gx ↦ if gx.1 = 0 then (fs, default :: vs) else
      ((expand gx.2).1.map (Frame.eval (gx.1 - 1)) ++
        Frame.comb (expand gx.2).2 (expand gx.2).1.length :: fs, vs)

/-- `stepM` with eliminators instead of `match` (`stepT_eq`). -/
def stepT (expand : α → List α × ρ) (apply : ρ → List β → β)
    (s : List (Frame α ρ) × List β) : List (Frame α ρ) × List β :=
  s.1.head?.elim s fun fr ↦ stepFrame expand apply fr s.1.tail s.2

theorem stepT_eq (expand : α → List α × ρ) (apply : ρ → List β → β) :
    stepT expand apply = stepM expand apply := by
  funext ⟨fs, vs⟩
  rcases fs with _ | ⟨(⟨_ | g, x⟩ | ⟨r, k⟩), fs⟩ <;> rfl

variable {π : Type} {encπ : π ↪ List Bool} {encα : α ↪ List Bool} {encρ : ρ ↪ List Bool}
  {encβ : β ↪ List Bool}

/-- The states of the stack machine. -/
abbrev encState (encα : α ↪ List Bool) (encρ : ρ ↪ List Bool) (encβ : β ↪ List Bool) :
    List (Frame α ρ) × List β ↪ List Bool :=
  encPair (encList (encFrame encα encρ)) (encList encβ)

/-- A frame's pair of options (the same encoding). -/
theorem toPair_polytime :
    ComputableInPolyTime (Frame.toPair (α := α) (ρ := ρ)) (encFrame encα encρ)
      (encFrameP encα encρ) :=
  .of_eq fun _ ↦ rfl

/-- Building an evaluation frame. -/
theorem eval_polytime : ComputableInPolyTime (fun p : ℕ × α ↦ Frame.eval (ρ := ρ) p.1 p.2)
    (encPair encUnary encα) (encFrame encα encρ) := by
  have : ComputableInPolyTime (fun p : ℕ × α ↦ ((some p, none) : Option (ℕ × α) × Option (ρ × ℕ)))
      (encPair encUnary encα) (encFrameP encα encρ) := by polytime
  exact this.of_enc_eq fun _ ↦ rfl

/-- Building a combination frame. -/
theorem comb_polytime : ComputableInPolyTime (fun p : ρ × ℕ ↦ Frame.comb (α := α) p.1 p.2)
    (encPair encρ encUnary) (encFrame encα encρ) := by
  have : ComputableInPolyTime (fun p : ρ × ℕ ↦ ((none, some p) : Option (ℕ × α) × Option (ρ × ℕ)))
      (encPair encρ encUnary) (encFrameP encα encρ) := by polytime
  exact this.of_enc_eq fun _ ↦ rfl



/-- **The step of the stack machine** is polynomial-time, for `expand` with a parameter. -/
theorem stepT_polytime {expand : π → α → List α × ρ} {apply : ρ → List β → β}
    (hexp : ComputableInPolyTime (fun p : π × α ↦ expand p.1 p.2) (encPair encπ encα)
      (encPair (encList encα) encρ))
    (happ : ComputableInPolyTime (fun p : ρ × List β ↦ apply p.1 p.2)
      (encPair encρ (encList encβ)) encβ) :
    ComputableInPolyTime (fun p : π × (List (Frame α ρ) × List β) ↦ stepT (expand p.1) apply p.2)
      (encPair encπ (encState encα encρ encβ)) (encState encα encρ encβ) := by
  have hP := toPair_polytime (encα := encα) (encρ := encρ)
  have hV := eval_polytime (encα := encα) (encρ := encρ)
  have hC := comb_polytime (encα := encα) (encρ := encρ)
  unfold stepT stepFrame
  refine (ComputableInPolyTime.optionElimWithInput (encB := encFrame encα encρ)
    (by fun_prop) (by fun_prop) ?_)
  refine ComputableInPolyTime.optionElimWithInput (encB := encPair encUnary encα)
    (by fun_prop) ?_ ?_
  · refine ComputableInPolyTime.optionElimWithInput (encB := encPair encρ encUnary)
      (by fun_prop) (by fun_prop) ?_
    fun_prop
  · fun_prop

/-- A list whose entries have encodings of length at most `b`. -/
theorem length_encList_le_mul {γ : Type} (enc : γ ↪ List Bool) (l : List γ) {b : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ b) : (encList enc l).length ≤ l.length * (2 * b + 1) := by
  rw [length_encList]
  have := List.sum_le_length_nsmul (l.map fun a ↦ 2 * (enc a).length + 1) (2 * b + 1)
    (fun x hx ↦ by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have := h a ha
      omega)
  simpa using this

theorem length_encFrame_eval (g : ℕ) (y : α) :
    (encFrame encα encρ (Frame.eval g y)).length = 4 * g + 2 * (encα y).length + 5 := by
  simp [encFrame, Frame.toPair, length_frame]
  omega

theorem length_encFrame_comb (r : ρ) (k : ℕ) :
    (encFrame encα encρ (Frame.comb r k)).length = 2 * (encρ r).length + k + 3 := by
  simp [encFrame, Frame.toPair, length_frame]
  omega


/-- The size of a machine state built from nodes with small encodings. -/
theorem length_encState_le {expand : α → List α × ρ} {apply : ρ → List β → β}
    {S : ℕ × α → Prop} {n : ℕ} {fs : List (Frame α ρ)} {vs : List β}
    (h : Partial expand apply S n fs vs) {b : ℕ}
    (hb : ∀ p, S p → p.1 ≤ b ∧ (encα p.2).length ≤ b ∧ (encρ (expand p.2).2).length ≤ b ∧
      (expand p.2).1.length ≤ b ∧ (encβ (evalTree expand apply p.1 p.2)).length ≤ b) :
    (encState encα encρ encβ (fs, vs)).length ≤ 3 * n * (14 * b + 11) + 1 := by
  have hfs : (encList (encFrame encα encρ) fs).length ≤ fs.length * (2 * (6 * b + 5) + 1) := by
    refine length_encList_le_mul _ _ fun fr hfr ↦ ?_
    have := h.frames fr hfr
    cases fr with
    | eval g y =>
      obtain ⟨h1, h2, -⟩ := hb _ this
      rw [length_encFrame_eval]
      dsimp only at h1 h2
      omega
    | comb r k =>
      obtain ⟨g, y, hy, rfl, rfl⟩ := this
      obtain ⟨-, -, h3, h4, -⟩ := hb _ hy
      dsimp only at h3 h4
      rw [length_encFrame_comb]
      omega
  have hvs : (encList encβ vs).length ≤ vs.length * (2 * b + 1) := by
    refine length_encList_le_mul _ _ fun v hv ↦ ?_
    obtain ⟨p, hp, rfl⟩ := h.vals v hv
    exact (hb p hp).2.2.2.2
  have h1 := Nat.mul_le_mul_right (2 * (6 * b + 5) + 1) h.length_frames
  have h2 := Nat.mul_le_mul_right (2 * b + 1) h.length_vals
  simp only [encState, length_encPair]
  nlinarith

variable {X : Type} {input : X ↪ List Bool}

/-- **Polynomial-time tree evaluation.** Let `expand` (with a parameter) and `apply` be
polynomial-time, and let the fuel, the root and a step count be computed in polynomial time (the
numbers in unary). If the count is at least the number of steps of the stack machine, and the
nodes of the tree, their fuel, their recipes, their numbers of children and their values have
encodings bounded by a polynomially bounded `size`, as is their number, then the evaluation is
polynomial-time. -/
theorem evalTree_polytime {expand : π → α → List α × ρ} {apply : ρ → List β → β}
    (hexp : ComputableInPolyTime (fun p : π × α ↦ expand p.1 p.2) (encPair encπ encα)
      (encPair (encList encα) encρ))
    (happ : ComputableInPolyTime (fun p : ρ × List β ↦ apply p.1 p.2)
      (encPair encρ (encList encβ)) encβ)
    {par : X → π} {fuel : X → ℕ} {root : X → α} {count : X → ℕ}
    (hpar : ComputableInPolyTime par input encπ) (hfuel : ComputableInPolyTime fuel input encUnary)
    (hroot : ComputableInPolyTime root input encα)
    (hcount : ComputableInPolyTime count input encUnary)
    (hsteps : ∀ x, steps (expand (par x)) (fuel x) (root x) ≤ count x)
    {size : X → ℕ} (hsize : PolyBounded (fun x ↦ (input x).length) size)
    (hnodes : ∀ x, nodes (expand (par x)) (fuel x) (root x) ≤ size x)
    (hb : ∀ x, ∀ p ∈ nodeList (expand (par x)) (fuel x) (root x),
      p.1 ≤ size x ∧ (encα p.2).length ≤ size x ∧ (encρ (expand (par x) p.2).2).length ≤ size x ∧
      (expand (par x) p.2).1.length ≤ size x ∧
      (encβ (evalTree (expand (par x)) apply p.1 p.2)).length ≤ size x) :
    ComputableInPolyTime (fun x ↦ evalTree (expand (par x)) apply (fuel x) (root x)) input
      encβ := by
  have hinit : ComputableInPolyTime
      (fun x ↦ (([Frame.eval (fuel x) (root x)], []) : List (Frame α ρ) × List β)) input
      (encState encα encρ encβ) := by
    have := (eval_polytime (encα := encα) (encρ := encρ)).comp (hfuel.prod hroot)
    fun_prop
  have hloop := (iterateWith_spec (step := fun q s ↦ stepT (expand q) apply s) hpar hcount hinit
    (stepT_polytime hexp happ)
    (fun x i s ↦ s = (stepM (expand (par x)) apply)^[i] ([.eval (fuel x) (root x)], []))
    (fun _ ↦ rfl)
    (fun x i s _ hs ↦ by
      rw [hs, stepT_eq, Function.iterate_succ_apply'])
    (size := fun x ↦ 3 * size x * (14 * size x + 11) + 1)
    (by
      refine ((PolyBounded.const 3).mul hsize |>.mul
        (((PolyBounded.const 14).mul hsize).add (.const 11))).add (.const 1) |>.mono ?_
      intro x
      exact le_rfl)
    (fun x i s _ hs ↦ by
      rw [hs]
      have hp := partial_runM (expand := expand (par x)) (apply := apply) (fuel x) (root x) i
      refine (length_encState_le (hp.mono (fun _ h ↦ h) (hnodes x)) (b := size x)
        (fun p hp ↦ hb x p hp)).trans ?_
      exact le_rfl)).1
  have hres := (ComputableInPolyTime.headD (encA := encβ) (encL := encList encβ) (default : β)).comp
    ((snd _ _).comp hloop)
  convert hres using 1
  funext x
  simp only [Function.comp_apply, stepT_eq]
  exact (runM_eq_evalTree (hsteps x)).symm


/-- `evalTree_polytime` with the recipes and the numbers of children bounded through the
certificate of `expand`: only the fuel, the nodes and the values need bounds. -/
theorem evalTree_polytime' {expand : π → α → List α × ρ} {apply : ρ → List β → β}
    (hexp : ComputableInPolyTime (fun p : π × α ↦ expand p.1 p.2) (encPair encπ encα)
      (encPair (encList encα) encρ))
    (happ : ComputableInPolyTime (fun p : ρ × List β ↦ apply p.1 p.2)
      (encPair encρ (encList encβ)) encβ)
    {par : X → π} {fuel : X → ℕ} {root : X → α} {count : X → ℕ}
    (hpar : ComputableInPolyTime par input encπ) (hfuel : ComputableInPolyTime fuel input encUnary)
    (hroot : ComputableInPolyTime root input encα)
    (hcount : ComputableInPolyTime count input encUnary)
    (hsteps : ∀ x, steps (expand (par x)) (fuel x) (root x) ≤ count x)
    {size : X → ℕ} (hsize : PolyBounded (fun x ↦ (input x).length) size)
    (hnodes : ∀ x, nodes (expand (par x)) (fuel x) (root x) ≤ size x)
    (hb : ∀ x, ∀ p ∈ nodeList (expand (par x)) (fuel x) (root x),
      p.1 ≤ size x ∧ (encα p.2).length ≤ size x ∧
      (encβ (evalTree (expand (par x)) apply p.1 p.2)).length ≤ size x) :
    ComputableInPolyTime (fun x ↦ evalTree (expand (par x)) apply (fuel x) (root x)) input
      encβ := by
  obtain ⟨c, d, hcd⟩ := hexp.polyBounded_length.exists_le
  obtain ⟨c', d', hcd'⟩ := hpar.polyBounded_length.exists_le
  set e : X → ℕ := fun x ↦ c * (2 * (c' * ((input x).length + 1) ^ d') + size x + 2) ^ d
  have he : PolyBounded (fun x ↦ (input x).length) e :=
    (PolyBounded.const c).mul ((((PolyBounded.const 2).mul ((PolyBounded.const c').mul
      ((PolyBounded.self.add (.const 1)).pow d'))).add hsize).add (.const 2) |>.pow d)
  refine evalTree_polytime hexp happ hpar hfuel hroot hcount hsteps (hsize.add he)
    (fun x ↦ (hnodes x).trans (Nat.le_add_right _ _)) fun x p hp ↦ ?_
  obtain ⟨h1, h2, h3⟩ := hb x p hp
  have hE : (encPair (encList encα) encρ (expand (par x) p.2)).length ≤ e x := by
    refine (hcd (par x, p.2)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have := hcd' x
    simp only [length_encPair]
    omega
  have hch := length_le_length_encList encα (expand (par x) p.2).1
  simp only [length_encPair] at hE
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ### Bounds on the number of nodes -/

section Nodes

variable {γ : Type} {expand : γ → List γ × ρ}

private theorem sum_nodes_le (μ : γ → ℕ) (f Z A : ℕ) (l : List γ)
    (h : ∀ c ∈ l, nodes expand f c ≤ (if μ c = 0 then Z else 0) + A * μ c) :
    (l.map (nodes expand f)).sum ≤ Z * (l.filter (μ · = 0)).length + A * (l.map μ).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := h c List.mem_cons_self
    have hl := ih fun c' hc' ↦ h c' (List.mem_cons_of_mem _ hc')
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    split_ifs at hc ⊢ with h0 h1 h1 <;> simp_all <;> nlinarith

/-- **A node bound without decrease.** If the measures of the children of every node sum to at
most the node's measure, at most `K` children have measure `0`, and the trees of the nodes of
measure `0` have at most `Z` nodes (up to fuel `F`), then a tree of fuel `f ≤ F` has at most
`(f + 1) μ (1 + K Z) + Z` nodes: the nodes of positive measure at one depth have disjoint
measures. -/
theorem nodes_le_of_sum (μ : γ → ℕ) (P : γ → Prop) {K Z F : ℕ}
    (h : ∀ x, P x → (∀ c ∈ (expand x).1, P c) ∧ ((expand x).1.map μ).sum ≤ μ x ∧
      ((expand x).1.filter (μ · = 0)).length ≤ K)
    (hz : ∀ x, P x → μ x = 0 → ∀ g ≤ F, nodes expand g x ≤ Z)
    {f : ℕ} (hf : f ≤ F) {x : γ} (hx : P x) :
    nodes expand f x ≤ (f + 1) * μ x * (1 + K * Z) + Z := by
  rcases Nat.eq_zero_or_pos (μ x) with h0 | hpos
  · exact (hz x hx h0 f hf).trans (Nat.le_add_left _ _)
  suffices key : ∀ f ≤ F, ∀ x, P x → 0 < μ x → nodes expand f x ≤ (f + 1) * μ x * (1 + K * Z) from
    (key f hf x hx hpos).trans (Nat.le_add_right _ _)
  intro f
  induction f with
  | zero =>
    intro _ x _ hpos
    simp only [nodes, zero_add, one_mul]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hpos.ne' (by omega))
  | succ f ih =>
    intro hf x hx hpos
    obtain ⟨hc, hs, hk⟩ := h x hx
    have hsum := sum_nodes_le μ f Z ((f + 1) * (1 + K * Z)) (expand x).1 fun c hcx ↦ by
      split_ifs with h0
      · exact (hz c (hc c hcx) h0 f (by omega)).trans (Nat.le_add_right _ _)
      · have := ih (by omega) c (hc c hcx) (Nat.pos_of_ne_zero h0)
        simp only [zero_add]
        nlinarith
    simp only [nodes]
    have h1 := Nat.mul_le_mul_left Z hk
    have h2 := Nat.mul_le_mul_left ((f + 1) * (1 + K * Z)) hs
    have h3 : 1 + K * Z ≤ μ x * (1 + K * Z) := Nat.le_mul_of_pos_left _ hpos
    have h4 : (f + 1 + 1) * μ x * (1 + K * Z) =
        (f + 1) * (1 + K * Z) * μ x + μ x * (1 + K * Z) := by ring
    rw [h4]
    have h5 : Z * K = K * Z := Nat.mul_comm _ _
    omega

/-- **A node bound by rank.** If every node has at most one child, of rank at most its own, or
at most `B` children, all of smaller rank, a tree of fuel `f` has at most `(f + 1) B ^ rank`
nodes. -/
theorem nodes_le_of_rank (rk : γ → ℕ) (P : γ → Prop) {B : ℕ} (hB : 1 ≤ B)
    (h : ∀ x, P x → (∀ c ∈ (expand x).1, P c) ∧
      (((expand x).1.length ≤ 1 ∧ ∀ c ∈ (expand x).1, rk c ≤ rk x) ∨
        ((expand x).1.length ≤ B ∧ ∀ c ∈ (expand x).1, rk c < rk x)))
    (f : ℕ) {x : γ} (hx : P x) : nodes expand f x ≤ (f + 1) * B ^ rk x := by
  induction f generalizing x with
  | zero => simpa [nodes] using Nat.one_le_pow _ _ hB
  | succ f ih =>
    obtain ⟨hc, h1 | h1⟩ := h x hx
    · have : ((expand x).1.map (nodes expand f)).sum ≤ (f + 1) * B ^ rk x := by
        obtain ⟨hl, hr⟩ := h1
        rcases hl' : (expand x).1 with _ | ⟨c, _ | ⟨c', l⟩⟩
        · simp
        · have hcx : c ∈ (expand x).1 := by simp [hl']
          simpa using (ih (hc c hcx)).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (hr c hcx)))
        · simp [hl'] at hl
      simp only [nodes]
      have := Nat.one_le_pow (rk x) B hB
      nlinarith
    · obtain ⟨hl, hr⟩ := h1
      have : ((expand x).1.map (nodes expand f)).sum ≤ (f + 1) * B ^ rk x := by
        rcases Nat.eq_zero_or_pos (expand x).1.length with h0 | hpos
        · simp [List.length_eq_zero_iff.1 h0]
        obtain ⟨c, hcx⟩ := List.exists_mem_of_length_pos hpos
        have hr0 : 0 < rk x := Nat.zero_lt_of_lt (hr c hcx)
        calc ((expand x).1.map (nodes expand f)).sum
            ≤ ((expand x).1.map fun _ ↦ (f + 1) * B ^ (rk x - 1)).sum :=
              List.sum_le_sum fun c hcx ↦ (ih (hc c hcx)).trans
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (by have := hr c hcx; omega)))
          _ = (expand x).1.length * ((f + 1) * B ^ (rk x - 1)) := by simp
          _ ≤ B * ((f + 1) * B ^ (rk x - 1)) := Nat.mul_le_mul_right _ hl
          _ = (f + 1) * B ^ rk x := by
              rw [← Nat.sub_add_cancel hr0, pow_succ]
              simp only [Nat.add_sub_cancel]
              ring
      simp only [nodes]
      have := Nat.one_le_pow (rk x) B hB
      nlinarith

end Nodes

end GraphicTSP.Tree
