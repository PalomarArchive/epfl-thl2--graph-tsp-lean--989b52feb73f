module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Ring.List
public import Mathlib.Data.List.Forall2
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# A generic tree evaluator and its stack machine

Many recursive algorithms have one shape: a node `x` unfolds into a list of children and a recipe
(`expand x : List α × ρ`), and its value is the recipe applied to the values of the children
(`apply : ρ → List β → β`).
`evalTree expand apply fuel x` evaluates this tree with `fuel` levels (a node without fuel has the
value `default`), by structural recursion on the fuel.

* `evalTree_spec` (and its index form `evalTree_spec'`): **correctness by strong induction**. If
  every node satisfying an invariant `P` has children satisfying `P` and smaller in a measure `μ`,
  and `apply` turns values satisfying a specification `S` at the children into a value satisfying
  `S` at the node, then the evaluation satisfies `S` as soon as `μ x < fuel`.
* `evalTree_congr_fuel`, `evalTree_eq`: under the same hypotheses on the children, the value does
  not depend on the fuel once it exceeds `μ`; so the value at a node is `apply` of the values of
  its children, each evaluated with any enough fuel (for instance its own canonical fuel).

For the running time the evaluation is simulated by a **stack machine** with a non-recursive step
`stepM` on states `(frames, values)`: a frame `eval fuel x` evaluates a node, `comb r k` applies
the recipe `r` to the top `k` values. The run is `Nat.iterate` of `stepM`.

* `stepM_iterate_eval`: from `eval fuel x :: fs`, after exactly `steps expand fuel x` steps the
  machine has replaced the frame by the value `evalTree expand apply fuel x`; `runM_eq_evalTree`:
  the machine started on `[eval fuel x]` computes `evalTree` after any `N ≥ steps` steps.
* `steps_le_two_mul_nodes`: the run has at most twice as many steps as the tree has nodes
  (`nodes`; `nodeList` lists them with their fuel). `nodes_le_sq`: if the children of a node have
  measures `≥ 1`, smaller than the node's, with sum at most the node's (as for disjoint vertex
  lists inside the parent), the tree has at most `μ x ^ 2` nodes.
* `partial_runM`: every intermediate state has at most `nodes` frames and `nodes` values; every
  frame evaluates a node or combines with the recipe of a node, and every value is the value of a
  node. With `mem_nodeList_of_inv` (invariants of nodes) this bounds the size of every state, as
  the polynomial-time certification of the iteration needs.
-/

@[expose] public section

namespace GraphicTSP.Tree

universe u v w

variable {α : Type u} {ρ : Type v} {β : Type w}

/-! ### The evaluator -/

/-- Evaluate the tree that `expand` unfolds from `x`, with `fuel` levels: the node `x` has the
children `(expand x).1` and the recipe `(expand x).2`; its value is `apply` of its recipe and the
values of its children. A node without fuel has the value `default`. -/
def evalTree [Inhabited β] (expand : α → List α × ρ) (apply : ρ → List β → β) : ℕ → α → β
  | 0, _ => default
  | f + 1, x => apply (expand x).2 ((expand x).1.map (evalTree expand apply f))

variable [Inhabited β] {expand : α → List α × ρ} {apply : ρ → List β → β}

@[simp] theorem evalTree_zero (x : α) : evalTree expand apply 0 x = default := rfl

theorem evalTree_succ (f : ℕ) (x : α) :
    evalTree expand apply (f + 1) x =
      apply (expand x).2 ((expand x).1.map (evalTree expand apply f)) := rfl

/-- **Correctness of the evaluator.** Let `P` be an invariant of the nodes and `μ` a measure such
that the children of a node satisfying `P` satisfy `P` and are smaller, and let `apply` turn
values satisfying the specification `S` at the children into a value satisfying `S` at the node.
Then with fuel above the measure, the evaluation satisfies `S`. -/
theorem evalTree_spec (μ : α → ℕ) (P : α → Prop) (S : α → β → Prop)
    (h : ∀ x, P x → (∀ c ∈ (expand x).1, P c ∧ μ c < μ x) ∧
      ∀ Fs : List β, List.Forall₂ S (expand x).1 Fs → S x (apply (expand x).2 Fs))
    {fuel : ℕ} {x : α} (hx : P x) (hf : μ x < fuel) : S x (evalTree expand apply fuel x) := by
  induction fuel generalizing x with
  | zero => exact absurd hf (Nat.not_lt_zero _)
  | succ f ih =>
    obtain ⟨hc, ha⟩ := h x hx
    refine ha _ ?_
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun c hcx ↦ ih (hc c hcx).1 ?_
    have := (hc c hcx).2
    omega

/-- `evalTree_spec` with the hypothesis on `apply` in index form. -/
theorem evalTree_spec' (μ : α → ℕ) (P : α → Prop) (S : α → β → Prop)
    (h : ∀ x, P x → (∀ c ∈ (expand x).1, P c ∧ μ c < μ x) ∧
      ∀ Fs : List β, (hlen : Fs.length = (expand x).1.length) →
        (∀ i (hi : i < Fs.length), S (expand x).1[i] Fs[i]) → S x (apply (expand x).2 Fs))
    {fuel : ℕ} {x : α} (hx : P x) (hf : μ x < fuel) : S x (evalTree expand apply fuel x) := by
  refine evalTree_spec μ P S (fun y hy ↦ ⟨(h y hy).1, fun Fs hF ↦ ?_⟩) hx hf
  have hlen := hF.length_eq.symm
  refine (h y hy).2 Fs hlen fun i hi ↦ ?_
  simpa using (List.forall₂_iff_get.1 hF).2 i (by omega) hi

/-- **The fuel does not matter** once it exceeds the measure. -/
theorem evalTree_congr_fuel (μ : α → ℕ) (P : α → Prop)
    (h : ∀ x, P x → ∀ c ∈ (expand x).1, P c ∧ μ c < μ x) {f₁ f₂ : ℕ} {x : α} (hx : P x)
    (h₁ : μ x < f₁) (h₂ : μ x < f₂) :
    evalTree expand apply f₁ x = evalTree expand apply f₂ x := by
  induction f₁ generalizing f₂ x with
  | zero => exact absurd h₁ (Nat.not_lt_zero _)
  | succ f ih =>
    obtain ⟨g, rfl⟩ : ∃ g, f₂ = g + 1 := ⟨f₂ - 1, by omega⟩
    rw [evalTree_succ, evalTree_succ]
    congr 1
    refine List.map_congr_left fun c hc ↦ ?_
    have := (h x hx c hc).2
    exact ih (h x hx c hc).1 (by omega) (by omega)

/-- **One level of the evaluation**: with fuel above the measure, the value of a node is `apply`
of the values of its children, each evaluated with any fuel `g c` above its measure. -/
theorem evalTree_eq (μ : α → ℕ) (P : α → Prop)
    (h : ∀ x, P x → ∀ c ∈ (expand x).1, P c ∧ μ c < μ x) {fuel : ℕ} {x : α} (hx : P x)
    (hf : μ x < fuel) (g : α → ℕ) (hg : ∀ c ∈ (expand x).1, μ c < g c) :
    evalTree expand apply fuel x =
      apply (expand x).2 ((expand x).1.map fun c ↦ evalTree expand apply (g c) c) := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [evalTree_succ]
  congr 1
  refine List.map_congr_left fun c hc ↦ ?_
  have := (h x hx c hc).2
  exact evalTree_congr_fuel μ P h (h x hx c hc).1 (by omega) (hg c hc)

/-! ### The tree: nodes and steps -/

/-- The number of nodes of the tree evaluated by `evalTree expand apply fuel x`. -/
def nodes (expand : α → List α × ρ) : ℕ → α → ℕ
  | 0, _ => 1
  | f + 1, x => ((expand x).1.map (nodes expand f)).sum + 1

/-- The nodes of the tree, with their fuel, in preorder. -/
def nodeList (expand : α → List α × ρ) : ℕ → α → List (ℕ × α)
  | 0, x => [(0, x)]
  | f + 1, x => (f + 1, x) :: (expand x).1.flatMap (nodeList expand f)

/-- The number of steps of the stack machine for the tree (one per leaf without fuel, two per other
node). -/
def steps (expand : α → List α × ρ) : ℕ → α → ℕ
  | 0, _ => 1
  | f + 1, x => ((expand x).1.map (steps expand f)).sum + 2

theorem one_le_nodes (f : ℕ) (x : α) : 1 ≤ nodes expand f x := by
  cases f <;> simp only [nodes] <;> omega

theorem length_nodeList (f : ℕ) (x : α) : (nodeList expand f x).length = nodes expand f x := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    simp only [nodeList, nodes, List.length_cons, List.length_flatMap]
    congr 2
    exact List.map_congr_left fun c _ ↦ ih c

theorem self_mem_nodeList (f : ℕ) (x : α) : (f, x) ∈ nodeList expand f x := by
  cases f <;> simp [nodeList]

/-- The nodes of the tree of a child are nodes of the tree. -/
theorem nodeList_subset_of_child {f : ℕ} {x c : α} (hc : c ∈ (expand x).1) {p : ℕ × α}
    (hp : p ∈ nodeList expand f c) : p ∈ nodeList expand (f + 1) x := by
  simp only [nodeList, List.mem_cons, List.mem_flatMap]
  exact Or.inr ⟨c, hc, hp⟩

/-- Invariants of nodes propagate to all nodes of the tree, which have at most the fuel of the
root. -/
theorem mem_nodeList_of_inv (Q : α → Prop) (hQ : ∀ y, Q y → ∀ c ∈ (expand y).1, Q c)
    {f : ℕ} {x : α} (hx : Q x) {p : ℕ × α} (hp : p ∈ nodeList expand f x) : Q p.2 ∧ p.1 ≤ f := by
  induction f generalizing x with
  | zero =>
    simp only [nodeList, List.mem_singleton] at hp
    subst hp
    exact ⟨hx, le_rfl⟩
  | succ f ih =>
    simp only [nodeList, List.mem_cons, List.mem_flatMap] at hp
    rcases hp with rfl | ⟨c, hc, hp⟩
    · exact ⟨hx, le_rfl⟩
    · obtain ⟨h1, h2⟩ := ih (hQ x hx c hc) hp
      exact ⟨h1, by omega⟩

theorem steps_le_two_mul_nodes (f : ℕ) (x : α) : steps expand f x ≤ 2 * nodes expand f x := by
  induction f generalizing x with
  | zero => simp [steps, nodes]
  | succ f ih =>
    simp only [steps, nodes, Nat.mul_add, Nat.mul_one]
    have : ((expand x).1.map (steps expand f)).sum ≤
        2 * ((expand x).1.map (nodes expand f)).sum := by
      rw [← List.sum_map_mul_left]
      exact List.sum_le_sum fun c _ ↦ ih c
    omega

/-- A sum of squares of numbers below `m` is at most `m` times the sum, minus the sum. -/
private theorem sum_sq_le {γ : Type*} (l : List γ) (g : γ → ℕ) (m : ℕ)
    (hl : ∀ c ∈ l, g c < m) : (l.map fun c ↦ g c ^ 2).sum ≤ (m - 1) * (l.map g).sum := by
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun c hc ↦ ?_
  have := hl c hc
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

/-- **The node bound.** If the children of every node satisfying `P` satisfy `P`, have measures
`≥ 1` smaller than the node's, and measures summing to at most the node's (for instance disjoint
nonempty vertex lists inside the parent's), the tree has at most `μ x ^ 2` nodes. -/
theorem nodes_le_sq (μ : α → ℕ) (P : α → Prop)
    (h : ∀ x, P x → (∀ c ∈ (expand x).1, P c ∧ 1 ≤ μ c ∧ μ c < μ x) ∧
      ((expand x).1.map μ).sum ≤ μ x)
    {f : ℕ} {x : α} (hx : P x) (h1 : 1 ≤ μ x) : nodes expand f x ≤ μ x ^ 2 := by
  induction f generalizing x with
  | zero => simpa [nodes] using Nat.one_le_pow _ _ h1
  | succ f ih =>
    obtain ⟨hc, hs⟩ := h x hx
    have hle : ((expand x).1.map (nodes expand f)).sum ≤
        ((expand x).1.map fun c ↦ μ c ^ 2).sum :=
      List.sum_le_sum fun c hcx ↦ ih (hc c hcx).1 (hc c hcx).2.1
    have hsq := sum_sq_le (expand x).1 μ (μ x) fun c hcx ↦ (hc c hcx).2.2
    have hm : (μ x - 1) * ((expand x).1.map μ).sum ≤ (μ x - 1) * μ x :=
      Nat.mul_le_mul_left _ hs
    have hsq' : (μ x - 1) * μ x + 1 ≤ μ x ^ 2 := by
      rw [Nat.sub_one_mul, pow_two]
      have := Nat.le_mul_self (μ x)
      omega
    simp only [nodes]
    omega

/-! ### The stack machine -/

/-- A frame of the stack machine: evaluate the node `x` with `fuel` levels, or replace the top `k`
values by `apply r` of them. -/
inductive Frame (α : Type u) (ρ : Type v) where
  | eval (fuel : ℕ) (x : α)
  | comb (r : ρ) (k : ℕ)
deriving Inhabited

/-- One step of the stack machine on a state `(frames, values)` (the top of each stack is its
head). An evaluation without fuel pushes `default`; one with fuel replaces itself by the
evaluations of the children and a combination of their values; a combination pops its values
(the first child's value is the deepest) and pushes the result. Without frames the machine
stops. -/
def stepM (expand : α → List α × ρ) (apply : ρ → List β → β) :
    List (Frame α ρ) × List β → List (Frame α ρ) × List β
  | ([], vs) => ([], vs)
  | (.eval 0 _ :: fs, vs) => (fs, default :: vs)
  | (.eval (f + 1) x :: fs, vs) =>
    ((expand x).1.map (.eval f) ++ .comb (expand x).2 (expand x).1.length :: fs, vs)
  | (.comb r k :: fs, vs) => (fs, apply r (vs.take k).reverse :: vs.drop k)

/-- The value computed by `N` steps of the stack machine from the single frame `eval fuel x`: the
top of the value stack. -/
def runM (expand : α → List α × ρ) (apply : ρ → List β → β) (fuel : ℕ) (x : α) (N : ℕ) : β :=
  ((stepM expand apply)^[N] ([.eval fuel x], [])).2.headD default

@[simp] theorem stepM_nil (vs : List β) : stepM expand apply ([], vs) = ([], vs) := rfl

@[simp] theorem stepM_eval_zero (x : α) (fs : List (Frame α ρ)) (vs : List β) :
    stepM expand apply (.eval 0 x :: fs, vs) = (fs, default :: vs) := rfl

@[simp] theorem stepM_eval_succ (f : ℕ) (x : α) (fs : List (Frame α ρ)) (vs : List β) :
    stepM expand apply (.eval (f + 1) x :: fs, vs) =
      ((expand x).1.map (.eval f) ++ .comb (expand x).2 (expand x).1.length :: fs, vs) := rfl

@[simp] theorem stepM_comb (r : ρ) (k : ℕ) (fs : List (Frame α ρ)) (vs : List β) :
    stepM expand apply (.comb r k :: fs, vs) =
      (fs, apply r (vs.take k).reverse :: vs.drop k) := rfl

/-- Evaluating a list of children, one after the other, given that each child evaluates. -/
private theorem stepM_iterate_evals (f : ℕ) (cs : List α)
    (ih : ∀ c ∈ cs, ∀ (fs : List (Frame α ρ)) (vs : List β),
      (stepM expand apply)^[steps expand f c] (.eval f c :: fs, vs) =
        (fs, evalTree expand apply f c :: vs))
    (fs : List (Frame α ρ)) (vs : List β) :
    (stepM expand apply)^[(cs.map (steps expand f)).sum] (cs.map (.eval f) ++ fs, vs) =
      (fs, (cs.map (evalTree expand apply f)).reverse ++ vs) := by
  induction cs generalizing vs with
  | nil => rfl
  | cons c cs ihc =>
    simp only [List.map_cons, List.sum_cons, List.cons_append, List.reverse_cons,
      List.append_assoc]
    rw [Nat.add_comm, Function.iterate_add_apply, ih c List.mem_cons_self,
      ihc fun c' hc' ↦ ih c' (List.mem_cons_of_mem _ hc')]
    rfl

/-- **The machine evaluates a node**: from `eval fuel x :: fs`, after `steps expand fuel x` steps
the frame has been replaced by the value of the node. -/
theorem stepM_iterate_eval (f : ℕ) (x : α) (fs : List (Frame α ρ)) (vs : List β) :
    (stepM expand apply)^[steps expand f x] (.eval f x :: fs, vs) =
      (fs, evalTree expand apply f x :: vs) := by
  induction f generalizing x fs vs with
  | zero => rfl
  | succ f ih =>
    have hk : (expand x).1.length =
        ((expand x).1.map (evalTree expand apply f)).reverse.length := by simp
    rw [steps, Function.iterate_succ_apply', Function.iterate_succ_apply, stepM_eval_succ,
      stepM_iterate_evals f _ (fun c _ ↦ ih c), stepM_comb]
    simp only [hk, List.take_left, List.drop_left, List.reverse_reverse]
    rfl

/-- The stopped machine stays stopped. -/
theorem stepM_iterate_nil (n : ℕ) (vs : List β) :
    (stepM expand apply)^[n] ([], vs) = ([], vs) :=
  Function.iterate_fixed rfl n

/-- After at least `steps` steps the machine has computed the value of the node and stopped. -/
theorem stepM_iterate_of_le {f : ℕ} {x : α} {N : ℕ} (h : steps expand f x ≤ N) :
    (stepM expand apply)^[N] ([.eval f x], []) = ([], [evalTree expand apply f x]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply, stepM_iterate_eval, stepM_iterate_nil]

/-- **The machine computes the evaluator.** -/
theorem runM_eq_evalTree {f : ℕ} {x : α} {N : ℕ} (h : steps expand f x ≤ N) :
    runM expand apply f x N = evalTree expand apply f x := by
  rw [runM, stepM_iterate_of_le h]
  rfl

/-! ### The intermediate states -/

/-- A frame belongs to the nodes `S` (pairs of fuel and node): it evaluates one of them, or
combines with the recipe of one of them that has fuel. -/
def FrameIn (expand : α → List α × ρ) (S : ℕ × α → Prop) : Frame α ρ → Prop
  | .eval g y => S (g, y)
  | .comb r k => ∃ g y, S (g + 1, y) ∧ r = (expand y).2 ∧ k = (expand y).1.length

variable (expand apply) in
/-- A part of a machine state built from the nodes `S`: at most `n` frames and at most `n`
values, each frame belonging to `S` and each value the value of a node of `S`. -/
structure Partial (S : ℕ × α → Prop) (n : ℕ) (fs : List (Frame α ρ)) (vs : List β) :
    Prop where
  length_frames : fs.length ≤ n
  length_vals : vs.length ≤ n
  frames : ∀ fr ∈ fs, FrameIn expand S fr
  vals : ∀ v ∈ vs, ∃ p, S p ∧ v = evalTree expand apply p.1 p.2

namespace Partial

variable {S S' : ℕ × α → Prop} {n n' : ℕ} {fs fs' : List (Frame α ρ)} {vs vs' : List β}

theorem mono (h : Partial expand apply S n fs vs) (hS : ∀ p, S p → S' p) (hn : n ≤ n') :
    Partial expand apply S' n' fs vs where
  length_frames := h.length_frames.trans hn
  length_vals := h.length_vals.trans hn
  frames fr hfr := by
    have := h.frames fr hfr
    cases fr with
    | eval g y => exact hS _ this
    | comb r k =>
      obtain ⟨g, y, hy, hr, hk⟩ := this
      exact ⟨g, y, hS _ hy, hr, hk⟩
  vals v hv := by
    obtain ⟨p, hp, rfl⟩ := h.vals v hv
    exact ⟨p, hS p hp, rfl⟩

theorem append (h : Partial expand apply S n fs vs) (h' : Partial expand apply S n' fs' vs') :
    Partial expand apply S (n + n') (fs ++ fs') (vs ++ vs') where
  length_frames := by simpa using Nat.add_le_add h.length_frames h'.length_frames
  length_vals := by simpa using Nat.add_le_add h.length_vals h'.length_vals
  frames fr hfr := (List.mem_append.1 hfr).elim (h.frames fr) (h'.frames fr)
  vals v hv := (List.mem_append.1 hv).elim (h.vals v) (h'.vals v)

theorem nil : Partial expand apply S n ([] : List (Frame α ρ)) ([] : List β) :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- A single value of a node. -/
theorem val {p : ℕ × α} (hp : S p) (hn : 1 ≤ n) :
    Partial expand apply S n ([] : List (Frame α ρ)) [evalTree expand apply p.1 p.2] :=
  ⟨by simp, by simpa using hn, by simp, fun v hv ↦ ⟨p, hp, List.mem_singleton.1 hv⟩⟩

end Partial

/-- The state while a list of children is being evaluated, given the statement for each child. -/
private theorem partial_evals (f : ℕ) (cs : List α)
    (ih : ∀ c ∈ cs, ∀ (fs : List (Frame α ρ)) (vs : List β) (i : ℕ), i ≤ steps expand f c →
      ∃ fs' vs', (stepM expand apply)^[i] (.eval f c :: fs, vs) = (fs' ++ fs, vs' ++ vs) ∧
        Partial expand apply (· ∈ nodeList expand f c) (nodes expand f c) fs' vs')
    (G : List (Frame α ρ)) (vs : List β) {j : ℕ} (hj : j ≤ (cs.map (steps expand f)).sum) :
    ∃ fs' vs', (stepM expand apply)^[j] (cs.map (.eval f) ++ G, vs) = (fs' ++ G, vs' ++ vs) ∧
      Partial expand apply (fun p ↦ ∃ c ∈ cs, p ∈ nodeList expand f c)
        (cs.map (nodes expand f)).sum fs' vs' := by
  induction cs generalizing vs j with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.le_zero] at hj
    subst hj
    exact ⟨[], [], rfl, Partial.nil⟩
  | cons c cs ihc =>
    have ih' : ∀ c' ∈ cs, _ := fun c' hc' ↦ ih c' (List.mem_cons_of_mem _ hc')
    have hS : ∀ p, p ∈ nodeList expand f c → ∃ c' ∈ c :: cs, p ∈ nodeList expand f c' :=
      fun p hp ↦ ⟨c, List.mem_cons_self, hp⟩
    have hS' : ∀ p, (∃ c' ∈ cs, p ∈ nodeList expand f c') →
        ∃ c' ∈ c :: cs, p ∈ nodeList expand f c' :=
      fun p ⟨c', hc', hp⟩ ↦ ⟨c', List.mem_cons_of_mem _ hc', hp⟩
    simp only [List.map_cons, List.sum_cons] at hj ⊢
    by_cases hjc : j ≤ steps expand f c
    · -- inside the first child
      obtain ⟨fs₁, vs₁, he, hp⟩ :=
        ih c List.mem_cons_self (cs.map (.eval f) ++ G) vs j hjc
      refine ⟨fs₁ ++ cs.map (.eval f), vs₁, by simpa using he, ?_⟩
      have hrest : Partial expand apply (fun p ↦ ∃ c' ∈ c :: cs, p ∈ nodeList expand f c')
          (cs.map (nodes expand f)).sum (cs.map (.eval f)) ([] : List β) := by
        refine ⟨?_, by simp, fun fr hfr ↦ ?_, by simp⟩
        · rw [List.length_map]
          calc cs.length = (cs.map fun _ ↦ 1).sum := by simp
            _ ≤ (cs.map (nodes expand f)).sum :=
              List.sum_le_sum fun c' _ ↦ one_le_nodes f c'
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hfr
          exact ⟨c', List.mem_cons_of_mem _ hc', self_mem_nodeList f c'⟩
      simpa using (hp.mono hS le_rfl).append hrest
    · -- the first child is done
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + steps expand f c :=
        ⟨j - steps expand f c, by omega⟩
      rw [Function.iterate_add_apply, List.cons_append, stepM_iterate_eval]
      obtain ⟨fs₂, vs₂, he, hp⟩ := ihc ih' (evalTree expand apply f c :: vs) (j := j') (by omega)
      refine ⟨fs₂, vs₂ ++ [evalTree expand apply f c], by simpa using he, ?_⟩
      have hv : Partial expand apply (fun p ↦ ∃ c' ∈ c :: cs, p ∈ nodeList expand f c')
          (nodes expand f c) ([] : List (Frame α ρ)) [evalTree expand apply f c] :=
        Partial.val (p := (f, c)) (hS _ (self_mem_nodeList f c)) (one_le_nodes f c)
      simpa [Nat.add_comm] using (hp.mono hS' le_rfl).append hv

/-- **The intermediate states of the evaluation of a node**: after `i ≤ steps` steps from
`eval fuel x :: fs`, the state is the old one with a part built from the nodes of the tree
prepended. -/
theorem partial_eval (f : ℕ) (x : α) (fs : List (Frame α ρ)) (vs : List β) {i : ℕ}
    (hi : i ≤ steps expand f x) :
    ∃ fs' vs', (stepM expand apply)^[i] (.eval f x :: fs, vs) = (fs' ++ fs, vs' ++ vs) ∧
      Partial expand apply (· ∈ nodeList expand f x) (nodes expand f x) fs' vs' := by
  have hstart : Partial expand apply (· ∈ nodeList expand f x) (nodes expand f x)
      [Frame.eval f x] ([] : List β) :=
    ⟨by simpa using one_le_nodes f x, by simp, by simpa [FrameIn] using self_mem_nodeList f x,
      by simp⟩
  induction f generalizing x fs vs i with
  | zero =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · exact ⟨[.eval 0 x], [], rfl, hstart⟩
    · exact ⟨[], [default], rfl, Partial.val (p := (0, x)) (self_mem_nodeList 0 x) le_rfl⟩
  | succ f ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨[.eval (f + 1) x], [], rfl, hstart⟩
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hsub : ∀ p, (∃ c ∈ (expand x).1, p ∈ nodeList expand f c) →
        p ∈ nodeList expand (f + 1) x := fun p ⟨c, hc, hp⟩ ↦ nodeList_subset_of_child hc hp
    rw [Function.iterate_succ_apply, stepM_eval_succ]
    by_cases hi' : i' ≤ ((expand x).1.map (steps expand f)).sum
    · -- the children are being evaluated
      obtain ⟨fs₁, vs₁, he, hp⟩ := partial_evals f (expand x).1
        (fun c _ fs vs i hi ↦ ih c fs vs hi
          ⟨by simpa using one_le_nodes f c, by simp,
            by simpa [FrameIn] using self_mem_nodeList f c, by simp⟩)
        (.comb (expand x).2 (expand x).1.length :: fs) vs hi'
      refine ⟨fs₁ ++ [.comb (expand x).2 (expand x).1.length], vs₁, by simpa using he, ?_⟩
      have hcomb : Partial expand apply (· ∈ nodeList expand (f + 1) x) 1
          [Frame.comb (expand x).2 (expand x).1.length] ([] : List β) :=
        ⟨by simp, by simp, by simpa [FrameIn] using ⟨f, x, self_mem_nodeList (f + 1) x, rfl, rfl⟩,
          by simp⟩
      simpa [nodes] using (hp.mono hsub le_rfl).append hcomb
    · -- the last step: the combination
      have hi'' : i' = ((expand x).1.map (steps expand f)).sum + 1 := by
        simp only [steps] at hi
        omega
      have hk : (expand x).1.length =
          ((expand x).1.map (evalTree expand apply f)).reverse.length := by simp
      rw [hi'', Function.iterate_succ_apply', stepM_iterate_evals f _
        (fun c _ ↦ stepM_iterate_eval f c), stepM_comb]
      simp only [hk, List.take_left, List.drop_left, List.reverse_reverse]
      exact ⟨[], [evalTree expand apply (f + 1) x], rfl,
        Partial.val (p := (f + 1, x)) (self_mem_nodeList (f + 1) x) (one_le_nodes _ _)⟩

/-- **Every state of the run** from `[eval fuel x]` has at most `nodes` frames and `nodes`
values; every frame belongs to the tree and every value is the value of a node of the tree. -/
theorem partial_runM (f : ℕ) (x : α) (i : ℕ) :
    Partial expand apply (· ∈ nodeList expand f x) (nodes expand f x)
      ((stepM expand apply)^[i] ([.eval f x], [])).1
      ((stepM expand apply)^[i] ([.eval f x], [])).2 := by
  by_cases hi : i ≤ steps expand f x
  · obtain ⟨fs', vs', he, hp⟩ := partial_eval (apply := apply) f x [] [] hi
    rw [he]
    simpa using hp
  · rw [stepM_iterate_of_le (Nat.le_of_not_le hi)]
    exact Partial.val (p := (f, x)) (self_mem_nodeList f x) (one_le_nodes f x)

end GraphicTSP.Tree
