module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import GraphicTSP.Six.Spec

/-!
# The path lemma: definitions (§§10.1–10.4)

The objects of the random-walk proof of the path lemma (Lemma 10.3), shared by the files of
`Six/Flight/`. Everything is a finite weighted sum: no measure theory.

* **Graph.** A finite type `V` with a simple graph `Q`; every vertex is active (the partition
  corollary passes to the subtype of the active set). `deg Q x` counts the neighbors of `x`,
  `bdry Q S` the ordered pairs `(x, y)` with `x ∈ S`, `y ∉ S` adjacent, `MaxDeg Q D` bounds the
  degrees and `Expands Q K d` says that every nonempty set of at most `K` vertices has more than
  `d |S|` boundary edges.
* **Walk.** `walkP Q D`, the `D`-regularized lazy walk `1 − (2D)⁻¹ L_Q`: transition `1/(2D)` along
  an edge and holding probability `1 − deg x/(2D)` (§10.2). `walkWt P w` is the product of the
  transitions of a walk `w : Fin (n + 1) → V`.
* **Comb** (Definition 10.6). For parameters `T, m` (`T` is the `J` of the paper): a main path of
  length `combLen T m = 4T(m + 1)` with an arm of `2T` vertices at each fork `fork T k = 4T(k + 1)`,
  `k < m`. The vertex type is `CombV T m = Fin (combLen T m + 1) ⊕ (Fin m × Fin (2T))`, where
  `inr (k, s)` is at depth `s + 1` on arm `k`; `combDist` is the tree distance, by the explicit
  formula through the attachment point `pos` and the depth `dep`. A comb map is `φ : CombV T m → V`,
  with weight `combWt P φ` (uniform start, independent transitions along the tree edges).
* **Separation** (Definition 10.9): `Sep φ v` says that no two comb vertices `a, b` with
  `T ≤ d(a, b)` and `d(a, v) ≤ d(a, b)` have the same image.
* **Spiders** (Definition 10.7). `Spider V T = V × (Fin 3 → Fin (2T) → V)`: a root and three legs of
  `2T` steps; `ψ.leg i s` is the vertex at time `s` on leg `i` (time `0` is the root). Leg `0` runs
  backward along the main path from a fork, leg `1` forward, leg `2` along the arm (`spiderAt φ k`).
  `spWt P ψ` is the spider weight, `Local ψ` the separation condition restricted to the spider,
  `Lazy Q ψ` says that each leg moves along edges of `Q` or stays.
* **The construction at a spider** (§10.4), all symmetric in the legs:
  - `hSet ψ`, the vertices visited by the legs in their first `T` steps;
  - `fvt ψ u`, the first time `u` is visited (within the first `T` steps);
  - `par Q ψ u`, the parent in the first-visit tree: a neighbor of `u` in `hSet ψ` visited
    earlier, chosen by a fixed rule (`pick`) from a set that does not depend on the order of the
    legs;
  - `IsAnc`, `ancDist`: ancestors in that tree;
  - `lastVis ψ i`, the last time in `[0, 2T]` at which leg `i` is in `hSet ψ`, the last vertex
    `xv ψ i` and the exit vertex `zv ψ i` after it;
  - `med Q ψ`, the deepest vertex that is an ancestor of at least two of the `xv ψ i`;
  - `first Q ψ i`, the other end of the first edge from `med Q ψ` towards `xv ψ i` (the exit
    edge to `zv ψ i` when `med Q ψ = xv ψ i`);
  - `Good Q lab ψ i j`: the turn `first i → med → first j` is good;
  - `treePath Q ψ`, the path of the tree from `xv ψ 0` to `xv ψ 1` up to their lowest common
    ancestor `lca Q ψ` and down, listed as `tpAt Q ψ n` for `n ≤ tpLen Q ψ`.
-/

@[expose] public section

namespace GraphicTSP.Flight

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### The graph and the walk matrix -/

section Graph

variable (Q : SimpleGraph V) [DecidableRel Q.Adj]

/-- The number of neighbors of `x`. -/
def deg (x : V) : ℕ := (univ.filter (Q.Adj x)).card

/-- The ordered pairs `(x, y)` of adjacent vertices. -/
def adjPairs : Finset (V × V) := (univ ×ˢ univ).filter fun p ↦ Q.Adj p.1 p.2

/-- The number of edges from `S` to its complement. -/
def bdry (S : Finset V) : ℕ := ((S ×ˢ Sᶜ).filter fun p ↦ Q.Adj p.1 p.2).card

/-- Every vertex has at most `D` neighbors. -/
def MaxDeg (D : ℕ) : Prop := ∀ x, deg Q x ≤ D

/-- Every nonempty set of at most `K` vertices has more than `d |S|` edges to its complement. -/
def Expands (K : ℕ) (d : ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card ≤ K → d * S.card < bdry Q S

/-- The `D`-regularized lazy walk `1 − (2D)⁻¹ L_Q`: transition `1/(2D)` along each edge, holding
probability `1 − deg x/(2D)`. -/
noncomputable def walkP (D : ℕ) : Matrix V V ℝ := fun x y ↦
  (if x = y then 1 - (deg Q x : ℝ) / (2 * D) else 0) + (if Q.Adj x y then (1 : ℝ) / (2 * D) else 0)

end Graph

/-- The weight of a walk `w` of `n` steps: the product of its transitions. -/
noncomputable def walkWt (P : Matrix V V ℝ) {n : ℕ} (w : Fin (n + 1) → V) : ℝ :=
  ∏ i : Fin n, P (w i.castSucc) (w i.succ)

/-! ### The comb -/

/-- The length `4T(m + 1)` of the main path of the comb. -/
def combLen (T m : ℕ) : ℕ := 4 * T * (m + 1)

/-- The position `4T(k + 1)` of fork `k` on the main path. -/
def fork (T k : ℕ) : ℕ := 4 * T * (k + 1)

lemma fork_add_le {T m : ℕ} (k : Fin m) : fork T k + 4 * T ≤ combLen T m := by
  have := k.isLt
  unfold fork combLen
  have : 4 * T * (k + 1) + 4 * T = 4 * T * (k + 2) := by ring
  rw [this]
  exact Nat.mul_le_mul_left _ (by omega)

lemma fork_le {T m : ℕ} (k : Fin m) : fork T k ≤ combLen T m := by
  have := fork_add_le (T := T) k
  omega

/-- The vertices of the comb: the main path `inl p`, `p ≤ 4T(m + 1)`, and the arm vertices
`inr (k, s)`, at depth `s + 1` on the arm at fork `k`. -/
abbrev CombV (T m : ℕ) : Type := Fin (combLen T m + 1) ⊕ (Fin m × Fin (2 * T))

namespace CombV

variable {T m : ℕ}

/-- The main-path vertex at position `p` (clamped to the length of the path). -/
def main (p : ℕ) : CombV T m := .inl ⟨min p (combLen T m), by omega⟩

/-- The fork vertex `k` on the main path. -/
def forkV (k : Fin m) : CombV T m := .inl ⟨fork T k, by have := fork_le (T := T) k; omega⟩

/-- The attachment point on the main path. -/
def pos : CombV T m → ℕ
  | .inl p => p
  | .inr (k, _) => fork T k

/-- The depth: `0` on the main path, `s + 1` at `inr (k, s)`. -/
def dep : CombV T m → ℕ
  | .inl _ => 0
  | .inr (_, s) => s + 1

end CombV

/-- The distance in the comb. -/
def combDist {T m : ℕ} (a b : CombV T m) : ℕ :=
  if a.pos = b.pos then Nat.dist a.dep b.dep else a.dep + b.dep + Nat.dist a.pos b.pos

/-- The weight of a comb map: uniform start and independent transitions along the tree edges
(main walk, then each arm from its fork). -/
noncomputable def combWt {T m : ℕ} (P : Matrix V V ℝ) (φ : CombV T m → V) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * walkWt P (fun p ↦ φ (.inl p)) *
    ∏ k : Fin m, walkWt P (Fin.cons (φ (CombV.forkV k)) (fun s ↦ φ (.inr (k, s))) :
      Fin (2 * T + 1) → V)

/-- **Separation at `v`** (Definition 10.9): no two comb vertices `a, b` with `T ≤ d(a, b)` and
`d(a, v) ≤ d(a, b)` have the same image. -/
def Sep {T m : ℕ} (φ : CombV T m → V) (v : CombV T m) : Prop :=
  ∀ a b : CombV T m, T ≤ combDist a b → combDist a v ≤ combDist a b → φ a ≠ φ b

instance {T m : ℕ} (φ : CombV T m → V) (v : CombV T m) : Decidable (Sep φ v) := by
  unfold Sep; infer_instance

/-! ### Spiders -/

/-- A spider: a root and three legs of `2T` steps. -/
abbrev Spider (V : Type) (T : ℕ) : Type := V × (Fin 3 → Fin (2 * T) → V)

namespace Spider

variable {T : ℕ}

/-- The vertex at time `s` on leg `i` (the root at time `0`; the root again after time `2T`). -/
def leg (ψ : Spider V T) (i : Fin 3) (s : ℕ) : V :=
  if h : s < 2 * T + 1 then (Fin.cons ψ.1 (ψ.2 i) : Fin (2 * T + 1) → V) ⟨s, h⟩ else ψ.1

/-- The spider with its legs permuted: leg `i` of `ψ.perm σ` is leg `σ i` of `ψ`. -/
def perm (ψ : Spider V T) (σ : Equiv.Perm (Fin 3)) : Spider V T := (ψ.1, fun i ↦ ψ.2 (σ i))

end Spider

/-- The weight of a spider: uniform root and independent legs. -/
noncomputable def spWt {T : ℕ} (P : Matrix V V ℝ) (ψ : Spider V T) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∏ i : Fin 3, walkWt P (Fin.cons ψ.1 (ψ.2 i) : Fin (2 * T + 1) → V)

/-- The spider of radius `2T` of a comb map around fork `k`: leg `0` backward along the main
path, leg `1` forward, leg `2` along the arm. -/
def spiderAt {T m : ℕ} (φ : CombV T m → V) (k : Fin m) : Spider V T :=
  (φ (CombV.forkV k), ![fun s ↦ φ (CombV.main (fork T k - (s + 1))),
    fun s ↦ φ (CombV.main (fork T k + (s + 1))), fun s ↦ φ (.inr (k, s))])

/-- The distance between time `s` on leg `i` and time `t` on leg `j`. -/
def spDist (i : Fin 3) (s : ℕ) (j : Fin 3) (t : ℕ) : ℕ := if i = j then Nat.dist s t else s + t

/-- The separation condition restricted to a spider. -/
def Local {T : ℕ} (ψ : Spider V T) : Prop :=
  ∀ (i j : Fin 3) (s t : ℕ), s ≤ 2 * T → t ≤ 2 * T → T ≤ spDist i s j t → s ≤ spDist i s j t →
    ψ.leg i s ≠ ψ.leg j t

noncomputable instance {T : ℕ} (ψ : Spider V T) : Decidable (Local ψ) := by
  unfold Local; exact Classical.dec _

/-- Each leg moves along an edge of `Q` or stays. -/
def Lazy (Q : SimpleGraph V) {T : ℕ} (ψ : Spider V T) : Prop :=
  ∀ (i : Fin 3) (s : ℕ), s < 2 * T →
    ψ.leg i s = ψ.leg i (s + 1) ∨ Q.Adj (ψ.leg i s) (ψ.leg i (s + 1))

/-! ### The local construction -/

/-- A fixed choice of an element of `S` (`d` when `S` is empty). -/
noncomputable def pick (S : Finset V) (d : V) : V := if h : S.Nonempty then h.choose else d

section Local

variable (Q : SimpleGraph V) [DecidableRel Q.Adj] {T : ℕ}

/-- `u` is visited at time `s` by some leg. -/
def occ (ψ : Spider V T) (s : ℕ) (u : V) : Prop := ∃ i, ψ.leg i s = u

/-- The vertices visited by the legs in their first `T` steps. -/
def hSet (ψ : Spider V T) : Finset V :=
  (univ : Finset (Fin 3 × Fin (T + 1))).image fun p ↦ ψ.leg p.1 p.2

open Classical in
/-- The first time `u` is visited, within the first `T` steps (`0` if never). -/
noncomputable def fvt (ψ : Spider V T) (u : V) : ℕ :=
  if h : ∃ s, s ≤ T ∧ occ ψ s u then Nat.find h else 0

/-- The parent of `u` in the first-visit tree: a neighbor of `u` in `hSet ψ` visited earlier,
chosen by `pick` (the root is its own parent). -/
noncomputable def par (ψ : Spider V T) (u : V) : V :=
  pick ((hSet ψ).filter fun v ↦ fvt ψ v < fvt ψ u ∧ Q.Adj v u) ψ.1

/-- `a` is an ancestor of `u` (or `u` itself) in the first-visit tree. -/
def IsAnc (ψ : Spider V T) (a u : V) : Prop := ∃ n, (par Q ψ)^[n] u = a

open Classical in
/-- The number of parent steps from `u` up to its ancestor `a`. -/
noncomputable def ancDist (ψ : Spider V T) (u a : V) : ℕ :=
  if h : IsAnc Q ψ a u then Nat.find h else 0

/-- The last time in `[0, 2T]` at which leg `i` is in `hSet ψ`. -/
def lastVis (ψ : Spider V T) (i : Fin 3) : ℕ :=
  Nat.findGreatest (fun s ↦ ψ.leg i s ∈ hSet ψ) (2 * T)

/-- The last vertex of leg `i` in `hSet ψ`. -/
def xv (ψ : Spider V T) (i : Fin 3) : V := ψ.leg i (lastVis ψ i)

/-- The vertex of leg `i` right after its last visit to `hSet ψ`. -/
def zv (ψ : Spider V T) (i : Fin 3) : V := ψ.leg i (lastVis ψ i + 1)

open Classical in
/-- The vertices of `hSet ψ` that are ancestors of at least two of the last vertices. -/
noncomputable def anc2 (ψ : Spider V T) : Finset V :=
  (hSet ψ).filter fun u ↦ ∃ i j : Fin 3, i ≠ j ∧ IsAnc Q ψ u (xv ψ i) ∧ IsAnc Q ψ u (xv ψ j)

/-- The median of the three last vertices: the deepest vertex of `anc2`. -/
noncomputable def med (ψ : Spider V T) : V :=
  pick (@Finset.filter V (fun u ↦ ∀ v ∈ anc2 Q ψ, fvt ψ v ≤ fvt ψ u) (Classical.decPred _)
    (anc2 Q ψ)) ψ.1

open Classical in
/-- The other end of the first edge from the median towards the last vertex of leg `i`: the exit
vertex `zv ψ i` when the median is that last vertex, the child on the way down when the median is
an ancestor of it, and the parent of the median otherwise. -/
noncomputable def first (ψ : Spider V T) (i : Fin 3) : V :=
  if med Q ψ = xv ψ i then zv ψ i
  else if IsAnc Q ψ (med Q ψ) (xv ψ i) then
    (par Q ψ)^[ancDist Q ψ (xv ψ i) (med Q ψ) - 1] (xv ψ i)
  else par Q ψ (med Q ψ)

/-- The turn from `first i` through the median to `first j` is good. -/
def Good (lab : V → V → ZMod 6) (ψ : Spider V T) (i j : Fin 3) : Prop :=
  goodTurn lab (first Q ψ i) (med Q ψ) (first Q ψ j)

noncomputable instance (lab : V → V → ZMod 6) (ψ : Spider V T) (i j : Fin 3) :
    Decidable (Good Q lab ψ i j) := by
  unfold Good goodTurn; infer_instance

open Classical in
/-- The number of parent steps from `xv ψ 0` up to the lowest common ancestor of `xv ψ 0` and
`xv ψ 1`. -/
noncomputable def lcaSteps (ψ : Spider V T) : ℕ :=
  if h : ∃ n, IsAnc Q ψ ((par Q ψ)^[n] (xv ψ 0)) (xv ψ 1) then Nat.find h else 0

/-- The lowest common ancestor of `xv ψ 0` and `xv ψ 1`. -/
noncomputable def lca (ψ : Spider V T) : V := (par Q ψ)^[lcaSteps Q ψ] (xv ψ 0)

/-- The number of edges of the tree path from `xv ψ 0` to `xv ψ 1`. -/
noncomputable def tpLen (ψ : Spider V T) : ℕ := lcaSteps Q ψ + ancDist Q ψ (xv ψ 1) (lca Q ψ)

/-- The vertex at position `n` of the tree path: `n` parent steps up from `xv ψ 0` while
`n ≤ lcaSteps Q ψ`, then down towards `xv ψ 1`. -/
noncomputable def tpAt (ψ : Spider V T) (n : ℕ) : V :=
  if n ≤ lcaSteps Q ψ then (par Q ψ)^[n] (xv ψ 0) else (par Q ψ)^[tpLen Q ψ - n] (xv ψ 1)

/-- The path of the first-visit tree from `xv ψ 0` to `xv ψ 1`: up to their lowest common
ancestor, then down. -/
noncomputable def treePath (ψ : Spider V T) : List V :=
  (List.range (tpLen Q ψ + 1)).map (tpAt Q ψ)

end Local

end GraphicTSP.Flight
