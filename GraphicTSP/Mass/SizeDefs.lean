module

public import GraphicTSP.Mass.RoundPolyTime2

/-!
# The measure of the pass and the clamped unit results

The pass over the blocks feeds each unit's result to the block rounding of its parent block,
whose groups are the input of the parent unit. The contracts of the block algorithm and of the ring
algorithm bound their outputs additively in the measure of the growth clause of the block algorithm
(the encoded list plus 16 times the attachment weights). This file fixes the shared vocabulary of
the size argument (§7.9):

* `resMu r`, `grpMu gs`: the measures of a result and of a list of groups;
* `skelU G C T w`: the size of a unit's input other than its groups;
* `normG`: a fixed group with its multiset normalized to multiplicities `0, 1, 2` (same support
  and parity, smaller sum), applied to the groups before a unit is rounded, so that fixed groups
  cost a size bounded by the host graph;
* `res0`: the result returned when a unit's result exceeds its size budget (never on the inputs
  of the contract);
* `unitResK`: the clamped unit result.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM

/-- The measure of a result: its encoding as a one-element list plus 16 times its attachment
weight (the form of the growth clause of the ring algorithm). -/
def resMu (r : Res) : ℕ := (encList encRes [r]).length + 16 * r.net.attW

/-- The measure of a list of groups (the form of the growth clauses of the block and ring
algorithms). -/
def grpMu (gs : List Group) : ℕ :=
  (encList encGroup gs).length + 16 * (gs.map fun g ↦ g.net.attW).sum

/-- The size of the input of the unit `w` other than its groups. -/
def skelU (G : MGraph) (C : Cover) (T : BTree) (w : ℕ) : ℕ :=
  (encMGraph G).length + (encCover C).length + (encBTree T).length + w

/-- A fixed group with its multiset normalized (multiplicities `0, 1, 2`); variable groups are
unchanged. -/
def normG (g : Group) : Group := if g.var then g else { g with fix := normSol g.fix }

/-- The result returned by a clamped unit whose result exceeds its budget. -/
def res0 : Res := ⟨.A, emptyNet, [], [], []⟩

@[simp] theorem var_normG (g : Group) : (normG g).var = g.var := by
  unfold normG; split_ifs <;> rfl

@[simp] theorem U_normG (g : Group) : (normG g).U = g.U := by
  unfold normG; split_ifs <;> rfl

@[simp] theorem net_normG (g : Group) : (normG g).net = g.net := by
  unfold normG; split_ifs <;> rfl

theorem normG_of_var {g : Group} (h : g.var = true) : normG g = g := by
  simp [normG, h]

theorem fix_normG_of_fixed {g : Group} (h : g.var = false) : (normG g).fix = normSol g.fix := by
  simp [normG, h]

section Clamp

variable (J : JoinQuery → Option (List Bool)) (R : MGraph × RingIn → List Res)
  (P : MGraph → Cover → BTree → ℕ → List Group → List Res)
  (S : Bool → MGraph → Cover → BTree → ℕ → List Group → List Res)

/-- **The clamped unit result**: the result of `unitResP` on the normalized groups when it fits
the budget `grpMu gs + K (skelU + 2)^D`, `res0` otherwise. -/
def unitResK (K D : ℕ) (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ)
    (gs : List Group) : Res :=
  if resMu (unitResP J R P S walk G C T w (gs.map normG)) ≤
      grpMu gs + K * (skelU G C T w + 2) ^ D then
    unitResP J R P S walk G C T w (gs.map normG)
  else res0

/-- The closed solution at the root, with the clamped unit results. -/
def rootClosedNK (RB : MGraph × BlockIn → List Group) (K D : ℕ) (walk : Bool) (G : MGraph)
    (C : Cover) (T : BTree) : List ℕ :=
  normSol (rootClosed J RB G C T (unitResK J R P S K D walk G C T))

/-- **The rounding** with the clamped unit results. -/
def roundCoverK (RB : MGraph × BlockIn → List Group) (BT : MGraph × Cover → BTree)
    (D : MGraph × List (ℕ × ℕ) × List ℕ → List ℕ) (K E : ℕ)
    (x : Bool × MGraph × Cover) : List ℕ :=
  D (x.2.1, x.2.2.artEdges, rootClosedNK J R P S RB K E x.1 x.2.1 x.2.2 (BT (x.2.1, x.2.2)))

theorem unitResK_of_le {K D : ℕ} {walk : Bool} {G : MGraph} {C : Cover} {T : BTree} {w : ℕ}
    {gs : List Group}
    (h : resMu (unitResP J R P S walk G C T w (gs.map normG)) ≤
      grpMu gs + K * (skelU G C T w + 2) ^ D) :
    unitResK J R P S K D walk G C T w gs = unitResP J R P S walk G C T w (gs.map normG) := by
  simp [unitResK, h]

theorem resMu_unitResK_le (K D : ℕ) (walk : Bool) (G : MGraph) (C : Cover) (T : BTree) (w : ℕ)
    (gs : List Group) :
    resMu (unitResK J R P S K D walk G C T w gs) ≤
      max (grpMu gs + K * (skelU G C T w + 2) ^ D) (resMu res0) := by
  unfold unitResK
  split_ifs with h
  · exact le_max_of_le_left h
  · exact le_max_right _ _

end Clamp

end GraphicTSP.Mass
