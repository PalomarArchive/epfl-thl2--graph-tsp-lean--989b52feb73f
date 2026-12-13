module

public import GraphicTSP.Block.CirclePolyTime
public import GraphicTSP.Mass.CombineBridge

/-!
# The owned circle result

The circle result of `Block/Circle.lean` with its auxiliary vertices relabeled so that the network
is owned by the walk: `Circle.ownRes` is `Circle.res` with the network `Circle.ownNet`, which is
the relabeling `relabelNet (ownOf off cyc)` of `Mass` applied to the circle network
(`ownNet_eq_relabelNet`). The relabeling is injective on the circle's vertices (`ownOf_injOn`), so
the relabeling lemmas of `Mass` carry over well-formedness, soundness and bridgelessness.

* `OK.valid_ownRes`: the result is valid (type (A)) for the walk.
* `owned_ownRes`, `thirds_ownRes`: the network is owned by the walk and has constants in thirds.
* `value_ownRes` (`4k/3 − 4/3`), `beta_ownRes_eq`, `eff_ownRes_eq` (the same budget as `res`),
  `OK.beta_ownRes` (`4k/3` for `k ≥ 6`).
* `ownRes_polytime`, `ownRes'`: computed in polynomial time.
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Mass.Nets

namespace Circle

theorem ownNet_eq_relabelNet (tag off : ℕ) (cyc ces : List ℕ) (inc : List Inc) :
    ownNet tag off cyc ces inc = relabelNet (ownOf off cyc) (net tag off cyc ces inc) := rfl

/-- The circle of a walk as a result of type (A), with the owned circle network. -/
def ownRes (tag off : ℕ) (Gx : MGraph) (cyc ces : List ℕ) (inc : List Inc) : Res :=
  ⟨.A, ownNet tag off cyc ces inc, closedSol Gx ces cyc.length, [], []⟩

variable {tag off : ℕ} {Gx : MGraph} {cyc ces : List ℕ} {inc : List Inc}

@[simp] theorem ownRes_net : (ownRes tag off Gx cyc ces inc).net = ownNet tag off cyc ces inc :=
  rfl

/-- **The owned circle result is valid** for the walk. -/
theorem OK.valid_ownRes (hO : OK Gx cyc ces inc) (hG : Gx.WF) (hI : IncOK Gx cyc inc) :
    (ownRes tag off Gx cyc ces inc).Valid Gx cyc := by
  have hf : InjV (ownOf off cyc) (net tag off cyc ces inc) := ownOf_injOn tag off cyc ces inc
  obtain ⟨-, -, -, hc, -, h5, h6, h7, h8⟩ := hO.valid_res (tag := tag) (off := off) hG hI
  exact ⟨wf_relabelNet (wf_net hO) hf,
    (sound_relabelNet (wf_net hO).local hf Gx cyc).2 (sound_net hO hG), hI, hc,
    isBridgeless_relabelNet (net_bridgeless hO.k_pos), h5, h6, h7, h8⟩

/-- The owned circle network is owned by the walk. -/
theorem owned_ownRes : (ownRes tag off Gx cyc ces inc).net.Owned cyc :=
  owned_ownNet tag off cyc ces inc

theorem thirds_ownRes : (ownRes tag off Gx cyc ces inc).net.Thirds :=
  thirds_ownNet tag off cyc ces inc

theorem value_ownRes (hk : 0 < cyc.length) :
    (ownRes tag off Gx cyc ces inc).net.value = 4 / 3 * (cyc.length : ℚ) - 4 / 3 :=
  value_net (tag := tag) (off := off) (ces := ces) (inc := inc) hk

theorem beta_ownRes_eq :
    (ownRes tag off Gx cyc ces inc).beta = (res tag off Gx cyc ces inc).beta := rfl

theorem eff_ownRes_eq : (ownRes tag off Gx cyc ces inc).eff = (res tag off Gx cyc ces inc).eff :=
  rfl

/-- For `k ≥ 6` the owned circle meets the budget `4k/3`. -/
theorem OK.beta_ownRes (hO : OK Gx cyc ces inc) (hk : 6 ≤ cyc.length) :
    (ownRes tag off Gx cyc ces inc).beta = 4 / 3 * cyc.length :=
  hO.beta_res (tag := tag) (off := off) hk

/-! ### Polynomial time -/

variable {α : Type} {input : α ↪ List Bool}

/-- **The owned circle result** is computed in polynomial time. -/
theorem ownRes_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × MGraph × List ℕ × List ℕ × List Inc ↦
      ownRes p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encCircG encRes := by
  unfold ownRes
  polytime

@[fun_prop] theorem ownRes' {t o : α → ℕ} {G : α → MGraph} {cyc ces : α → List ℕ}
    {inc : α → List Inc} (ht : ComputableInPolyTime t input encUnary)
    (ho : ComputableInPolyTime o input encUnary) (hG : ComputableInPolyTime G input encMGraph)
    (hc : ComputableInPolyTime cyc input encUnaryList)
    (hs : ComputableInPolyTime ces input encUnaryList)
    (hi : ComputableInPolyTime inc input (encList encInc)) :
    ComputableInPolyTime (fun a ↦ ownRes (t a) (o a) (G a) (cyc a) (ces a) (inc a)) input
      encRes :=
  ownRes_polytime.comp (g := fun a ↦ ((t a, o a), G a, cyc a, ces a, inc a))
    ((ht.prod ho).prod (hG.prod (hc.prod (hs.prod hi))))

end Circle

end GraphicTSP
