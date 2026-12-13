module

public import GraphicTSP.Reduce.Greedy
public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Polynomial-time certificate: the greedy split rule

The greedy split rule `greedySplit` of `Reduce/Greedy.lean` is defined by structural recursion
(`pickBig`, `prefixSplit`). For the polynomial-time certificate we restate both recursions in
closed form with list indexing (`pickBigC`, `prefixLen`), prove the closed forms equal to the
originals, and certify the closed forms with the `polytime` tactic.

## Main results

* `greedySplit_eq`: `greedySplit K = greedySplitC K`.
* `greedySplit_polytime`: the greedy split rule runs in polynomial time.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open Turing.MultiTapeTM ComputableInPolyTime PolyTime

variable {α : Type} {input : α ↪ List Bool}

/-! ### Closed forms -/

/-- The index of the first component with at least `K` vertices. -/
def bigIdx (K : ℕ) (l : List (List ℕ)) : ℕ := l.findIdx fun c ↦ decide (K ≤ c.length)

/-- `pickBig` in closed form. -/
def pickBigC (K : ℕ) (l : List (List ℕ)) : Option (List ℕ × List (List ℕ)) :=
  if bigIdx K l < l.length then
    some (l.getD (bigIdx K l) [], l.take (bigIdx K l) ++ l.drop (bigIdx K l + 1))
  else none

theorem pickBig_eq (K : ℕ) : ∀ l, pickBig K l = pickBigC K l
  | [] => by simp [pickBig, pickBigC, bigIdx]
  | c :: cs => by
    by_cases h : K ≤ c.length
    · simp [pickBig, pickBigC, bigIdx, h, List.findIdx_cons]
    · simp only [pickBig, h, ↓reduceIte]
      rw [pickBig_eq K cs]
      simp only [pickBigC, bigIdx, List.findIdx_cons, h, decide_false]
      split_ifs <;> simp_all

/-- The length of the prefix taken by `prefixSplit`. -/
def prefixLen (K : ℕ) (l : List (List ℕ)) : ℕ :=
  min ((List.range l.length).findIdx (fun j ↦ decide (K ≤ total (l.take (j + 1)))) + 1) l.length

theorem prefixSplit_eq : ∀ (K : ℕ) (l : List (List ℕ)),
    prefixSplit K l = (l.take (prefixLen K l), l.drop (prefixLen K l))
  | K, [] => by simp [prefixSplit, prefixLen]
  | K, c :: cs => by
    by_cases h : K ≤ c.length
    · have : prefixLen K (c :: cs) = 1 := by
        simp [prefixLen, List.range_succ_eq_map, List.findIdx_cons, h]
      rw [this]
      simp [prefixSplit, h]
    · have hp : prefixLen K (c :: cs) = prefixLen (K - c.length) cs + 1 := by
        have hf : ((List.range cs.length).map Nat.succ).findIdx
            (fun j ↦ decide (K ≤ total ((c :: cs).take (j + 1)))) =
            (List.range cs.length).findIdx
              (fun j ↦ decide (K - c.length ≤ total (cs.take (j + 1)))) := by
          rw [List.findIdx_map]
          congr 1
          funext j
          simp only [Function.comp_apply, Nat.succ_eq_add_one, List.take_succ_cons, total_cons]
          exact decide_eq_decide.2 (by omega)
        have h0 : decide (K ≤ total ((c :: cs).take (0 + 1))) = false := by simp [h]
        unfold prefixLen
        rw [List.length_cons, List.range_succ_eq_map, List.findIdx_cons, h0, hf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      have hs : prefixSplit K (c :: cs) =
          (c :: (prefixSplit (K - c.length) cs).1, (prefixSplit (K - c.length) cs).2) := by
        simp [prefixSplit, h]
      rw [hp, hs, prefixSplit_eq (K - c.length) cs]
      simp

/-- `greedyCand` in closed form. -/
def greedyCandC (K : ℕ) (comps : List (List ℕ)) : List (List ℕ) × List (List ℕ) :=
  (pickBigC K comps).elim (comps.take (prefixLen K comps), comps.drop (prefixLen K comps))
    fun r ↦ ([r.1], r.2)

/-- `greedySplit` in closed form. -/
def greedySplitC (K : ℕ) (comps : List (List ℕ)) : Option (List (List ℕ) × List (List ℕ)) :=
  if K ≤ total (greedyCandC K comps).1 ∧ K ≤ total (greedyCandC K comps).2 then
    some (greedyCandC K comps)
  else none

theorem greedyCand_eq (K : ℕ) (comps : List (List ℕ)) :
    greedyCand K comps = greedyCandC K comps := by
  unfold greedyCand greedyCandC
  rw [pickBig_eq, prefixSplit_eq]
  cases pickBigC K comps <;> rfl

theorem greedySplit_eq (K : ℕ) (comps : List (List ℕ)) :
    greedySplit K comps = greedySplitC K comps := by
  unfold greedySplit greedySplitC
  rw [greedyCand_eq]

/-! ### Certificates -/

/-- Lists of components. -/
abbrev encComps : List (List ℕ) ↪ List Bool := encList (encList encUnary)

theorem total_polytime : ComputableInPolyTime total encComps encUnary := by
  unfold total
  polytime

@[fun_prop]
theorem total' {f : α → List (List ℕ)} (hf : ComputableInPolyTime f input encComps) :
    ComputableInPolyTime (fun a ↦ total (f a)) input encUnary :=
  total_polytime.comp hf

theorem pickBigC_polytime (K : ℕ) : ComputableInPolyTime (pickBigC K) encComps
    (encOption (encPair (encList encUnary) encComps)) := by
  unfold pickBigC bigIdx
  simp only [getD_eq_getDL, findIdx_eq_idxOf_map]
  polytime

@[fun_prop]
theorem pickBigC' (K : ℕ) {f : α → List (List ℕ)} (hf : ComputableInPolyTime f input encComps) :
    ComputableInPolyTime (fun a ↦ pickBigC K (f a)) input
      (encOption (encPair (encList encUnary) encComps)) :=
  (pickBigC_polytime K).comp hf

theorem prefixLen_polytime (K : ℕ) : ComputableInPolyTime (prefixLen K) encComps encUnary := by
  unfold prefixLen
  simp only [findIdx_eq_idxOf_map]
  polytime

@[fun_prop]
theorem prefixLen' (K : ℕ) {f : α → List (List ℕ)} (hf : ComputableInPolyTime f input encComps) :
    ComputableInPolyTime (fun a ↦ prefixLen K (f a)) input encUnary :=
  (prefixLen_polytime K).comp hf

theorem greedyCandC_polytime (K : ℕ) : ComputableInPolyTime (greedyCandC K) encComps
    (encPair encComps encComps) := by
  unfold greedyCandC
  polytime

@[fun_prop]
theorem greedyCandC' (K : ℕ) {f : α → List (List ℕ)} (hf : ComputableInPolyTime f input encComps) :
    ComputableInPolyTime (fun a ↦ greedyCandC K (f a)) input (encPair encComps encComps) :=
  (greedyCandC_polytime K).comp hf

theorem greedySplitC_polytime (K : ℕ) : ComputableInPolyTime (greedySplitC K) encComps
    (encOption (encPair encComps encComps)) := by
  unfold greedySplitC
  polytime

/-- **The greedy split rule runs in polynomial time.** -/
theorem greedySplit_polytime (K : ℕ) : ComputableInPolyTime (greedySplit K) encComps
    (encOption (encPair encComps encComps)) := by
  rw [show greedySplit K = greedySplitC K from funext (greedySplit_eq K)]
  exact greedySplitC_polytime K

@[fun_prop]
theorem greedySplit' (K : ℕ) {f : α → List (List ℕ)} (hf : ComputableInPolyTime f input encComps) :
    ComputableInPolyTime (fun a ↦ greedySplit K (f a)) input
      (encOption (encPair encComps encComps)) :=
  (greedySplit_polytime K).comp hf

end GraphicTSP.Reduce
