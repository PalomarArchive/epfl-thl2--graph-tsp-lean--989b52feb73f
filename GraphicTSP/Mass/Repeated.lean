module

public import GraphicTSP.Mass.UnitNets

/-!
# Repeated visits and passing the child savings (Lemmas 7.11, 7.19 and 8.5)

The requirements of the units of the rest of the tree (`ReqTop`, `Mass/Shares.lean`) from their
candidates:

* `pass_simple` (**Lemma 7.19** for `d = 0`): the ring outcome on a simple cycle of length at least
  six with at least two distinct ports gives, among the candidates of the ring algorithm and their
  mixtures (`mixMenu`), a valid result with `eff ≤ 4k/3 + F`; `reqTop_simple` states it as `ReqTop`.
* The arithmetic of (A) results at repeated visits (Lemmas 7.11 and 8.5) and of exceptional units:
  an (A) network with a closed solution of size at most its value has `β ≤ value + 2`
  (`beta_le_value_add_two`); the tree-credit value `4k/3 − 2(d+1)/3` meets `ReqTop` for `d ≥ 3`
  (`reqTop_treeCredit`) and for exceptional units (`reqTop_exc_treeCredit`); a network `7/3` below
  the budget meets it for `d ≤ 2` (`reqTop_split`, the splitting test `Σ min(4, j) ≥ 7`).
* `value_treeNet_le`: the tree-credit network of a unit (tree of `n_v − 1` steps among at most `k`
  steps) has value at most `4k/3 − 2(d+1)/3` (Lemma 7.10).
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph

section Requirements

theorem reqTop_nonexc {U : UnitW} (he : U.exc = false) {F : ℚ} {r : Res} :
    ReqTop U F r ↔ r.eff ≤ 4 / 3 * U.k + F - U.d / 9 := by
  simp [ReqTop, he]

theorem reqTop_exc {U : UnitW} (he : U.exc = true) {F : ℚ} {r : Res} :
    ReqTop U F r ↔ r.ty = .A ∧ r.beta ≤ 4 / 3 * U.k + F + 4 / 3 - 2 / 3 * U.d := by
  simp [ReqTop, he]

theorem eff_of_A {r : Res} (hty : r.ty = .A) : r.eff = r.beta := by
  simp [Res.eff, hty]

theorem beta_of_A {r : Res} (hty : r.ty = .A) :
    r.beta = max (r.net.value + 4 / 3) ((r.closed.sum : ℚ) + 2) := by
  simp only [Res.beta, hty]

/-- An (A) result whose closed solution costs at most the value of its network has
`β ≤ value + 2` (as in Lemma 7.8, where the network itself gives the closed solution). -/
theorem beta_le_value_add_two {r : Res} (hty : r.ty = .A)
    (hc : (r.closed.sum : ℚ) ≤ r.net.value) : r.beta ≤ r.net.value + 2 := by
  rw [beta_of_A hty]
  exact max_le (by linarith) (by linarith)

end Requirements

/-! ### Lemma 7.19: a simple cycle -/

section Pass

variable {Gx : MGraph} {ri : RingIn} {cands : List Res}

/-- **Lemma 7.19, a simple cycle** (`d = 0`): the ring outcome on a cycle of length at least six
with at least two distinct ports gives a valid result of effective budget at most `4k/3 + F` among
the candidates of the ring algorithm and their (A) mixtures. -/
theorem pass_simple (hval : ∀ r ∈ cands, r.Valid Gx ri.W) (hout : RingOutcome Gx ri cands)
    (hk : 6 ≤ ri.k) (hports : 2 ≤ ri.ports.length) :
    ∃ r ∈ mixMenu cands, r.Valid Gx ri.W ∧ r.eff ≤ 4 / 3 * ri.k + ri.F := by
  obtain ⟨F', hF', hnet, hbr⟩ := hout
  rcases hbr with hcl | ⟨C, -, -, hnA, -⟩
  · obtain ⟨r, hr, hv, hty, hb⟩ := exists_mixA hval hnet hcl
    exact ⟨r, hr, hv, by rw [eff_of_A hty]; linarith⟩
  · obtain ⟨r, hr, -, hb⟩ := hnA hk hports
    exact ⟨r, List.mem_append_left _ hr, hval r hr, by linarith [eff_le_beta r]⟩

/-- **Lemma 7.19** as the requirement of a nonexceptional simple unit of the rest of the tree
(its cycle is the cycle of the ring input, `F` at least the charges of its groups). -/
theorem reqTop_simple {U : UnitW} (he : U.exc = false) (hd : U.d = 0) (hk : ri.k = U.k)
    {F : ℚ} (hF : ri.F ≤ F) (hval : ∀ r ∈ cands, r.Valid Gx ri.W)
    (hout : RingOutcome Gx ri cands) (h6 : 6 ≤ ri.k) (hports : 2 ≤ ri.ports.length) :
    ∃ r ∈ mixMenu cands, r.Valid Gx ri.W ∧ ReqTop U F r := by
  obtain ⟨r, hr, hv, hb⟩ := pass_simple hval hout h6 hports
  refine ⟨r, hr, hv, (reqTop_nonexc he).2 ?_⟩
  rw [hd, ← hk]
  push_cast
  linarith

end Pass

/-! ### The arithmetic of repeated visits and of exceptional units -/

section Repeats

variable {U : UnitW} {F : ℚ} {r : Res}

/-- **Lemma 7.11, `d ≥ 3`** (the tree-credit value and `2(d+1)/3 ≥ 2 + d/9`): an (A) result of
value at most `4k/3 − 2(d+1)/3 + F` with a closed solution of size at most its value. -/
theorem reqTop_treeCredit (he : U.exc = false) (hd : 3 ≤ U.d) (hty : r.ty = .A)
    (hv : r.net.value ≤ 4 / 3 * U.k - 2 / 3 * (U.d + 1) + F)
    (hc : (r.closed.sum : ℚ) ≤ r.net.value) : ReqTop U F r := by
  refine (reqTop_nonexc he).2 ?_
  rw [eff_of_A hty]
  have := beta_le_value_add_two hty hc
  have hd' : (3 : ℚ) ≤ U.d := by exact_mod_cast hd
  linarith

/-- **Exceptional units** (Lemma 7.11): an (A) result of value at most
`4k/3 − 2(d+1)/3 + F` with a closed solution of size at most its value. -/
theorem reqTop_exc_treeCredit (he : U.exc = true) (hty : r.ty = .A)
    (hv : r.net.value ≤ 4 / 3 * U.k - 2 / 3 * (U.d + 1) + F)
    (hc : (r.closed.sum : ℚ) ≤ r.net.value) : ReqTop U F r := by
  refine (reqTop_exc he).2 ⟨hty, ?_⟩
  have := beta_le_value_add_two hty hc
  linarith

/-- **Lemma 8.5 (b), splitting the walk** (`Σ min(4, j) ≥ 7`, `d ≤ 2`): an (A) result of value at
most `4k/3 + F − 7/3` with a closed solution of size at most its value. -/
theorem reqTop_split (he : U.exc = false) (hd : U.d ≤ 2) (hty : r.ty = .A)
    (hv : r.net.value ≤ 4 / 3 * U.k + F - 7 / 3)
    (hc : (r.closed.sum : ℚ) ≤ r.net.value) : ReqTop U F r := by
  refine (reqTop_nonexc he).2 ?_
  rw [eff_of_A hty]
  have := beta_le_value_add_two hty hc
  have hd' : (U.d : ℚ) ≤ 2 := by exact_mod_cast hd
  linarith

/-- **A pair outcome** (`d = 1`): a (P) result at the budget, whose effective budget is `1/9`
lower. -/
theorem reqTop_pair (he : U.exc = false) (hd : U.d = 1) (hty : r.ty = .P)
    (hb : r.beta ≤ 4 / 3 * U.k + F) : ReqTop U F r := by
  refine (reqTop_nonexc he).2 ?_
  simp only [Res.eff, hty, ↓reduceIte, hd, Nat.cast_one]
  linarith

theorem sum_range_ite2 (n : ℕ) (p : ℕ → Bool) (a b : ℚ) :
    ((List.range n).map fun k ↦ if p k then a else b).sum =
      ((List.range n).filter p).length * a +
        (n - ((List.range n).filter p).length) * b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.filter_append]
    cases h : p n <;> simp [h] <;> ring

/-- **The tree-credit value** (Lemma 7.10): with `n_v − 1` tree steps among at most `k`
steps, the value is at most `4k/3 − 2(d+1)/3`. -/
theorem value_treeNet_le {vs : List ℕ} {st : List (ℕ × ℕ)} {es : List ℕ} {tr : List Bool}
    {inc : List Inc} {t : ℕ}
    (hT : ((List.range st.length).filter fun k ↦ tr.getD k false).length + 1 = U.nv)
    (hn : st.length ≤ U.k) :
    (treeNet vs st es tr inc t).value ≤ 4 / 3 * U.k - 2 / 3 * (U.d + 1) := by
  rw [value_treeNet, sum_range_ite2]
  have hnk := UnitFacts.nv_le_k U
  have hd : (U.d : ℚ) = U.k - U.nv := by
    unfold UnitW.d
    push_cast [hnk]
    ring
  have hT' : (((List.range st.length).filter fun k ↦ tr.getD k false).length : ℚ) + 1 = U.nv := by
    exact_mod_cast hT
  have hn' : (st.length : ℚ) ≤ U.k := by exact_mod_cast hn
  rw [hd]
  linarith

/-- **An exceptional unit without groups**: the tree-credit result with the doubled
tree as closed solution meets `ReqTop` when `2 n_v ≤ k + 2` (e.g. `n_v ≤ 3`, `k = 4`, U6). -/
theorem reqTop_exc_treeRes {Gx : MGraph} {vs : List ℕ} {st : List (ℕ × ℕ)} {es : List ℕ}
    {tr : List Bool} {inc : List Inc} {t : ℕ} (he : U.exc = true) (h : TNetOK Gx vs st es tr)
    (hT : ((List.range st.length).filter fun k ↦ tr.getD k false).length + 1 = U.nv)
    (hn : st.length ≤ U.k) (h2 : 2 * U.nv ≤ U.k + 2) (hF : 0 ≤ F) :
    ReqTop U F (treeRes Gx vs st es tr inc t) := by
  refine (reqTop_exc he).2 ⟨rfl, ?_⟩
  rw [beta_of_A rfl]
  have hv := value_treeNet_le (vs := vs) (es := es) (inc := inc) (t := t) hT hn
  have hc := closed_treeRes (inc := inc) (t := t) h
  have hnk := UnitFacts.nv_le_k U
  have hd : (U.d : ℚ) = U.k - U.nv := by
    unfold UnitW.d
    push_cast [hnk]
    ring
  have hT' : (((List.range st.length).filter fun k ↦ tr.getD k false).length : ℚ) + 1 = U.nv := by
    exact_mod_cast hT
  have h2' : 2 * (U.nv : ℚ) ≤ U.k + 2 := by exact_mod_cast h2
  change max ((treeNet vs st es tr inc t).value + 4 / 3)
    (((treeRes Gx vs st es tr inc t).closed.sum : ℚ) + 2) ≤ _
  refine max_le ?_ ?_
  · rw [hd] at hv ⊢
    linarith
  · rw [hd]
    linarith

end Repeats

end GraphicTSP.Mass
