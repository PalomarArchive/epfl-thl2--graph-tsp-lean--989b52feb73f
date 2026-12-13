module

public import GraphicTSP.Found.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sublist

/-!
# Bounded enumeration in polynomial time

Enumerations whose length is polynomial in the input for a fixed bound, each with its membership
lemma and a composable polynomial-time certificate (`Turing.MultiTapeTM.ComputableInPolyTime`).
They are built on cslib-frontier's `List.listsUpTo l r` (the lists of length at most `r` with
entries from `l`, at most `(|l| + 1)^r` of them, certificate `ComputableInPolyTime.listsUpTo`).

* **Sublists of bounded length.** `subsetsUpTo l r`: the sublists of `l` of length at most `r`
  (`mem_subsetsUpTo`), at most `(|l| + 1)^r` of them (`length_subsetsUpTo_le`). Over a list
  without repetitions they are the subsets of size at most `r`, listed once each in the order of
  `l` (`nodup_subsetsUpTo`, `filter_mem_subsetsUpTo`: every subset of size at most `r` appears as
  the filter of `l` by it). Over `List.range n` they are the increasing lists of at most `r`
  indices below `n`.
* **Capped vectors.** `vecsCap vals cap n`: the lists of length `n` with entries from `vals`,
  provided `n ≤ cap`, and the empty list beyond the cap (`mem_vecsCap`). Their number is at most
  `(|vals| + 1)^cap`, a constant for constant `vals` and `cap`, on **every** input: the cap is
  inside the enumeration. `multsUpTo cap n`: the multiplicity vectors
  `{0, 1, 2}^n` if `n ≤ cap`, and `none` beyond the cap (`mem_of_multsUpTo_eq_some`,
  `multsUpTo_eq_none_iff`).
* **Hamming balls of Boolean vectors.** `flipAt X s` flips the entries of `X` at the indices of
  `s`; `diffIdx X Y` lists the indices where `X` and `Y` differ and `hamming X Y` counts them.
  `hammingBall K X` lists the vectors at Hamming distance at most `K` from `X`
  (`mem_hammingBall`), at most `(|X| + 1)^K` of them: the neighborhoods of a local search over
  edge sets (`Search.localSearch`, Lemma 2.22).
* **Certificates**, each in a composable `@[fun_prop]` form taking certificates of the arguments:
  `subsetsUpTo'`, `vecsCap'`, `multsUpTo'`, `flipAt'`, `diffIdx'`, `hamming'`, `hammingBall'`.

## How a caller certifies a loop over an enumeration

A caller writes its algorithm as plain list code over an enumeration and certifies it by composing
the certificates of the enumeration and of the loop body, with the body allowed to read the whole
input (the `…WithInput` rules of cslib-frontier). For instance, the pairs of vertices of a
multigraph that are joined by an edge:

```
def adjPairs (H : MGraph) : List (List ℕ) :=
  (subsetsUpTo H.verts 2).filter fun s ↦ s.length == 2 && H.edges.any fun p ↦
    (p.1 == s.headD 0 && p.2 == s.tail.headD 0) || (p.2 == s.headD 0 && p.1 == s.tail.headD 0)

theorem adjPairs_polytime :
    ComputableInPolyTime adjPairs encMGraph (encList (encList encUnary)) := by
  unfold adjPairs
  exact filterWithInput (subsetsUpTo' (Matching.verts' id') 2) (by polytime)
```

(checked at the end of this file). Only the body needs a certificate on pairs (input, element);
the enumeration contributes its fixed exponent `r`. Searching an enumeration (`Search.firstSat`,
`Search.argminBy`, `Search.capMin`) composes the same way (`Found/PolyTime/Search.lean`).
-/

@[expose] public section

namespace GraphicTSP.Enum

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β : Type} {input : α ↪ List Bool}

/-! ### Sublists of bounded length -/

/-- The sublists of `l` of length at most `r` (`mem_subsetsUpTo`); over a list without
repetitions, its subsets of size at most `r`, listed in the order of `l`. -/
def subsetsUpTo [BEq β] (l : List β) (r : ℕ) : List (List β) :=
  (l.listsUpTo r).filter fun s ↦ s.isSublist l

section Subsets

variable [BEq β] [LawfulBEq β]

theorem mem_subsetsUpTo {l s : List β} {r : ℕ} :
    s ∈ subsetsUpTo l r ↔ s.length ≤ r ∧ s.Sublist l := by
  simp only [subsetsUpTo, List.mem_filter, List.mem_listsUpTo, List.isSublist_iff_sublist]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun _ ha ↦ h.2.subset ha⟩, h.2⟩⟩

omit [LawfulBEq β] in
/-- There are at most `(|l| + 1)^r` sublists of length at most `r`. -/
theorem length_subsetsUpTo_le (l : List β) (r : ℕ) :
    (subsetsUpTo l r).length ≤ (l.length + 1) ^ r :=
  (List.length_filter_le _ _).trans (List.length_listsUpTo_le l r)

omit [LawfulBEq β] in
/-- Over a list without repetitions, every sublist is listed once. -/
theorem nodup_subsetsUpTo {l : List β} (hl : l.Nodup) (r : ℕ) : (subsetsUpTo l r).Nodup :=
  (List.nodup_listsUpTo hl r).filter _

/-- The empty list is listed. -/
theorem nil_mem_subsetsUpTo (l : List β) (r : ℕ) : [] ∈ subsetsUpTo l r :=
  mem_subsetsUpTo.2 ⟨Nat.zero_le _, List.nil_sublist l⟩

/-- **Every small subset is listed**: the filter of `l` by any test, if it keeps at most `r`
entries. -/
theorem filter_mem_subsetsUpTo (l : List β) {r : ℕ} (p : β → Bool) (h : (l.filter p).length ≤ r) :
    l.filter p ∈ subsetsUpTo l r :=
  mem_subsetsUpTo.2 ⟨h, List.filter_sublist⟩

/-- A sublist of a list without repetitions is the filter of the list by membership in it. -/
theorem filter_mem_eq_of_sublist {s l : List β} (h : s.Sublist l) (hl : l.Nodup) :
    l.filter (fun a ↦ s.contains a) = s := by
  induction h with
  | slnil => rfl
  | @cons s l a h ih =>
    have ha : a ∉ s := fun ha ↦ (List.nodup_cons.1 hl).1 (h.subset ha)
    rw [List.filter_cons_of_neg (by simpa using ha)]
    exact ih (List.nodup_cons.1 hl).2
  | @cons_cons s l a h ih =>
    obtain ⟨hal, hl⟩ := List.nodup_cons.1 hl
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    rw [← ih hl]
    refine List.filter_congr fun b hb ↦ ?_
    have hba : b ≠ a := fun hba ↦ hal (hba ▸ hb)
    simp [hba, hb]

/-- The sublists of `List.range n` of length at most `r` are the increasing lists of at most `r`
indices below `n`. -/
theorem mem_subsetsUpTo_range {n r : ℕ} {s : List ℕ} :
    s ∈ subsetsUpTo (List.range n) r ↔ s.length ≤ r ∧ s.Pairwise (· < ·) ∧ ∀ i ∈ s, i < n := by
  rw [mem_subsetsUpTo]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨List.pairwise_lt_range.sublist h, fun i hi ↦
    List.mem_range.1 (h.subset hi)⟩, fun ⟨hs, hn⟩ ↦ ?_⟩
  have : (List.range n).filter (fun a ↦ s.contains a) = s := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ hab hba ↦ absurd hab
      (Nat.lt_asymm hba)) (List.pairwise_lt_range.sublist List.filter_sublist) hs ?_
    rw [List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (hs.imp ne_of_lt).nodup]
    intro i
    simp only [List.mem_filter, List.mem_range, List.contains_iff_mem]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hn i h, h⟩⟩
  rw [← this]
  exact List.filter_sublist

theorem subsetsUpTo_polytime (enc : β ↪ List Bool) (r : ℕ) :
    ComputableInPolyTime (fun l : List β ↦ subsetsUpTo l r) (encList enc)
      (encList (encList enc)) := by
  unfold subsetsUpTo
  exact filterWithInput (ComputableInPolyTime.listsUpTo id' r)
    ((ComputableInPolyTime.isSublist enc).comp ((snd _ _).prod (fst _ _)))

@[fun_prop]
theorem subsetsUpTo' {enc : β ↪ List Bool} {f : α → List β}
    (hf : ComputableInPolyTime f input (encList enc)) (r : ℕ) :
    ComputableInPolyTime (fun a ↦ subsetsUpTo (f a) r) input (encList (encList enc)) :=
  (subsetsUpTo_polytime enc r).comp hf

end Subsets

/-! ### Capped vectors -/

/-- The lists of length `n` with entries from `vals`, if `n ≤ cap`; the empty list beyond the cap
(`mem_vecsCap`). At most `(|vals| + 1)^cap` lists, whatever `n` is. -/
def vecsCap (vals : List β) (cap n : ℕ) : List (List β) :=
  (vals.listsUpTo cap).filter fun v ↦ decide (v.length = n)

theorem mem_vecsCap {vals v : List β} {cap n : ℕ} :
    v ∈ vecsCap vals cap n ↔ n ≤ cap ∧ v.length = n ∧ ∀ a ∈ v, a ∈ vals := by
  simp only [vecsCap, List.mem_filter, List.mem_listsUpTo, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    exact ⟨h1, rfl, h2⟩
  · rintro ⟨h1, rfl, h2⟩
    exact ⟨⟨h1, h2⟩, rfl⟩

theorem length_vecsCap_le (vals : List β) (cap n : ℕ) :
    (vecsCap vals cap n).length ≤ (vals.length + 1) ^ cap :=
  (List.length_filter_le _ _).trans (List.length_listsUpTo_le vals cap)

theorem nodup_vecsCap {vals : List β} (h : vals.Nodup) (cap n : ℕ) :
    (vecsCap vals cap n).Nodup :=
  (List.nodup_listsUpTo h cap).filter _

/-- The values of a multiplicity: `0`, `1`, `2`. -/
def mults : List ℕ := [0, 1, 2]

@[simp] theorem mem_mults {a : ℕ} : a ∈ mults ↔ a ≤ 2 := by
  simp only [mults, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- The multiplicity vectors `{0, 1, 2}^n` if `n ≤ cap`, and `none` beyond the cap. -/
def multsUpTo (cap n : ℕ) : Option (List (List ℕ)) :=
  if n ≤ cap then some (vecsCap mults cap n) else none

theorem multsUpTo_eq_none_iff {cap n : ℕ} : multsUpTo cap n = none ↔ cap < n := by
  unfold multsUpTo
  split_ifs with h <;> simp <;> omega

theorem multsUpTo_eq_some {cap n : ℕ} (h : n ≤ cap) :
    multsUpTo cap n = some (vecsCap mults cap n) := by
  simp [multsUpTo, h]

theorem mem_of_multsUpTo_eq_some {cap n : ℕ} {vs : List (List ℕ)} (h : multsUpTo cap n = some vs)
    {v : List ℕ} : v ∈ vs ↔ v.length = n ∧ ∀ a ∈ v, a ≤ 2 := by
  unfold multsUpTo at h
  split_ifs at h with hn
  · cases h
    rw [mem_vecsCap]
    simp [hn]

theorem vecsCap_polytime {enc : β ↪ List Bool} (vals : List β) (cap : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ vecsCap vals cap n) encUnary (encList (encList enc)) := by
  unfold vecsCap
  refine filterWithInput (ComputableInPolyTime.listsUpTo (const vals) cap) ?_
  have hl := (ComputableInPolyTime.length_list enc).comp (snd encUnary (encList enc))
  exact ComputableInPolyTime.unary_eq' hl (fst _ _)

@[fun_prop]
theorem vecsCap' {enc : β ↪ List Bool} (vals : List β) (cap : ℕ) {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ vecsCap vals cap (n a)) input (encList (encList enc)) :=
  (vecsCap_polytime vals cap).comp hn

theorem multsUpTo_polytime (cap : ℕ) :
    ComputableInPolyTime (fun n : ℕ ↦ multsUpTo cap n) encUnary
      (encOption (encList (encList encUnary))) := by
  unfold multsUpTo
  have hc := ComputableInPolyTime.unary_le' (id' (encIn := encUnary)) (const cap)
  have h := ite' hc ((optionSome (encList (encList encUnary))).comp
    (vecsCap_polytime mults cap)) (const none)
  simpa [Function.comp_def] using h

@[fun_prop]
theorem multsUpTo' (cap : ℕ) {n : α → ℕ} (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun a ↦ multsUpTo cap (n a)) input
      (encOption (encList (encList encUnary))) :=
  (multsUpTo_polytime cap).comp hn

/-! ### Hamming balls of Boolean vectors -/

/-- `X` with the entries at the indices of `s` flipped. -/
def flipAt (X : List Bool) (s : List ℕ) : List Bool :=
  (List.range X.length).map fun i ↦ X.getD i false ^^ s.contains i

/-- The indices where `X` and `Y` differ, in increasing order (below the length of `X`). -/
def diffIdx (X Y : List Bool) : List ℕ :=
  (List.range X.length).filter fun i ↦ X.getD i false != Y.getD i false

/-- The Hamming distance: the number of indices (below the length of `X`) where `X` and `Y`
differ. -/
def hamming (X Y : List Bool) : ℕ := (diffIdx X Y).length

/-- The vectors at Hamming distance at most `K` from `X` (`mem_hammingBall`). -/
def hammingBall (K : ℕ) (X : List Bool) : List (List Bool) :=
  (subsetsUpTo (List.range X.length) K).map (flipAt X)

@[simp] theorem length_flipAt (X : List Bool) (s : List ℕ) : (flipAt X s).length = X.length := by
  simp [flipAt]

theorem getD_flipAt (X : List Bool) (s : List ℕ) (i : ℕ) :
    (flipAt X s).getD i false = (X.getD i false ^^ (decide (i < X.length) && s.contains i)) := by
  by_cases hi : i < X.length
  · simp [flipAt, List.getD_eq_getElem?_getD, hi]
  · have : X.length ≤ i := Nat.le_of_not_lt hi
    simp [flipAt, List.getD_eq_getElem?_getD, hi]

theorem getD_of_lt {γ : Type} {l : List γ} {i : ℕ} (d : γ) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem mem_diffIdx {X Y : List Bool} {i : ℕ} :
    i ∈ diffIdx X Y ↔ i < X.length ∧ X.getD i false ≠ Y.getD i false := by
  simp [diffIdx]

theorem hamming_self (X : List Bool) : hamming X X = 0 := by
  simp [hamming, diffIdx]

theorem diffIdx_flipAt {X : List Bool} {s : List ℕ} :
    diffIdx X (flipAt X s) = (List.range X.length).filter fun i ↦ s.contains i := by
  unfold diffIdx
  refine List.filter_congr fun i hi ↦ ?_
  rw [List.mem_range] at hi
  rw [getD_flipAt]
  simp [hi]

/-- Flipping `X` where it differs from `Y` gives `Y`. -/
theorem flipAt_diffIdx {X Y : List Bool} (h : Y.length = X.length) :
    flipAt X (diffIdx X Y) = Y := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ ↦ ?_
  have hi : i < X.length := by simpa using h₁
  have h3 := getD_flipAt X (diffIdx X Y) i
  rw [getD_of_lt _ h₁] at h3
  rw [h3]
  have hY : Y.getD i false = Y[i] := getD_of_lt _ h₂
  have hc : (diffIdx X Y).contains i = (X.getD i false != Y.getD i false) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, mem_diffIdx]
    simp [hi]
  rw [hc, hY]
  simp only [hi, decide_true, Bool.true_and]
  cases X.getD i false <;> cases Y[i] <;> rfl

/-- **The Hamming ball**: the vectors of the same length as `X` that differ from `X` in at most
`K` entries. -/
theorem mem_hammingBall {K : ℕ} {X Y : List Bool} :
    Y ∈ hammingBall K X ↔ Y.length = X.length ∧ hamming X Y ≤ K := by
  unfold hammingBall
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_subsetsUpTo] at hs
    refine ⟨length_flipAt X s, ?_⟩
    rw [hamming, diffIdx_flipAt, filter_mem_eq_of_sublist hs.2 List.nodup_range]
    exact hs.1
  · rintro ⟨hlen, hK⟩
    exact ⟨diffIdx X Y, mem_subsetsUpTo.2 ⟨hK, List.filter_sublist⟩, flipAt_diffIdx hlen⟩

theorem self_mem_hammingBall (K : ℕ) (X : List Bool) : X ∈ hammingBall K X :=
  mem_hammingBall.2 ⟨rfl, by rw [hamming_self]; exact Nat.zero_le _⟩

theorem length_hammingBall_le (K : ℕ) (X : List Bool) :
    (hammingBall K X).length ≤ (X.length + 1) ^ K := by
  simpa [hammingBall] using length_subsetsUpTo_le (List.range X.length) K

theorem flipAt_polytime : ComputableInPolyTime (fun p : List Bool × List ℕ ↦ flipAt p.1 p.2)
    (encPair (encList encBool) (encList encUnary)) (encList encBool) := by
  unfold flipAt
  simp only [PolyTime.getD_eq_getDB]
  polytime

@[fun_prop]
theorem flipAt' {f : α → List Bool} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input (encList encBool))
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ flipAt (f a) (g a)) input (encList encBool) :=
  flipAt_polytime.comp (hf.prod hg)

theorem diffIdx_polytime : ComputableInPolyTime (fun p : List Bool × List Bool ↦ diffIdx p.1 p.2)
    (encPair (encList encBool) (encList encBool)) (encList encUnary) := by
  unfold diffIdx
  simp only [PolyTime.getD_eq_getDB]
  polytime

@[fun_prop]
theorem diffIdx' {f g : α → List Bool}
    (hf : ComputableInPolyTime f input (encList encBool))
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ diffIdx (f a) (g a)) input (encList encUnary) :=
  diffIdx_polytime.comp (hf.prod hg)

@[fun_prop]
theorem hamming' {f g : α → List Bool}
    (hf : ComputableInPolyTime f input (encList encBool))
    (hg : ComputableInPolyTime g input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ hamming (f a) (g a)) input encUnary :=
  (length_list encUnary).comp (diffIdx' hf hg)

theorem hammingBall_polytime (K : ℕ) :
    ComputableInPolyTime (hammingBall K) (encList encBool) (encList (encList encBool)) := by
  unfold hammingBall
  have hs : ComputableInPolyTime (fun X : List Bool ↦ subsetsUpTo (List.range X.length) K)
      (encList encBool) (encList (encList encUnary)) :=
    subsetsUpTo' (by polytime) K
  exact mapWithInput hs (flipAt' (fst _ _) (snd _ _))

@[fun_prop]
theorem hammingBall' (K : ℕ) {f : α → List Bool}
    (hf : ComputableInPolyTime f input (encList encBool)) :
    ComputableInPolyTime (fun a ↦ hammingBall K (f a)) input (encList (encList encBool)) :=
  (hammingBall_polytime K).comp hf

/-! ### The worked example of the module doc -/

/-- The pairs of vertices joined by an edge (the worked example of the module doc). -/
def adjPairs (H : MGraph) : List (List ℕ) :=
  (subsetsUpTo H.verts 2).filter fun s ↦ s.length == 2 && H.edges.any fun p ↦
    (p.1 == s.headD 0 && p.2 == s.tail.headD 0) || (p.2 == s.headD 0 && p.1 == s.tail.headD 0)

theorem adjPairs_polytime :
    ComputableInPolyTime adjPairs encMGraph (encList (encList encUnary)) := by
  unfold adjPairs
  exact filterWithInput (subsetsUpTo' (Matching.verts' id') 2) (by polytime)

end GraphicTSP.Enum
