module

public import GraphicTSP.Block.RoundAlg
public import GraphicTSP.Block.NetPolyTime
public import GraphicTSP.Found.Graph.OpsPolyTime

/-!
# Polynomial time of the ears (§5.9)

Certificates (`Turing.MultiTapeTM.ComputableInPolyTime`) for the ear constructions of
`Block/Ears.lean`, for every polynomial-time disjoint-paths algorithm `P`. Each function `foo`
has a certificate `foo_polytime` on the tuple of its arguments and a composable `@[fun_prop]`
form `foo'` (namespace `GraphicTSP.Block.RPT`).

* The subdivided quotient: `qe`, `sqEdges`, `nodesQ`, `qg`, `fanT`.
* Routes: `cut` (a `take` up to the first node of the targets, `cut_eq_take`), `routeOf`,
  `routeCore` (one call of `P`).
* Ears: `findTurn` (`List.findSome?` as a search followed by one evaluation,
  `findSome?_eq_bind`), `targets`, `closeFan`, `turnEar`, `orient`, `extendEar`, `completeEar`,
  `inner`.
-/

@[expose] public section

namespace GraphicTSP.Block.RPT

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round Ears

variable {α : Type} {input : α ↪ List Bool}

/-- The input of the disjoint-paths algorithm. -/
abbrev encPO : Option (List (List ℕ)) ↪ List Bool := encOption encNatLists

/-- Optional node lists (ears). -/
abbrev encOL : Option (List ℕ) ↪ List Bool := encOption encUnaryList

/-! ### The subdivided quotient -/

theorem qe_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ qe p.1 p.2) encGN encDart :=
  endsN_polytime

@[fun_prop] theorem qe' {f : α → MGraph} {g : α → ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ qe (f a) (g a)) input encDart :=
  qe_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem sqEdges_polytime : ComputableInPolyTime sqEdges encMGraph (encList encDart) := by
  unfold sqEdges
  polytime

@[fun_prop] theorem sqEdges' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ sqEdges (f a)) input (encList encDart) :=
  sqEdges_polytime.comp hf

theorem nodesQ_polytime : ComputableInPolyTime nodesQ encMGraph encUnaryList := by
  unfold nodesQ
  polytime

@[fun_prop] theorem nodesQ' {f : α → MGraph} (hf : ComputableInPolyTime f input encMGraph) :
    ComputableInPolyTime (fun a ↦ nodesQ (f a)) input encUnaryList :=
  nodesQ_polytime.comp hf

theorem qg_polytime : ComputableInPolyTime (fun p : MGraph × List ℕ ↦ qg p.1 p.2)
    (encPair encMGraph encUnaryList) encMGraph := by
  unfold qg
  polytime

@[fun_prop] theorem qg' {f : α → MGraph} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ qg (f a) (g a)) input encMGraph :=
  qg_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem fanT_polytime : ComputableInPolyTime (fun p : MGraph × ℕ ↦ fanT p.1 p.2) encGN
    encUnaryList := by
  unfold fanT
  polytime

@[fun_prop] theorem fanT' {f : α → MGraph} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ fanT (f a) (g a)) input encUnaryList :=
  fanT_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-! ### Routes -/

/-- `cut` as a `take` up to the first node of the targets. -/
theorem cut_eq_take (T : List ℕ) : ∀ p : List ℕ, cut T p = p.take (p.findIdx (· ∈ T) + 1)
  | [] => rfl
  | x :: p => by
    unfold cut
    rw [List.findIdx_cons]
    by_cases hx : x ∈ T
    · simp [hx]
    · simp [hx, cut_eq_take T p]

theorem cut_polytime : ComputableInPolyTime (fun p : List ℕ × List ℕ ↦ cut p.1 p.2)
    (encPair encUnaryList encUnaryList) encUnaryList := by
  simp only [cut_eq_take, findIdx_eq_idxOf_map]
  polytime

@[fun_prop] theorem cut' {f g : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList)
    (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ cut (f a) (g a)) input encUnaryList :=
  cut_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem routeOf_polytime : ComputableInPolyTime
    (fun p : (List ℕ × List (List ℕ)) × ℕ ↦ routeOf p.1.1 p.1.2 p.2)
    (encPair (encPair encUnaryList encNatLists) encUnary) encUnaryList := by
  unfold routeOf
  polytime

@[fun_prop] theorem routeOf' {f : α → List ℕ} {g : α → List (List ℕ)} {h : α → ℕ}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encNatLists)
    (hh : ComputableInPolyTime h input encUnary) :
    ComputableInPolyTime (fun a ↦ routeOf (f a) (g a) (h a)) input encUnaryList :=
  routeOf_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

/-! ### Small list helpers -/

/-- The last entry of a list of numbers, `0` for the empty list. -/
def lastN (l : List ℕ) : ℕ := l.getLast?.getD 0

theorem lastN_eq (l : List ℕ) : lastN l = l.reverse.headD 0 := by
  unfold lastN
  rw [List.headD_eq_head?_getD, List.head?_reverse]

@[fun_prop] theorem lastN' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ lastN (f a)) input encUnary := by
  simp only [lastN_eq]
  exact listHeadDWithInput (listReverseWithInput hf) (const 0)

theorem getLast?_getD_eq_lastN (l : List ℕ) : l.getLast?.getD 0 = lastN l := rfl

theorem head?_getD_eq_headD (l : List ℕ) : l.head?.getD 0 = l.headD 0 :=
  (List.headD_eq_head?_getD).symm

/-- `l = [a]` as a boolean test. -/
def isSingle (l : List ℕ) (a : ℕ) : Bool := l.length == 1 && l.headD 0 == a

theorem eq_single_iff (l : List ℕ) (a : ℕ) : l = [a] ↔ isSingle l a = true := by
  unfold isSingle
  cases l with
  | nil => simp
  | cons x l =>
    cases l with
    | nil =>
      simp only [List.cons.injEq, and_true, List.length_cons, List.length_nil, List.headD_cons,
        beq_self_eq_true, Bool.true_and, beq_iff_eq]
    | cons y l => simp

@[fun_prop] theorem isSingle' {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ isSingle (f a) (g a)) input encBool := by
  unfold isSingle
  polytime

/-- `l.head? = some a` as a boolean test. -/
def headIs (l : List ℕ) (a : ℕ) : Bool := !l.isEmpty && l.headD 0 == a

theorem head?_eq_some_iff (l : List ℕ) (a : ℕ) : l.head? = some a ↔ headIs l a = true := by
  unfold headIs
  cases l <;> simp

@[fun_prop] theorem headIs' {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ headIs (f a) (g a)) input encBool := by
  unfold headIs
  have := isEmpty' hf
  polytime

/-- `l.getLast? = some a` as a boolean test. -/
def lastIs (l : List ℕ) (a : ℕ) : Bool := !l.isEmpty && lastN l == a

theorem getLast?_eq_some_iff (l : List ℕ) (a : ℕ) : l.getLast? = some a ↔ lastIs l a = true := by
  unfold lastIs lastN
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.1 h]
  | some b =>
    have : l ≠ [] := by rintro rfl; simp at h
    simp [this]

@[fun_prop] theorem lastIs' {f : α → List ℕ} {g : α → ℕ}
    (hf : ComputableInPolyTime f input encUnaryList) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ lastIs (f a) (g a)) input encBool := by
  unfold lastIs
  have := isEmpty' hf
  have := lastN' hf
  polytime

theorem dropLast_eq_take (l : List ℕ) : l.dropLast = l.take (l.length - 1) :=
  List.dropLast_eq_take

/-- `List.findSome?` as a search followed by one evaluation. -/
theorem findSome?_eq_bind {β γ : Type} (f : β → Option γ) (l : List β) :
    l.findSome? f = (l.find? fun a ↦ (f a).isSome).bind f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons, List.find?_cons]
    cases h : f a with
    | none => simp [ih]
    | some b => simp [h]

/-! ### Routing a core -/

theorem routeCore_eq (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)
    (l T c : List ℕ) : routeCore P Q l T c =
      (P (qg Q l, [c.headD 0, lastN c], T)).elim none fun ps ↦
        some ((routeOf T ps (c.headD 0)).tail.reverse ++ c ++ (routeOf T ps (lastN c)).tail) := by
  unfold routeCore
  rw [head?_getD_eq_headD, getLast?_getD_eq_lastN]
  cases P (qg Q l, [c.headD 0, lastN c], T) <;> rfl

/-- The input of `routeCore`: the quotient, the node list, the targets and the core. -/
abbrev encRC : (MGraph × List ℕ) × List ℕ × List ℕ ↪ List Bool :=
  encPair (encPair encMGraph encUnaryList) (encPair encUnaryList encUnaryList)

theorem routeCore_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) :
    ComputableInPolyTime (fun x : (MGraph × List ℕ) × List ℕ × List ℕ ↦
      routeCore P x.1.1 x.1.2 x.2.1 x.2.2) encRC encOL := by
  simp only [routeCore_eq]
  refine optionElim' (hP.comp (by polytime)) (const none) ?_
  exact (optionSome _).comp (by polytime)

@[fun_prop] theorem routeCore' {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn encPO) {f : α → MGraph} {g h k : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnaryList)
    (hk : ComputableInPolyTime k input encUnaryList) :
    ComputableInPolyTime (fun a ↦ routeCore P (f a) (g a) (h a) (k a)) input encOL :=
  (routeCore_polytime hP).comp (g := fun a ↦ ((f a, g a), h a, k a))
    ((hf.prod hg).prod (hh.prod hk))

/-! ### Ears -/

section EarsPT

variable {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}

theorem findTurn_eq (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)
    (l T : List ℕ) (w : ℕ) (C : List (ℕ × ℕ)) : findTurn P Q l T w C =
      (C.find? fun p ↦ (routeCore P Q l T [p.1, 2 * w, p.2]).isSome).elim none
        fun p ↦ routeCore P Q l T [p.1, 2 * w, p.2] := by
  unfold findTurn
  rw [findSome?_eq_bind]
  cases C.find? fun p ↦ (routeCore P Q l T [p.1, 2 * w, p.2]).isSome <;> rfl

@[fun_prop] theorem findTurn' (hP : ComputableInPolyTime P encPathsIn encPO) {f : α → MGraph}
    {g h : α → List ℕ} {k : α → ℕ} {m : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnaryList) (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ findTurn P (f a) (g a) (h a) (k a) (m a)) input encOL := by
  simp only [findTurn_eq]
  have hr : ComputableInPolyTime (fun q : α × (ℕ × ℕ) ↦
      routeCore P (f q.1) (g q.1) (h q.1) [q.2.1, 2 * k q.1, q.2.2]) (encPair input encDart)
      encOL :=
    routeCore' hP (hf.comp (fst _ _)) (hg.comp (fst _ _)) (hh.comp (fst _ _)) (by polytime)
  refine optionElim' (findWithInput hm (optionIsSome hr)) (const none) hr

theorem targets_eq (Q : MGraph) (ρ : ℕ) (R : List ℕ) :
    targets Q ρ R = if isSingle R (2 * ρ) then 2 * ρ :: fanT Q ρ else R := by
  unfold targets
  simp only [eq_single_iff]

@[fun_prop] theorem targets' {f : α → MGraph} {g : α → ℕ} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ targets (f a) (g a) (h a)) input encUnaryList := by
  simp only [targets_eq]
  polytime

theorem closeFan_eq (ρ : ℕ) (R J : List ℕ) : closeFan ρ R J =
    if isSingle R (2 * ρ) then (if headIs J (2 * ρ) then J else 2 * ρ :: J) ++ [2 * ρ] else J := by
  unfold closeFan
  simp only [eq_single_iff, head?_eq_some_iff]

@[fun_prop] theorem closeFan' {f : α → ℕ} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ closeFan (f a) (g a) (h a)) input encUnaryList := by
  simp only [closeFan_eq]
  polytime

theorem turnEar_eq (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph) (ρ : ℕ)
    (R : List ℕ) (w : ℕ) (C : List (ℕ × ℕ)) : turnEar P Q ρ R w C =
      (findTurn P Q ((nodesQ Q).filter (· ≠ 2 * w)) (targets Q ρ R) w C).elim none
        fun J ↦ some (closeFan ρ R J) := by
  unfold turnEar
  cases findTurn P Q ((nodesQ Q).filter (· ≠ 2 * w)) (targets Q ρ R) w C <;> rfl

@[fun_prop] theorem turnEar' (hP : ComputableInPolyTime P encPathsIn encPO) {f : α → MGraph}
    {g : α → ℕ} {h : α → List ℕ} {k : α → ℕ} {m : α → List (ℕ × ℕ)}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnaryList) (hk : ComputableInPolyTime k input encUnary)
    (hm : ComputableInPolyTime m input (encList encDart)) :
    ComputableInPolyTime (fun a ↦ turnEar P (f a) (g a) (h a) (k a) (m a)) input encOL := by
  simp only [turnEar_eq]
  refine optionElim' (findTurn' hP hf (by polytime) (targets' hf hg hh) hk hm) (const none) ?_
  exact (optionSome _).comp (closeFan' (hg.comp (fst _ _)) (hh.comp (fst _ _)) (snd _ _))

theorem orient_eq (ρ : ℕ) (E : List ℕ) :
    orient ρ E = if lastIs E (2 * ρ) then E.reverse else E := by
  unfold orient
  simp only [getLast?_eq_some_iff]

@[fun_prop] theorem orient' {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnaryList) :
    ComputableInPolyTime (fun a ↦ orient (f a) (g a)) input encUnaryList := by
  simp only [orient_eq]
  have := listReverseWithInput hg
  polytime

theorem extendEar_eq (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)
    (ρ : ℕ) (Rn Rj E : List ℕ) : extendEar P Q ρ Rn Rj E =
      (routeCore P Q Rn (targets Q ρ Rj) (orient ρ E)).elim none
        fun J ↦ some (closeFan ρ Rj J) := by
  unfold extendEar
  cases routeCore P Q Rn (targets Q ρ Rj) (orient ρ E) <;> rfl

@[fun_prop] theorem extendEar' (hP : ComputableInPolyTime P encPathsIn encPO) {f : α → MGraph}
    {g : α → ℕ} {h k m : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnary)
    (hh : ComputableInPolyTime h input encUnaryList)
    (hk : ComputableInPolyTime k input encUnaryList)
    (hm : ComputableInPolyTime m input encUnaryList) :
    ComputableInPolyTime (fun a ↦ extendEar P (f a) (g a) (h a) (k a) (m a)) input encOL := by
  simp only [extendEar_eq]
  refine optionElim' (routeCore' hP hf hh (targets' hf hg hk) (orient' hg hm)) (const none) ?_
  exact (optionSome _).comp (closeFan' (hg.comp (fst _ _)) (hk.comp (fst _ _)) (snd _ _))

@[fun_prop] theorem completeEar' (hP : ComputableInPolyTime P encPathsIn encPO)
    {f : α → MGraph} {g : α → List ℕ} {v e u : α → ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hv : ComputableInPolyTime v input encUnary) (he : ComputableInPolyTime e input encUnary)
    (hu : ComputableInPolyTime u input encUnary) :
    ComputableInPolyTime (fun a ↦ completeEar P (f a) (g a) (v a) (e a) (u a)) input encOL := by
  unfold completeEar
  exact routeCore' hP hf (by polytime) hg (by polytime)

end EarsPT

theorem inner_eq_take (E : List ℕ) : Ears.inner E = E.tail.take (E.tail.length - 1) := by
  unfold Ears.inner
  exact dropLast_eq_take _

@[fun_prop] theorem inner' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ Ears.inner (f a)) input encUnaryList := by
  simp only [inner_eq_take]
  have := tail' hf
  polytime

/-! ### Sizes of the ears with the cleaned oracle -/

/-- Every entry of `l` is at most `M`. -/
def Bd (M : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x ≤ M

theorem Bd.mono {M : ℕ} {l l' : List ℕ} (h : Bd M l) (h' : ∀ x ∈ l', x ∈ l) : Bd M l' :=
  fun x hx ↦ h x (h' x hx)

theorem bd_append {M : ℕ} {l l' : List ℕ} : Bd M (l ++ l') ↔ Bd M l ∧ Bd M l' := by
  simp [Bd, or_imp, forall_and]

theorem bd_cons {M a : ℕ} {l : List ℕ} : Bd M (a :: l) ↔ a ≤ M ∧ Bd M l := by
  simp [Bd]

theorem bd_nil (M : ℕ) : Bd M [] := by simp [Bd]

/-- A list without repetitions of entries at most `M` has at most `M + 1` entries. -/
theorem length_le_of_nodup_bd {M : ℕ} {l : List ℕ} (hn : l.Nodup) (hb : Bd M l) :
    l.length ≤ M + 1 := by
  have : l.Subperm (List.range (M + 1)) :=
    hn.subperm fun x hx ↦ List.mem_range.2 (Nat.lt_succ_of_le (hb x hx))
  simpa using this.length_le

theorem headD_le {M : ℕ} {l : List ℕ} (h : Bd M l) : l.headD 0 ≤ M := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons a l => exact h a (by simp)

theorem lastN_le {M : ℕ} {l : List ℕ} (h : Bd M l) : lastN l ≤ M := by
  rw [lastN_eq]
  exact headD_le (h.mono fun x hx ↦ List.mem_reverse.1 hx)

/-- The paths of the cleaned oracle have no repetition and lie in the vertices or the sources. -/
theorem safeP_some {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {G : MGraph}
    {S T : List ℕ} {ps : List (List ℕ)} (h : safeP P (G, S, T) = some ps) :
    ∀ p ∈ ps, p.Nodup ∧ ∀ v ∈ p, v ∈ G.verts ∨ v ∈ S := by
  unfold safeP at h
  cases hq : P (G, S, T) with
  | none => rw [hq] at h; simp at h
  | some qs =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro p hp
    obtain ⟨p0, -, rfl⟩ := List.mem_map.1 hp
    exact ⟨nodup_cleanPath _ _ _, fun v hv ↦ (mem_cleanPath.1 hv).2⟩

theorem routeOf_bound {M : ℕ} {T : List ℕ} {ps : List (List ℕ)} (s : ℕ)
    (h : ∀ p ∈ ps, p.Nodup ∧ Bd M p) :
    Bd M (routeOf T ps s) ∧ (routeOf T ps s).length ≤ M + 1 := by
  unfold routeOf
  cases hf : ps.find? fun p ↦ p.head? == some s with
  | none => simp [cut, bd_nil]
  | some p =>
    have hp := h p (List.mem_of_find?_eq_some hf)
    have hs := (cut_prefix T p).sublist
    simp only [Option.getD_some]
    exact ⟨hp.2.mono fun x hx ↦ hs.subset hx,
      (length_le_of_nodup_bd (hp.1.sublist hs) (hp.2.mono fun x hx ↦ hs.subset hx))⟩

/-- **Routing with the cleaned oracle** keeps the entries below `M` and adds at most
`2 (M + 1)` nodes to the core. -/
theorem routeCore_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M : ℕ} {l T c E : List ℕ} (h : routeCore (safeP P) Q l T c = some E) (hl : Bd M l)
    (hc : Bd M c) : Bd M E ∧ E.length ≤ c.length + 2 * (M + 1) := by
  rw [routeCore_eq] at h
  cases hq : safeP P (qg Q l, [c.headD 0, lastN c], T) with
  | none => rw [hq] at h; simp at h
  | some ps =>
    rw [hq] at h
    simp only [Option.elim_some, Option.some.injEq] at h
    subst h
    have hps : ∀ p ∈ ps, p.Nodup ∧ Bd M p := by
      intro p hp
      obtain ⟨hn, hv⟩ := safeP_some hq p hp
      refine ⟨hn, fun v hvp ↦ ?_⟩
      rcases hv v hvp with hv | hv
      · exact hl v hv
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact headD_le hc
        · exact lastN_le hc
    obtain ⟨b1, l1⟩ := routeOf_bound (T := T) (c.headD 0) hps
    obtain ⟨b2, l2⟩ := routeOf_bound (T := T) (lastN c) hps
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_reverse] at hx
      rcases hx with (hx | hx) | hx
      · exact b1 x (List.mem_of_mem_tail hx)
      · exact hc x hx
      · exact b2 x (List.mem_of_mem_tail hx)
    · simp only [List.length_append, List.length_reverse, List.length_tail]
      omega

theorem closeFan_bound {M ρ : ℕ} {R J : List ℕ} (hJ : Bd M J) (hρ : 2 * ρ ≤ M) :
    Bd M (closeFan ρ R J) ∧ (closeFan ρ R J).length ≤ J.length + 2 := by
  unfold closeFan
  split_ifs
  · simp only [bd_append, bd_cons, List.length_append, List.length_singleton]
    exact ⟨⟨hJ, hρ, bd_nil M⟩, by omega⟩
  · simp only [bd_append, bd_cons, List.length_append, List.length_cons, List.length_nil]
    exact ⟨⟨⟨hρ, hJ⟩, hρ, bd_nil M⟩, by omega⟩
  · exact ⟨hJ, by omega⟩

theorem filter_bd {M : ℕ} {l : List ℕ} (h : Bd M l) (p : ℕ → Bool) : Bd M (l.filter p) :=
  h.mono fun _ hx ↦ List.mem_of_mem_filter hx

/-- **A turn** with the cleaned oracle. -/
theorem turnEar_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M ρ w : ℕ} {R E : List ℕ} {C : List (ℕ × ℕ)} (h : turnEar (safeP P) Q ρ R w C = some E)
    (hQ : Bd M (nodesQ Q)) (hw : 2 * w ≤ M) (hC : ∀ p ∈ C, p.1 ≤ M ∧ p.2 ≤ M)
    (hρ : 2 * ρ ≤ M) : Bd M E ∧ E.length ≤ 2 * M + 7 := by
  unfold turnEar at h
  cases hf : findTurn (safeP P) Q ((nodesQ Q).filter (· ≠ 2 * w)) (targets Q ρ R) w C with
  | none => rw [hf] at h; simp at h
  | some J =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨p, hp, hr⟩ := findTurn_spec hf
    have hc : Bd M [p.1, 2 * w, p.2] := by
      simp only [bd_cons]
      exact ⟨(hC p hp).1, hw, (hC p hp).2, bd_nil M⟩
    obtain ⟨b, l⟩ := routeCore_bound hr (filter_bd hQ _) hc
    obtain ⟨b', l'⟩ := closeFan_bound (R := R) b hρ
    exact ⟨b', by simp only [List.length_cons, List.length_nil] at l; omega⟩

theorem orient_bd {M ρ : ℕ} {E : List ℕ} (h : Bd M E) :
    Bd M (orient ρ E) ∧ (orient ρ E).length = E.length := by
  unfold orient
  split_ifs
  · exact ⟨h.mono fun x hx ↦ List.mem_reverse.1 hx, List.length_reverse⟩
  · exact ⟨h, rfl⟩

/-- **An extension** with the cleaned oracle. -/
theorem extendEar_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M ρ : ℕ} {Rn Rj E E' : List ℕ} (h : extendEar (safeP P) Q ρ Rn Rj E = some E')
    (hR : Bd M Rn) (hE : Bd M E) (hρ : 2 * ρ ≤ M) :
    Bd M E' ∧ E'.length ≤ E.length + 2 * M + 4 := by
  unfold extendEar at h
  cases hf : routeCore (safeP P) Q Rn (targets Q ρ Rj) (orient ρ E) with
  | none => rw [hf] at h; simp at h
  | some J =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    obtain ⟨ho, hol⟩ := orient_bd (ρ := ρ) hE
    obtain ⟨b, l⟩ := routeCore_bound hf hR ho
    obtain ⟨b', l'⟩ := closeFan_bound (R := Rj) b hρ
    exact ⟨b', by omega⟩

/-- **A completion** with the cleaned oracle. -/
theorem completeEar_bound {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {M v e u : ℕ} {R E : List ℕ} (h : completeEar (safeP P) Q R v e u = some E)
    (hQ : Bd M (nodesQ Q)) (hv : 2 * v ≤ M) (he : 2 * e + 1 ≤ M) (hu : 2 * u ≤ M) :
    Bd M E ∧ E.length ≤ 2 * M + 5 := by
  unfold completeEar at h
  have hc : Bd M [2 * v, 2 * e + 1, 2 * u] := by
    simp only [bd_cons]
    exact ⟨hv, he, hu, bd_nil M⟩
  obtain ⟨b, l⟩ := routeCore_bound h (filter_bd hQ _) hc
  exact ⟨b, by simp only [List.length_cons, List.length_nil] at l; omega⟩

theorem inner_bd {M : ℕ} {E : List ℕ} (h : Bd M E) :
    Bd M (Ears.inner E) ∧ (Ears.inner E).length ≤ E.length := by
  unfold Ears.inner
  refine ⟨h.mono fun x hx ↦ List.mem_of_mem_tail (List.dropLast_subset _ hx), ?_⟩
  simp only [List.length_dropLast, List.length_tail]
  omega

end GraphicTSP.Block.RPT
