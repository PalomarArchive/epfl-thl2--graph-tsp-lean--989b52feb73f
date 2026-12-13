module

public import GraphicTSP.Found.PolyTime.Basic
public import GraphicTSP.Found.Graph.EulerHierholzer

/-!
# Polynomial-time certificates: Hierholzer's algorithm

Certificates for `Found/Graph/EulerHierholzer.lean`. The input is a multigraph with multiplicities
`(G, m)`, all numbers in unary; the loop runs `2 * m.sum + 1` steps, polynomial in the unary
input.

* `takeEdge` is a structural recursion on two lists; `takeEdge_eq` restates it with the position
  of the first usable edge (`takeIdx`, a `findIdx` on the zipped lists) and the multiplicities
  lowered at that position (`decAt`).
* `eulerStep` is a `match` on the stack and on the edge found; `eulerStep_eq` restates it with
  tests and an eliminator.
* The loop invariant `EInv` bounds the state: the remaining multiplicities keep their number and
  stay at most the input length, and after `i` steps the stack has at most `i + 1` and the output
  at most `i` vertices, each at most the input length.
* **Main results**: `takeEdge_polytime`, `eulerStep_polytime`, `eulerWalk_polytime` (vertices in
  unary), `eulerWalk_polytime_binary` (vertices in binary, as in `encVertexList`) and
  `eulerWalk_polytime_weighted` (input encoded by `encWeighted`).
-/

@[expose] public section

namespace GraphicTSP.PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Matching

variable {α : Type} {input : α ↪ List Bool}

/-! ### Finding an edge -/

/-- The test of `takeEdge` at a position: positive multiplicity, and an edge at `v`. -/
def takeTest (v : ℕ) (q : (ℕ × ℕ) × ℕ) : Bool := decide (0 < q.2 ∧ (q.1.1 = v ∨ q.1.2 = v))

/-- The position of the first edge at `v` with positive multiplicity. -/
def takeIdx (v : ℕ) (ps : List (ℕ × ℕ)) (cs : List ℕ) : ℕ := (ps.zip cs).findIdx (takeTest v)

/-- The list `cs` with its entry at `j` lowered by one. -/
def decAt (cs : List ℕ) (j : ℕ) : List ℕ := cs.take j ++ (cs.getD j 0 - 1) :: cs.drop (j + 1)

/-- The other end of the pair `p` (its first end if `v` is not an end). -/
def otherEnd (v : ℕ) (p : ℕ × ℕ) : ℕ := if p.1 = v then p.2 else p.1

/-- `takeEdge` with an explicit position. -/
def takeEdgeT (v : ℕ) (ps : List (ℕ × ℕ)) (cs : List ℕ) : Option (ℕ × List ℕ) :=
  if takeIdx v ps cs < (ps.zip cs).length then
    some (otherEnd v (ps.getD (takeIdx v ps cs) (0, 0)), decAt cs (takeIdx v ps cs))
  else none

theorem takeEdge_eq (v : ℕ) (ps : List (ℕ × ℕ)) (cs : List ℕ) :
    MGraph.takeEdge v ps cs = takeEdgeT v ps cs := by
  induction ps generalizing cs with
  | nil => cases cs <;> rfl
  | cons p ps ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      by_cases hc : 0 < c ∧ (p.1 = v ∨ p.2 = v)
      · have ht : takeTest v (p, c) = true := by simp [takeTest, hc]
        have hidx : takeIdx v (p :: ps) (c :: cs) = 0 := by
          simp [takeIdx, List.findIdx_cons, ht]
        rw [takeEdgeT, hidx]
        simp [MGraph.takeEdge, hc, decAt, otherEnd]
      · have ht : takeTest v (p, c) = false := by simp [takeTest, hc]
        have hidx : takeIdx v (p :: ps) (c :: cs) = takeIdx v ps cs + 1 := by
          simp [takeIdx, List.findIdx_cons, ht]
        have hlen : ((p :: ps).zip (c :: cs)).length = (ps.zip cs).length + 1 := by simp
        simp only [MGraph.takeEdge, ite_eq_right_of_eq_false _ _ (eq_false hc), ih]
        rw [takeEdgeT, takeEdgeT, hidx, hlen]
        by_cases hj : takeIdx v ps cs < (ps.zip cs).length
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hj),
            ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          simp [decAt]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hj),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
          rfl

theorem takeTest_polytime : ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × ℕ) ↦ takeTest p.1 p.2)
    (encPair encUnary (encPair encDart encUnary)) encBool := by
  unfold takeTest
  polytime

@[fun_prop]
theorem takeTest' {f : α → ℕ} {g : α → (ℕ × ℕ) × ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encPair encDart encUnary)) :
    ComputableInPolyTime (fun a ↦ takeTest (f a) (g a)) input encBool :=
  takeTest_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The input of `takeEdge`: a vertex, the pairs and the multiplicities. -/
abbrev encTakeIn : ℕ × List (ℕ × ℕ) × List ℕ ↪ List Bool :=
  encPair encUnary (encPair (encList encDart) (encList encUnary))

theorem zip_polytime : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦ p.2.1.zip p.2.2)
    encTakeIn (encList (encPair encDart encUnary)) :=
  (zip _ _).comp (snd _ _)

theorem takeIdx_polytime : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦
    takeIdx p.1 p.2.1 p.2.2) encTakeIn encUnary := by
  unfold takeIdx
  have h := zip_polytime
  simp only [findIdx_eq_idxOf_map]
  polytime

@[fun_prop]
theorem takeIdx' {f : α → ℕ} {g : α → List (ℕ × ℕ)} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encDart))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ takeIdx (f a) (g a) (h a)) input encUnary :=
  takeIdx_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

theorem decAt_polytime : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ decAt p.1 p.2)
    (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold decAt
  have h1 : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.take p.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    (ComputableInPolyTime.listTakeWithInput (fst _ _) (snd _ _))
  have hs : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.2 + 1)
      (encPair (encList encUnary) encUnary) encUnary := by polytime
  have h2 : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.drop (p.2 + 1))
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    (ComputableInPolyTime.listDropWithInput (fst _ _) hs)
  have h3 : ComputableInPolyTime (fun p : List ℕ × ℕ ↦ p.1.getD p.2 0)
      (encPair (encList encUnary) encUnary) encUnary := listGetDWithInput (fst _ _) (snd _ _) 0
  polytime

@[fun_prop]
theorem decAt' {f : α → List ℕ} {g : α → ℕ} (hf : ComputableInPolyTime f input (encList encUnary))
    (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a ↦ decAt (f a) (g a)) input (encList encUnary) :=
  decAt_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

theorem otherEnd_polytime : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) ↦ otherEnd p.1 p.2)
    (encPair encUnary encDart) encUnary := by
  unfold otherEnd
  polytime

@[fun_prop]
theorem otherEnd' {f : α → ℕ} {g : α → ℕ × ℕ} (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input encDart) :
    ComputableInPolyTime (fun a ↦ otherEnd (f a) (g a)) input encUnary :=
  otherEnd_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- The result of `takeEdge`: the other end and the lowered multiplicities. -/
abbrev encTake : ℕ × List ℕ ↪ List Bool := encPair encUnary (encList encUnary)

theorem takeEdgeT_polytime : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦
    takeEdgeT p.1 p.2.1 p.2.2) encTakeIn (encOption encTake) := by
  unfold takeEdgeT
  have hz : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦ (p.2.1.zip p.2.2).length)
      encTakeIn encUnary := (length_list _).comp zip_polytime
  have hp : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦
      p.2.1.getD (takeIdx p.1 p.2.1 p.2.2) (0, 0)) encTakeIn encDart :=
    listGetDWithInput (by polytime) takeIdx_polytime (0, 0)
  have hsome : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦
      some (otherEnd p.1 (p.2.1.getD (takeIdx p.1 p.2.1 p.2.2) (0, 0)),
        decAt p.2.2 (takeIdx p.1 p.2.1 p.2.2))) encTakeIn (encOption encTake) :=
    ((ComputableInPolyTime.optionSome encTake).comp (by polytime))
  have hlt : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦
      decide (takeIdx p.1 p.2.1 p.2.2 < (p.2.1.zip p.2.2).length)) encTakeIn encBool := by
    polytime
  exact ite_decide hlt hsome (const none)

@[fun_prop]
theorem takeEdgeT' {f : α → ℕ} {g : α → List (ℕ × ℕ)} {h : α → List ℕ}
    (hf : ComputableInPolyTime f input encUnary)
    (hg : ComputableInPolyTime g input (encList encDart))
    (hh : ComputableInPolyTime h input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ takeEdgeT (f a) (g a) (h a)) input (encOption encTake) :=
  takeEdgeT_polytime.comp (g := fun a ↦ (f a, g a, h a)) (hf.prod (hg.prod hh))

/-- **Finding an edge** (`takeEdge`) runs in polynomial time. -/
theorem takeEdge_polytime : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) × List ℕ ↦
    MGraph.takeEdge p.1 p.2.1 p.2.2) encTakeIn (encOption encTake) := by
  simp only [takeEdge_eq]
  exact takeEdgeT_polytime

theorem otherEnd_le {v M : ℕ} {p : ℕ × ℕ} (h : p.1 ≤ M ∧ p.2 ≤ M) : otherEnd v p ≤ M := by
  unfold otherEnd
  split_ifs
  · exact h.2
  · exact h.1

theorem le_of_mem_decAt {cs : List ℕ} {M j c : ℕ} (h : ∀ c ∈ cs, c ≤ M) (hc : c ∈ decAt cs j) :
    c ≤ M := by
  unfold decAt at hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c (List.mem_of_mem_take hc)
  · rcases List.mem_cons.1 hc with rfl | hc
    · exact (Nat.sub_le _ _).trans (getD_le h j)
    · exact h c (List.mem_of_mem_drop hc)

theorem length_decAt {cs : List ℕ} {j : ℕ} (hj : j < cs.length) :
    (decAt cs j).length = cs.length := by
  simp [decAt]
  omega

/-- The result of `takeEdge` is bounded by the bounds on the pairs and the multiplicities. -/
theorem takeEdgeT_spec {v M : ℕ} {ps : List (ℕ × ℕ)} {cs : List ℕ} {q : ℕ × List ℕ}
    (hps : ∀ p ∈ ps, p.1 ≤ M ∧ p.2 ≤ M) (hcs : ∀ c ∈ cs, c ≤ M)
    (h : takeEdgeT v ps cs = some q) :
    q.1 ≤ M ∧ q.2.length = cs.length ∧ ∀ c ∈ q.2, c ≤ M := by
  unfold takeEdgeT at h
  split_ifs at h with hj
  obtain rfl := (Option.some.inj h).symm
  have hjc : takeIdx v ps cs < cs.length := hj.trans_le (by simp)
  refine ⟨otherEnd_le ?_, length_decAt hjc, fun c hc ↦ le_of_mem_decAt hcs hc⟩
  rw [List.getD_eq_getElem?_getD]
  cases hp : ps[takeIdx v ps cs]? with
  | none => simp
  | some p => exact hps p (List.mem_of_getElem? hp)

/-! ### The step -/

/-- The state of Hierholzer's algorithm: remaining multiplicities, stack, output. -/
abbrev EState : Type := List ℕ × List ℕ × List ℕ

/-- The encoding of the state. -/
abbrev encEState : EState ↪ List Bool :=
  encPair (encList encUnary) (encPair (encList encUnary) (encList encUnary))

/-- The top of the stack. -/
def eTop (s : EState) : ℕ := s.2.1.headD 0

/-- The step of Hierholzer's algorithm with tests and an eliminator instead of `match`. -/
def eulerStepT (edges : List (ℕ × ℕ)) (s : EState) : EState :=
  if s.2.1.isEmpty then s
  else (takeEdgeT (eTop s) edges s.1).elim (s.1, s.2.1.tail, eTop s :: s.2.2)
    fun q ↦ (q.2, q.1 :: s.2.1, s.2.2)

theorem eulerStep_eq (edges : List (ℕ × ℕ)) (s : EState) :
    MGraph.eulerStep edges s = eulerStepT edges s := by
  obtain ⟨r, stk, out⟩ := s
  cases stk with
  | nil => rfl
  | cons v stack =>
    unfold MGraph.eulerStep eulerStepT eTop
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, takeEdge_eq]
    cases takeEdgeT v edges r <;> rfl

theorem eTop_polytime : ComputableInPolyTime eTop encEState encUnary :=
  headD' 0 ((fst _ _).comp (snd _ _))

@[fun_prop]
theorem eTop' {f : α → EState} (hf : ComputableInPolyTime f input encEState) :
    ComputableInPolyTime (fun a ↦ eTop (f a)) input encUnary :=
  eTop_polytime.comp hf

/-- **One step of Hierholzer's algorithm** runs in polynomial time. -/
theorem eulerStep_polytime : ComputableInPolyTime (fun p : List (ℕ × ℕ) × EState ↦
    MGraph.eulerStep p.1 p.2) (encPair (encList encDart) encEState) encEState := by
  simp only [eulerStep_eq]
  unfold eulerStepT
  have hfind : ComputableInPolyTime (fun p : List (ℕ × ℕ) × EState ↦
      takeEdgeT (eTop p.2) p.1 p.2.1) (encPair (encList encDart) encEState)
      (encOption encTake) := by polytime
  have hpop : ComputableInPolyTime (fun p : List (ℕ × ℕ) × EState ↦
      ((p.2.1, p.2.2.1.tail, eTop p.2 :: p.2.2.2) : EState))
      (encPair (encList encDart) encEState) encEState := by polytime
  have hpush : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × EState) × (ℕ × List ℕ) ↦
      ((q.2.2, q.2.1 :: q.1.2.2.1, q.1.2.2.2) : EState))
      (encPair (encPair (encList encDart) encEState) encTake) encEState := by polytime
  exact ite (isEmpty' ((fst _ _).comp ((snd _ _).comp (snd _ _)))) (snd _ _)
    (optionElim' hfind hpop hpush)

/-! ### The loop -/

/-- The invariant of the loop, for the bound `M`, `L` multiplicities and `i` steps. -/
def EInv (M L i : ℕ) (s : EState) : Prop :=
  (s.1.length = L ∧ ∀ c ∈ s.1, c ≤ M) ∧ ((∀ v ∈ s.2.1, v ≤ M) ∧ s.2.1.length ≤ i + 1) ∧
    (∀ v ∈ s.2.2, v ≤ M) ∧ s.2.2.length ≤ i

theorem eInv_eulerStep {edges : List (ℕ × ℕ)} {M L i : ℕ}
    (hps : ∀ p ∈ edges, p.1 ≤ M ∧ p.2 ≤ M) {s : EState} (hs : EInv M L i s) :
    EInv M L (i + 1) (MGraph.eulerStep edges s) := by
  rw [eulerStep_eq]
  unfold eulerStepT
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hs
  split_ifs with hemp
  · exact ⟨⟨h1, h2⟩, ⟨h3, by omega⟩, h5, by omega⟩
  have htop : eTop s ≤ M := by
    unfold eTop
    cases hst : s.2.1 with
    | nil => simp
    | cons v l => exact h3 v (by rw [hst]; exact List.mem_cons_self)
  cases hf : takeEdgeT (eTop s) edges s.1 with
  | none =>
    simp only [Option.elim_none]
    refine ⟨⟨h1, h2⟩, ⟨fun v hv ↦ h3 v (List.mem_of_mem_tail hv), by simp; omega⟩,
      fun v hv ↦ ?_, by simp; omega⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact htop
    · exact h5 v hv
  | some q =>
    obtain ⟨hq1, hq2, hq3⟩ := takeEdgeT_spec hps h2 hf
    simp only [Option.elim_some]
    refine ⟨⟨by rw [hq2, h1], hq3⟩, ⟨fun v hv ↦ ?_, by simp; omega⟩, h5, by dsimp only; omega⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hq1
    · exact h3 v hv

/-- The input of Hierholzer's algorithm: a multigraph and multiplicities. -/
abbrev encEulerIn : MGraph × List ℕ ↪ List Bool := encPair encMGraph (encList encUnary)

theorem eInv_init (x : MGraph × List ℕ) : EInv (encEulerIn x).length x.2.length 0
    ((x.2, [x.1.verts.headD 0], []) : EState) := by
  have e1 : (encMGraph x.1).length ≤ (encEulerIn x).length := length_le_encPair_left _ _ x
  have e2 : (encList encUnary x.2).length ≤ (encEulerIn x).length := length_le_encPair_right _ _ x
  have hr : x.1.verts.headD 0 ≤ (encMGraph x.1).length := by
    cases h : x.1.verts with
    | nil => simp
    | cons v l => exact le_length_of_mem_verts (by rw [h]; exact List.mem_cons_self)
  refine ⟨⟨rfl, fun c hc ↦ ?_⟩, ⟨fun v hv ↦ by rw [List.mem_singleton.1 hv]; omega, by simp⟩,
    by simp, by simp⟩
  have := le_length_of_mem_encList (l := x.2) hc
  omega

theorem eInv_size (x : MGraph × List ℕ) (i : ℕ) (s : EState) (hi : i ≤ 2 * x.2.sum + 1)
    (hs : EInv (encEulerIn x).length x.2.length i s) :
    (encEState s).length ≤ 108 * ((encEulerIn x).length + 1) ^ 2 := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := hs
  have e2 : (encList encUnary x.2).length ≤ (encEulerIn x).length := length_le_encPair_right _ _ x
  have e3 := sum_le_length_encList x.2
  have e4 := length_le_length_encList encUnary x.2
  set N := (encEulerIn x).length
  set B := N + i + 1
  have b1 := length_encList_unary_le s.1 h2 (L := B) (by omega)
  have b2 := length_encList_unary_le s.2.1 h3 (L := B) (by omega)
  have b3 := length_encList_unary_le s.2.2 h5 (L := B) (by omega)
  have hB : B ≤ 3 * (N + 1) := by omega
  have hBB : B * (2 * N + 1) ≤ 2 * B ^ 2 := by
    calc B * (2 * N + 1) ≤ B * (2 * B) := Nat.mul_le_mul_left B (by omega)
      _ = 2 * B ^ 2 := by ring
  have hB2 : B ^ 2 ≤ 9 * (N + 1) ^ 2 := by
    calc B ^ 2 ≤ (3 * (N + 1)) ^ 2 := Nat.pow_le_pow_left hB 2
      _ = 9 * (N + 1) ^ 2 := by ring
  have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  simp only [length_encPair]
  omega

/-- The loop of Hierholzer's algorithm. -/
theorem eulerLoop_polytime : ComputableInPolyTime (fun x : MGraph × List ℕ ↦
    (MGraph.eulerStep x.1.edges)^[2 * x.2.sum + 1] (x.2, [x.1.verts.headD 0], []))
    encEulerIn encEState := by
  have hpar : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ x.1.edges) encEulerIn
      (encList encDart) := edges' (fst _ _)
  have hcount : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ 2 * x.2.sum + 1) encEulerIn
      encUnary := by
    have := sum' (input := encEulerIn) (f := fun x : MGraph × List ℕ ↦ x.2) (snd _ _)
    polytime
  have hinit : ComputableInPolyTime (fun x : MGraph × List ℕ ↦
      ((x.2, [x.1.verts.headD 0], []) : EState)) encEulerIn encEState := by
    have := headD' (input := encEulerIn) (f := fun x : MGraph × List ℕ ↦ x.1.verts) 0
      (verts' (fst _ _))
    polytime
  have h := iterate_bounded hpar hcount hinit eulerStep_polytime
    (fun x i s ↦ EInv (encEulerIn x).length x.2.length i s) eInv_init
    (fun x i s _ hs ↦ eInv_eulerStep (fun p hp ↦ by
      have := le_length_of_mem_edges hp
      have e1 : (encMGraph x.1).length ≤ (encEulerIn x).length := length_le_encPair_left _ _ x
      omega) hs) 108 2 eInv_size
  exact h

/-- The output of the loop, before dropping its last entry. -/
def eulerOut (x : MGraph × List ℕ) : List ℕ :=
  ((MGraph.eulerStep x.1.edges)^[2 * x.2.sum + 1] (x.2, [x.1.verts.headD 0], [])).2.2

theorem eulerOut_polytime : ComputableInPolyTime eulerOut encEulerIn (encList encUnary) :=
  (snd _ _).comp ((snd _ _).comp eulerLoop_polytime)

/-- **Hierholzer's algorithm** runs in polynomial time (vertices in unary). -/
theorem eulerWalk_polytime : ComputableInPolyTime (fun x : MGraph × List ℕ ↦
    x.1.eulerWalk x.2) encEulerIn (encList encUnary) := by
  have e : (fun x : MGraph × List ℕ ↦ x.1.eulerWalk x.2) =
      fun x ↦ (eulerOut x).take ((eulerOut x).length - 1) := by
    funext x
    rw [MGraph.eulerWalk, List.dropLast_eq_take]
    rfl
  rw [e]
  have hl : ComputableInPolyTime (fun x : MGraph × List ℕ ↦ (eulerOut x).length - 1)
      encEulerIn encUnary := by
    have := (length_list encUnary).comp eulerOut_polytime
    polytime
  exact (ComputableInPolyTime.listTakeWithInput eulerOut_polytime hl)

@[fun_prop]
theorem eulerWalk' {f : α → MGraph} {g : α → List ℕ} (hf : ComputableInPolyTime f input encMGraph)
    (hg : ComputableInPolyTime g input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ (f a).eulerWalk (g a)) input (encList encUnary) :=
  eulerWalk_polytime.comp (g := fun a ↦ (f a, g a)) (hf.prod hg)

/-- **Hierholzer's algorithm**, with the vertices of the walk in binary (as in
`encVertexList`). -/
theorem eulerWalk_polytime_binary : ComputableInPolyTime (fun x : MGraph × List ℕ ↦
    x.1.eulerWalk x.2) encEulerIn encVertexList :=
  toBinaryList eulerWalk_polytime

/-- **Hierholzer's algorithm**, stated with `encWeighted` (multigraph and unary multiplicities) and
the statement's `encVertexList`. -/
theorem eulerWalk_polytime_weighted : ComputableInPolyTime (fun x : MGraph × List ℕ ↦
    x.1.eulerWalk x.2) encWeighted encVertexList := by
  rw [encWeighted_eq]
  exact eulerWalk_polytime_binary

end GraphicTSP.PolyTime
