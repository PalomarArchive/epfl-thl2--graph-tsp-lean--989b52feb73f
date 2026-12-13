module

public import GraphicTSP.Block.Lemma42
public import GraphicTSP.Found.Graph.Paths
public import GraphicTSP.Found.Join.MinJoin
public import GraphicTSP.Found.PolyTime.Basic

/-!
# The block algorithm: a cleaned oracle and an input check (§5.9)

The algorithm of Lemma 5.12 is `Round.roundBlock`, run with two safeguards that
change nothing on valid inputs and keep every input polynomial and additive in size.

* **The cleaned oracle** `safeP P`: every path returned by the disjoint-paths algorithm is
  restricted to the vertices of the graph and the sources, without repetitions (`cleanPath`). On a
  well-formed graph the paths of a correct algorithm are unchanged (`cleanPath_of_pathFrom`), so
  `safeP P` is again a disjoint-paths algorithm (`isDisjointPathsAlg_safeP`). On every input, a
  route then has no repeated node and lies in the given node list or the sources: this bounds the
  ears, hence the loops of the two stages, by the size of the input.
* **The input check** `safeIn`: the host edges of the block are distinct, and every kid's network
  has aligned lists and distinct incidence names. Valid inputs pass it (`safeIn_of_ok`); the
  additive growth of the output is proved for inputs that pass it.
* `blockAlg P J x`: `roundBlock (safeP P) J x` if `x` passes the check, no group otherwise.
  `blockAlg_correct`: the correctness part of `IsRoundBlockAlg`.
-/

@[expose] public section

namespace GraphicTSP.Block

open Turing.MultiTapeTM ComputableInPolyTime PolyTime Round Ears

variable {α : Type} {input : α ↪ List Bool}

/-! ### The cleaned oracle -/

/-- A path restricted to the vertices of `G` and the sources `S`, without repetitions. -/
def cleanPath (G : MGraph) (S : List ℕ) (p : List ℕ) : List ℕ :=
  (p.filter fun v ↦ decide (v ∈ G.verts ∨ v ∈ S)).dedup

/-- **The cleaned oracle**: the paths of `P` restricted by `cleanPath`. -/
def safeP (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (x : MGraph × List ℕ × List ℕ) : Option (List (List ℕ)) :=
  (P x).map fun ps ↦ ps.map (cleanPath x.1 x.2.1)

theorem nodup_cleanPath (G : MGraph) (S p : List ℕ) : (cleanPath G S p).Nodup :=
  List.nodup_dedup _

theorem mem_cleanPath {G : MGraph} {S p : List ℕ} {v : ℕ} :
    v ∈ cleanPath G S p ↔ v ∈ p ∧ (v ∈ G.verts ∨ v ∈ S) := by
  simp [cleanPath, List.mem_dedup]

/-- In a well-formed graph, every vertex of a walk with at least two vertices is a vertex of the
graph. -/
theorem mem_verts_of_isChain {G : MGraph} (hG : G.WF) :
    ∀ {p : List ℕ}, p.IsChain G.Adj → 2 ≤ p.length → ∀ v ∈ p, v ∈ G.verts
  | [], _, h, _, _ => by simp at h
  | [_], _, h, _, _ => by simp at h
  | a :: b :: l, hc, _, v, hv => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨⟨e, he⟩, hc⟩ := hc
    have hmem : G.ends e ∈ G.edges := List.get_mem _ _
    have hab : a ∈ G.verts ∧ b ∈ G.verts := by
      rcases he with he | he
      · rw [he] at hmem
        exact ⟨(hG.2 _ hmem).1, (hG.2 _ hmem).2.1⟩
      · rw [he] at hmem
        exact ⟨(hG.2 _ hmem).2.1, (hG.2 _ hmem).1⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hab.1
    · cases l with
      | nil =>
        rcases List.mem_singleton.1 hv with rfl
        exact hab.2
      | cons c l => exact mem_verts_of_isChain hG hc (by simp) v hv

/-- On a well-formed graph, `cleanPath` keeps every path from `S`. -/
theorem cleanPath_of_pathFrom {G : MGraph} (hG : G.WF) {S T p : List ℕ}
    (hp : G.PathFrom S T p) : cleanPath G S p = p := by
  obtain ⟨⟨hne, hnd, hc⟩, hS, -⟩ := hp
  have hall : ∀ v ∈ p, v ∈ G.verts ∨ v ∈ S := by
    intro v hv
    by_cases h2 : 2 ≤ p.length
    · exact Or.inl (mem_verts_of_isChain hG hc h2 v hv)
    · right
      cases p with
      | nil => simp at hv
      | cons a l =>
        cases l with
        | nil =>
          rcases List.mem_singleton.1 hv with rfl
          exact hS v (by simp)
        | cons b l => simp at h2
  unfold cleanPath
  rw [List.filter_eq_self.2 (fun v hv ↦ by simpa using hall v hv), List.dedup_eq_self.2 hnd]

theorem safeP_eq {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {k : ℕ}
    (hP : IsDisjointPathsAlg k P) {G : MGraph} (hG : G.WF) (S T : List ℕ) :
    safeP P (G, S, T) = P (G, S, T) := by
  have h := hP.2 G S T hG
  unfold safeP
  cases hq : P (G, S, T) with
  | none => rfl
  | some ps =>
    rw [hq] at h
    simp only [Option.map_some, Option.some.injEq]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun p hp ↦ cleanPath_of_pathFrom hG (h.2.1 p hp)

/-! ### Polynomial time of the cleaned oracle -/

/-- `List.dedup` as a filter over the positions (an entry is kept when it does not occur later). -/
theorem dedup_eq_filter_range (l : List ℕ) : l.dedup = ((List.range l.length).filter fun i ↦
    !(l.drop (i + 1)).contains (l.getD i 0)).map fun i ↦ l.getD i 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    simp only [List.getD_eq_getElem?_getD] at ih ⊢
    by_cases h : a ∈ l
    · simp [h, ih, Function.comp_def, List.dedup_cons_of_mem h]
    · simp [h, ih, Function.comp_def, List.dedup_cons_of_notMem h]

theorem dedupB_polytime : ComputableInPolyTime (fun l : List ℕ ↦ l.dedup) encUnaryList
    encUnaryList := by
  simp only [dedup_eq_filter_range]
  polytime

@[fun_prop] theorem dedupB' {f : α → List ℕ} (hf : ComputableInPolyTime f input encUnaryList) :
    ComputableInPolyTime (fun a ↦ (f a).dedup) input encUnaryList :=
  dedupB_polytime.comp hf

theorem cleanPath_polytime : ComputableInPolyTime
    (fun x : (MGraph × List ℕ) × List ℕ ↦ cleanPath x.1.1 x.1.2 x.2)
    (encPair (encPair encMGraph encUnaryList) encUnaryList) encUnaryList := by
  unfold cleanPath
  exact dedupB' (by polytime)

@[fun_prop] theorem cleanPath' {f : α → MGraph} {g h : α → List ℕ}
    (hf : ComputableInPolyTime f input encMGraph) (hg : ComputableInPolyTime g input encUnaryList)
    (hh : ComputableInPolyTime h input encUnaryList) :
    ComputableInPolyTime (fun a ↦ cleanPath (f a) (g a) (h a)) input encUnaryList :=
  cleanPath_polytime.comp (g := fun a ↦ ((f a, g a), h a)) ((hf.prod hg).prod hh)

theorem safeP_polytime {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : ComputableInPolyTime P encPathsIn (encOption encNatLists)) :
    ComputableInPolyTime (safeP P) encPathsIn (encOption encNatLists) := by
  have h : safeP P = fun x ↦ (P x).elim none fun ps ↦ some (ps.map (cleanPath x.1 x.2.1)) := by
    funext x
    unfold safeP
    cases P x <;> rfl
  rw [h]
  refine optionElim' hP (const none) ?_
  exact (optionSome _).comp
    (mapWithInput (snd _ _) (cleanPath' (by polytime) (by polytime) (snd _ _)))

/-- **The cleaned oracle is a disjoint-paths algorithm.** -/
theorem isDisjointPathsAlg_safeP {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    {k : ℕ} (hP : IsDisjointPathsAlg k P) : IsDisjointPathsAlg k (safeP P) := by
  refine ⟨safeP_polytime hP.1, fun G S T hG ↦ ?_⟩
  rw [safeP_eq hP hG]
  exact hP.2 G S T hG

/-! ### The input check and the algorithm -/

instance (N : Net) : Decidable N.Aligned := by unfold Net.Aligned; infer_instance

/-- **The input check**: distinct host edges, and every kid's network with aligned lists and
distinct incidence names. -/
def safeIn (x : MGraph × BlockIn) : Bool :=
  decide (x.2.edges.Nodup ∧ ∀ k ∈ x.2.kids, k.res.net.Aligned ∧ k.res.net.ext.Nodup)

/-- Valid inputs pass the check. -/
theorem safeIn_of_ok {Gx : MGraph} {bi : BlockIn} (h : bi.OK Gx) : safeIn (Gx, bi) = true := by
  obtain ⟨-, -, -, -, hk, hE, -⟩ := h
  refine decide_eq_true ⟨hE, fun k hkm ↦ ?_⟩
  have hW := (hk k hkm).2.2.2.1.1
  refine ⟨hW.aligned, ?_⟩
  exact (List.nodup_append.1 hW.2.2.2.2.2.2.2).2.1

/-- **The block algorithm** (Lemma 5.12): `roundBlock` with the cleaned oracle on inputs
passing the check, no group otherwise. -/
def blockAlg (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ)))
    (J : JoinQuery → Option (List Bool)) (x : MGraph × BlockIn) : List Group :=
  if safeIn x then roundBlock (safeP P) J x else []

theorem blockAlg_of_ok {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    {J : JoinQuery → Option (List Bool)} {Gx : MGraph} {bi : BlockIn} (h : bi.OK Gx) :
    blockAlg P J (Gx, bi) = roundBlock (safeP P) J (Gx, bi) := by
  simp [blockAlg, safeIn_of_ok h]

/-- **Correctness** of the block algorithm: the correctness part of `IsRoundBlockAlg`. -/
theorem blockAlg_correct {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))}
    (hP : IsDisjointPathsAlg 2 P) (J : JoinQuery → Option (List Bool)) :
    ∀ (Gx : MGraph) (bi : BlockIn), Gx.WF → bi.OK Gx → (∀ k ∈ bi.kids, k.res.net.Owned k.W) →
      (∀ g ∈ blockAlg P J (Gx, bi), g.Valid Gx bi.par) ∧
      ((blockAlg P J (Gx, bi)).flatMap Group.U).Perm (bi.kids.flatMap Kid.W) ∧
      (∀ g ∈ blockAlg P J (Gx, bi), g.var = true → ∀ j ∈ g.net.inc, j.edge ∈ bi.edges) ∧
      (((blockAlg P J (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.aux).Nodup ∧
      (((blockAlg P J (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.aux).Disjoint
        (((blockAlg P J (Gx, bi)).filter (·.var)).flatMap fun g ↦ g.net.ext) ∧
      (∀ g ∈ blockAlg P J (Gx, bi), g.var = true → ∀ s ∈ g.net.aux,
        s ∈ bi.auxNames ∨ s ∈ bi.extNames ∨ ∃ i, s = freshName bi.tag i) ∧
      ((blockAlg P J (Gx, bi)).map Group.charge).sum ≤ (bi.kids.map fun k ↦ k.res.eff).sum ∧
      ((∀ k ∈ bi.kids, k.res.net.Thirds) →
        ∀ g ∈ blockAlg P J (Gx, bi), g.var = true → g.net.Thirds) ∧
      (∀ g ∈ blockAlg P J (Gx, bi), g.var = true → g.net.Owned g.U) ∧
      ((∀ k ∈ bi.kids, k.res.ty = .A) → ∀ g ∈ blockAlg P J (Gx, bi), g.var = false) := by
  intro Gx bi hGx h hown
  rw [blockAlg_of_ok h]
  exact roundBlock_correct (isDisjointPathsAlg_safeP hP) J Gx bi hGx h hown

end GraphicTSP.Block
