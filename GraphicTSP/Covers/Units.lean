module

public import GraphicTSP.Covers.WalkMatch
public import GraphicTSP.Covers.CycleCover

/-!
# Walk-case units (Lemma 4.12)

The cover of the walk case built from the pairs `xs` of a triangle-free 2-matching on the
vertices of a connected graph `G`.

* Shortest paths, `expSteps G xs`: every pair `(a, b)` replaced by the steps of a shortest path
  from `a` to `b` (`spath`, by the breadth-first search `bfsPath`); `expGraph G xs`, the
  multigraph of these steps on the vertices of `G`. Its odd vertices are the vertices with exactly
  one pair (`ldeg_expSteps_add`).
* The units: one per component `C` of `expGraph G xs`. Its steps plus one closure for each two
  of its odd vertices (`pairUp`) form an Eulerian multigraph (`closedGraph`), whose Euler walk
  is the walk of the unit (`compWalk`). A unit is exceptional when one of its vertices has fewer
  than two pairs; its artificial steps are those between non-adjacent vertices (`mkUnit`).
* Normalization (`unitPos`): a component with at most three vertices becomes the padded list
  of its vertices (`pad4`), and a walk longer than twice the number of vertices is replaced by a
  doubled spanning tree of `G[C]` (`treeWalk`).
* **`walkCover_spec`**: `walkCover (G, xs)` satisfies `WalkCaseOK`, `h = n − |xs|`,
  `L ≤ L₀ + 4h` with `L₀ = Σ dist` over the pairs, `Σ nv = n` and `Σ d = L − n`.
* **`walkCover_zeta`** (Proposition 4.13): combined with Lemma 4.11 (`WalkMatch.walkMatch_zeta`),
  for a locally optimal triangle-free 2-matching (the conclusion of Proposition 4.4, a hypothesis)
  the cover of its pairs of nonzero weight has `h ≤ ζ n` and `M h + L ≤ tsp + ζ n / 2 + 4h`.

The odd vertices of a component are paired in their order in the component; the construction of
Lemma 4.12 allows any order.
-/

@[expose] public section

namespace GraphicTSP

namespace CoverUnits

open MGraph Weighted

/-! ### Definitions -/

/-- A shortest path from `a` to `b` (breadth-first search); `[a, b]` if there is none. -/
def spath (G : MGraph) (a b : ℕ) : List ℕ := (bfsPath (G, a, b)).getD [a, b]

/-- The steps of shortest paths joining the pairs `xs`. -/
def expSteps (G : MGraph) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  xs.flatMap fun p ↦ (spath G p.1 p.2).zip (spath G p.1 p.2).tail

/-- The walk-case multigraph: the vertices of `G` and the expanded steps. -/
def expGraph (G : MGraph) (xs : List (ℕ × ℕ)) : MGraph := ⟨G.verts, expSteps G xs⟩

/-- Consecutive entries paired up: `[a, b, c, d, …] ↦ [(a, b), (c, d), …]`. -/
def pairUp : List ℕ → List (ℕ × ℕ)
  | a :: b :: t => (a, b) :: pairUp t
  | _ => []

/-- The vertices of `C` of odd degree in `H`. -/
def oddIn (H : MGraph) (C : List ℕ) : List ℕ := C.filter fun v ↦ ldeg H.edges v % 2 == 1

/-- The steps of a component of `H` and one closure for every two odd vertices. -/
def closedGraph (H : MGraph) (C : List ℕ) : MGraph := (H.induce C).addEdges (pairUp (oddIn H C))

/-- The Euler walk of the closed component. -/
def compWalk (H : MGraph) (C : List ℕ) : List ℕ :=
  (closedGraph H C).eulerWalk (List.replicate (closedGraph H C).edges.length 1)

/-- The Euler walk of a doubled spanning tree of `G[C]`. -/
def treeWalk (G : MGraph) (C : List ℕ) : List ℕ := (G.induce C).eulerWalk (G.induce C).doubledTree

/-- The positions of the unit of the component `C`, normalized. -/
def unitPos (G : MGraph) (xs : List (ℕ × ℕ)) (C : List ℕ) : List ℕ :=
  if C.length ≤ 3 then pad4 C 0
  else if (compWalk (expGraph G xs) C).length ≤ 2 * C.length then compWalk (expGraph G xs) C
  else treeWalk G C

/-- The unit of the component `C`: exceptional when a vertex has fewer than two pairs. -/
def walkUnit (G : MGraph) (xs : List (ℕ × ℕ)) (C : List ℕ) : UnitW :=
  mkUnit G (unitPos G xs C) (C.any fun v ↦ ldeg xs v < 2)

/-- **The walk cover** of the pairs `xs` (Lemma 4.12), with `h = n − |xs|`. -/
def walkCover (x : MGraph × List (ℕ × ℕ)) : Cover :=
  ⟨(comps (expGraph x.1 x.2)).map (walkUnit x.1 x.2), x.1.card - x.2.length⟩

/-! ### Shortest paths -/

variable {G : MGraph} {xs : List (ℕ × ℕ)}

theorem spath_spec (hG : G.WF) (hc : G.IsConnected) {a b : ℕ} (ha : a ∈ G.verts)
    (hb : b ∈ G.verts) :
    G.PathFrom [a] [b] (spath G a b) ∧ (spath G a b).length = G.dist a b + 1 := by
  unfold spath
  cases h : bfsPath (G, a, b) with
  | none => exact absurd (hc a ha b hb) ((bfsPath_eq_none_iff hG ha).1 h)
  | some p => exact ⟨(bfsPath_some hG h).1, bfsPath_length hG h⟩

/-! ### General facts -/

theorem length_pairUp_le : ∀ l : List ℕ, 2 * (pairUp l).length ≤ l.length
  | [] => by simp [pairUp]
  | [_] => by simp [pairUp]
  | _ :: _ :: t => by
    have := length_pairUp_le t
    simp only [pairUp, List.length_cons]
    omega

theorem mem_pairUp : ∀ {l : List ℕ} {p : ℕ × ℕ}, p ∈ pairUp l → p.1 ∈ l ∧ p.2 ∈ l
  | [], _, hp => by simp [pairUp] at hp
  | [_], _, hp => by simp [pairUp] at hp
  | a :: b :: t, p, hp => by
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp
    · have := mem_pairUp hp
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.2)⟩

theorem ne_of_mem_pairUp : ∀ {l : List ℕ}, l.Nodup → ∀ {p : ℕ × ℕ}, p ∈ pairUp l → p.1 ≠ p.2
  | [], _, _, hp => by simp [pairUp] at hp
  | [_], _, _, hp => by simp [pairUp] at hp
  | a :: b :: t, hl, p, hp => by
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp
    · intro hab
      change a = b at hab
      exact (List.nodup_cons.1 hl).1 (by rw [hab]; exact List.mem_cons_self)
    · exact ne_of_mem_pairUp (List.nodup_cons.1 (List.nodup_cons.1 hl).2).2 hp

theorem ldeg_pairUp : ∀ {l : List ℕ}, l.Nodup → l.length % 2 = 0 → ∀ v,
    ldeg (pairUp l) v = if v ∈ l then 1 else 0
  | [], _, _, v => by simp [pairUp]
  | [_], _, hl2, _ => by simp at hl2
  | a :: b :: t, hl, hl2, v => by
    have hnd := List.nodup_cons.1 hl
    have hnd2 := List.nodup_cons.1 hnd.2
    have ih := ldeg_pairUp hnd2.2 (by simp only [List.length_cons] at hl2; omega) v
    simp only [pairUp, ldeg_cons, ih, List.mem_cons]
    have hab : a ≠ b := fun e ↦ hnd.1 (by rw [e]; exact List.mem_cons_self)
    have hat : a ∉ t := fun e ↦ hnd.1 (List.mem_cons_of_mem _ e)
    by_cases h1 : v = a
    · subst h1
      simp [hab, hat]
    · by_cases h2 : v = b
      · subst h2
        simp [hnd2.1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

theorem length_filter_odd_mod (f : ℕ → ℕ) : ∀ l : List ℕ,
    (l.filter fun v ↦ f v % 2 == 1).length % 2 = (l.map f).sum % 2
  | [] => rfl
  | a :: t => by
    have := length_filter_odd_mod f t
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rename_i hx
      simp only [beq_iff_eq] at hx
      rw [List.length_cons]
      omega
    · rename_i hx
      simp only [beq_iff_eq] at hx
      omega

theorem sum_map_sub_add {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, g a ≤ f a) :
    (l.map fun a ↦ f a - g a).sum + (l.map g).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    omega

theorem linked_map {K K' : MGraph} {S : K.Edge → Prop} {T : K'.Edge → Prop}
    (hst : ∀ e, S e → K'.AdjBy T (K.ends e).1 (K.ends e).2) {u v : ℕ} (h : K.Linked S u v) :
    K'.Linked T u v := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, he, hends⟩ := hxy
    obtain ⟨e', hT, hj⟩ := hst e he
    rw [hends] at hj
    exact hj.linked hT
  | refl x => exact Relation.EqvGen.refl x
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem countP_range_le (nb : ℕ) :
    ∀ n : ℕ, (List.range n).countP (fun i ↦ decide (nb ≤ i)) = n - nb
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.countP_append, countP_range_le nb n]
    simp only [List.countP_singleton]
    split <;> rename_i hx <;> simp at hx <;> omega

/-- Along a walk of `K`, the steps between non-adjacent vertices of `G` use edges in `P`, if the
edges outside `P` join adjacent vertices of `G`. -/
theorem count_nonadj_le {K : MGraph} {P : K.Edge → Prop} [DecidablePred P]
    (hP : ∀ e, ¬ P e → G.Adj (K.ends e).1 (K.ends e).2) :
    ∀ {vs : List ℕ} {es : List K.Edge}, K.IsWalk vs es →
      ((vs.zip vs.tail).map fun s ↦ !adjB G s.1 s.2).count true ≤
        es.countP fun e ↦ decide (P e)
  | _, _, .single _ => by simp
  | _, _, .cons (u := u) (v := v) (e := e) he hw => by
    have ih := count_nonadj_le hP hw
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.count_cons,
      List.countP_cons] at ih ⊢
    by_cases hPe : P e
    · simp only [hPe, decide_true, ite_true]
      split <;> omega
    · have hadj : G.Adj u v := by
        have := hP e hPe
        rcases he with h | h <;> rw [h] at this
        · exact this
        · exact this.symm
      have : adjB G u v = true := adjB_iff.2 hadj
      simp [this, hPe, ih]

/-- An Euler walk using every edge of `K` once: the steps between non-adjacent vertices of `G`
are at most the edges of index at least `nb`, if the edges of index less than `nb` join adjacent
vertices of `G`. -/
theorem count_artOf_eulerWalk_le {K : MGraph} (hK : K.WF) (h2 : 2 ≤ K.card)
    (hT : K.IsTour (K.mult (List.replicate K.edges.length 1))) (nb : ℕ)
    (hP : ∀ e : K.Edge, e.val < nb → G.Adj (K.ends e).1 (K.ends e).2) :
    (artOf G (K.eulerWalk (List.replicate K.edges.length 1))).count true ≤
      K.edges.length - nb := by
  obtain ⟨es, hw, hcount⟩ := isWalk_eulerWalk hK h2 hT
  set w := K.eulerWalk (List.replicate K.edges.length 1)
  rcases eq_or_ne w [] with hw0 | hw0
  · rw [hw0]
    simp [artOf]
  have hle := count_nonadj_le (P := fun e : K.Edge ↦ nb ≤ e.val)
    (fun e he ↦ hP e (by omega)) hw
  rw [artOf, zip_rotate_eq hw0]
  refine hle.trans (le_of_eq ?_)
  have hperm : es.Perm (List.finRange K.edges.length) := by
    rw [List.perm_iff_count]
    intro e
    rw [hcount e, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange e)]
    simp [MGraph.mult, List.getD_eq_getElem?_getD, e.isLt]
  rw [hperm.countP_eq, ← countP_range_le nb, ← List.map_coe_finRange_eq_range, List.countP_map]
  rfl

theorem isTour_ones {K : MGraph} (hc : K.IsConnected)
    (hdeg : ∀ v ∈ K.verts, ldeg K.edges v % 2 = 0) :
    K.IsTour (K.mult (List.replicate K.edges.length 1)) := by
  refine ⟨fun v hv ↦ ?_, fun u hu v hv ↦ ?_⟩
  · rw [degOf_ones, Nat.even_iff]
    exact hdeg v hv
  · refine (hc u hu v hv).mono fun e _ ↦ ?_
    simp [MGraph.mult, List.getD_eq_getElem?_getD, e.isLt]

theorem adj_of_joins {K : MGraph} {e : K.Edge} {x y : ℕ} (hj : K.Joins e x y)
    (hR : G.Adj (K.ends e).1 (K.ends e).2) : G.Adj x y := by
  rcases hj with hj | hj <;> rw [hj] at hR
  · exact hR
  · exact hR.symm

/-- Values at most two, and below two where `p` holds. -/
theorem sum_add_countP_le (f : ℕ → ℕ) (p : ℕ → Bool) :
    ∀ l : List ℕ, (∀ v ∈ l, f v ≤ 2) → (∀ v ∈ l, p v = true → f v < 2) →
      (l.map f).sum + l.countP p ≤ 2 * l.length
  | [], _, _ => by simp
  | a :: t, h1, h2 => by
    have ih := sum_add_countP_le f p t (fun v hv ↦ h1 v (List.mem_cons_of_mem _ hv))
      (fun v hv ↦ h2 v (List.mem_cons_of_mem _ hv))
    have ha := h1 a List.mem_cons_self
    have hb := h2 a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
    split
    · rename_i hx
      have := hb hx
      omega
    · omega

theorem length_filter_map_le_sum {α β : Type*} (g : α → β) (p : β → Bool) (f : α → ℕ) :
    ∀ l : List α, (∀ a ∈ l, p (g a) = true → 1 ≤ f a) →
      ((l.map g).filter p).length ≤ (l.map f).sum
  | [], _ => by simp
  | a :: t, hl => by
    have ih := length_filter_map_le_sum g p f t fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    have ha := hl a List.mem_cons_self
    rw [List.map_cons, List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rename_i hx
      rw [List.length_cons]
      have := ha hx
      omega
    · omega

/-! ### The hypotheses -/

/-- The hypotheses of the walk case: `G` well formed and connected, and `xs` the pairs, each
once, of a triangle-free 2-matching on the vertices of `G`. -/
structure WHyp (G : MGraph) (xs : List (ℕ × ℕ)) : Prop where
  wf : G.WF
  conn : G.IsConnected
  nodup : (xs.map toSym).Nodup
  tf : TF2M G.verts (toEdges xs)

namespace WHyp

variable (h : WHyp G xs)
include h

theorem pair_mem {p : ℕ × ℕ} (hp : p ∈ xs) : p.1 ∈ G.verts ∧ p.2 ∈ G.verts ∧ p.1 ≠ p.2 := by
  have he : toSym p ∈ toEdges xs := mem_toEdges.2 ⟨p, hp, rfl⟩
  obtain ⟨hd, hv⟩ := h.tf.1 _ he
  refine ⟨hv _ (Sym2.mem_mk_left _ _), hv _ (Sym2.mem_mk_right _ _), fun h' ↦ hd ?_⟩
  simp [toSym, h']

theorem ldeg_le (v : ℕ) : ldeg xs v ≤ 2 := by
  have := h.tf.2.1 v
  rw [degE_toEdges h.nodup, ← List.countP_eq_length_filter] at this
  exact this

theorem not_tri {a b c : ℕ} (hab : s(a, b) ∈ xs.map toSym) (hbc : s(b, c) ∈ xs.map toSym)
    (hac : s(a, c) ∈ xs.map toSym) : False :=
  h.tf.2.2 a b c (List.mem_toFinset.2 hab) (List.mem_toFinset.2 hbc) (List.mem_toFinset.2 hac)

theorem spath_pair {p : ℕ × ℕ} (hp : p ∈ xs) :
    G.PathFrom [p.1] [p.2] (spath G p.1 p.2) ∧
      (spath G p.1 p.2).length = G.dist p.1 p.2 + 1 :=
  spath_spec h.wf h.conn (h.pair_mem hp).1 (h.pair_mem hp).2.1

/-- The steps of the expanded paths join distinct adjacent vertices. -/
theorem step_mem {q : ℕ × ℕ} (hq : q ∈ expSteps G xs) :
    G.Adj q.1 q.2 ∧ q.1 ≠ q.2 ∧ q.1 ∈ G.verts ∧ q.2 ∈ G.verts := by
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨⟨hne, hnd, hch⟩, -, -⟩ := (h.spath_pair hp).1
  have hadj : G.Adj q.1 q.2 := rel_of_mem_zip_tail hch hq
  have hne' : q.1 ≠ q.2 := rel_of_mem_zip_tail (isChain_ne_of_nodup hnd) hq
  obtain ⟨e, he⟩ := hadj
  have h1 : G.Incident e q.1 := by rcases he with he | he <;> simp [Incident, he]
  have h2 : G.Incident e q.2 := by rcases he with he | he <;> simp [Incident, he]
  exact ⟨⟨e, he⟩, hne', h.wf.mem_of_incident h1, h.wf.mem_of_incident h2⟩

/-- The walk-case multigraph is well formed. -/
theorem wf_expGraph : (expGraph G xs).WF :=
  ⟨h.wf.1, fun _ hq ↦ let hs := h.step_mem hq; ⟨hs.2.2.1, hs.2.2.2, hs.2.1⟩⟩

/-- `L₀`: the expanded steps are as many as the distances of the pairs add up to. -/
theorem length_expSteps : (expSteps G xs).length = (xs.map fun p ↦ G.dist p.1 p.2).sum := by
  unfold expSteps
  rw [List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
  rw [List.length_zip, List.length_tail, (h.spath_pair hp).2]
  omega

/-- Adjacency in the walk-case multigraph is adjacency in `G`. -/
theorem adj_of_adj_expGraph {x y : ℕ} (hxy : (expGraph G xs).Adj x y) : G.Adj x y := by
  rcases adj_iff_mem.1 hxy with hq | hq
  · exact (h.step_mem hq).1
  · exact (h.step_mem hq).1.symm

/-- The ends of a pair are linked in the walk-case multigraph. -/
theorem linked_pair {p : ℕ × ℕ} (hp : p ∈ xs) :
    (expGraph G xs).Linked (fun _ ↦ True) p.1 p.2 := by
  have hpf := (h.spath_pair hp).1
  have hch := hpf.1.2.2
  have hchain : (spath G p.1 p.2).IsChain ((expGraph G xs).AdjBy fun _ ↦ True) := by
    rw [List.isChain_iff_getElem] at hch ⊢
    intro i hi
    refine adjBy_true.2 (adj_iff_mem.2 (Or.inl ?_))
    exact List.mem_flatMap.2 ⟨p, hp, mem_zip_tail_of_lt hi⟩
  exact linked_of_chain hchain hpf.head?_eq hpf.getLast?_eq

/-- **Odd vertices**: the degree of `v` in the expanded steps plus its number of pairs is
even. -/
theorem ldeg_expSteps_add (v : ℕ) : ∀ ys : List (ℕ × ℕ), (∀ p ∈ ys, p ∈ xs) →
    ldeg (expSteps G ys) v + ldeg ys v =
      2 * (ys.map fun p ↦ (spath G p.1 p.2).count v).sum
  | [], _ => by simp [expSteps]
  | p :: ys, hys => by
    have ih := ldeg_expSteps_add v ys fun q hq ↦ hys q (List.mem_cons_of_mem _ hq)
    have hp := hys p List.mem_cons_self
    have hpf := (h.spath_pair hp).1
    have hid := ldeg_zip_tail (isChain_ne_of_nodup hpf.1.2.1) v
    rw [hpf.head?_eq, hpf.getLast?_eq] at hid
    simp only [Option.some.injEq] at hid
    have hne := (h.pair_mem hp).2.2
    have key : (if p.1 = v ∨ p.2 = v then 1 else 0) =
        (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0) := by
      by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v
      · exact absurd (h1.trans h2.symm) hne
      all_goals simp [h1, h2]
    rw [expSteps, List.flatMap_cons, ← expSteps, ldeg_append, ldeg_cons, key, List.map_cons,
      List.sum_cons]
    omega

/-- The odd vertices of the walk-case multigraph are those with an odd number of pairs. -/
theorem ldeg_expGraph_mod (v : ℕ) : ldeg (expGraph G xs).edges v % 2 = ldeg xs v % 2 := by
  have := h.ldeg_expSteps_add v xs fun _ hp ↦ hp
  change ldeg (expSteps G xs) v % 2 = _
  omega

/-- The other end of a pair at `v`. -/
theorem ne_of_mem_sym {v a : ℕ} (hva : s(v, a) ∈ xs.map toSym) : v ≠ a := by
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hva
  have hne := (h.pair_mem hp).2.2
  rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact hne
  · rw [← h1, ← h2]; exact hne.symm

/-- A vertex with two pairs has two distinct neighbors. -/
theorem exists_two_nbrs {v : ℕ} (hv : ldeg xs v = 2) :
    ∃ a b, a ≠ b ∧ s(v, a) ∈ xs.map toSym ∧ s(v, b) ∈ xs.map toSym := by
  rw [ldeg_eq_length_filter] at hv
  obtain ⟨z1, z2, hz⟩ := List.length_eq_two.1 hv
  have hnd' := h.nodup.filter fun z ↦ decide (v ∈ z)
  have hm : ∀ z ∈ [z1, z2], z ∈ xs.map toSym ∧ v ∈ z := by
    intro z hz'
    rw [← hz] at hz'
    have := List.mem_filter.1 hz'
    exact ⟨this.1, by simpa using this.2⟩
  have hne : z1 ≠ z2 := by
    have : ((xs.map toSym).filter fun z ↦ decide (v ∈ z)).Nodup := hnd'
    rw [show (xs.map toSym) = xs.map fun p ↦ s(p.1, p.2) from rfl, hz] at this
    simpa using this
  obtain ⟨hz1, hv1⟩ := hm z1 (by simp)
  obtain ⟨hz2, hv2⟩ := hm z2 (by simp)
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hv1
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hv2
  exact ⟨a, b, fun hab ↦ hne (by rw [hab]), hz1, hz2⟩

/-! ### Components -/

variable {C : List ℕ} (hC : C ∈ comps (expGraph G xs))
include hC

theorem mem_comp_iff_of_pair {p : ℕ × ℕ} (hp : p ∈ xs) : p.1 ∈ C ↔ p.2 ∈ C :=
  ⟨fun h1 ↦ mem_comps_of_linked h.wf_expGraph hC h1 (h.pair_mem hp).2.1 (h.linked_pair hp),
    fun h2 ↦ mem_comps_of_linked h.wf_expGraph hC h2 (h.pair_mem hp).1 (h.linked_pair hp).symm⟩

theorem nbr_mem {v a : ℕ} (hv : v ∈ C) (hva : s(v, a) ∈ xs.map toSym) : a ∈ C := by
  obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hva
  have := h.mem_comp_iff_of_pair hC hp
  rcases Sym2.eq_iff.1 hpe with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h2]; rw [← h1] at hv; exact this.1 hv
  · rw [← h1]; rw [← h2] at hv; exact this.2 hv

/-- The pairs at a vertex of `C` are inside `C`. -/
theorem ldeg_filter_comp {v : ℕ} (hv : v ∈ C) :
    ldeg (xs.filter fun p ↦ decide (p.1 ∈ C)) v = ldeg xs v := by
  unfold ldeg
  rw [List.countP_filter]
  refine List.countP_congr fun p hp ↦ ?_
  have := h.mem_comp_iff_of_pair hC hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · exact And.left
  · intro h'
    refine ⟨h', ?_⟩
    rcases h' with rfl | rfl
    · exact hv
    · exact this.2 hv

/-- The handshake for the pairs inside a component. -/
theorem sum_ldeg_comp :
    (C.map (ldeg xs)).sum = 2 * (xs.filter fun p ↦ decide (p.1 ∈ C)).length := by
  rw [← sum_ldeg (nodup_of_mem_comps h.wf_expGraph hC) fun p hp ↦ ?_]
  · exact congrArg List.sum (List.map_congr_left fun v hv ↦ (h.ldeg_filter_comp hC hv).symm)
  · obtain ⟨hp, h1⟩ := List.mem_filter.1 hp
    simp only [decide_eq_true_eq] at h1
    exact ⟨h1, (h.mem_comp_iff_of_pair hC hp).1 h1, (h.pair_mem hp).2.2⟩

/-- A component whose vertices all have two pairs has at least four vertices (no triangle). -/
theorem four_le_of_all_two (hall : ∀ v ∈ C, ldeg xs v = 2) : 4 ≤ C.length := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (ne_nil_of_mem_comps hC)
  obtain ⟨a, b, hab, hva, hvb⟩ := h.exists_two_nbrs (hall v hv)
  have haC := h.nbr_mem hC hv hva
  have hbC := h.nbr_mem hC hv hvb
  obtain ⟨c1, c2, hc12, hac1, hac2⟩ := h.exists_two_nbrs (hall a haC)
  obtain ⟨c, hcv, hac⟩ : ∃ c, c ≠ v ∧ s(a, c) ∈ xs.map toSym := by
    by_cases h1 : c1 = v
    · exact ⟨c2, fun h2 ↦ hc12 (h1.trans h2.symm), hac2⟩
    · exact ⟨c1, h1, hac1⟩
  have hcC := h.nbr_mem hC haC hac
  have hva' := h.ne_of_mem_sym hva
  have hvb' := h.ne_of_mem_sym hvb
  have hac' := h.ne_of_mem_sym hac
  have hcb : c ≠ b := by
    rintro rfl
    exact h.not_tri hva hac hvb
  have hnd : [v, a, b, c].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hva', hvb', hcv.symm⟩, ⟨hab, hac'⟩, hcb.symm⟩
  have hsub : [v, a, b, c].Subperm C := hnd.subperm fun x hx ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  simpa using hsub.length_le

omit hC in
/-- The odd vertices of a component are its vertices with exactly one pair. -/
theorem mem_oddIn {v : ℕ} : v ∈ oddIn (expGraph G xs) C ↔ v ∈ C ∧ ldeg xs v = 1 := by
  unfold oddIn
  rw [List.mem_filter, beq_iff_eq, h.ldeg_expGraph_mod]
  have := h.ldeg_le v
  constructor
  · rintro ⟨hv, h1⟩; exact ⟨hv, by omega⟩
  · rintro ⟨hv, h1⟩; exact ⟨hv, by omega⟩


/-! ### Counting inside a component -/

theorem pairsIn_le : (xs.filter fun p ↦ decide (p.1 ∈ C)).length ≤ C.length := by
  have := sum_add_countP_le (ldeg xs) (fun _ ↦ false) C (fun v _ ↦ h.ldeg_le v)
    (fun _ _ h ↦ absurd h Bool.false_ne_true)
  rw [h.sum_ldeg_comp hC] at this
  omega

theorem length_oddIn_add : (oddIn (expGraph G xs) C).length +
    2 * (xs.filter fun p ↦ decide (p.1 ∈ C)).length ≤ 2 * C.length := by
  have := sum_add_countP_le (ldeg xs) (fun v ↦ ldeg (expGraph G xs).edges v % 2 == 1) C
    (fun v _ ↦ h.ldeg_le v) fun v _ hv ↦ by
      have h1 := h.ldeg_expGraph_mod v
      have h2 := h.ldeg_le v
      simp only [beq_iff_eq] at hv
      omega
  rw [h.sum_ldeg_comp hC, List.countP_eq_length_filter] at this
  unfold oddIn
  omega

theorem pairsIn_lt (hx : (C.any fun v ↦ decide (ldeg xs v < 2)) = true) :
    (xs.filter fun p ↦ decide (p.1 ∈ C)).length < C.length := by
  have hpos : 0 < C.countP fun v ↦ decide (ldeg xs v < 2) :=
    List.countP_pos_iff.2 (List.any_eq_true.1 hx)
  have := sum_add_countP_le (ldeg xs) (fun v ↦ decide (ldeg xs v < 2)) C
    (fun v _ ↦ h.ldeg_le v) fun v _ hv ↦ of_decide_eq_true hv
  rw [h.sum_ldeg_comp hC] at this
  omega

omit hC in
theorem all_two (hx : (C.any fun v ↦ decide (ldeg xs v < 2)) = false) {v : ℕ} (hv : v ∈ C) :
    ldeg xs v = 2 := by
  have h1 := List.any_eq_false.1 hx v hv
  have h2 := h.ldeg_le v
  simp only [decide_eq_true_eq, not_lt] at h1
  omega

omit hC in
theorem oddIn_eq_nil (hx : (C.any fun v ↦ decide (ldeg xs v < 2)) = false) :
    oddIn (expGraph G xs) C = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun v hv ↦ by
    have := h.mem_oddIn.1 hv
    rw [h.all_two hx this.1] at this
    exact absurd this.2 (by decide)

theorem length_oddIn_even : (oddIn (expGraph G xs) C).length % 2 = 0 := by
  rw [oddIn, length_filter_odd_mod, sum_ldeg_comps h.wf_expGraph hC]
  omega

theorem nodup_oddIn : (oddIn (expGraph G xs) C).Nodup :=
  (nodup_of_mem_comps h.wf_expGraph hC).filter _

theorem pairUp_mem {p : ℕ × ℕ} (hp : p ∈ pairUp (oddIn (expGraph G xs) C)) :
    p.1 ∈ C ∧ p.2 ∈ C ∧ p.1 ≠ p.2 := by
  have := mem_pairUp hp
  exact ⟨(h.mem_oddIn.1 this.1).1, (h.mem_oddIn.1 this.2).1,
    ne_of_mem_pairUp (h.nodup_oddIn hC) hp⟩

/-! ### The closed multigraph of a component and its Euler walk -/

omit h in
theorem mem_closedGraph_verts {v : ℕ} : v ∈ (closedGraph (expGraph G xs) C).verts ↔ v ∈ C :=
  mem_induce_comps_verts hC

theorem wf_closedGraph : (closedGraph (expGraph G xs) C).WF :=
  (h.wf_expGraph.induce C).addEdges fun _ hp ↦ by
    have := h.pairUp_mem hC hp
    exact ⟨(mem_induce_comps_verts hC).2 this.1, (mem_induce_comps_verts hC).2 this.2.1,
      this.2.2⟩

theorem conn_closedGraph : (closedGraph (expGraph G xs) C).IsConnected :=
  (isConnected_induce_comps h.wf_expGraph hC).addEdges

theorem card_closedGraph : (closedGraph (expGraph G xs) C).card = C.length :=
  card_induce_comps h.wf_expGraph hC

theorem ldeg_closedGraph_even {v : ℕ} (hv : v ∈ (closedGraph (expGraph G xs) C).verts) :
    ldeg (closedGraph (expGraph G xs) C).edges v % 2 = 0 := by
  have hvC := (mem_closedGraph_verts hC).1 hv
  rw [closedGraph, addEdges_edges, ldeg_append, ldeg_induce_comps h.wf_expGraph hC hvC,
    ldeg_pairUp (h.nodup_oddIn hC) (h.length_oddIn_even hC)]
  split_ifs with hO
  · simp only [oddIn, List.mem_filter, hvC, true_and, beq_iff_eq] at hO
    omega
  · simp only [oddIn, List.mem_filter, hvC, true_and, beq_iff_eq] at hO
    omega

theorem step_adj_of_mem_induce {q : ℕ × ℕ} (hq : q ∈ ((expGraph G xs).induce C).edges) :
    G.Adj q.1 q.2 :=
  (h.step_mem (mem_induce_comps_edges h.wf_expGraph hC hq).2.2.2).1

/-- The Euler walk of a component: its length, its vertices, its artificial steps, and its
steps when the component has no odd vertex. -/
theorem compWalk_spec (h2 : 2 ≤ C.length) :
    (compWalk (expGraph G xs) C).length = ((expGraph G xs).induce C).edges.length +
        (pairUp (oddIn (expGraph G xs) C)).length ∧
      (∀ v, v ∈ compWalk (expGraph G xs) C ↔ v ∈ C) ∧
      (artOf G (compWalk (expGraph G xs) C)).count true ≤
        (pairUp (oddIn (expGraph G xs) C)).length ∧
      (oddIn (expGraph G xs) C = [] →
        (compWalk (expGraph G xs) C ++ (compWalk (expGraph G xs) C).take 1).IsChain G.Adj) := by
  have hKw := h.wf_closedGraph hC
  have hKc := h.conn_closedGraph hC
  have hK2 : 2 ≤ (closedGraph (expGraph G xs) C).card := by rw [h.card_closedGraph hC]; exact h2
  have hdeg := fun v hv ↦ h.ldeg_closedGraph_even hC (v := v) hv
  obtain ⟨hlen, hmem, hch⟩ := eulerWalk_ones hKw hKc hK2 hdeg
  have hedges : (closedGraph (expGraph G xs) C).edges =
      ((expGraph G xs).induce C).edges ++ pairUp (oddIn (expGraph G xs) C) := rfl
  have hl : (closedGraph (expGraph G xs) C).edges.length =
      ((expGraph G xs).induce C).edges.length + (pairUp (oddIn (expGraph G xs) C)).length := by
    rw [hedges, List.length_append]
  refine ⟨hlen.trans hl, fun v ↦ (hmem v).trans (mem_closedGraph_verts hC), ?_, fun hO ↦ ?_⟩
  · have := count_artOf_eulerWalk_le (G := G) hKw hK2 (isTour_ones hKc hdeg)
      ((expGraph G xs).induce C).edges.length fun e he ↦ by
        have hget : (closedGraph (expGraph G xs) C).ends e =
            (((expGraph G xs).induce C).edges ++ pairUp (oddIn (expGraph G xs) C))[e.val]'
              (by rw [← hedges]; exact e.isLt) := rfl
        rw [hget, List.getElem_append_left he]
        exact h.step_adj_of_mem_induce hC (List.getElem_mem _)
    exact this.trans (by omega)
  · refine hch.imp fun x y hxy ↦ ?_
    obtain ⟨e, hj⟩ := hxy
    refine adj_of_joins hj (h.step_adj_of_mem_induce hC ?_)
    have hm : (closedGraph (expGraph G xs) C).ends e ∈
        ((expGraph G xs).induce C).edges ++ pairUp (oddIn (expGraph G xs) C) := List.get_mem _ _
    rw [hO] at hm
    simpa [pairUp] using hm

/-- `C` induces a connected subgraph of `G`. -/
theorem connSet_comp : G.ConnSet C := by
  refine ⟨ne_nil_of_mem_comps hC, ?_⟩
  rw [isConnected_induce_iff]
  intro u _ hu v _ hv
  have hl := linked_transfer (T := (expGraph G xs).IsInside C) (P := fun x ↦ x ∈ C)
    (fun e _ ↦ mem_comps_iff_of_mem_edges h.wf_expGraph hC (List.get_mem _ _))
    (fun e _ h1 ↦ ⟨h1, (mem_comps_iff_of_mem_edges h.wf_expGraph hC (List.get_mem _ _)).1 h1⟩)
    (linked_of_mem_comps h.wf_expGraph hC hu hv) hu
  refine linked_map (fun e he ↦ ?_) hl
  obtain ⟨e', hj⟩ := (h.step_mem (List.get_mem (expGraph G xs).edges e)).1
  refine ⟨e', ?_, hj⟩
  obtain ⟨he1, he2⟩ := he
  change (G.ends e').1 ∈ C ∧ (G.ends e').2 ∈ C
  rcases hj with hj | hj <;> rw [hj]
  · exact ⟨he1, he2⟩
  · exact ⟨he2, he1⟩

/-- The doubled spanning tree walk of `G[C]`. -/
theorem treeWalk_spec (h2 : 2 ≤ C.length) :
    (treeWalk G C).length = 2 * (C.length - 1) ∧ (∀ v, v ∈ treeWalk G C ↔ v ∈ C) ∧
      (treeWalk G C ++ (treeWalk G C).take 1).IsChain G.Adj := by
  have hT := h.wf.induce C
  have hTc := (h.connSet_comp hC).2
  have hcard : (G.induce C).card = C.length :=
    card_induce h.wf.nodup (fun _ hx ↦ mem_verts_of_mem_comps hC hx)
      (nodup_of_mem_comps h.wf_expGraph hC)
  have h2' : 2 ≤ (G.induce C).card := hcard ▸ h2
  have hw := isTourWalk_eulerWalk hT h2' (isTour_doubledTree hT hTc)
  refine ⟨?_, fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ hw.2.1 v ?_⟩, hw.2.2.imp fun x y hxy ↦ ?_⟩
  · rw [treeWalk, length_eulerWalk hT h2' (isTour_doubledTree hT hTc),
      size_doubledTree hT hTc, hcard]
  · have := mem_verts_of_closed_chain hT hw.2.2 hv
    rw [mem_induce_verts] at this
    exact this.2
  · rw [mem_induce_verts]
    exact ⟨mem_verts_of_mem_comps hC hv, hv⟩
  · rw [adj_iff_mem] at hxy ⊢
    rw [induce_edges_eq] at hxy
    simp only [List.mem_filter] at hxy
    exact hxy.imp And.left And.left


/-! ### The unit of a component -/

theorem mem_unitPos {v : ℕ} : v ∈ unitPos G xs C ↔ v ∈ C := by
  unfold unitPos
  split_ifs with h3
  · exact mem_pad4 (ne_nil_of_mem_comps hC) 0
  · exact (h.compWalk_spec hC (by omega)).2.1 v
  · exact (h.treeWalk_spec hC (by omega)).2.1 v

theorem V_walkUnit_perm : (walkUnit G xs C).V.Perm C :=
  (List.perm_ext_iff_of_nodup (UnitW.nodup_V _) (nodup_of_mem_comps h.wf_expGraph hC)).2
    fun _ ↦ UnitW.mem_V.trans (h.mem_unitPos hC)

theorem nv_walkUnit : (walkUnit G xs C).nv = C.length := (h.V_walkUnit_perm hC).length_eq

omit h hC in
theorem length_unitPos_of_le_three (h3 : C.length ≤ 3) : (unitPos G xs C).length = 4 := by
  simp only [unitPos, h3, ↓reduceIte, length_pad4]
  omega

theorem four_le_k : 4 ≤ (walkUnit G xs C).k := by
  change 4 ≤ (unitPos G xs C).length
  by_cases h3 : C.length ≤ 3
  · rw [length_unitPos_of_le_three h3]
  · have := ((nodup_of_mem_comps h.wf_expGraph hC).subperm fun _ hv ↦
      (h.mem_unitPos hC).2 hv).length_le
    omega

omit h hC in
theorem exc_walkUnit : (walkUnit G xs C).exc = C.any fun v ↦ decide (ldeg xs v < 2) := rfl

theorem exc_of_le_three (h3 : C.length ≤ 3) : (walkUnit G xs C).exc = true := by
  rw [exc_walkUnit]
  by_contra hx
  rw [Bool.not_eq_true] at hx
  have := h.four_le_of_all_two hC fun v hv ↦ h.all_two hx hv
  omega

/-- A nonexceptional unit is a closed walk along edges of `G`. -/
theorem art_walkUnit_false (he : (walkUnit G xs C).exc = false) :
    ∀ b ∈ (walkUnit G xs C).art, b = false := by
  rw [exc_walkUnit] at he
  have h4 := h.four_le_of_all_two hC fun v hv ↦ h.all_two he hv
  have hO := h.oddIn_eq_nil he
  have hch : (unitPos G xs C ++ (unitPos G xs C).take 1).IsChain G.Adj := by
    unfold unitPos
    split_ifs with h3
    · omega
    · exact (h.compWalk_spec hC (by omega)).2.2.2 hO
    · exact (h.treeWalk_spec hC (by omega)).2.2
  exact artOf_eq_false_of_isChain hch

theorem count_art_walkUnit_le : (walkUnit G xs C).art.count true ≤
    4 * (C.length - (xs.filter fun p ↦ decide (p.1 ∈ C)).length) := by
  cases he : (walkUnit G xs C).exc with
  | false =>
    rw [List.count_eq_zero.2 fun hm ↦ absurd (h.art_walkUnit_false hC he true hm) (by decide)]
    exact Nat.zero_le _
  | true =>
    have hlt := h.pairsIn_lt hC he
    have hO := h.length_oddIn_add hC
    have hP := length_pairUp_le (oddIn (expGraph G xs) C)
    change (artOf G (unitPos G xs C)).count true ≤ _
    unfold unitPos
    split_ifs with h3 hk
    · have := List.count_le_length (a := true) (l := artOf G (pad4 C 0))
      rw [length_artOf, length_pad4] at this
      omega
    · have := (h.compWalk_spec hC (by omega)).2.2.1
      omega
    · rw [List.count_eq_zero.2 fun hm ↦ absurd (artOf_eq_false_of_isChain
        (h.treeWalk_spec hC (by omega)).2.2 true hm) (by decide)]
      exact Nat.zero_le _

theorem k_walkUnit_le : (walkUnit G xs C).k ≤ ((expGraph G xs).induce C).edges.length +
    4 * (C.length - (xs.filter fun p ↦ decide (p.1 ∈ C)).length) := by
  have hO := h.length_oddIn_add hC
  have hP := length_pairUp_le (oddIn (expGraph G xs) C)
  change (unitPos G xs C).length ≤ _
  by_cases h3 : C.length ≤ 3
  · rw [length_unitPos_of_le_three h3]
    have := h.pairsIn_lt hC (h.exc_of_le_three hC h3)
    omega
  · obtain ⟨hc1, -, -, -⟩ := h.compWalk_spec hC (by omega)
    unfold unitPos
    split_ifs with hk
    · omega
    · have := (h.treeWalk_spec hC (by omega)).1
      omega

theorem k_le_two_mul (h4 : 4 ≤ C.length) : (walkUnit G xs C).k ≤ 2 * C.length := by
  change (unitPos G xs C).length ≤ _
  unfold unitPos
  split_ifs with h3 hk
  · omega
  · exact hk
  · have := (h.treeWalk_spec hC (by omega)).1
    omega

end WHyp


/-! ### The walk-case cover -/

/-- **Walk units** (Lemma 4.12): for the pairs `xs` (each unordered pair once) of a triangle-free
2-matching on the vertices of a well-formed connected graph `G`, `walkCover (G, xs)` is a
walk-case cover with `h = n − |xs|`, `L ≤ L₀ + 4h` where `L₀ = Σ dist` over the pairs,
`Σ nv = n` and `Σ d = L − n`. -/
theorem walkCover_spec (hG : G.WF) (hc : G.IsConnected) (hnd : (xs.map toSym).Nodup)
    (hX : TF2M G.verts (toEdges xs)) :
    WalkCaseOK G (walkCover (G, xs)) ∧ (walkCover (G, xs)).h = G.card - xs.length ∧
      (walkCover (G, xs)).L ≤ (xs.map fun p ↦ G.dist p.1 p.2).sum + 4 * (walkCover (G, xs)).h ∧
      ((walkCover (G, xs)).units.map UnitW.nv).sum = G.card ∧
      ((walkCover (G, xs)).units.map UnitW.d).sum = (walkCover (G, xs)).L - G.card := by
  have h : WHyp G xs := ⟨hG, hc, hnd, hX⟩
  have hΓ := h.wf_expGraph
  have hH : (walkCover (G, xs)).h = G.card - xs.length := rfl
  have hU : (walkCover (G, xs)).units = (comps (expGraph G xs)).map (walkUnit G xs) := rfl
  have hsumC : ((comps (expGraph G xs)).map List.length).sum = G.card := by
    rw [← List.length_flatten, (perm_flatten_comps hΓ).length_eq]
    rfl
  have hsumX : ((comps (expGraph G xs)).map fun C ↦
      (xs.filter fun p ↦ decide (p.1 ∈ C)).length).sum = xs.length := by
    simp only [← List.countP_eq_length_filter]
    exact sum_countP_comps hΓ Prod.fst xs fun p hp ↦ (h.pair_mem hp).1
  have hsumD := sum_map_sub_add (comps (expGraph G xs)) List.length
    (fun C ↦ (xs.filter fun p ↦ decide (p.1 ∈ C)).length) fun C hC ↦ h.pairsIn_le hC
  have hsumE : ((comps (expGraph G xs)).map fun C ↦ ((expGraph G xs).induce C).edges.length).sum =
      (xs.map fun p ↦ G.dist p.1 p.2).sum := by
    rw [← h.length_expSteps]
    have : ∀ C ∈ comps (expGraph G xs), ((expGraph G xs).induce C).edges.length =
        (expGraph G xs).edges.countP fun p ↦ decide (p.1 ∈ C) := fun C hC ↦ by
      rw [induce_comps_edges hΓ hC, List.countP_eq_length_filter]
    rw [List.map_congr_left this]
    exact sum_countP_comps hΓ Prod.fst _ fun p hp ↦ (hΓ.2 p hp).1
  have hOK : CoverOK G (walkCover (G, xs)) := by
    refine ⟨fun U hU' ↦ ?_, fun U hU' ↦ ?_, ?_, fun U hU' ↦ ?_, fun U hU' ↦ ?_, fun U hU' ↦ ?_,
      fun U hU' ↦ ?_, ?_, ?_⟩
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
      exact ⟨length_art_mkUnit _ _ _, h.four_le_k hC⟩
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
      exact mkUnit_adj _ _ _
    · rw [hU, List.flatMap_map]
      refine (List.Perm.flatMap_left _ fun C hC ↦ h.V_walkUnit_perm hC).trans ?_
      rw [List.flatMap_id']
      exact perm_flatten_comps hΓ
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
      exact (connSet_congr fun _ ↦ UnitW.mem_V.trans (h.mem_unitPos hC)).2 (h.connSet_comp hC)
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
      exact h.art_walkUnit_false hC
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
      intro hnv
      rw [h.nv_walkUnit hC] at hnv
      exact ⟨h.exc_of_le_three hC hnv, WHyp.length_unitPos_of_le_three hnv⟩
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
      intro hnv
      rw [h.nv_walkUnit hC] at hnv ⊢
      exact h.k_le_two_mul hC hnv
    · rw [hU, hH]
      refine (length_filter_map_le_sum (walkUnit G xs) (·.exc)
        (fun C ↦ C.length - (xs.filter fun p ↦ decide (p.1 ∈ C)).length) _
        fun C hC he ↦ ?_).trans (by omega)
      have := h.pairsIn_lt hC he
      omega
    · rw [hU, hH, List.map_map]
      refine (List.sum_le_sum fun C hC ↦ h.count_art_walkUnit_le hC).trans ?_
      rw [List.sum_map_mul_left]
      omega
  refine ⟨⟨hOK, fun U hU' he ↦ ?_⟩, hH, ?_, hOK.sum_nv, hOK.sum_d⟩
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (hU ▸ hU')
    rw [h.nv_walkUnit hC]
    exact h.four_le_of_all_two hC fun v hv ↦ h.all_two he hv
  · rw [Cover.L, hU, hH, List.map_map]
    refine (List.sum_le_sum fun C hC ↦ h.k_walkUnit_le hC).trans ?_
    rw [List.sum_map_add, List.sum_map_mul_left]
    omega


open WalkMatch in
/-- **The walk cover of a local optimum** (Proposition 4.13): let `xs` list the pairs (each
unordered pair once) of a triangle-free 2-matching that is locally optimal for the weights
`wClos G (Mζ ζ)` (the conclusion of Proposition 4.4, a hypothesis here), and `ys` its pairs of
nonzero weight. Then `walkCover (G, ys)` is a walk-case cover with `h ≤ ζ n` and
`M h + L ≤ tsp + ζ n / 2 + 4h` for `M = Mζ ζ`; in particular `L ≤ tsp + ζ n / 2 + 4h`. -/
theorem walkCover_zeta (hG : G.WF) (hc : G.IsConnected) (h4 : 4 ≤ G.card) {ζ : ℚ}
    (hζ : 0 < ζ) (hnd : (xs.map toSym).Nodup) (hX : TF2M G.verts (toEdges xs))
    (hopt : ∀ O, TF2M G.verts O → (Weighted.wsum (wClos G (Mζ ζ)) O : ℚ) ≤
      Weighted.wsum (wClos G (Mζ ζ)) (toEdges xs) + 8 * (Mζ ζ) * G.card / (sζ ζ))
    {ys : List (ℕ × ℕ)} (hys : ys = xs.filter fun p ↦ wClos G (Mζ ζ) p.1 p.2 ≠ 0) :
    WalkCaseOK G (walkCover (G, ys)) ∧ ((walkCover (G, ys)).h : ℚ) ≤ ζ * G.card ∧
      (Mζ ζ : ℚ) * (walkCover (G, ys)).h + (walkCover (G, ys)).L ≤
        G.tsp + ζ * G.card / 2 + 4 * (walkCover (G, ys)).h ∧
      ((walkCover (G, ys)).L : ℚ) ≤ G.tsp + ζ * G.card / 2 + 4 * (walkCover (G, ys)).h := by
  have h : WHyp G xs := ⟨hG, hc, hnd, hX⟩
  have hte : toEdges ys = dropZero G (Mζ ζ) (toEdges xs) := by
    rw [hys]
    exact toEdges_filter hG hc _ fun p hp ↦ ⟨(h.pair_mem hp).1, (h.pair_mem hp).2.1⟩
  obtain ⟨hX', -, hb, hh, -⟩ := walkMatch_zeta hG hc h4 hζ (toEdges xs) hX hopt
  rw [← hte] at hX' hb hh
  have hnd' : (ys.map toSym).Nodup := by
    rw [hys]
    exact hnd.sublist (List.filter_sublist.map _)
  obtain ⟨hok, hH, hL, -, -⟩ := walkCover_spec hG hc hnd' hX'
  rw [hClos_toEdges hnd', ← hH] at hb hh
  rw [L0_toEdges hnd'] at hb
  have hL' : ((walkCover (G, ys)).L : ℚ) ≤
      ((ys.map fun p ↦ G.dist p.1 p.2).sum : ℕ) + 4 * (walkCover (G, ys)).h := by
    exact_mod_cast hL
  have hM : (0 : ℚ) ≤ (Mζ ζ : ℚ) * (walkCover (G, ys)).h := by positivity
  refine ⟨hok, hh, by linarith, by linarith⟩

end CoverUnits

end GraphicTSP
