module

public import GraphicTSP.Found.Graph.Menger
public import GraphicTSP.Found.ListGraph.PolyTime
public import GraphicTSP.Found.PolyTime.Basic
public import CslibFrontier.Foundations.Data.List.ListsUpTo
public import CslibFrontier.Foundations.Data.List.EraseDupsBy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy

/-!
# `k` disjoint paths or a small separator (Theorem 2.18)

For a fixed `k`, the algorithm `disjointPaths k` takes a multigraph `G` and vertex lists `S`, `T`,
and returns `k` pairwise disjoint paths of `G` from `S` to `T`, or (`none`) when some set of fewer
than `k` vertices meets every such path (`isDisjointPathsAlg_disjointPaths`, the contract
`IsDisjointPathsAlg k` of `Found/Spec.lean`). It is a self-reduction on a separator test; there is
no flow computation, and correctness is Menger's theorem (`Found/Graph/Menger.lean`).

The graph is read as the simple graph of its edge list on the vertex list `W = G.verts ++ S` (the
one-vertex paths at vertices of `S ∩ T` outside `G` count, as in `MGraph.PathFrom`).

* **Separator test** (`goodB`, `goodB_eq_true`): every list `Y` of fewer than `k` entries of `W`
  (`seps`, through `List.listsUpTo`) is tried; `Y` separates when no vertex of `T` is reached from
  `S` in the graph without `Y` (`meetsB`, through `ListGraph.reach`). If some `Y` separates, the
  answer is `none`.
* **Greedy deletion** (`prune`, `prune_spec`): the edges are deleted one at a time (each pair of
  `G.edges` in turn, all its parallel copies at once) as long as no small separator appears. In
  the final graph every edge is critical: deleting it creates a small separator.
* **Read-off** (`readOff`, `readOff_spec`): from each vertex of `S` that reaches `T`, a path to
  `T` is grown greedily (`growPath`: extend by the first neighbor outside the path from which `T`
  is still reachable avoiding the path); the paths that meet an earlier kept one are dropped
  (`List.eraseDupsBy`), and the first `k` are returned. By Menger the final graph has `k` disjoint
  paths from `S` to `T`; criticality puts both ends of every edge on the same one of them, so each
  grown path stays inside one of them and at least `k` paths are kept.
* **Polynomial time** (`disjointPaths_polytime`, for each fixed `k`): at most `(|W| + 1)^(k - 1)`
  candidate separators, each tested by one reachability search; one separator test per edge in the
  greedy deletion; `|W|` steps per grown path. The main theorem is
  `isDisjointPathsAlg_disjointPaths`.
* **Menger for multigraphs** (`MGraph.exists_disjoint_pathFrom_iff`): `k` pairwise disjoint paths
  from `S` to `T` exist iff every list meeting all such paths has at least `k` entries.
-/

@[expose] public section

namespace GraphicTSP.Paths

open ListGraph

variable {k : ℕ} {Γ : EdgeList} {W : List ℕ} {F : EdgeList} {S T : List ℕ}

/-! ### Edge lists and vertex lists -/

/-- The edges of `F ++ [p]`: those of `F` and `p`. -/
theorem edgeSetOf_append_singleton (F : EdgeList) (p : ℕ × ℕ) :
    edgeSetOf (F ++ [p]) = edgeSetOf F ∪ {s(p.1, p.2)} := by
  ext e
  simp only [edgeSetOf, List.mem_append, List.mem_singleton, Set.mem_union]
  constructor
  · rintro ⟨q, hq | rfl, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr rfl
  · rintro (⟨q, hq, rfl⟩ | rfl)
    · exact ⟨q, Or.inl hq, rfl⟩
    · exact ⟨p, Or.inr rfl, rfl⟩

/-- `edgeSetOf` is monotone. -/
theorem edgeSetOf_mono {F F' : EdgeList} (h : ∀ q ∈ F, q ∈ F') : edgeSetOf F ⊆ edgeSetOf F' :=
  fun _ ⟨q, hq, he⟩ ↦ ⟨q, h q hq, he⟩

@[simp] theorem delVerts_nil (W : List ℕ) : delVerts W [] = W := by
  simp [delVerts]

/-! ### The separator test -/

/-- The candidate separators: the lists of fewer than `k` entries of `W`. -/
def seps : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | r + 1, W => W.listsUpTo r

theorem mem_seps {Y : List ℕ} : Y ∈ seps k W ↔ Y.length < k ∧ ∀ y ∈ Y, y ∈ W := by
  cases k with
  | zero => simp [seps]
  | succ r => simp [seps, List.mem_listsUpTo]

/-- Some vertex of `T` is reached from `S` in `gr Γ W F`. -/
def meetsB (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (S T : List ℕ) : Bool :=
  (reach Γ W F S).any fun t ↦ T.contains t

theorem meetsB_eq_true :
    meetsB Γ W F S T = true ↔ ∃ s ∈ S, s ∈ W ∧ ∃ t ∈ T, (gr Γ W F).Reachable s t := by
  unfold meetsB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨t, ht, htT⟩
    obtain ⟨-, s, hs, hsW, hr⟩ := mem_reach.1 ht
    exact ⟨s, hs, hsW, t, List.contains_iff_mem.1 htT, hr⟩
  · rintro ⟨s, hs, hsW, t, ht, hr⟩
    exact ⟨t, mem_reach.2 ⟨mem_of_reachable hsW hr, s, hs, hsW, hr⟩, List.contains_iff_mem.2 ht⟩

/-- **The separator test**: no list of fewer than `k` entries of `W` separates `S` from `T` in
`gr Γ W F`. -/
def goodB (k : ℕ) (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (S T : List ℕ) : Bool :=
  (seps k W).all fun Y ↦ meetsB Γ (delVerts W Y) F S T

/-- Deleting the entries of `Y` outside `W` changes nothing. -/
theorem delVerts_filter (W Y : List ℕ) : delVerts W (Y.filter (· ∈ W)) = delVerts W Y := by
  unfold delVerts
  refine List.filter_congr fun x hx ↦ ?_
  simp [hx]

theorem goodB_eq_true : goodB k Γ W F S T = true ↔ Good k Γ W F S T := by
  unfold goodB
  rw [List.all_eq_true]
  constructor
  · intro h Y hY
    have hmem : Y.filter (· ∈ W) ∈ seps k W := mem_seps.2
      ⟨lt_of_le_of_lt (List.length_filter_le _ _) hY,
        fun y hy ↦ (by simpa using hy : y ∈ Y ∧ y ∈ W).2⟩
    have := meetsB_eq_true.1 (h _ hmem)
    rwa [delVerts_filter] at this
  · intro h Y hY
    exact meetsB_eq_true.2 (h Y (mem_seps.1 hY).1)

/-! ### Greedy deletion -/

/-- One step of the greedy deletion: delete (block) the edge `p` if no small separator appears. -/
def pruneStep (k : ℕ) (Γ : EdgeList) (W S T : List ℕ) (F : EdgeList) (p : ℕ × ℕ) : EdgeList :=
  if goodB k Γ W (F ++ [p]) S T then F ++ [p] else F

/-- **Greedy deletion**: the list of deleted edges, after trying each edge of `Γ` in turn. -/
def prune (k : ℕ) (Γ : EdgeList) (W S T : List ℕ) : EdgeList :=
  Γ.foldl (pruneStep k Γ W S T) []

theorem foldl_pruneStep : ∀ (L : EdgeList) (F : EdgeList), Good k Γ W F S T →
    Good k Γ W (L.foldl (pruneStep k Γ W S T) F) S T ∧
      (∀ q ∈ F, q ∈ L.foldl (pruneStep k Γ W S T) F) ∧
      ∀ p ∈ L, p ∈ L.foldl (pruneStep k Γ W S T) F ∨
        ¬ Good k Γ W (L.foldl (pruneStep k Γ W S T) F ++ [p]) S T
  | [], F, h => ⟨h, fun _ hq ↦ hq, by simp⟩
  | a :: L, F, h => by
    simp only [List.foldl_cons]
    have hstep : Good k Γ W (pruneStep k Γ W S T F a) S T ∧
        (∀ q ∈ F, q ∈ pruneStep k Γ W S T F a) ∧
        (a ∈ pruneStep k Γ W S T F a ∨ ¬ Good k Γ W (F ++ [a]) S T) := by
      unfold pruneStep
      split_ifs with ha
      · exact ⟨goodB_eq_true.1 ha, fun q hq ↦ by simp [hq], Or.inl (by simp)⟩
      · exact ⟨h, fun _ hq ↦ hq, Or.inr fun h' ↦ ha (goodB_eq_true.2 h')⟩
    obtain ⟨h1, h2, h3⟩ := foldl_pruneStep L _ hstep.1
    refine ⟨h1, fun q hq ↦ h2 q (hstep.2.1 q hq), fun p hp ↦ ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · rcases hstep.2.2 with ha | ha
      · exact Or.inl (h2 _ ha)
      · refine Or.inr fun h' ↦ ha (h'.mono ?_)
        rw [edgeSetOf_append_singleton, edgeSetOf_append_singleton]
        exact Set.union_subset_union_left _ (edgeSetOf_mono fun q hq ↦ h2 q (hstep.2.1 q hq))
    · exact h3 p hp

/-- **Greedy deletion keeps the graph good and makes every edge critical.** -/
theorem prune_spec (h : Good k Γ W [] S T) :
    Good k Γ W (prune k Γ W S T) S T ∧
      ∀ p ∈ Γ, p ∈ prune k Γ W S T ∨ ¬ Good k Γ W (prune k Γ W S T ++ [p]) S T :=
  let h' := foldl_pruneStep Γ [] h
  ⟨h'.1, h'.2.2⟩

/-- In the graph left by the greedy deletion, deleting any edge creates a small separator. -/
theorem not_good_of_adj
    (hcrit : ∀ p ∈ Γ, p ∈ F ∨ ¬ Good k Γ W (F ++ [p]) S T) {x y : ℕ}
    (h : (gr Γ W F).Adj x y) : ¬ Good k Γ W (F ++ [(x, y)]) S T := by
  rw [hg_adj] at h
  obtain ⟨-, -, hadj, hF⟩ := h
  obtain ⟨-, hxy | hyx⟩ := toGraph_adj.1 hadj
  · rcases hcrit _ hxy with h | h
    · exact absurd ⟨_, h, rfl⟩ hF
    · exact h
  · rcases hcrit _ hyx with h | h
    · exact absurd ⟨_, h, Sym2.eq_swap⟩ hF
    · refine fun h' ↦ h (h'.mono fun e he ↦ ?_)
      rw [edgeSetOf_append_singleton] at he ⊢
      rcases he with he | he
      · exact Or.inl he
      · exact Or.inr ((Set.mem_singleton_iff.1 he).trans Sym2.eq_swap)

/-! ### Growing a path -/

/-- The neighbors `y` of the current vertex (the head of `p`) through which the path can be
extended: `y ∈ W`, the edge is not deleted, `y` is not on the path, and `T` is reached from `y`
avoiding the path. -/
def growCands (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (T p : List ℕ) : List ℕ :=
  W.filter fun y ↦ adjB Γ (p.headD 0) y && !blockedB F (p.headD 0) y && !p.contains y &&
    meetsB Γ (delVerts W p) F [y] T

/-- One step: stop at a vertex of `T`, otherwise extend by the first candidate. The path is kept
reversed (current vertex first). -/
def growStep (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (T p : List ℕ) : List ℕ :=
  if T.contains (p.headD 0) then p else (growCands Γ W F T p).take 1 ++ p

/-- A path from `s` to `T` in `gr Γ W F`, grown greedily (`W.length` steps). -/
def growPath (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (T : List ℕ) (s : ℕ) : List ℕ :=
  ((growStep Γ W F T)^[W.length] [s]).reverse

/-- The invariant of the search: `p` is a reversed path from `s` in `gr Γ W F`, and its head is in
`T` or reaches `T` avoiding the rest of the path. -/
def GrowInv (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (T : List ℕ) (s : ℕ) (p : List ℕ) :
    Prop :=
  ∃ x rest, p = x :: rest ∧ p.Nodup ∧ p.IsChain (gr Γ W F).Adj ∧ (∀ z ∈ p, z ∈ W) ∧
    p.getLast? = some s ∧ (x ∈ T ∨ ∃ t ∈ T, (gr Γ (delVerts W rest) F).Reachable x t)

theorem growStep_spec {s : ℕ} {p : List ℕ} (hp : GrowInv Γ W F T s p) :
    GrowInv Γ W F T s (growStep Γ W F T p) ∧
      ((p.headD 0 ∈ T ∧ growStep Γ W F T p = p) ∨
        (growStep Γ W F T p).length = p.length + 1) := by
  obtain ⟨x, rest, rfl, hnd, hchain, hW, hlast, hT⟩ := hp
  by_cases hx : x ∈ T
  · have : growStep Γ W F T (x :: rest) = x :: rest := by simp [growStep, hx]
    rw [this]
    exact ⟨⟨x, rest, rfl, hnd, hchain, hW, hlast, Or.inl hx⟩, Or.inl ⟨hx, rfl⟩⟩
  obtain ⟨t, ht, hr⟩ := hT.resolve_left hx
  have hxt : x ≠ t := fun h ↦ hx (h ▸ ht)
  obtain ⟨l, hlh, hll, hlnd, hlc⟩ := exists_isChain_of_reachable hr
  -- the second vertex `y` of a path from `x` to `t` is a candidate
  obtain ⟨m, rfl⟩ : ∃ m, l = x :: m := by
    cases l with
    | nil => simp at hlh
    | cons a m => exact ⟨m, by simpa using hlh⟩
  obtain ⟨y, l', rfl⟩ : ∃ y l', m = y :: l' := by
    cases m with
    | nil => exact absurd (by simpa using hll : x = t) hxt
    | cons y l' => exact ⟨y, l', rfl⟩
  have hxy := (List.isChain_cons_cons.1 hlc).1
  have hyl := (List.isChain_cons_cons.1 hlc).2
  have hxnot : x ∉ y :: l' := (List.nodup_cons.1 hlnd).1
  have hxW : x ∈ W := hW x (by simp)
  obtain ⟨-, hyW, hadj, hbl⟩ := hg_adj_edgeSetOf.1 hxy
  have hyW' := mem_delVerts.1 hyW
  have hyp : y ∉ x :: rest := by
    rintro (_ | ⟨_, hy⟩)
    · exact hxnot (by simp)
    · exact hyW'.2 hy
  have hmeets : meetsB Γ (delVerts W (x :: rest)) F [y] T = true := by
    refine meetsB_eq_true.2 ⟨y, by simp, mem_delVerts.2 ⟨hyW'.1, hyp⟩, t, ht, ?_⟩
    have hmem : ∀ z ∈ y :: l', z ∈ delVerts W (x :: rest) := by
      intro z hz
      have hz' : z ∈ delVerts W rest := by
        rcases mem_or_eq_singleton_of_isChain hlc
          (fun a b hab ↦ ⟨(hg_adj.1 hab).1, (hg_adj.1 hab).2.1⟩) z (List.mem_cons_of_mem _ hz)
          with h | h
        · exact h
        · simp at h
      refine mem_delVerts.2 ⟨(mem_delVerts.1 hz').1, ?_⟩
      rintro (_ | ⟨_, hz''⟩)
      · exact hxnot hz
      · exact (mem_delVerts.1 hz').2 hz''
    have hchain' : (y :: l').IsChain (gr Γ (delVerts W (x :: rest)) F).Adj :=
      isChain_of_mem_imp hyl fun a ha b hb hab ↦ by
        rw [hg_adj] at hab ⊢
        exact ⟨hmem a ha, hmem b hb, hab.2.2⟩
    have htl : t ∈ y :: l' := by
      have := List.mem_of_mem_getLast? hll
      rcases List.mem_cons.1 this with h | h
      · exact absurd h.symm hxt
      · exact h
    exact reachable_of_isChain hchain' y (by simp) t htl
  have hcand : y ∈ growCands Γ W F T (x :: rest) := by
    simp only [growCands, List.headD_cons, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hyW'.1, ⟨⟨hadj, hbl⟩, ?_⟩, hmeets⟩
    simpa using hyp
  -- the first candidate `y'` extends the path
  obtain ⟨y', cs, hcs⟩ : ∃ y' cs, growCands Γ W F T (x :: rest) = y' :: cs := by
    cases h : growCands Γ W F T (x :: rest) with
    | nil => rw [h] at hcand; simp at hcand
    | cons y' cs => exact ⟨y', cs, rfl⟩
  have hy' : y' ∈ growCands Γ W F T (x :: rest) := by simp [hcs]
  simp only [growCands, List.headD_cons, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true'] at hy'
  obtain ⟨hy'W, ⟨⟨hadj', hbl'⟩, hy'p⟩, hmeets'⟩ := hy'
  have hy'p' : y' ∉ x :: rest := by simpa using hy'p
  have hstep : growStep Γ W F T (x :: rest) = y' :: x :: rest := by
    simp [growStep, hx, hcs]
  rw [hstep]
  refine ⟨⟨y', x :: rest, rfl, List.nodup_cons.2 ⟨hy'p', hnd⟩, ?_, ?_, ?_, ?_⟩, Or.inr (by simp)⟩
  · exact List.isChain_cons_cons.2
      ⟨(hg_adj_edgeSetOf.2 ⟨hxW, hy'W, hadj', hbl'⟩).symm, hchain⟩
  · intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hy'W
    · exact hW z hz
  · rw [List.getLast?_cons_cons]
    exact hlast
  · obtain ⟨s', hs', -, t', ht', hr'⟩ := meetsB_eq_true.1 hmeets'
    obtain rfl : s' = y' := by simpa using hs'
    exact Or.inr ⟨t', ht', hr'⟩

theorem iterate_growStep_spec {s : ℕ} (hs : s ∈ W)
    (hr : ∃ t ∈ T, (gr Γ W F).Reachable s t) (n : ℕ) :
    GrowInv Γ W F T s ((growStep Γ W F T)^[n] [s]) ∧
      (((growStep Γ W F T)^[n] [s]).headD 0 ∈ T ∨
        ((growStep Γ W F T)^[n] [s]).length = n + 1) := by
  induction n with
  | zero =>
    refine ⟨⟨s, [], rfl, by simp, .singleton s, by simpa using hs, rfl, ?_⟩, Or.inr rfl⟩
    simpa using Or.inr hr
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hinv, hlen⟩ := growStep_spec ih.1
    refine ⟨hinv, ?_⟩
    rcases hlen with ⟨hT, heq⟩ | hlen
    · rw [heq]
      exact Or.inl hT
    · rcases ih.2 with hT | hlen'
      · exact Or.inl (by
          have hc : T.contains (((growStep Γ W F T)^[n] [s]).headD 0) = true :=
            List.contains_iff_mem.2 hT
          have : growStep Γ W F T ((growStep Γ W F T)^[n] [s]) =
              (growStep Γ W F T)^[n] [s] := by simp only [growStep, hc, ↓reduceIte]
          rw [this]
          exact hT)
      · exact Or.inr (by omega)

/-- **The grown path**: from a vertex `s` of `W` that reaches `T`, `growPath` is a path of
`gr Γ W F` from `s` to `T`. -/
theorem growPath_spec {s : ℕ} (hs : s ∈ W) (hr : ∃ t ∈ T, (gr Γ W F).Reachable s t) :
    IsLPath (gr Γ W F) W [s] T (growPath Γ W F T s) := by
  obtain ⟨hinv, hlen⟩ := iterate_growStep_spec hs hr W.length
  obtain ⟨x, rest, hp, hnd, hchain, hW, hlast, -⟩ := hinv
  have hxT : x ∈ T := by
    rcases hlen with h | h
    · simpa [hp] using h
    · have := (hnd.subperm fun z hz ↦ hW z hz).length_le
      omega
  unfold growPath
  rw [hp] at hnd hchain hW hlast ⊢
  refine ⟨by simp, List.nodup_reverse.2 hnd, ?_, fun z hz ↦ hW z (List.mem_reverse.1 hz), ?_, ?_⟩
  · exact List.isChain_reverse.2 (hchain.imp fun a b h ↦ h.symm)
  · intro a ha
    rw [List.head?_reverse, hlast] at ha
    simp at ha
    simp [ha]
  · intro b hb
    rw [List.getLast?_reverse] at hb
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    exact hb ▸ hxT

/-! ### Reading the paths off -/

/-- The path grown from `s`, if `s` is a vertex of `W` that reaches `T`; otherwise `[]`. -/
def cand (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (T : List ℕ) (s : ℕ) : List ℕ :=
  if meetsB Γ W F [s] T then growPath Γ W F T s else []

theorem cand_spec {s : ℕ} (h : cand Γ W F T s ≠ []) :
    IsLPath (gr Γ W F) W [s] T (cand Γ W F T s) := by
  unfold cand at h ⊢
  split_ifs at h ⊢ with hm
  · obtain ⟨s', hs', hsW, hr⟩ := meetsB_eq_true.1 hm
    obtain rfl : s' = s := by simpa using hs'
    exact growPath_spec hsW hr
  · exact absurd rfl h

theorem cand_ne_nil {s : ℕ} (hs : s ∈ W) (hr : ∃ t ∈ T, (gr Γ W F).Reachable s t) :
    cand Γ W F T s ≠ [] := by
  have hm : meetsB Γ W F [s] T = true := meetsB_eq_true.2 ⟨s, by simp, hs, hr⟩
  unfold cand
  simp only [hm, ↓reduceIte]
  exact (growPath_spec hs hr).1

/-- The two lists share an entry. -/
def meetB (p q : List ℕ) : Bool := p.any fun x ↦ q.contains x

theorem meetB_eq_false {p q : List ℕ} : meetB p q = false ↔ List.Disjoint p q := by
  unfold meetB
  rw [Bool.eq_false_iff, Ne, List.any_eq_true]
  simp only [List.contains_iff_mem, not_exists, not_and]
  exact ⟨fun h x hp hq ↦ h x hp hq, fun h x hp hq ↦ h hp hq⟩

/-- **The read-off**: the paths grown from the vertices of `S`, without those meeting an earlier
kept one, the first `k`. -/
def readOff (k : ℕ) (Γ : EdgeList) (W : List ℕ) (F : EdgeList) (S T : List ℕ) :
    List (List ℕ) :=
  (((S.map (cand Γ W F T)).filter fun p ↦ !p.isEmpty).eraseDupsBy meetB).take k

/-- An `S`-to-`T` path through one vertex. -/
theorem IsLPath.of_singleton {H : SimpleGraph ℕ} {s : ℕ} {p : List ℕ} (h : IsLPath H W [s] T p)
    (hs : s ∈ S) : IsLPath H W S T p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, fun a ha ↦ by simpa [List.mem_singleton.1 (h5 a ha)] using hs, h6⟩

/-- **Correctness of the read-off**: in a graph without small separators in which every edge is
critical, the read-off gives `k` pairwise disjoint paths from `S` to `T`. -/
theorem readOff_spec (hgood : Good k Γ W F S T)
    (hcrit : ∀ x y, (gr Γ W F).Adj x y → ¬ Good k Γ W (F ++ [(x, y)]) S T) :
    (readOff k Γ W F S T).length = k ∧ (∀ p ∈ readOff k Γ W F S T, IsLPath (gr Γ W F) W S T p) ∧
      (readOff k Γ W F S T).Pairwise List.Disjoint := by
  obtain ⟨ps, hlen, hps, hd⟩ := exists_paths_of_good hgood
  -- both ends of an edge lie on the same Menger path, or on none
  have hcomp : ∀ x y, (gr Γ W F).Adj x y → ∀ q ∈ ps, (x ∈ q ↔ y ∈ q) := by
    intro x y hxy q hq
    by_contra hne
    have hnot : ∀ q' ∈ ps, ¬ (x ∈ q' ∧ y ∈ q') := by
      rintro q' hq' ⟨hxq', hyq'⟩
      by_cases hxq : x ∈ q
      · exact hne (iff_of_true hxq ((eq_of_mem_of_mem hd hq hq' hxq hxq') ▸ hyq'))
      · have hyq : y ∈ q := by tauto
        exact hxq ((eq_of_mem_of_mem hd hq hq' hyq hyq') ▸ hxq')
    refine hcrit x y hxy (good_of_paths ps hlen.ge (fun q' hq' ↦ ?_) hd)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hps q' hq'
    refine ⟨h1, h2, isChain_of_mem_imp h3 fun a ha b hb hab ↦ ?_, h4, h5, h6⟩
    rw [hg_adj] at hab ⊢
    refine ⟨hab.1, hab.2.1, hab.2.2.1, ?_⟩
    rw [edgeSetOf_append_singleton]
    rintro (h | h)
    · exact hab.2.2.2 h
    · rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnot q' hq' ⟨ha, hb⟩
      · exact hnot q' hq' ⟨hb, ha⟩
  -- a path of the graph that meets a Menger path stays on it
  have hstay : ∀ c : List ℕ, c.IsChain (gr Γ W F).Adj → ∀ q ∈ ps, ∀ z ∈ c, z ∈ q →
      ∀ z' ∈ c, z' ∈ q :=
    fun c hc q hq z hz hzq z' hz' ↦
      (iff_of_isChain (P := (· ∈ q)) hc (fun a b hab ↦ hcomp a b hab q hq) z hz z' hz').1 hzq
  set cs := (S.map (cand Γ W F T)).filter fun p ↦ !p.isEmpty with hcs
  have hcs_spec : ∀ c ∈ cs, c ≠ [] ∧ IsLPath (gr Γ W F) W S T c := by
    intro c hc
    rw [hcs, List.mem_filter, List.mem_map] at hc
    obtain ⟨⟨s, hs, rfl⟩, hne⟩ := hc
    have hne' : cand Γ W F T s ≠ [] := by simpa using hne
    exact ⟨hne', (cand_spec hne').of_singleton hs⟩
  set kept := cs.eraseDupsBy meetB with hkept
  have hkept_sub : ∀ c ∈ kept, c ∈ cs := fun c hc ↦ (List.eraseDupsBy_sublist cs).subset hc
  -- every Menger path contains a kept path
  have hcount : ps.length ≤ kept.length := by
    refine length_le_of_forall_exists (R := fun q c ↦ c ≠ [] ∧ ∀ z ∈ c, z ∈ q) ps kept hd
      (fun q hq ↦ ?_) (fun q q' c hq hq' hqq' ↦ ?_)
    · obtain ⟨h1, -, h3, h4, h5, h6⟩ := hps q hq
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 h1)
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 (List.getLast?_eq_none_iff.not.2 h1)
      have hsq : s ∈ q := List.mem_of_mem_head? hs
      have hr : (gr Γ W F).Reachable s t :=
        reachable_of_isChain h3 s hsq t (List.mem_of_mem_getLast? ht)
      have hne := cand_ne_nil (h4 s hsq) ⟨t, h6 t ht, hr⟩
      have hc : cand Γ W F T s ∈ cs := by
        rw [hcs, List.mem_filter, List.mem_map]
        exact ⟨⟨s, h5 s hs, rfl⟩, by simpa using hne⟩
      have hcq : ∀ z ∈ cand Γ W F T s, z ∈ q := by
        have hc' := cand_spec hne
        obtain ⟨-, -, hcc, -, hch, -⟩ := hc'
        obtain ⟨s', hs'⟩ := Option.ne_none_iff_exists'.1 (List.head?_eq_none_iff.not.2 hne)
        obtain rfl : s' = s := by simpa using hch s' hs'
        exact hstay _ hcc q hq s' (List.mem_of_mem_head? hs') hsq
      obtain ⟨c', hc', hcc'⟩ := List.exists_mem_eraseDupsBy (r := meetB) hc
      refine ⟨c', hc', (hcs_spec c' (hkept_sub c' hc')).1, ?_⟩
      rcases hcc' with heq | hmeet
      · exact heq ▸ hcq
      · obtain ⟨z, hz, hzc'⟩ : ∃ z ∈ cand Γ W F T s, z ∈ c' := by
          by_contra hno
          push Not at hno
          exact absurd (meetB_eq_false.2 fun z hz hz' ↦ hno z hz hz') (by simp [hmeet])
        exact hstay c' (hcs_spec c' (hkept_sub c' hc')).2.2.2.1 q hq z hzc' (hcq z hz)
    · obtain ⟨hne, hcq⟩ := hq
      obtain ⟨-, hcq'⟩ := hq'
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil c hne
      exact hqq' (hcq z hz) (hcq' z hz)
  refine ⟨?_, fun p hp ↦ (hcs_spec p (hkept_sub p (List.mem_of_mem_take hp))).2, ?_⟩
  · rw [readOff, ← hcs, ← hkept, List.length_take]
    omega
  · refine ((List.pairwise_eraseDupsBy cs).sublist (List.take_sublist _ _)).imp fun h ↦ ?_
    exact (meetB_eq_false.1 h).symm

/-! ### The algorithm -/

/-- **`k` disjoint paths or a small separator** (Theorem 2.18): on `(G, S, T)`, if no list of
fewer than `k` vertices separates `S` from `T`, delete edges greedily and read `k` disjoint paths
off; otherwise `none`. -/
def disjointPaths (k : ℕ) (x : MGraph × List ℕ × List ℕ) : Option (List (List ℕ)) :=
  if goodB k x.1.edges (x.1.verts ++ x.2.1) [] x.2.1 x.2.2 then
    some (readOff k x.1.edges (x.1.verts ++ x.2.1)
      (prune k x.1.edges (x.1.verts ++ x.2.1) x.2.1 x.2.2) x.2.1 x.2.2)
  else none

/-- **Correctness of `disjointPaths k`** on a well-formed multigraph. -/
theorem disjointPaths_spec (k : ℕ) (G : MGraph) (S T : List ℕ) (hG : G.WF) :
    match disjointPaths k (G, S, T) with
    | some ps => ps.length = k ∧ (∀ p ∈ ps, G.PathFrom S T p) ∧ ps.Pairwise List.Disjoint
    | none => ∃ Y : List ℕ, Y.length < k ∧ G.Separates Y S T := by
  by_cases h : goodB k G.edges (G.verts ++ S) [] S T
  · have hgood := goodB_eq_true.1 h
    obtain ⟨hgood', hcrit⟩ := prune_spec hgood
    obtain ⟨h1, h2, h3⟩ := readOff_spec hgood' fun x y hxy ↦ not_good_of_adj hcrit hxy
    simp only [disjointPaths, h, ↓reduceIte]
    exact ⟨h1, fun p hp ↦ (h2 p hp).pathFrom, h3⟩
  · simp only [disjointPaths, h, Bool.false_eq_true, ↓reduceIte]
    have hbad : ¬ Good k G.edges (G.verts ++ S) [] S T := fun h' ↦ h (goodB_eq_true.2 h')
    unfold Good at hbad
    push Not at hbad
    obtain ⟨Y, hY, hno⟩ := hbad
    refine ⟨Y, hY, separates_of_not_reach hG (fun v hv ↦ List.mem_append_left _ hv)
      (fun s hs ↦ List.mem_append_right _ hs) ?_⟩
    rintro ⟨s, hs, hsW, t, ht, hr⟩
    exact hno s hs hsW t ht (by simpa using hr)

/-- **Menger's theorem for multigraphs**: a well-formed multigraph has `k` pairwise disjoint
paths from `S` to `T` exactly when every list of vertices meeting all paths from `S` to `T` has
at least `k` entries. -/
theorem _root_.GraphicTSP.MGraph.exists_disjoint_pathFrom_iff {G : MGraph} (hG : G.WF) (k : ℕ)
    (S T : List ℕ) :
    (∃ ps : List (List ℕ), ps.length = k ∧ (∀ p ∈ ps, G.PathFrom S T p) ∧
        ps.Pairwise List.Disjoint) ↔
      ∀ Y : List ℕ, G.Separates Y S T → k ≤ Y.length := by
  constructor
  · rintro ⟨ps, rfl, hps, hd⟩ Y hY
    exact length_le_of_forall_exists (R := fun p y ↦ y ∈ p) ps Y hd
      (fun p hp ↦ hY p (hps p hp)) fun p q y hp hq hpq ↦ hpq hp hq
  · intro h
    have hspec := disjointPaths_spec k G S T hG
    cases hres : disjointPaths k (G, S, T) with
    | none =>
      rw [hres] at hspec
      obtain ⟨Y, hY, hsep⟩ := hspec
      exact absurd (h Y hsep) (by omega)
    | some ps =>
      rw [hres] at hspec
      exact ⟨ps, hspec⟩

/-! ### Polynomial time

The pieces in turn, each with a composable `@[fun_prop]` form: the separator test is a fixed
number of nested list operations around `ListGraph.reach`; the greedy deletion is a fold over the
edges whose state lists at most as many edges as were tried (`PolyTime.foldl_bounded`); the path
search is `W.length` steps of a state that gains at most one vertex of `W` per step
(`PolyTime.iterate_bounded`); the read-off erases duplicates with cslib-frontier's
`eraseDupsByWithInput`.
-/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

theorem seps_polytime (k : ℕ) : ComputableInPolyTime (seps k) encVs (encList encVs) := by
  cases k with
  | zero => exact ComputableInPolyTime.const (encIn := encVs) (encOut := encList encVs) []
  | succ r =>
    exact ComputableInPolyTime.listsUpTo (l := fun W : List ℕ ↦ W) (encA := encUnary)
      ComputableInPolyTime.id' r

@[fun_prop] theorem seps' (k : ℕ) {W : α → List ℕ} (hW : ComputableInPolyTime W input encVs) :
    ComputableInPolyTime (fun a ↦ seps k (W a)) input (encList encVs) :=
  (seps_polytime k).comp hW

@[fun_prop] theorem meetsB' {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {S T : α → List ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hS : ComputableInPolyTime S input encVs) (hT : ComputableInPolyTime T input encVs) :
    ComputableInPolyTime (fun a ↦ meetsB (Γ a) (W a) (F a) (S a) (T a)) input encBool := by
  unfold meetsB
  polytime

@[fun_prop] theorem goodB' (k : ℕ) {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {S T : α → List ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hS : ComputableInPolyTime S input encVs) (hT : ComputableInPolyTime T input encVs) :
    ComputableInPolyTime (fun a ↦ goodB k (Γ a) (W a) (F a) (S a) (T a)) input encBool := by
  unfold goodB
  polytime

/-- The parameters of the greedy deletion: the edges, the vertices, `S` and `T`. -/
abbrev encP : EdgeList × List ℕ × List ℕ × List ℕ ↪ List Bool :=
  encPair encE (encPair encVs (encPair encVs encVs))

theorem pruneStep_polytime (k : ℕ) : ComputableInPolyTime
    (fun q : ((EdgeList × List ℕ × List ℕ × List ℕ) × EdgeList) × (ℕ × ℕ) ↦
      pruneStep k q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2 q.2)
    (encPair (encPair encP encE) (encPair encUnary encUnary)) encE := by
  unfold pruneStep
  polytime

theorem prune_polytime (k : ℕ) : ComputableInPolyTime
    (fun q : EdgeList × List ℕ × List ℕ × List ℕ ↦ prune k q.1 q.2.1 q.2.2.1 q.2.2.2)
    encP encE := by
  unfold prune
  refine PolyTime.foldl_bounded (α := EdgeList × List ℕ × List ℕ × List ℕ) (input := encP)
    (π := EdgeList × List ℕ × List ℕ × List ℕ) (encPar := encP) (encState := encE)
    (encA := encPair encUnary encUnary) (par := fun q ↦ q) (list := fun q ↦ q.1)
    (init := fun _ ↦ [])
    (step := fun q F p ↦ pruneStep k q.1 q.2.1 q.2.2.1 q.2.2.2 F p)
    ComputableInPolyTime.id' (by polytime) (ComputableInPolyTime.const _) (pruneStep_polytime k)
    (fun q l F ↦ (∀ r ∈ F, r ∈ q.1) ∧ F.length ≤ l.length) (fun _ ↦ by simp) ?_ 6 2 ?_
  · intro q l F p hpre ⟨hmem, hlen⟩
    have hp : p ∈ q.1 := hpre.sublist.subset (by simp)
    unfold pruneStep
    split_ifs
    · refine ⟨fun r hr ↦ ?_, by simp; omega⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact hmem r hr
      · rw [List.mem_singleton.1 hr]
        exact hp
    · exact ⟨hmem, by simp; omega⟩
  · intro q l F hpre ⟨hmem, hlen⟩
    have hΓN : (encE q.1).length ≤ (encP q).length := length_le_encPair_left _ _ _
    have hFlen : F.length ≤ (encP q).length :=
      hlen.trans (hpre.length_le.trans ((length_le_length_encList _ _).trans hΓN))
    have hent : ∀ r ∈ F, r.1 ≤ (encP q).length ∧ r.2 ≤ (encP q).length := fun r hr ↦ by
      have := le_length_encE (hmem r hr)
      omega
    calc (encE F).length ≤ F.length * (2 * (3 * (encP q).length + 1) + 1) :=
          length_encE_le F hent
      _ ≤ (encP q).length * (2 * (3 * (encP q).length + 1) + 1) := Nat.mul_le_mul_right _ hFlen
      _ ≤ 6 * ((encP q).length + 1) ^ 2 := by nlinarith

@[fun_prop] theorem prune' (k : ℕ) {Γ : α → EdgeList} {W S T : α → List ℕ}
    (hΓ : ComputableInPolyTime Γ input encE) (hW : ComputableInPolyTime W input encVs)
    (hS : ComputableInPolyTime S input encVs) (hT : ComputableInPolyTime T input encVs) :
    ComputableInPolyTime (fun a ↦ prune k (Γ a) (W a) (S a) (T a)) input encE :=
  (prune_polytime k).comp (g := fun a ↦ (Γ a, W a, S a, T a)) (hΓ.prod (hW.prod (hS.prod hT)))

/-- The parameters of the path search: the edges, the vertices, the deleted edges and `T`. -/
abbrev encG : EdgeList × List ℕ × EdgeList × List ℕ ↪ List Bool :=
  encPair encE (encPair encVs (encPair encE encVs))

theorem growStep_polytime : ComputableInPolyTime
    (fun q : (EdgeList × List ℕ × EdgeList × List ℕ) × List ℕ ↦
      growStep q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (encPair encG encVs) encVs := by
  unfold growStep growCands
  polytime

theorem growStep_mem {Γ : EdgeList} {W : List ℕ} {F : EdgeList} {T p : List ℕ} :
    (growStep Γ W F T p).length ≤ p.length + 1 ∧ ∀ z ∈ growStep Γ W F T p, z ∈ W ∨ z ∈ p := by
  unfold growStep
  split_ifs
  · exact ⟨by omega, fun z hz ↦ Or.inr hz⟩
  · refine ⟨by simp; omega, fun z hz ↦ ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact Or.inl (List.mem_filter.1 (List.mem_of_mem_take hz)).1
    · exact Or.inr hz

theorem growPath_polytime : ComputableInPolyTime
    (fun q : (EdgeList × List ℕ × EdgeList × List ℕ) × ℕ ↦
      growPath q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2) (encPair encG encUnary) encVs := by
  unfold growPath
  have hit : ComputableInPolyTime
      (fun q : (EdgeList × List ℕ × EdgeList × List ℕ) × ℕ ↦
        (growStep q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)^[q.1.2.1.length] [q.2])
      (encPair encG encUnary) encVs := by
    refine PolyTime.iterate_bounded (α := (EdgeList × List ℕ × EdgeList × List ℕ) × ℕ)
      (input := encPair encG encUnary) (π := EdgeList × List ℕ × EdgeList × List ℕ)
      (encPar := encG) (encState := encVs) (par := fun q ↦ q.1) (count := fun q ↦ q.1.2.1.length)
      (init := fun q ↦ [q.2]) (step := fun g p ↦ growStep g.1 g.2.1 g.2.2.1 g.2.2.2 p)
      (by polytime) (by polytime) (by polytime) growStep_polytime
      (fun q i p ↦ p.length ≤ i + 1 ∧ ∀ z ∈ p, z ∈ q.1.2.1 ∨ z = q.2) (fun _ ↦ by simp) ?_ 3 2 ?_
    · intro q i p _ ⟨hlen, hmem⟩
      obtain ⟨h1, h2⟩ := growStep_mem (Γ := q.1.1) (W := q.1.2.1) (F := q.1.2.2.1)
        (T := q.1.2.2.2) (p := p)
      refine ⟨by omega, fun z hz ↦ ?_⟩
      rcases h2 z hz with h | h
      · exact Or.inl h
      · exact hmem z h
    · intro q i p hi ⟨hlen, hmem⟩
      set N := (encPair encG encUnary q).length
      have hWN : (encVs q.1.2.1).length ≤ N :=
        (length_le_encPair_left _ _ _).trans ((length_le_encPair_right _ _ _).trans
          (length_le_encPair_left _ _ _))
      have hsN : q.2 ≤ N := by
        have h := length_le_encPair_right encG encUnary q
        rwa [length_encUnary] at h
      have hent : ∀ z ∈ p, z ≤ N := fun z hz ↦ by
        rcases hmem z hz with h | h
        · exact (le_length_encVs h).trans hWN
        · exact h ▸ hsN
      have hplen : p.length ≤ N + 1 :=
        hlen.trans (by have := (length_le_length_encVs q.1.2.1).trans hWN; omega)
      calc (encVs p).length ≤ p.length * (2 * N + 1) := length_encVs_le p hent
        _ ≤ (N + 1) * (2 * N + 1) := Nat.mul_le_mul_right _ hplen
        _ ≤ 3 * (N + 1) ^ 2 := by nlinarith
  polytime

@[fun_prop] theorem growPath' {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {T : α → List ℕ} {s : α → ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hT : ComputableInPolyTime T input encVs) (hs : ComputableInPolyTime s input encUnary) :
    ComputableInPolyTime (fun a ↦ growPath (Γ a) (W a) (F a) (T a) (s a)) input encVs :=
  growPath_polytime.comp (g := fun a ↦ ((Γ a, W a, F a, T a), s a))
    ((hΓ.prod (hW.prod (hF.prod hT))).prod hs)

@[fun_prop] theorem cand' {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {T : α → List ℕ} {s : α → ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hT : ComputableInPolyTime T input encVs) (hs : ComputableInPolyTime s input encUnary) :
    ComputableInPolyTime (fun a ↦ cand (Γ a) (W a) (F a) (T a) (s a)) input encVs := by
  unfold cand
  polytime

theorem meetB_polytime :
    ComputableInPolyTime (fun q : List ℕ × List ℕ ↦ meetB q.1 q.2) (encPair encVs encVs)
      encBool := by
  unfold meetB
  polytime

/-- The parameters of the read-off. -/
abbrev encR : EdgeList × List ℕ × EdgeList × List ℕ × List ℕ ↪ List Bool :=
  encPair encE (encPair encVs (encPair encE (encPair encVs encVs)))

theorem readOff_polytime (k : ℕ) : ComputableInPolyTime
    (fun q : EdgeList × List ℕ × EdgeList × List ℕ × List ℕ ↦
      readOff k q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) encR (encList encVs) := by
  unfold readOff
  have hcs : ComputableInPolyTime
      (fun q : EdgeList × List ℕ × EdgeList × List ℕ × List ℕ ↦
        (q.2.2.2.1.map (cand q.1 q.2.1 q.2.2.1 q.2.2.2.2)).filter fun p ↦ !p.isEmpty)
      encR (encList encVs) := by
    polytime
  have hed := eraseDupsByWithInput (r := fun _ ↦ meetB) hcs
    (meetB_polytime.comp
      (g := fun p : ((EdgeList × List ℕ × EdgeList × List ℕ × List ℕ) × List ℕ) × List ℕ ↦
        (p.1.2, p.2)) ((fst _ _).snd'.prod (snd _ _)))
  exact listTakeWithInput hed (ComputableInPolyTime.const k)

@[fun_prop] theorem readOff' (k : ℕ) {Γ : α → EdgeList} {W : α → List ℕ} {F : α → EdgeList}
    {S T : α → List ℕ} (hΓ : ComputableInPolyTime Γ input encE)
    (hW : ComputableInPolyTime W input encVs) (hF : ComputableInPolyTime F input encE)
    (hS : ComputableInPolyTime S input encVs) (hT : ComputableInPolyTime T input encVs) :
    ComputableInPolyTime (fun a ↦ readOff k (Γ a) (W a) (F a) (S a) (T a)) input
      (encList encVs) :=
  (readOff_polytime k).comp (g := fun a ↦ (Γ a, W a, F a, S a, T a))
    (hΓ.prod (hW.prod (hF.prod (hS.prod hT))))

theorem disjointPaths_polytime (k : ℕ) :
    ComputableInPolyTime (disjointPaths k) encPathsIn (encOption encNatLists) := by
  unfold disjointPaths
  rw [show encPathsIn = encPair encMGraph (encPair encVs encVs) from rfl,
    show encNatLists = encList encVs from rfl]
  polytime

end PolyTime

/-- **`k` disjoint paths or a small separator** (Theorem 2.18): `disjointPaths k` is a
polynomial-time algorithm for the Menger contract `IsDisjointPathsAlg k` of `Found/Spec.lean`. -/
theorem isDisjointPathsAlg_disjointPaths (k : ℕ) : IsDisjointPathsAlg k (disjointPaths k) :=
  ⟨disjointPaths_polytime k, disjointPaths_spec k⟩

end GraphicTSP.Paths
