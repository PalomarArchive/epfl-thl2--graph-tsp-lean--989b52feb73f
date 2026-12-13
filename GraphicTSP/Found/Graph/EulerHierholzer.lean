module

public import GraphicTSP.Found.Graph.EulerWalk

/-!
# Hierholzer's algorithm

The second half of Euler's theorem, as a computable function: from a tour `m` of a well-formed
multigraph `G` with at least two vertices (a connected multiset of edges with even degrees),
`G.eulerWalk m` is a closed walk visiting every vertex with `size m` steps, which uses every edge
`e` exactly `m e` times. The multiplicities are given as a list aligned with `G.edges` (read as a
vector by `G.mult`).

## The algorithm

Hierholzer's algorithm with a stack. The state is `(r, stack, out)`: the remaining multiplicities,
a stack of vertices (top first) and the output so far. A step looks at the top `t` of the stack:
if some edge at `t` has positive remaining multiplicity (the first one in `G.edges`, found by
`takeEdge`), it uses it, pushing its other end; otherwise it moves `t` from the stack to the
output (`eulerStep`). Starting from `(m, [s₀], [])`, `s₀` the first vertex of `G`, each step
lowers `2 * (remaining size) + (stack length)` by one, so after `2 * m.sum + 1` steps the stack is
empty, and the output is the closed walk `s₀ ⋯ s₀`; `eulerWalk` drops its last entry.

`eulerWalk` is written for later certification as a polynomial-time function: a fixed number of
iterations (`Nat.iterate`) of a step function built from structural recursion on lists, and
nothing noncomputable. The number of iterations is `2 * m.sum + 1`, polynomial in the input when
the multiplicities are bounded (for instance by `2`, see `Found/Graph/Reduce.lean`).

## Correctness

The invariant of the loop (`RunInv`) carries ghost data: the edges `fs` of the walk along the
stack, the edges `gs` of the walk `a :: out`, and an anchor vertex `a` (the top of the stack just
after the last move to the output; initially `s₀`). Every copy of an edge of `m` is remaining, on
the stack or in `gs`; the remaining degree of every vertex `v`, plus one for `v = a` and one for
`v` the top of the stack, is even. So when the top `t` has no remaining edge, `t = a`, and moving
`t` to the output keeps `a :: out` a walk. When the stack is empty (`DoneInv`) the output is a
closed walk from `s₀`, and none of its vertices has a remaining edge; since the edges of `m`
connect all vertices, every vertex is on the output and no edge remains.

## Main results

* `isTourWalk_eulerWalk`: `G.eulerWalk m` is a closed walk visiting every vertex
  (`G.IsTourWalk`);
* `length_eulerWalk`: its length is `G.size (G.mult m)`;
* `isWalk_eulerWalk`: it traverses every edge `e` exactly `G.mult m e` times.
-/

@[expose] public section

namespace GraphicTSP

namespace MGraph

/-! ### The algorithm -/

/-- `takeEdge v ps cs`: the first edge `p` of `ps` at `v` whose multiplicity in the aligned list
`cs` is positive. Returns the other end of `p` and `cs` with that multiplicity lowered by one, or
`none` if there is no such edge. -/
def takeEdge (v : ℕ) : List (ℕ × ℕ) → List ℕ → Option (ℕ × List ℕ)
  | p :: ps, c :: cs =>
    if 0 < c ∧ (p.1 = v ∨ p.2 = v) then some (if p.1 = v then p.2 else p.1, (c - 1) :: cs)
    else (takeEdge v ps cs).map fun q ↦ (q.1, c :: q.2)
  | _, _ => none

/-- One step of Hierholzer's algorithm on the state `(r, stack, out)` (remaining multiplicities,
stack with its top first, output): if the top of the stack has an edge of positive remaining
multiplicity, use it and push its other end; otherwise move the top to the output. A state with
an empty stack is final. -/
def eulerStep (edges : List (ℕ × ℕ)) : List ℕ × List ℕ × List ℕ → List ℕ × List ℕ × List ℕ
  | (r, [], out) => (r, [], out)
  | (r, v :: stack, out) =>
    match takeEdge v edges r with
    | some (w, r') => (r', w :: v :: stack, out)
    | none => (r, stack, v :: out)

/-- **Hierholzer's algorithm**: a closed walk through the multiset of edges `m` (a list aligned
with `G.edges`), starting at the first vertex of `G`. It runs `2 * m.sum + 1` steps of `eulerStep`
from the state `(m, [s₀], [])` and returns the output without its last entry (which is `s₀`
again). For a tour `m` of a well-formed graph with at least two vertices, the result is a closed
walk visiting every vertex, with `size m` steps, using every edge `e` exactly `m e` times
(`isTourWalk_eulerWalk`, `length_eulerWalk`, `isWalk_eulerWalk`). -/
def eulerWalk (G : MGraph) (m : List ℕ) : List ℕ :=
  ((eulerStep G.edges)^[2 * m.sum + 1] (m, [G.verts.headD 0], [])).2.2.dropLast

/-! ### Finding an edge -/

/-- If `takeEdge` finds nothing, every edge at `v` has multiplicity `0`. -/
theorem takeEdge_eq_none {v : ℕ} {ps : List (ℕ × ℕ)} {cs : List ℕ}
    (h : takeEdge v ps cs = none) (i : ℕ) (hi : i < ps.length)
    (hinc : ps[i].1 = v ∨ ps[i].2 = v) : cs.getD i 0 = 0 := by
  induction ps generalizing cs i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons p ps ih =>
    cases cs with
    | nil => exact List.getD_nil
    | cons c cs =>
      by_cases hc : 0 < c ∧ (p.1 = v ∨ p.2 = v)
      · simp only [takeEdge, ite_eq_left hc] at h
        exact absurd h (Option.some_ne_none _)
      · simp only [takeEdge, ite_eq_right hc, Option.map_eq_none_iff] at h
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero] at hinc
          simp only [List.getD_cons_zero]
          by_contra hc0
          exact hc ⟨Nat.pos_of_ne_zero hc0, hinc⟩
        | succ i =>
          simp only [List.getElem_cons_succ] at hinc
          simp only [List.getD_cons_succ]
          exact ih h i (by simpa using hi) hinc

/-- If `takeEdge` returns `(w, r)`, some edge `(v, w)` or `(w, v)` had positive multiplicity, and
`r` is the list with that multiplicity lowered by one. -/
theorem takeEdge_eq_some {v w : ℕ} {ps : List (ℕ × ℕ)} {cs r : List ℕ}
    (h : takeEdge v ps cs = some (w, r)) :
    ∃ i, ∃ hi : i < ps.length, (ps[i] = (v, w) ∨ ps[i] = (w, v)) ∧ 0 < cs.getD i 0 ∧
      ∀ j, cs.getD j 0 = r.getD j 0 + if j = i then 1 else 0 := by
  induction ps generalizing cs r with
  | nil => cases cs <;> simp [takeEdge] at h
  | cons p ps ih =>
    cases cs with
    | nil => simp [takeEdge] at h
    | cons c cs =>
      by_cases hc : 0 < c ∧ (p.1 = v ∨ p.2 = v)
      · simp only [takeEdge, ite_eq_left hc, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hw, rfl⟩ := h
        refine ⟨0, by simp, ?_, by simpa using hc.1, fun j ↦ ?_⟩
        · simp only [List.getElem_cons_zero]
          by_cases h1 : p.1 = v
          · rw [ite_eq_left h1] at hw
            left
            rw [← h1, ← hw]
          · rw [ite_eq_right h1] at hw
            right
            have h2 : p.2 = v := hc.2.resolve_left h1
            rw [← h2, ← hw]
        · cases j with
          | zero => rw [List.getD_cons_zero, List.getD_cons_zero, ite_eq_left rfl]; omega
          | succ j => simp
      · simp only [takeEdge, ite_eq_right hc, Option.map_eq_some_iff] at h
        obtain ⟨⟨w', r'⟩, hq, hqe⟩ := h
        simp only [Prod.mk.injEq] at hqe
        obtain ⟨rfl, rfl⟩ := hqe
        obtain ⟨i, hi, hp, hpos, hr⟩ := ih hq
        refine ⟨i + 1, by simpa using hi, by simpa using hp, by simpa using hpos, fun j ↦ ?_⟩
        cases j with
        | zero => simp
        | succ j => simpa using hr j

variable {G : MGraph}

/-- If `takeEdge` finds no edge at `v`, every edge at `v` has multiplicity `0`. -/
theorem mult_eq_zero_of_takeEdge_eq_none {v : ℕ} {r : List ℕ}
    (h : takeEdge v G.edges r = none) {e : G.Edge} (he : G.Incident e v) : G.mult r e = 0 :=
  takeEdge_eq_none h e.val e.isLt he

/-- If `takeEdge` returns `(w, r')`, it used an edge `e` joining `v` and `w` with positive
multiplicity, and `r'` is `r` with one copy of `e` removed. -/
theorem exists_of_takeEdge_eq_some {v w : ℕ} {r r' : List ℕ}
    (h : takeEdge v G.edges r = some (w, r')) :
    ∃ e : G.Edge, G.Joins e v w ∧ 0 < G.mult r e ∧
      G.mult r = G.mult r' + fun e' ↦ if e' = e then 1 else 0 := by
  obtain ⟨i, hi, hp, hpos, hr⟩ := takeEdge_eq_some h
  refine ⟨⟨i, hi⟩, hp, hpos, funext fun e' ↦ ?_⟩
  have h' := hr e'.val
  have hiff : e' = ⟨i, hi⟩ ↔ e'.val = i := Fin.ext_iff
  simp only [mult, Pi.add_apply]
  by_cases hei : e'.val = i
  · rw [ite_eq_left (hiff.2 hei)]; rwa [ite_eq_left hei] at h'
  · rw [ite_eq_right (mt hiff.1 hei)]; rwa [ite_eq_right hei] at h'

/-- The size of the multiplicity vector of a list is at most the sum of the list. -/
theorem size_mult_le (m : List ℕ) : G.size (G.mult m) ≤ m.sum := by
  suffices h : ∀ (l : List ℕ) (k : ℕ), ∑ i : Fin k, l.getD i.val 0 ≤ l.sum from h m _
  intro l
  induction l with
  | nil => intro k; simp
  | cons c cs ih =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ,
        List.sum_cons]
      exact Nat.add_le_add_left (ih k) c

/-! ### The invariant -/

/-- The invariant of the loop of `eulerWalk` for the tour `m` from `s₀`, in the state
`(r, t :: rest, out)` with a nonempty stack, with ghost data: the edges `fs` of the walk along the
stack, the edges `gs` of the walk `a :: out`, and the anchor `a`. -/
structure RunInv (m : G.Edge → ℕ) (s₀ : ℕ) (r : List ℕ) (t : ℕ) (rest out : List ℕ)
    (fs gs : List G.Edge) (a : ℕ) : Prop where
  stack_walk : G.IsWalk (t :: rest) fs
  out_walk : G.IsWalk (a :: out) gs
  count : ∀ e, G.mult r e + fs.count e + gs.count e = m e
  parity : ∀ v,
    (G.degOf (G.mult r) v + (if a = v then 1 else 0) + (if t = v then 1 else 0)) % 2 = 0
  last_stack : (t :: rest).getLast? = some s₀
  last_out : (a :: out).getLast? = some s₀
  done : ∀ v ∈ out, ∀ e, G.Incident e v → G.mult r e = 0

/-- The invariant of `eulerWalk` for the tour `m` from `s₀` once the stack is empty: the output
`out` is a closed walk from `s₀` through the edges `gs`, which together with the remaining edges
`r` make up `m`, and no vertex of `out` has a remaining edge. -/
structure DoneInv (m : G.Edge → ℕ) (s₀ : ℕ) (r out : List ℕ) (gs : List G.Edge) : Prop where
  out_walk : G.IsWalk out gs
  count : ∀ e, G.mult r e + gs.count e = m e
  head : out.head? = some s₀
  last : out.getLast? = some s₀
  done : ∀ v ∈ out, ∀ e, G.Incident e v → G.mult r e = 0

/-- The invariant of the loop of `eulerWalk`, for any state. -/
def LoopInv (m : G.Edge → ℕ) (s₀ : ℕ) : List ℕ × List ℕ × List ℕ → Prop
  | (r, t :: rest, out) => ∃ fs gs a, RunInv m s₀ r t rest out fs gs a
  | (r, [], out) => ∃ gs, DoneInv m s₀ r out gs

/-- One step keeps the invariant and lowers `2 * (remaining size) + (stack length)` by one. -/
theorem RunInv.step (hG : G.WF) {m : G.Edge → ℕ} {s₀ : ℕ} {r : List ℕ} {t : ℕ}
    {rest out : List ℕ} {fs gs : List G.Edge} {a : ℕ} (h : RunInv m s₀ r t rest out fs gs a) :
    LoopInv m s₀ (eulerStep G.edges (r, t :: rest, out)) ∧
      2 * G.size (G.mult (eulerStep G.edges (r, t :: rest, out)).1) +
        (eulerStep G.edges (r, t :: rest, out)).2.1.length + 1 =
        2 * G.size (G.mult r) + (rest.length + 1) := by
  rcases hte : takeEdge t G.edges r with _ | ⟨w, r'⟩
  · -- No edge left at the top `t`: then `t` is the anchor, and it moves to the output.
    have hstuck : ∀ e, G.Incident e t → G.mult r e = 0 :=
      fun e he ↦ mult_eq_zero_of_takeEdge_eq_none hte he
    have hat : a = t := by
      have hp := h.parity t
      rw [degOf_eq_zero_iff.2 hstuck, ite_eq_left rfl] at hp
      by_contra hne
      rw [ite_eq_right hne] at hp
      exact absurd hp (by decide)
    subst hat
    have hstep : eulerStep G.edges (r, a :: rest, out) = (r, rest, a :: out) := by
      simp only [eulerStep, hte]
    rw [hstep]
    refine ⟨?_, by dsimp only; omega⟩
    have hdone : ∀ v ∈ a :: out, ∀ e, G.Incident e v → G.mult r e = 0 := by
      intro v hv e he
      rcases List.mem_cons.1 hv with rfl | hv
      · exact hstuck e he
      · exact h.done v hv e he
    cases rest with
    | nil =>
      have hfs : fs = [] := by cases h.stack_walk; rfl
      subst hfs
      have ha : a = s₀ := by simpa using h.last_stack
      refine ⟨gs, h.out_walk, fun e ↦ by simpa using h.count e, by simp [ha], h.last_out, hdone⟩
    | cons u rest' =>
      obtain ⟨f, fs', hf, hfs', rfl⟩ :
          ∃ f fs', G.Joins f a u ∧ G.IsWalk (u :: rest') fs' ∧ fs = f :: fs' := by
        cases h.stack_walk with
        | cons hf hfs' => exact ⟨_, _, hf, hfs', rfl⟩
      refine ⟨fs', f :: gs, u, hfs', .cons hf.symm h.out_walk, fun e ↦ ?_, fun v ↦ ?_, ?_, ?_,
        hdone⟩
      · have := h.count e
        rw [count_cons_eq] at this ⊢
        omega
      · have := h.parity v
        omega
      · rw [← h.last_stack, List.getLast?_cons_cons]
      · rw [← h.last_out, List.getLast?_cons_cons]
  · -- An edge `e` at the top `t` is left: use it and push its other end `w`.
    obtain ⟨e, hj, hpos, hr⟩ := exists_of_takeEdge_eq_some hte
    have hstep : eulerStep G.edges (r, t :: rest, out) = (r', w :: t :: rest, out) := by
      simp only [eulerStep, hte]
    rw [hstep]
    have hr' : ∀ e', G.mult r e' = G.mult r' e' + if e' = e then 1 else 0 :=
      fun e' ↦ congrFun hr e'
    refine ⟨⟨e :: fs, gs, a, .cons hj.symm h.stack_walk, h.out_walk, fun e' ↦ ?_, fun v ↦ ?_,
      ?_, h.last_out, fun v hv e' he' ↦ ?_⟩, ?_⟩
    · have h1 := h.count e'
      have h2 := hr' e'
      rw [count_cons_eq]
      omega
    · have h1 := h.parity v
      have h2 : G.degOf (G.mult r) v = G.degOf (G.mult r') v + if G.Incident e v then 1 else 0 := by
        rw [hr, degOf_add, degOf_indicator]
      have h3 := hj.ite_incident hG v
      omega
    · rw [← h.last_stack, List.getLast?_cons_cons]
    · have h1 := h.done v hv e' he'
      have h2 := hr' e'
      omega
    · have hsize : G.size (G.mult r) = G.size (G.mult r') + 1 := by
        rw [hr, size_add, size_indicator]
      simp only [List.length_cons]
      omega

/-- A state with an empty stack is final. -/
theorem eulerStep_iterate_nil (edges : List (ℕ × ℕ)) (k : ℕ) (r out : List ℕ) :
    (eulerStep edges)^[k] (r, [], out) = (r, [], out) :=
  Function.iterate_fixed rfl k

/-- After at least `2 * (remaining size) + (stack length)` steps, the stack is empty and the final
invariant holds. -/
theorem LoopInv.iterate (hG : G.WF) {m : G.Edge → ℕ} {s₀ : ℕ} (k : ℕ) :
    ∀ st : List ℕ × List ℕ × List ℕ, LoopInv m s₀ st →
      2 * G.size (G.mult st.1) + st.2.1.length ≤ k →
      ∃ r out, (eulerStep G.edges)^[k] st = (r, [], out) ∧ ∃ gs, DoneInv m s₀ r out gs := by
  induction k with
  | zero =>
    rintro ⟨r, _ | ⟨t, rest⟩, out⟩ hinv hk
    · exact ⟨r, out, rfl, hinv⟩
    · simp at hk
  | succ k ih =>
    rintro ⟨r, _ | ⟨t, rest⟩, out⟩ hinv hk
    · exact ⟨r, out, eulerStep_iterate_nil _ _ _ _, hinv⟩
    · obtain ⟨fs, gs, a, hrun⟩ := hinv
      obtain ⟨hinv', hμ⟩ := hrun.step hG
      rw [Function.iterate_succ_apply]
      refine ih _ hinv' ?_
      simp only [List.length_cons] at hk
      omega

/-- From the final invariant: every vertex is on the output, and the output uses every edge `e`
exactly `m e` times. -/
theorem DoneInv.spec (hG : G.WF) {m : G.Edge → ℕ} (hm : G.IsTour m) {s₀ : ℕ}
    (hs₀ : s₀ ∈ G.verts) {r out : List ℕ} {gs : List G.Edge} (h : DoneInv m s₀ r out gs) :
    (∀ v ∈ G.verts, v ∈ out) ∧ ∀ e, gs.count e = m e := by
  have hgs : ∀ e x, G.Incident e x → x ∈ out → 0 < m e → e ∈ gs := by
    intro e x hx hxo hpos
    have h0 := h.done x hxo e hx
    have := h.count e
    exact List.count_pos_iff.1 (by omega)
  have hmem : ∀ v ∈ G.verts, v ∈ out := by
    intro v hv
    have key := (hm.2 s₀ hs₀ v hv).iff_of_forall (P := fun x ↦ x ∈ out) fun e he ↦
      ⟨fun h1 ↦ (h.out_walk.ends_mem (hgs e _ (Or.inl rfl) h1 he)).2,
        fun h2 ↦ (h.out_walk.ends_mem (hgs e _ (Or.inr rfl) h2 he)).1⟩
    exact key.1 (List.mem_of_mem_head? h.head)
  refine ⟨hmem, fun e ↦ ?_⟩
  have h0 := h.done _ (hmem _ (hG.fst_mem e)) e (Or.inl rfl)
  have := h.count e
  omega

/-! ### Correctness -/

/-- A closed walk `l = [x₀, …, x_t]` (`x₀ = x_t`, `t ≥ 1`) is `l.dropLast` followed by its first
entry. -/
theorem dropLast_append_take_one {l : List ℕ} (h : l.head? = l.getLast?) (hl : 2 ≤ l.length) :
    l.dropLast ++ l.dropLast.take 1 = l := by
  obtain ⟨x, y, t, rfl⟩ : ∃ x y t, l = x :: y :: t := by
    match l, hl with
    | x :: y :: t, _ => exact ⟨x, y, t, rfl⟩
  have hne : x :: y :: t ≠ [] := List.cons_ne_nil _ _
  have hlast : (x :: y :: t).getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne, List.head?_cons, Option.some.injEq] at h
    exact h.symm
  conv_rhs => rw [← List.dropLast_append_getLast hne, hlast]
  rw [List.dropLast_cons_cons]
  rfl

/-- The output of the loop of `eulerWalk` for a tour: a closed walk from the first vertex, through
every vertex, using every edge `e` exactly `m e` times. -/
theorem exists_eulerWalk_eq (hG : G.WF) (hcard : 2 ≤ G.card) {m : List ℕ}
    (hm : G.IsTour (G.mult m)) :
    ∃ out gs, G.eulerWalk m = out.dropLast ∧ G.IsWalk out gs ∧ (∀ e, gs.count e = G.mult m e) ∧
      out.head? = out.getLast? ∧ (∀ v ∈ G.verts, v ∈ out) ∧ 2 ≤ out.length := by
  obtain ⟨u, v, vs, hverts⟩ : ∃ u v vs, G.verts = u :: v :: vs := by
    unfold card at hcard
    match h : G.verts, hcard with
    | u :: v :: vs, _ => exact ⟨u, v, vs, rfl⟩
  have huv : u ≠ v := by
    have := hG.nodup
    rw [hverts, List.nodup_cons] at this
    exact fun huv ↦ this.1 (huv ▸ List.mem_cons_self)
  have hu : u ∈ G.verts := by simp [hverts]
  have hv : v ∈ G.verts := by simp [hverts]
  set s₀ := G.verts.headD 0 with hs₀def
  have hs₀ : s₀ = u := by simp [hs₀def, hverts]
  have hinit : LoopInv (G.mult m) s₀ (m, [s₀], []) := by
    refine ⟨[], [], s₀, .single s₀, .single s₀, fun e ↦ by simp, fun x ↦ ?_, rfl, rfl,
      fun _ hx ↦ absurd hx List.not_mem_nil⟩
    have heven : G.degOf (G.mult m) x % 2 = 0 := by
      by_cases hx : x ∈ G.verts
      · exact Nat.even_iff.1 (hm.1 x hx)
      · rw [degOf_eq_zero_of_not_mem hG _ hx]
    omega
  obtain ⟨r, out, hfinal, gs, hdone⟩ := LoopInv.iterate hG (2 * m.sum + 1) _ hinit (by
    have := size_mult_le (G := G) m
    simp only [List.length_singleton]
    omega)
  have heq : G.eulerWalk m = out.dropLast := by
    simp only [eulerWalk, ← hs₀def, hfinal]
  obtain ⟨hmem, hcount⟩ := hdone.spec hG hm (hs₀ ▸ hu)
  have hlen : out.length = G.size (G.mult m) + 1 := by
    rw [hdone.out_walk.length_eq, ← size_edgeCount]
    congr 2
    funext e
    exact hcount e
  have hpos : 1 ≤ G.size (G.mult m) := by
    obtain ⟨e, he, -⟩ := (hm.2 u hu v hv).exists_incident_of_ne huv
    exact le_trans he (le_size _ e)
  exact ⟨out, gs, heq, hdone.out_walk, hcount, hdone.head.trans hdone.last.symm, hmem,
    by omega⟩

/-- **Euler's theorem, computably**: for a tour `m` of a well-formed graph with at least two
vertices, `G.eulerWalk m` is a closed walk visiting every vertex. -/
theorem isTourWalk_eulerWalk (hG : G.WF) (hcard : 2 ≤ G.card) {m : List ℕ}
    (hm : G.IsTour (G.mult m)) : G.IsTourWalk (G.eulerWalk m) := by
  obtain ⟨out, gs, heq, hwalk, -, hclosed, hmem, hlen⟩ := exists_eulerWalk_eq hG hcard hm
  have happ := dropLast_append_take_one hclosed hlen
  refine ⟨?_, fun v hv ↦ ?_, ?_⟩
  · rw [heq, ← List.length_pos_iff, List.length_dropLast]
    omega
  · have := hmem v hv
    rw [← happ, List.mem_append] at this
    rw [heq]
    exact this.elim id List.mem_of_mem_take
  · rw [heq, happ]
    exact hwalk.isChain

/-- The closed walk `G.eulerWalk m` has `size m` steps. -/
theorem length_eulerWalk (hG : G.WF) (hcard : 2 ≤ G.card) {m : List ℕ}
    (hm : G.IsTour (G.mult m)) : (G.eulerWalk m).length = G.size (G.mult m) := by
  obtain ⟨out, gs, heq, hwalk, hcount, -, -, -⟩ := exists_eulerWalk_eq hG hcard hm
  rw [heq, List.length_dropLast, hwalk.length_eq, ← size_edgeCount]
  simp only [Nat.add_sub_cancel]
  congr 1
  funext e
  exact hcount e

/-- The closed walk `G.eulerWalk m` traverses every edge `e` exactly `m e` times: the walk
`G.eulerWalk m ++ (G.eulerWalk m).take 1` goes through the edges `es`, with `m e` copies of
`e`. -/
theorem isWalk_eulerWalk (hG : G.WF) (hcard : 2 ≤ G.card) {m : List ℕ}
    (hm : G.IsTour (G.mult m)) :
    ∃ es, G.IsWalk (G.eulerWalk m ++ (G.eulerWalk m).take 1) es ∧
      ∀ e, es.count e = G.mult m e := by
  obtain ⟨out, gs, heq, hwalk, hcount, hclosed, -, hlen⟩ := exists_eulerWalk_eq hG hcard hm
  refine ⟨gs, ?_, hcount⟩
  rw [heq, dropLast_append_take_one hclosed hlen]
  exact hwalk

end MGraph

end GraphicTSP
