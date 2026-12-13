module

public import GraphicTSP.Block.Ears

/-!
# The two stages of ears in a block (§5.6)

The ear procedure of Lemma 5.12 on the subdivided quotient `SQ` of a block (`Block/Ears`),
with the parent `ρ`:

* **Reached lists.** `RInv Q ρ R`: the reached node list `R` has no repetition, lies in `SQ`, is
  closed (with an edge node, both of its ends), is `2`-connected and contains the parent node.
  Adding an ear keeps `RInv` (`RInv.add`) and adds one more edge node than vertex nodes
  (`RInv.count_add`).
* **First stage** (split vertices, data `(v, A, B)`: the vertex and the edges of its two sides):
  `stage1` reaches every split vertex with reached edges on both sides, using at most one ear per
  split vertex (`stage1_spec`).
* **Second stage** (pair vertices, data `(w, C)`: the vertex and its compatible pairs of edge
  nodes): while a pair vertex is unreached, `stage2Loop` proposes a turn at it, `settle` applies
  the three tests (`firing`), extending the proposal back to a prefix of the ears (`extendEar`)
  until no test applies, and appends it with its class (number of new pair nodes, capped at `3`)
  and its mark. The invariant `Good` (every ear `AppOK` after its prefix) is kept
  (`settle_spec`, `SInv.appOK`), and the potential `phi` (`(p + 1)^(c − 1)` per ear of class
  `c`) grows at each append (`phi_lt`), so the fuel `(p + 1)³ + 1` suffices: `stage2_spec`.
* **Counting** (`Good.earcount`): surviving marks (`survB`) are pair vertices keeping exactly a
  compatible pair (`markB`, `Good.surv_le`); with the invariant `3 |L| + 2 s₂ ≤ Σ cls + 3 s`
  (`Good.count_inv`) and `Σ cls ≤ p` (`Good.sum_cls_le`) this gives `3 r₂ ≤ p + 3 t`.
* **Both stages** (`reach`, `reach_spec`): `3 r ≤ 3 s + p + 3 t` for `r` ears.
* **Trees.** `grow` adds vertices along allowed edges (`grow_spec`, `grow_new`,
  `grow_edges_nodup`, `grow_closed`); `spanT` is a spanning tree of the reached vertices other
  than the parent by reached edges avoiding it (`spanT_spec`), and `forestT` attaches the
  unreached vertices to the reached ones (`forestT_spec`), with the `anchor` (root and top) of
  each of its vertices (`anchor_spec`, `anchor_root`).
-/

@[expose] public section

namespace GraphicTSP

namespace Ears

open MGraph

/-! ### Reached lists -/

section Reached

variable {Q : MGraph}

/-- The invariant of a reached node list. -/
structure RInv (Q : MGraph) (ρ : ℕ) (R : List ℕ) : Prop where
  nodup : R.Nodup
  sub : ∀ x ∈ R, x ∈ nodesQ Q
  closed : Closed Q R
  conn2 : Conn2 Q (· ∈ R)
  root : 2 * ρ ∈ R

theorem rInv_single {ρ : ℕ} (hρ : ρ ∈ Q.verts) : RInv Q ρ [2 * ρ] :=
  ⟨List.nodup_singleton _, fun x hx ↦ by
    rw [List.mem_singleton] at hx; exact hx ▸ Ears.mem_nodesQ.2 (Or.inl ⟨ρ, hρ, rfl⟩),
    closed_single ρ, conn2_single _, List.mem_singleton_self _⟩

/-- The nodes of an ear are nodes of `SQ`. -/
theorem IsEar.mem_nodesQ (hQ : Q.WF) {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E)
    {x : ℕ} (hx : x ∈ E) : x ∈ nodesQ Q := by
  obtain ⟨a, I, b, rfl, hI, hc, -⟩ := hE
  have h2 : 2 ≤ (a :: (I ++ [b])).length := by simp
  have := mem_of_isChain_rel (X := fun x ↦ x ∈ nodesQ Q)
    (isChain_rel_of hc fun y hy ↦ ?_) h2 x hx
  · exact this
  · obtain ⟨A, B, hAB⟩ := List.append_of_mem hy
    rcases B with _ | ⟨z, B⟩
    · obtain ⟨A', w, rfl⟩ := A.eq_nil_or_concat.resolve_left (by
        rintro rfl; simp at hAB)
      rw [List.concat_eq_append] at hAB
      have : [w, y] <:+ a :: (I ++ [b]) := ⟨A', by rw [hAB]; simp⟩
      exact (List.isChain_pair.1 (hc.suffix this)).symm.mem_nodesQ hQ
    · have : [y, z] <:+: a :: (I ++ [b]) := ⟨A, B, by rw [hAB]; simp⟩
      exact (List.isChain_pair.1 (hc.infix this)).mem_nodesQ hQ

theorem IsEar.inner_not_mem {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) {x : ℕ}
    (hx : x ∈ inner E) : x ∉ R := by
  obtain ⟨a, I, b, rfl, -, -, -, -, hIR, -⟩ := hE
  rw [inner_eq] at hx
  exact hIR x hx

theorem IsEar.inner_nodup {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) :
    (inner E).Nodup := by
  obtain ⟨a, I, b, rfl, -, -, -, -, -, hnd, -⟩ := hE
  rwa [inner_eq]

/-- A node of an ear outside the reached list is an inner node. -/
theorem IsEar.mem_inner {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) {x : ℕ}
    (hx : x ∈ E) (hxR : x ∉ R) : x ∈ inner E := by
  obtain ⟨a, I, b, rfl, -, -, ha, hb, -⟩ := hE
  rw [inner_eq]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl
  · exact absurd ha hxR
  · exact hx
  · exact absurd hb hxR

theorem IsEar.inner_sub {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) {x : ℕ}
    (hx : x ∈ inner E) : x ∈ E := by
  obtain ⟨a, I, b, rfl, -⟩ := hE
  rw [inner_eq] at hx
  simp [hx]

/-- **Adding an ear keeps the invariant.** -/
theorem RInv.add (hQ : Q.WF) {ρ : ℕ} {R E : List ℕ} (hR : RInv Q ρ R) (hE : IsEar Q R ρ E) :
    RInv Q ρ (R ++ inner E) := by
  obtain ⟨a, I, b, rfl, -⟩ := id hE
  have hE' := hE
  rw [show inner (a :: (I ++ [b])) = I from inner_eq]
  refine ⟨?_, fun x hx ↦ ?_, hE.closed hR.closed, hE.conn2 hR.conn2,
    List.mem_append_left _ hR.root⟩
  · rw [List.nodup_append]
    refine ⟨hR.nodup, hE'.dest.2.2.2.2.2.1, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    exact hE'.dest.2.2.2.2.1 x hy hx
  · rcases List.mem_append.1 hx with hx | hx
    · exact hR.sub x hx
    · exact hE.mem_nodesQ hQ (by simp [hx])

/-- The number of edge nodes of a list. -/
def oddCount (R : List ℕ) : ℕ := R.countP fun x ↦ x % 2 = 1

/-- The number of vertex nodes of a list. -/
def evenCount (R : List ℕ) : ℕ := R.countP fun x ↦ x % 2 = 0

/-- **An ear adds one more edge node than vertex nodes.** -/
theorem RInv.count_add {ρ : ℕ} {R E : List ℕ} (hR : RInv Q ρ R) (hE : IsEar Q R ρ E) :
    oddCount (R ++ inner E) = oddCount R + evenCount (inner E) + 1 ∧
      evenCount (R ++ inner E) = evenCount R + evenCount (inner E) := by
  obtain ⟨a, I, b, rfl, -⟩ := id hE
  rw [inner_eq]
  have hev := hE.ends_even hR.closed
  have := count_inner hE.dest.2.1 hev.1 hev.2
  unfold oddCount evenCount
  rw [List.countP_append, List.countP_append, this]
  omega

end Reached

/-! ### The first stage: split vertices -/

section Stage1

variable (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph) (ρ : ℕ)

theorem headD_mem {l : List ℕ} (h : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => simp

/-- The pairs of edge nodes across the two sides `A`, `B` of a split vertex. -/
def sidePairs (A B : List ℕ) : List (ℕ × ℕ) :=
  A.flatMap fun e ↦ B.map fun e' ↦ (2 * e + 1, 2 * e' + 1)

/-- Some edge of `A` is reached. -/
def hasSide (R A : List ℕ) : Bool := A.any fun e ↦ decide (2 * e + 1 ∈ R)

/-- The end of the edge `e` other than `v`. -/
def otherEnd (e v : ℕ) : ℕ := if (qe Q e).1 = v then (qe Q e).2 else (qe Q e).1

/-- One step of the first stage at the split vertex `(v, A, B)`: if `v` is unreached, an ear
turning at `v` between its sides; if it is reached with one side only, an ear starting along an
edge of the missing side. The state is the reached list and the number of ears. -/
def stage1Step (st : List ℕ × ℕ) (sv : ℕ × List ℕ × List ℕ) : List ℕ × ℕ :=
  if 2 * sv.1 ∈ st.1 then
    if hasSide st.1 sv.2.1 && hasSide st.1 sv.2.2 then st
    else
      let e := if hasSide st.1 sv.2.1 then sv.2.2.headD 0 else sv.2.1.headD 0
      match completeEar P Q st.1 sv.1 e (otherEnd Q e sv.1) with
      | some E => (st.1 ++ inner E, st.2 + 1)
      | none => st
  else
    match turnEar P Q ρ st.1 sv.1 (sidePairs sv.2.1 sv.2.2) with
    | some E => (st.1 ++ inner E, st.2 + 1)
    | none => st

/-- **The first stage** (Lemma 5.20): the reached list and the number of ears. -/
def stage1 (Sd : List (ℕ × List ℕ × List ℕ)) : List ℕ × ℕ :=
  Sd.foldl (stage1Step P Q ρ) ([2 * ρ], 0)

variable {P Q ρ}

/-- The data of a split vertex: not the parent, two disjoint nonempty sides covering its edges. -/
def SOK (Q : MGraph) (ρ : ℕ) (sv : ℕ × List ℕ × List ℕ) : Prop :=
  sv.1 ≠ ρ ∧ sv.1 ∈ Q.verts ∧ sv.2.1 ≠ [] ∧ sv.2.2 ≠ [] ∧
    (∀ e ∈ sv.2.1 ++ sv.2.2, IsEnd Q sv.1 e) ∧ (∀ e, IsEnd Q sv.1 e → e ∈ sv.2.1 ++ sv.2.2) ∧
    sv.2.1.Disjoint sv.2.2

/-- The split vertex is reached with reached edges on both sides. -/
def SDone (R : List ℕ) (sv : ℕ × List ℕ × List ℕ) : Prop :=
  2 * sv.1 ∈ R ∧ (∃ e ∈ sv.2.1, 2 * e + 1 ∈ R) ∧ ∃ e ∈ sv.2.2, 2 * e + 1 ∈ R

theorem SDone.mono {R R' : List ℕ} {sv : ℕ × List ℕ × List ℕ} (h : SDone R sv)
    (hR : ∀ x ∈ R, x ∈ R') : SDone R' sv := by
  obtain ⟨h1, ⟨e, he, h2⟩, ⟨e', he', h3⟩⟩ := h
  exact ⟨hR _ h1, ⟨e, he, hR _ h2⟩, ⟨e', he', hR _ h3⟩⟩

theorem hasSide_iff {R A : List ℕ} : hasSide R A = true ↔ ∃ e ∈ A, 2 * e + 1 ∈ R := by
  simp [hasSide]

theorem mem_fanT_iff {v s : ℕ} : s ∈ fanT Q v ↔ ∃ e, s = 2 * e + 1 ∧ IsEnd Q v e := by
  rw [mem_fanT]
  constructor
  · intro h
    have := sa_odd h
    obtain ⟨e, rfl⟩ : ∃ e, s = 2 * e + 1 := ⟨s / 2, by omega⟩
    exact ⟨e, rfl, sa_vert_edge.1 h⟩
  · rintro ⟨e, rfl, h⟩
    exact sa_vert_edge.2 h

/-- An edge node at a vertex outside a closed list is not in it. -/
theorem not_mem_of_closed {R : List ℕ} {v e : ℕ} (hR : Closed Q R) (hv : 2 * v ∉ R)
    (he : IsEnd Q v e) : 2 * e + 1 ∉ R := fun h ↦ hv (hR e v he h)

theorem sidePairs_spec {Q : MGraph} {sv : ℕ × List ℕ × List ℕ} (h : SOK Q ρ sv) :
    (∀ p ∈ sidePairs sv.2.1 sv.2.2, p.1 ∈ fanT Q sv.1 ∧ p.2 ∈ fanT Q sv.1 ∧ p.1 ≠ p.2) ∧
    ∀ s ∈ fanT Q sv.1, ∀ s' ∈ fanT Q sv.1,
      Relation.EqvGen (fun a b ↦ (a, b) ∈ sidePairs sv.2.1 sv.2.2) s s' := by
  obtain ⟨-, -, hA, hB, hend, hcov, hdis⟩ := h
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · simp only [sidePairs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, he, e', he', rfl⟩ := hp
    refine ⟨mem_fanT_iff.2 ⟨e, rfl, hend e (by simp [he])⟩,
      mem_fanT_iff.2 ⟨e', rfl, hend e' (by simp [he'])⟩, ?_⟩
    intro h
    have : e = e' := by simp only at h; omega
    exact hdis he (this ▸ he')
  · obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ hA
    obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil _ hB
    have hrel : ∀ e ∈ sv.2.1, ∀ e' ∈ sv.2.2,
        (2 * e + 1, 2 * e' + 1) ∈ sidePairs sv.2.1 sv.2.2 := fun e he e' he' ↦ by
      simp only [sidePairs, List.mem_flatMap, List.mem_map]
      exact ⟨e, he, e', he', rfl⟩
    have hto : ∀ s ∈ fanT Q sv.1, Relation.EqvGen (fun a b ↦ (a, b) ∈ sidePairs sv.2.1 sv.2.2)
        s (2 * a₀ + 1) := by
      intro s hs
      obtain ⟨e, rfl, he⟩ := mem_fanT_iff.1 hs
      rcases List.mem_append.1 (hcov e he) with he | he
      · exact (Relation.EqvGen.rel _ _ (hrel e he b₀ hb₀)).trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hrel a₀ ha₀ b₀ hb₀)))
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (hrel a₀ ha₀ e he))
    intro s hs s' hs'
    exact (hto s hs).trans _ _ _ (Relation.EqvGen.symm _ _ (hto s' hs'))

/-- A reached vertex other than the parent has a reached edge. -/
theorem RInv.exists_edge {R : List ℕ} {v : ℕ} (hR : RInv Q ρ R) (hv : 2 * v ∈ R) (hvρ : v ≠ ρ) :
    ∃ e, IsEnd Q v e ∧ 2 * e + 1 ∈ R := by
  obtain ⟨x, hx, hxR⟩ := (hR.conn2.1 _ _ hv hR.root).exists_nbr hv (by omega)
  obtain ⟨e, rfl, he⟩ := mem_fanT_iff.1 (mem_fanT.2 hx)
  exact ⟨e, he, hxR⟩

/-- **One step of the first stage.** -/
theorem stage1Step_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF)
    (hN : Conn2 Q (· ∈ nodesQ Q)) {st : List ℕ × ℕ} {sv : ℕ × List ℕ × List ℕ}
    (hst : RInv Q ρ st.1) (hsv : SOK Q ρ sv) :
    RInv Q ρ (stage1Step P Q ρ st sv).1 ∧ (∀ x ∈ st.1, x ∈ (stage1Step P Q ρ st sv).1) ∧
      SDone (stage1Step P Q ρ st sv).1 sv ∧
      (∃ k ≤ 1, (stage1Step P Q ρ st sv).2 = st.2 + k ∧
        oddCount (stage1Step P Q ρ st sv).1 + evenCount st.1 + k =
          oddCount st.1 + evenCount (stage1Step P Q ρ st sv).1 + 2 * k) := by
  obtain ⟨R, r⟩ := st
  obtain ⟨v, A, B⟩ := sv
  obtain ⟨hvρ, hv, hA, hB, hend, hcov, hdis⟩ := hsv
  simp only at hst hvρ hv hA hB hend hcov hdis ⊢
  have hvN : 2 * v ∈ nodesQ Q := Ears.mem_nodesQ.2 (Or.inl ⟨v, hv, rfl⟩)
  -- the result of adding an ear
  have hadd : ∀ E, IsEar Q R ρ E → RInv Q ρ (R ++ inner E) ∧ (∀ x ∈ R, x ∈ R ++ inner E) ∧
      oddCount (R ++ inner E) + evenCount R + 1 =
        oddCount R + evenCount (R ++ inner E) + 2 * 1 := by
    intro E hE
    have := hst.count_add hE
    exact ⟨hst.add hQ hE, fun x hx ↦ List.mem_append_left _ hx, by omega⟩
  unfold stage1Step
  by_cases hvR : 2 * v ∈ R
  · simp only [hvR, ↓reduceIte]
    by_cases hboth : (hasSide R A && hasSide R B) = true
    · simp only [hboth, ↓reduceIte]
      rw [Bool.and_eq_true, hasSide_iff, hasSide_iff] at hboth
      exact ⟨hst, fun x hx ↦ hx, ⟨hvR, hboth⟩, 0, by omega, by simp⟩
    · simp only [Bool.not_eq_true] at hboth
      simp only [hboth]
      -- the missing side
      obtain ⟨e₀, he₀, he₀R⟩ := hst.exists_edge hvR hvρ
      set e := if hasSide R A = true then B.headD 0 else A.headD 0 with he_def
      have heM : (e ∈ A ∧ hasSide R A = false) ∨ (e ∈ B ∧ hasSide R B = false) := by
        by_cases hsA : hasSide R A = true
        · right
          simp only [he_def, hsA, ↓reduceIte]
          refine ⟨headD_mem hB, ?_⟩
          rw [Bool.and_eq_false_iff] at hboth
          exact hboth.resolve_left (by simp [hsA])
        · left
          simp only [Bool.not_eq_true] at hsA
          refine ⟨?_, hsA⟩
          simp only [he_def, hsA, Bool.false_eq_true, ↓reduceIte]
          exact headD_mem hA
      have heR : 2 * e + 1 ∉ R := by
        rcases heM with ⟨he, hs⟩ | ⟨he, hs⟩
        · intro h; have := hasSide_iff.2 ⟨e, he, h⟩; simp_all
        · intro h; have := hasSide_iff.2 ⟨e, he, h⟩; simp_all
      have hve : IsEnd Q v e := hend e (by rcases heM with ⟨he, -⟩ | ⟨he, -⟩ <;> simp [he])
      have hue : IsEnd Q (otherEnd Q e v) e := by
        unfold otherEnd; split_ifs
        · exact ⟨hve.1, Or.inr rfl⟩
        · exact ⟨hve.1, Or.inl rfl⟩
      have huv : otherEnd Q e v ≠ v := by
        have := (qe_mem hQ hve.1).2.2
        unfold otherEnd; split_ifs with h
        · exact fun h' ↦ this (h.trans h'.symm)
        · exact h
      obtain ⟨E, hE⟩ := completeEar_exists (ρ := ρ) hP hQ hN hvR hst.root (Ne.symm hvρ) hve hue
        huv (hst.sub _ hst.root)
      rw [hE]
      obtain ⟨hEar, E', rfl⟩ := completeEar_spec (ρ := ρ) hP hQ hvR heR hve hue huv hE
      obtain ⟨h1, h2, h3⟩ := hadd _ hEar
      refine ⟨h1, h2, ?_, 1, le_refl _, rfl, h3⟩
      have hein : 2 * e + 1 ∈ R ++ inner (2 * v :: (2 * e + 1) :: E') :=
        List.mem_append_right _ (hEar.mem_inner (by simp) heR)
      have he₀' := hcov e₀ he₀
      refine ⟨List.mem_append_left _ hvR, ?_, ?_⟩
      · rcases heM with ⟨he, hs⟩ | ⟨he, hs⟩
        · exact ⟨e, he, hein⟩
        · rcases List.mem_append.1 he₀' with h | h
          · exact ⟨e₀, h, List.mem_append_left _ he₀R⟩
          · exact absurd (hasSide_iff.2 ⟨e₀, h, he₀R⟩) (by simp [hs])
      · rcases heM with ⟨he, hs⟩ | ⟨he, hs⟩
        · rcases List.mem_append.1 he₀' with h | h
          · exact absurd (hasSide_iff.2 ⟨e₀, h, he₀R⟩) (by simp [hs])
          · exact ⟨e₀, h, List.mem_append_left _ he₀R⟩
        · exact ⟨e, he, hein⟩
  · simp only [hvR, ↓reduceIte]
    obtain ⟨hC, hconn⟩ := sidePairs_spec (ρ := ρ) (Q := Q) (sv := (v, A, B))
      ⟨hvρ, hv, hA, hB, hend, hcov, hdis⟩
    obtain ⟨E, hE⟩ := turnEar_exists hP hQ hN hst.sub hst.nodup hst.root hvR hvN
      (fun p hp ↦ ⟨(hC p hp).1, (hC p hp).2.1⟩) hconn
    rw [hE]
    obtain ⟨hEar, p, hp, hinf⟩ := turnEar_spec hP hQ hvR hC hE
    obtain ⟨h1, h2, h3⟩ := hadd _ hEar
    refine ⟨h1, h2, ?_, 1, le_refl _, rfl, h3⟩
    simp only [sidePairs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨e, he, e', he', rfl⟩ := hp
    have hmem : ∀ x ∈ [2 * e + 1, 2 * v, 2 * e' + 1], x ∉ R → x ∈ R ++ inner E :=
      fun x hx hxR ↦ List.mem_append_right _ (hEar.mem_inner (hinf.subset hx) hxR)
    refine ⟨hmem _ (by simp) hvR, ⟨e, he, hmem _ (by simp) ?_⟩, ⟨e', he', hmem _ (by simp) ?_⟩⟩
    · exact not_mem_of_closed hst.closed hvR (hend e (by simp [he]))
    · exact not_mem_of_closed hst.closed hvR (hend e' (by simp [he']))

/-- **The first stage** (Lemma 5.20): the reached list satisfies the invariant, every split
vertex is reached with reached edges on both sides, and there is at most one ear per split
vertex, each adding one more edge node than vertex nodes. -/
theorem stage1_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF) (hN : Conn2 Q (· ∈ nodesQ Q))
    (hρ : ρ ∈ Q.verts) {Sd : List (ℕ × List ℕ × List ℕ)} (hSd : ∀ sv ∈ Sd, SOK Q ρ sv) :
    RInv Q ρ (stage1 P Q ρ Sd).1 ∧ (∀ sv ∈ Sd, SDone (stage1 P Q ρ Sd).1 sv) ∧
      (stage1 P Q ρ Sd).2 ≤ Sd.length ∧
      oddCount (stage1 P Q ρ Sd).1 + 1 = evenCount (stage1 P Q ρ Sd).1 + (stage1 P Q ρ Sd).2 := by
  suffices h : ∀ (L : List (ℕ × List ℕ × List ℕ)) (st : List ℕ × ℕ), (∀ sv ∈ L, SOK Q ρ sv) →
      RInv Q ρ st.1 → oddCount st.1 + 1 = evenCount st.1 + st.2 →
      RInv Q ρ (L.foldl (stage1Step P Q ρ) st).1 ∧
        (∀ x ∈ st.1, x ∈ (L.foldl (stage1Step P Q ρ) st).1) ∧
        (∀ sv ∈ L, SDone (L.foldl (stage1Step P Q ρ) st).1 sv) ∧
        (L.foldl (stage1Step P Q ρ) st).2 ≤ st.2 + L.length ∧
        oddCount (L.foldl (stage1Step P Q ρ) st).1 + 1 =
          evenCount (L.foldl (stage1Step P Q ρ) st).1 + (L.foldl (stage1Step P Q ρ) st).2 by
    obtain ⟨h1, -, h3, h4, h5⟩ := h Sd ([2 * ρ], 0) hSd (rInv_single hρ)
      (by simp [oddCount, evenCount])
    exact ⟨h1, h3, by rw [stage1]; simpa using h4, h5⟩
  intro L
  induction L with
  | nil => intro st _ hst hc; exact ⟨hst, fun x hx ↦ hx, by simp, by simp, hc⟩
  | cons sv L ih =>
    intro st hL hst hc
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, k, hk, h4, h5⟩ := stage1Step_spec hP hQ hN hst (hL sv (by simp))
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih (stage1Step P Q ρ st sv)
      (fun sv' h ↦ hL sv' (by simp [h])) h1 (by omega)
    refine ⟨g1, fun x hx ↦ g2 x (h2 x hx), ?_, by simp only [List.length_cons]; omega, g5⟩
    intro sv' hsv'
    rcases List.mem_cons.1 hsv' with rfl | hsv'
    · exact h3.mono g2
    · exact g3 sv' hsv'

end Stage1

/-! ### The second stage: pair vertices -/

/-- An ear of the second stage: its nodes, its class (number of new pair vertices, capped at `3`)
and its mark (the node of its turn vertex; meaningful for classes `1` and `2`). -/
structure ERec where
  nodes : List ℕ
  cls : ℕ
  mark : ℕ
  deriving Inhabited

section Stage2

variable (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph) (ρ : ℕ)

/-- The reached list after the ears `L` of the second stage, from `R0`. -/
def reachedOf (R0 : List ℕ) (L : List ERec) : List ℕ := R0 ++ L.flatMap fun e ↦ inner e.nodes

/-- The class of an interior `I`: its number of pair-vertex nodes (of `Pn`), capped at `3`. -/
def clsOf (Pn I : List ℕ) : ℕ := min 3 (I.countP fun x ↦ x ∈ Pn)

/-- **The tests** of the second stage (§5.6) on a proposal `E` of class `c` after the
ears `L` (classes nonincreasing): the length of the prefix to go back to, if a test applies.
(1) An ear of class below `c`: back before the first one. (2) Class `c ≤ 2` with an end marked
by an ear of class `c`: back before the first such ear. (3) Class `1` with both ends marked by
ears of class `2`: back before the first of them. -/
def firing (Pn : List ℕ) (L : List ERec) (E : List ℕ) : Option ℕ :=
  let c := clsOf Pn (inner E)
  let a := E.headD 0
  let b := E.getLastD 0
  if L.any (fun e ↦ decide (e.cls < c)) then some (L.findIdx fun e ↦ decide (e.cls < c))
  else if c ≤ 2 ∧ L.any (fun e ↦ decide (e.cls = c ∧ (e.mark = a ∨ e.mark = b))) = true then
    some (L.findIdx fun e ↦ decide (e.cls = c ∧ (e.mark = a ∨ e.mark = b)))
  else if c = 1 ∧ L.any (fun e ↦ decide (e.cls = 2 ∧ e.mark = a)) = true ∧
      L.any (fun e ↦ decide (e.cls = 2 ∧ e.mark = b)) = true then
    some (L.findIdx fun e ↦ decide (e.cls = 2 ∧ (e.mark = a ∨ e.mark = b)))
  else none

/-- **Settling a proposal**: apply the tests, extending the proposal back to the prefix they
name and discarding the later ears, until no test applies (fuel: one more than the number of
ears). -/
def settle (R0 Pn : List ℕ) : ℕ → List ERec → List ℕ → List ERec × List ℕ
  | 0, L, E => (L, E)
  | f + 1, L, E =>
    match firing Pn L E with
    | none => (L, E)
    | some j =>
      match extendEar P Q ρ (reachedOf R0 L) (reachedOf R0 (L.take j)) E with
      | some E' => settle R0 Pn f (L.take j) E'
      | none => (L, E)

/-- The nodes of the pair vertices. -/
def pnodes (Pd : List (ℕ × List (ℕ × ℕ))) : List ℕ := Pd.map fun d ↦ 2 * d.1

/-- **The second stage loop**: while a pair vertex `d` is unreached, propose a turn at it through
a compatible pair, settle it and append it (with the mark `2 d`). -/
def stage2Loop (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ))) : ℕ → List ERec → List ERec
  | 0, L => L
  | f + 1, L =>
    match Pd.find? (fun d ↦ 2 * d.1 ∉ reachedOf R0 L) with
    | none => L
    | some d =>
      match turnEar P Q ρ (reachedOf R0 L) d.1 d.2 with
      | none => L
      | some E =>
        let LE := settle P Q ρ R0 (pnodes Pd) (L.length + 1) L E
        stage2Loop R0 Pd f (LE.1 ++ [⟨LE.2, clsOf (pnodes Pd) (inner LE.2), 2 * d.1⟩])

/-- **The second stage** (Lemma 5.22), with fuel `(p + 1)³ + 1` for `p` pair vertices. -/
def stage2 (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ))) : List ERec :=
  stage2Loop P Q ρ R0 Pd ((Pd.length + 1) ^ 3 + 1) []

variable {P Q ρ}

/-- The pair vertex `d` turns on `E` through one of its compatible pairs. -/
def HasTurn (E : List ℕ) (d : ℕ × List (ℕ × ℕ)) : Prop :=
  ∃ p ∈ d.2, [p.1, 2 * d.1, p.2] <:+: E ∨ [p.2, 2 * d.1, p.1] <:+: E

/-- The two ends of an ear. -/
def ends (E : List ℕ) : List ℕ := [E.headD 0, E.getLastD 0]

/-- The ear `e` may follow the ears `L` in the second stage. -/
structure AppOK (Q : MGraph) (ρ : ℕ) (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ)))
    (L : List ERec) (e : ERec) : Prop where
  ear : IsEar Q (reachedOf R0 L) ρ e.nodes
  cls : e.cls = clsOf (pnodes Pd) (inner e.nodes)
  pos : 1 ≤ e.cls
  mono : ∀ e' ∈ L, e.cls ≤ e'.cls
  mark : e.cls ≤ 2 → e.mark ∈ inner e.nodes ∧ ∃ d ∈ Pd, e.mark = 2 * d.1 ∧ HasTurn e.nodes d
  kill : ∀ e' ∈ L, e'.cls ≤ 2 → e'.mark ∈ ends e.nodes → e'.cls = 2 ∧ e.cls = 1
  two : e.cls = 1 → ¬((∃ e' ∈ L, e'.cls = 2 ∧ e'.mark = e.nodes.headD 0) ∧
    ∃ e' ∈ L, e'.cls = 2 ∧ e'.mark = e.nodes.getLastD 0)

/-- Every ear of `L` may follow its predecessors. -/
def Good (Q : MGraph) (ρ : ℕ) (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ))) (L : List ERec) :
    Prop :=
  ∀ L₁ e L₂, L = L₁ ++ e :: L₂ → AppOK Q ρ R0 Pd L₁ e

variable {R0 : List ℕ} {Pd : List (ℕ × List (ℕ × ℕ))}

theorem good_nil : Good Q ρ R0 Pd [] := by
  intro L₁ e L₂ h
  exact absurd h.symm (by simp)

theorem good_append_iff {L : List ERec} {e : ERec} :
    Good Q ρ R0 Pd (L ++ [e]) ↔ Good Q ρ R0 Pd L ∧ AppOK Q ρ R0 Pd L e := by
  constructor
  · intro h
    refine ⟨fun L₁ e' L₂ hL ↦ h L₁ e' (L₂ ++ [e]) (by rw [hL]; simp), h L e [] rfl⟩
  · rintro ⟨hL, he⟩ L₁ e' L₂ h
    rcases L₂.eq_nil_or_concat with rfl | ⟨L₂', x, rfl⟩
    · obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
      rw [List.singleton_inj] at h2
      subst h2
      exact he
    · rw [List.concat_eq_append, show L₁ ++ e' :: (L₂' ++ [x]) = (L₁ ++ e' :: L₂') ++ [x] by
        simp] at h
      obtain ⟨h1, -⟩ := List.append_inj' h rfl
      exact hL L₁ e' L₂' h1

theorem Good.take {L : List ERec} (h : Good Q ρ R0 Pd L) (j : ℕ) :
    Good Q ρ R0 Pd (L.take j) := by
  intro L₁ e L₂ hL
  refine h L₁ e (L₂ ++ L.drop j) ?_
  calc L = L.take j ++ L.drop j := (List.take_append_drop j L).symm
    _ = _ := by rw [hL]; simp

theorem Good.app {L : List ERec} (h : Good Q ρ R0 Pd L) {k : ℕ} (hk : k < L.length) :
    AppOK Q ρ R0 Pd (L.take k) L[k] :=
  h _ _ (L.drop (k + 1)) (by simp)

theorem reachedOf_append (L : List ERec) (e : ERec) :
    reachedOf R0 (L ++ [e]) = reachedOf R0 L ++ inner e.nodes := by
  simp [reachedOf]

theorem reachedOf_take_sub (L : List ERec) {j k : ℕ} (hjk : j ≤ k) {x : ℕ}
    (hx : x ∈ reachedOf R0 (L.take j)) : x ∈ reachedOf R0 (L.take k) := by
  unfold reachedOf at *
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ hx
  · refine List.mem_append_right _ ?_
    obtain ⟨e, he, hxe⟩ := List.mem_flatMap.1 hx
    exact List.mem_flatMap.2 ⟨e, (List.take_subset_take_left _ hjk) he, hxe⟩

theorem reachedOf_take_sub' (L : List ERec) (j : ℕ) {x : ℕ}
    (hx : x ∈ reachedOf R0 (L.take j)) : x ∈ reachedOf R0 L := by
  have := reachedOf_take_sub (R0 := R0) L (Nat.le_refl _) (j := j) hx
  by_cases hj : j ≤ L.length
  · have h2 := reachedOf_take_sub (R0 := R0) L hj hx
    rwa [List.take_length] at h2
  · rwa [List.take_of_length_le (by omega)] at this

/-- **The reached list after good ears satisfies the invariant**, and each ear adds one more edge
node than vertex nodes. -/
theorem Good.rinv (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec} (h : Good Q ρ R0 Pd L) :
    RInv Q ρ (reachedOf R0 L) ∧
      oddCount (reachedOf R0 L) + evenCount R0 =
        oddCount R0 + evenCount (reachedOf R0 L) + L.length := by
  induction L using List.reverseRecOn with
  | nil => simp [reachedOf, hR0]
  | append_singleton L e ih =>
    rw [good_append_iff] at h
    obtain ⟨ih1, ih2⟩ := ih h.1
    have := ih1.count_add h.2.ear
    rw [reachedOf_append]
    refine ⟨ih1.add hQ h.2.ear, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega

theorem Good.pairwise {L : List ERec} (h : Good Q ρ R0 Pd L) :
    L.Pairwise fun e e' ↦ e'.cls ≤ e.cls := by
  induction L using List.reverseRecOn with
  | nil => exact List.Pairwise.nil
  | append_singleton L e ih =>
    rw [good_append_iff] at h
    rw [List.pairwise_append]
    exact ⟨ih h.1, List.pairwise_singleton _ _, fun a ha b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; exact h.2.mono a ha⟩

theorem getLastD_mem {l : List ℕ} (h : l ≠ []) : l.getLastD 0 ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]
  exact List.getLast_mem h

theorem mem_ends {E : List ℕ} {m : ℕ} : m ∈ ends E ↔ m = E.headD 0 ∨ m = E.getLastD 0 := by
  simp [ends]

/-- The ends of an ear are reached nodes of the ear. -/
theorem IsEar.ends_mem {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) {m : ℕ}
    (hm : m ∈ ends E) : m ∈ E ∧ m ∈ R := by
  obtain ⟨a, I, b, rfl, -, -, ha, hb, -⟩ := hE
  rw [mem_ends] at hm
  rcases hm with rfl | rfl
  · simpa using ha
  · rw [List.getLastD_eq_getLast?, ← List.cons_append, List.getLast?_concat]
    simpa using hb

theorem IsEar.inner_ne_nil {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) :
    inner E ≠ [] := by
  obtain ⟨a, I, b, rfl, hI, -⟩ := hE
  rwa [inner_eq]

/-- The two ends of an ear are distinct unless it is a cycle through the parent node alone. -/
theorem IsEar.ends_ne {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E)
    (h : E.headD 0 = E.getLastD 0) : ∀ x, x ∈ R ↔ x = 2 * ρ := by
  obtain ⟨a, I, b, rfl, -, -, -, -, -, -, hab⟩ := hE
  rw [List.getLastD_eq_getLast?, ← List.cons_append, List.getLast?_concat] at h
  simp only [Option.getD_some] at h
  rcases hab with hab | ⟨-, h2⟩
  · exact absurd h hab
  · exact h2

theorem countP_add_le {p : ℕ → Bool} {l₁ l₂ ms : List ℕ} (hnd : (l₁ ++ ms).Nodup)
    (hsub : ∀ x ∈ l₁ ++ ms, x ∈ l₂) (hms : ∀ m ∈ ms, p m = true) :
    l₁.countP p + ms.length ≤ l₂.countP p := by
  have := (hnd.subperm hsub).countP_le p
  rwa [List.countP_append, List.countP_eq_length.2 hms] at this

theorem clsOf_le_three (Pn I : List ℕ) : clsOf Pn I ≤ 3 := min_le_left _ _

theorem ERec_cls_le_three {Q : MGraph} {ρ : ℕ} {R0 : List ℕ} {Pd : List (ℕ × List (ℕ × ℕ))}
    {L : List ERec} {e : ERec} (h : AppOK Q ρ R0 Pd L e) : e.cls ≤ 3 := by
  rw [h.cls]; exact clsOf_le_three _ _

/-- What a firing test says. -/
theorem firing_some {Pn : List ℕ} {L : List ERec} {E : List ℕ} {j : ℕ}
    (h : firing Pn L E = some j) :
    ∃ hj : j < L.length,
      L[j].cls < clsOf Pn (inner E) ∨
      (clsOf Pn (inner E) ≤ 2 ∧ L[j].cls = clsOf Pn (inner E) ∧ L[j].mark ∈ ends E) ∨
      (clsOf Pn (inner E) = 1 ∧ L[j].cls = 2 ∧
        ∀ m ∈ ends E, ∃ i, ∃ hi : i < L.length, j ≤ i ∧ L[i].cls = 2 ∧ L[i].mark = m) := by
  unfold firing at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  · obtain rfl := Option.some_inj.1 h
    obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 h1
    have hj := List.findIdx_lt_length_of_exists
      (p := fun e ↦ decide (e.cls < clsOf Pn (inner E))) ⟨x, hx, hx'⟩
    refine ⟨hj, Or.inl ?_⟩
    simpa using List.findIdx_getElem (w := hj)
  · obtain rfl := Option.some_inj.1 h
    obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 h2.2
    have hj := List.findIdx_lt_length_of_exists (p := fun e ↦ decide
      (e.cls = clsOf Pn (inner E) ∧ (e.mark = E.headD 0 ∨ e.mark = E.getLastD 0))) ⟨x, hx, hx'⟩
    refine ⟨hj, Or.inr (Or.inl ⟨h2.1, ?_⟩)⟩
    have := List.findIdx_getElem (w := hj)
    simp only [decide_eq_true_eq] at this
    exact ⟨this.1, mem_ends.2 this.2⟩
  · obtain rfl := Option.some_inj.1 h
    obtain ⟨ea, hea, hea'⟩ := List.any_eq_true.1 h3.2.1
    simp only [decide_eq_true_eq] at hea'
    have hj := List.findIdx_lt_length_of_exists
      (p := fun e ↦ decide (e.cls = 2 ∧ (e.mark = E.headD 0 ∨ e.mark = E.getLastD 0)))
      ⟨ea, hea, by simp [hea']⟩
    refine ⟨hj, Or.inr (Or.inr ⟨h3.1, ?_, ?_⟩)⟩
    · have := List.findIdx_getElem (w := hj)
      simp only [decide_eq_true_eq] at this
      exact this.1
    · intro m hm
      have hex : ∃ e ∈ L, e.cls = 2 ∧ e.mark = m := by
        rcases mem_ends.1 hm with rfl | rfl
        · exact ⟨ea, hea, hea'⟩
        · obtain ⟨eb, heb, heb'⟩ := List.any_eq_true.1 h3.2.2
          simp only [decide_eq_true_eq] at heb'
          exact ⟨eb, heb, heb'⟩
      obtain ⟨e, he, he2, rfl⟩ := hex
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      refine ⟨i, hi, ?_, he2, rfl⟩
      by_contra hlt
      have := List.not_of_lt_findIdx (not_le.1 hlt)
      rcases mem_ends.1 hm with h' | h' <;> simp [he2, h'] at this

/-- What the absence of a firing test says. -/
theorem firing_none {Pn : List ℕ} {L : List ERec} {E : List ℕ} (h : firing Pn L E = none) :
    (∀ e ∈ L, clsOf Pn (inner E) ≤ e.cls) ∧
      (clsOf Pn (inner E) ≤ 2 → ∀ e ∈ L, e.cls = clsOf Pn (inner E) → e.mark ∉ ends E) ∧
      (clsOf Pn (inner E) = 1 → ¬((∃ e ∈ L, e.cls = 2 ∧ e.mark = E.headD 0) ∧
        ∃ e ∈ L, e.cls = 2 ∧ e.mark = E.getLastD 0)) := by
  unfold firing at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, not_lt] at h1
  refine ⟨h1, fun hc e he hce hm ↦ h2 ⟨hc, ?_⟩, fun hc ⟨⟨ea, hea, hea'⟩, eb, heb, heb'⟩ ↦
    h3 ⟨hc, List.any_eq_true.2 ⟨ea, hea, by simp [hea']⟩,
      List.any_eq_true.2 ⟨eb, heb, by simp [heb']⟩⟩⟩
  exact List.any_eq_true.2 ⟨e, he, by simpa [hce] using mem_ends.1 hm⟩

theorem Good.cls_le {L : List ERec} (h : Good Q ρ R0 Pd L) {i k : ℕ} (hi : i < L.length)
    (hk : k < L.length) (hik : i ≤ k) : L[k].cls ≤ L[i].cls := by
  rcases hik.lt_or_eq with hik | rfl
  · exact List.pairwise_iff_getElem.1 h.pairwise i k hi hk hik
  · exact le_rfl

/-- The mark of an ear of class at most `2` is an unreached pair node before it. -/
theorem Good.mark_not_mem {L : List ERec} (h : Good Q ρ R0 Pd L) {i : ℕ} (hi : i < L.length)
    (hc : L[i].cls ≤ 2) {j : ℕ} (hj : j ≤ i) : L[i].mark ∉ reachedOf R0 (L.take j) := by
  have hA := h.app hi
  intro hm
  exact hA.ear.inner_not_mem (hA.mark hc).1 (reachedOf_take_sub L hj hm)

theorem Good.mark_mem_pn {L : List ERec} (h : Good Q ρ R0 Pd L) {i : ℕ} (hi : i < L.length)
    (hc : L[i].cls ≤ 2) : L[i].mark ∈ pnodes Pd := by
  obtain ⟨-, d, hd, he, -⟩ := (h.app hi).mark hc
  exact List.mem_map.2 ⟨d, hd, he.symm⟩

theorem Good.big {L : List ERec} (h : Good Q ρ R0 Pd L) (hR0 : 2 * ρ ∈ R0) (hL : L ≠ []) :
    ∃ x ∈ reachedOf R0 L, x ≠ 2 * ρ := by
  have h0 : 0 < L.length := List.length_pos_iff.2 hL
  have hA := h.app h0
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hA.ear.inner_ne_nil
  refine ⟨x, List.mem_append_right _ (List.mem_flatMap.2 ⟨L[0], List.getElem_mem h0, hx⟩), ?_⟩
  rintro rfl
  exact hA.ear.inner_not_mem hx (List.mem_append_left _ hR0)

/-- The invariant of a proposal for the pair vertex `d` after the ears `L`. -/
structure SInv (Q : MGraph) (ρ : ℕ) (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ)))
    (d : ℕ × List (ℕ × ℕ)) (L : List ERec) (E : List ℕ) : Prop where
  good : Good Q ρ R0 Pd L
  ear : IsEar Q (reachedOf R0 L) ρ E
  turn : HasTurn E d
  mem : d ∈ Pd
  unr : 2 * d.1 ∉ reachedOf R0 L

theorem HasTurn.mono {E E' : List ℕ} {d : ℕ × List (ℕ × ℕ)} (h : HasTurn E d)
    (hE : E <:+: E' ∨ E.reverse <:+: E') : HasTurn E' d := by
  obtain ⟨p, hp, hpE⟩ := h
  refine ⟨p, hp, ?_⟩
  rcases hE with hE | hE
  · exact hpE.imp (·.trans hE) (·.trans hE)
  · rcases hpE with h1 | h1
    · exact Or.inr ((by simpa using h1.reverse : [p.2, 2 * d.1, p.1] <:+: E.reverse).trans hE)
    · exact Or.inl ((by simpa using h1.reverse : [p.1, 2 * d.1, p.2] <:+: E.reverse).trans hE)

theorem HasTurn.mem {E : List ℕ} {d : ℕ × List (ℕ × ℕ)} (h : HasTurn E d) : 2 * d.1 ∈ E := by
  obtain ⟨p, -, h1 | h1⟩ := h <;> exact h1.subset (by simp)

/-- **One test**: the extension of a proposal after a test has a class above every discarded
ear. -/
theorem firing_cls (hR0 : 2 * ρ ∈ R0) {d : ℕ × List (ℕ × ℕ)} {L : List ERec} {E E₁ : List ℕ}
    {j : ℕ} (hI : SInv Q ρ R0 Pd d L E) (hF : firing (pnodes Pd) L E = some j)
    (hin : ∀ x ∈ E, x ∉ reachedOf R0 (L.take j) → x ∈ inner E₁) :
    clsOf (pnodes Pd) (inner E) ≤ clsOf (pnodes Pd) (inner E₁) ∧
      ∀ k (hk : k < L.length), j ≤ k → L[k].cls < clsOf (pnodes Pd) (inner E₁) := by
  set Pn := pnodes Pd
  have hsub : ∀ x ∈ inner E, x ∈ inner E₁ := fun x hx ↦
    hin x (hI.ear.inner_sub hx) fun h ↦ hI.ear.inner_not_mem hx (reachedOf_take_sub' L j h)
  have hnd := hI.ear.inner_nodup
  have hext : ∀ ms : List ℕ, ms.Nodup → (∀ m ∈ ms, m ∈ ends E ∧
      m ∉ reachedOf R0 (L.take j) ∧ m ∈ Pn) →
      (inner E).countP (· ∈ Pn) + ms.length ≤ (inner E₁).countP (· ∈ Pn) := by
    intro ms hms hm
    refine countP_add_le ?_ ?_ fun m h ↦ by simpa using (hm m h).2.2
    · refine List.nodup_append.2 ⟨hnd, hms, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      exact hI.ear.inner_not_mem hx (hI.ear.ends_mem (hm x hy).1).2
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hsub x hx
      · exact hin x (hI.ear.ends_mem (hm x hx).1).1 (hm x hx).2.1
  have hmono : clsOf Pn (inner E) ≤ clsOf Pn (inner E₁) := by
    have := hext [] List.nodup_nil (by simp)
    unfold clsOf
    simp only [List.length_nil, add_zero] at this
    omega
  refine ⟨hmono, ?_⟩
  obtain ⟨hj, h1 | ⟨hc, hcj, hm⟩ | ⟨hc, hcj, hm⟩⟩ := firing_some hF
  · intro k hk hjk
    exact lt_of_le_of_lt (hI.good.cls_le hj hk hjk) (lt_of_lt_of_le h1 hmono)
  · intro k hk hjk
    have h1 := hext [L[j].mark] (List.nodup_singleton _) (by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨hm, hI.good.mark_not_mem hj (by omega) le_rfl, hI.good.mark_mem_pn hj (by omega)⟩)
    have h2 := hI.good.cls_le hj hk hjk
    unfold clsOf at *
    simp only [List.length_singleton] at h1
    omega
  · intro k hk hjk
    have hends : ∀ m ∈ ends E, m ∉ reachedOf R0 (L.take j) ∧ m ∈ Pn := by
      intro m hm'
      obtain ⟨i, hi, hji, hi2, rfl⟩ := hm m hm'
      exact ⟨hI.good.mark_not_mem hi (by omega) hji, hI.good.mark_mem_pn hi (by omega)⟩
    have hab : E.headD 0 ≠ E.getLastD 0 := by
      intro hab
      have ha : E.headD 0 ∈ ends E := mem_ends.2 (Or.inl rfl)
      have := (hI.ear.ends_ne hab _).1 (hI.ear.ends_mem ha).2
      exact (hends _ ha).1 (by rw [this]; exact List.mem_append_left _ hR0)
    have h1 := hext [E.headD 0, E.getLastD 0] (by simpa using hab) (by
      intro m hm'
      have hm'' : m ∈ ends E := by simpa [ends] using hm'
      exact ⟨hm'', hends m hm''⟩)
    have h2 := hI.good.cls_le hj hk hjk
    unfold clsOf at *
    simp only [List.length_cons, List.length_nil] at h1
    omega

/-- The result of settling a proposal for `d` after the ears `L`. -/
def SOut (Q : MGraph) (ρ : ℕ) (R0 : List ℕ) (Pd : List (ℕ × List (ℕ × ℕ)))
    (d : ℕ × List (ℕ × ℕ)) (L : List ERec) (E : List ℕ) (r : List ERec × List ℕ) : Prop :=
  ∃ j, r.1 = L.take j ∧ SInv Q ρ R0 Pd d r.1 r.2 ∧ firing (pnodes Pd) r.1 r.2 = none ∧
    clsOf (pnodes Pd) (inner E) ≤ clsOf (pnodes Pd) (inner r.2) ∧
    ∀ k (hk : k < L.length), j ≤ k → L[k].cls < clsOf (pnodes Pd) (inner r.2)

/-- **Settling** (Lemma 5.21): with enough fuel, a proposal settles to an ear after a prefix
of the ears on which no test applies, of class above every discarded ear. -/
theorem settle_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF) (hR0 : RInv Q ρ R0)
    {d : ℕ × List (ℕ × ℕ)} :
    ∀ (f : ℕ) (L : List ERec) (E : List ℕ), L.length < f → SInv Q ρ R0 Pd d L E →
      SOut Q ρ R0 Pd d L E (settle P Q ρ R0 (pnodes Pd) f L E) := by
  intro f
  induction f with
  | zero => intro L E h; omega
  | succ f ih =>
    intro L E hlen hI
    rw [settle.eq_2]
    cases hF : firing (pnodes Pd) L E with
    | none =>
      exact ⟨L.length, by simp, hI, hF, le_rfl, fun k hk hjk ↦ absurd hk (by omega)⟩
    | some j =>
      obtain ⟨hj, -⟩ := firing_some hF
      have hinv := hI.good.rinv hQ hR0
      have hinvj := (hI.good.take j).rinv hQ hR0
      have hbig := hI.good.big hR0.root (List.ne_nil_of_length_pos (by omega))
      have hsub : ∀ x ∈ reachedOf R0 (L.take j), x ∈ reachedOf R0 L :=
        fun x hx ↦ reachedOf_take_sub' L j hx
      obtain ⟨E₁, hE₁⟩ := extendEar_exists hP hinv.1.nodup hinv.1.conn2 hsub hinvj.1.nodup
        hinvj.1.root hbig hI.ear
      obtain ⟨hear, hinf, hin⟩ := extendEar_spec hP hinv.1.nodup hinv.1.closed hsub hbig hI.ear hE₁
      simp only [hE₁]
      have hI₁ : SInv Q ρ R0 Pd d (L.take j) E₁ :=
        ⟨hI.good.take j, hear, hI.turn.mono hinf, hI.mem, fun h ↦ hI.unr (hsub _ h)⟩
      obtain ⟨hc1, hc2⟩ := firing_cls hR0.root hI hF hin
      obtain ⟨j₂, h1, h2, h3, h4, h5⟩ := ih (L.take j) E₁ (by simp; omega) hI₁
      refine ⟨min j₂ j, by rw [h1, List.take_take], h2, h3, hc1.trans h4, ?_⟩
      intro k hk hjk
      by_cases hkj : j ≤ k
      · exact lt_of_lt_of_le (hc2 k hk hkj) h4
      · have hk' : k < (L.take j).length := by simp; omega
        have := h5 k hk' (by omega)
        simpa [List.getElem_take] using this

/-- An ear that settles after the ears `L` with no test applying may follow them. -/
theorem SInv.appOK {d : ℕ × List (ℕ × ℕ)} {L : List ERec} {E : List ℕ}
    (hI : SInv Q ρ R0 Pd d L E) (hF : firing (pnodes Pd) L E = none) :
    AppOK Q ρ R0 Pd L ⟨E, clsOf (pnodes Pd) (inner E), 2 * d.1⟩ := by
  obtain ⟨h1, h2, h3⟩ := firing_none hF
  have hin : 2 * d.1 ∈ inner E := hI.ear.mem_inner hI.turn.mem hI.unr
  have hpos : 1 ≤ clsOf (pnodes Pd) (inner E) := by
    have : 0 < (inner E).countP (fun x ↦ decide (x ∈ pnodes Pd)) :=
      List.countP_pos_iff.2 ⟨_, hin, by
        simp only [pnodes, List.mem_map, decide_eq_true_eq]; exact ⟨d, hI.mem, rfl⟩⟩
    unfold clsOf; omega
  refine ⟨hI.ear, rfl, hpos, h1, fun _ ↦ ⟨hin, d, hI.mem, rfl, hI.turn⟩, ?_, h3⟩
  intro e' he' hc hm
  have hge := h1 e' he'
  dsimp only
  by_cases heq : e'.cls = clsOf (pnodes Pd) (inner E)
  · exact absurd hm (h2 (by omega) e' he' heq)
  · omega

/-- The data of the pair vertices: each a vertex of `Q` with compatible pairs of distinct edge
nodes at it, connecting all of its edge nodes. -/
def PdOK (Q : MGraph) (Pd : List (ℕ × List (ℕ × ℕ))) : Prop :=
  ∀ d ∈ Pd, d.1 ∈ Q.verts ∧ (∀ p ∈ d.2, p.1 ∈ fanT Q d.1 ∧ p.2 ∈ fanT Q d.1 ∧ p.1 ≠ p.2) ∧
    ∀ s ∈ fanT Q d.1, ∀ s' ∈ fanT Q d.1, Relation.EqvGen (fun a b ↦ (a, b) ∈ d.2) s s'

theorem sum_map_le {α : Type*} {l : List α} {f g : α → ℕ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

theorem countP_le_of_nodup {p : ℕ → Bool} {l Pn : List ℕ} (hl : l.Nodup)
    (hp : ∀ x ∈ l, p x = true → x ∈ Pn) : l.countP p ≤ Pn.length := by
  rw [List.countP_eq_length_filter]
  exact ((hl.filter p).subperm fun x hx ↦
    hp x (List.mem_filter.1 hx).1 (List.mem_filter.1 hx).2).length_le

/-- **The classes sum to at most the number of pair vertices**: each class counts new pair
nodes. -/
theorem Good.sum_cls_le (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec}
    (h : Good Q ρ R0 Pd L) : (L.map ERec.cls).sum ≤ Pd.length := by
  have hnd : (L.flatMap fun e ↦ inner e.nodes).Nodup :=
    (List.nodup_append.1 (h.rinv hQ hR0).1.nodup).2.1
  have h1 : (L.map ERec.cls).sum ≤
      (L.map fun e ↦ (inner e.nodes).countP fun x ↦ decide (x ∈ pnodes Pd)).sum := by
    apply sum_map_le
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rw [(h.app hi).cls]
    exact min_le_right _ _
  have h2 := countP_le_of_nodup (p := fun x ↦ decide (x ∈ pnodes Pd)) hnd
    (fun x _ hx ↦ by simpa using hx)
  rw [List.countP_flatMap] at h2
  have h3 : (pnodes Pd).length = Pd.length := by simp [pnodes]
  exact h1.trans (by simpa [Function.comp_def, h3] using h2)

theorem Good.length_le (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec}
    (h : Good Q ρ R0 Pd L) : L.length ≤ Pd.length := by
  have : (L.map fun _ ↦ 1).sum ≤ (L.map ERec.cls).sum := by
    apply sum_map_le
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact (h.app hi).pos
  have h1 := h.sum_cls_le hQ hR0
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at this
  omega

/-- The potential of the second stage: `(p + 1)^(c - 1)` for an ear of class `c`. -/
def phi (p : ℕ) (L : List ERec) : ℕ := (L.map fun e ↦ (p + 1) ^ (e.cls - 1)).sum

theorem Good.phi_le {L : List ERec} (h : Good Q ρ R0 Pd L) (p : ℕ) :
    phi p L ≤ L.length * (p + 1) ^ 2 := by
  have := List.sum_le_length_nsmul (L.map fun e ↦ (p + 1) ^ (e.cls - 1)) ((p + 1) ^ 2) (by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := ERec_cls_le_three (h.app hi)
    exact Nat.pow_le_pow_right (by omega) (by omega))
  simpa [phi] using this

/-- **The potential grows** when the ears after a prefix are replaced by one ear of a higher
class. -/
theorem phi_lt {p : ℕ} {L : List ERec} {j : ℕ} {x : ERec}
    (hcls : ∀ k (hk : k < L.length), j ≤ k → 1 ≤ L[k].cls ∧ L[k].cls < x.cls)
    (hlen : L.length ≤ p) : phi p L < phi p (L.take j ++ [x]) := by
  have hsplit : phi p L = phi p (L.take j) + phi p (L.drop j) := by
    conv_lhs => rw [← List.take_append_drop j L]
    simp [phi]
  have hx : phi p (L.take j ++ [x]) = phi p (L.take j) + (p + 1) ^ (x.cls - 1) := by
    simp [phi]
  rw [hsplit, hx]
  apply Nat.add_lt_add_left
  have hD : ∀ e ∈ L.drop j, 1 ≤ e.cls ∧ e.cls < x.cls := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_drop_iff_getElem.1 he
    exact hcls (j + i) (by omega) (by omega)
  rcases hd : L.drop j with _ | ⟨e, D⟩
  · simp only [phi, List.map_nil, List.sum_nil]
    positivity
  · have he := hD e (by simp [hd])
    have hle : phi p (L.drop j) ≤ (L.drop j).length * (p + 1) ^ (x.cls - 2) := by
      have := List.sum_le_length_nsmul ((L.drop j).map fun e ↦ (p + 1) ^ (e.cls - 1))
        ((p + 1) ^ (x.cls - 2)) (by
          intro y hy
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
          have := hD e' he'
          exact Nat.pow_le_pow_right (by omega) (by omega))
      simpa [phi] using this
    have hlen' : (L.drop j).length ≤ p := by simp; omega
    have hA : 0 < (p + 1) ^ (x.cls - 2) := by positivity
    have h3 : (p + 1) ^ (x.cls - 1) = (p + 1) * (p + 1) ^ (x.cls - 2) := by
      rw [show x.cls - 1 = x.cls - 2 + 1 by omega, pow_succ, mul_comm]
    rw [← hd, h3]
    calc phi p (L.drop j) ≤ (L.drop j).length * (p + 1) ^ (x.cls - 2) := hle
      _ ≤ p * (p + 1) ^ (x.cls - 2) := Nat.mul_le_mul_right _ hlen'
      _ < (p + 1) * (p + 1) ^ (x.cls - 2) := Nat.mul_lt_mul_of_pos_right (by omega) hA

/-- **The loop of the second stage** (Lemma 5.22): with fuel above the room left for the
potential, it ends with good ears reaching every pair vertex. -/
theorem stage2Loop_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF)
    (hN : Conn2 Q (· ∈ nodesQ Q)) (hR0 : RInv Q ρ R0) (hPd : PdOK Q Pd) :
    ∀ (f : ℕ) (L : List ERec), Good Q ρ R0 Pd L →
      (Pd.length + 1) ^ 3 < phi Pd.length L + f →
      Good Q ρ R0 Pd (stage2Loop P Q ρ R0 Pd f L) ∧
        ∀ d ∈ Pd, 2 * d.1 ∈ reachedOf R0 (stage2Loop P Q ρ R0 Pd f L) := by
  intro f
  induction f with
  | zero =>
    intro L hL hf
    exfalso
    have h1 := hL.phi_le Pd.length
    have h2 := hL.length_le hQ hR0
    have h3 : L.length * (Pd.length + 1) ^ 2 ≤ Pd.length * (Pd.length + 1) ^ 2 :=
      Nat.mul_le_mul_right _ h2
    have h4 : Pd.length * (Pd.length + 1) ^ 2 < (Pd.length + 1) ^ 3 := by
      have : 0 < (Pd.length + 1) ^ 2 := by positivity
      rw [pow_succ]
      nlinarith
    omega
  | succ f ih =>
    intro L hL hf
    rw [stage2Loop.eq_2]
    cases hfd : Pd.find? (fun d ↦ decide (2 * d.1 ∉ reachedOf R0 L)) with
    | none =>
      refine ⟨hL, fun d hd ↦ ?_⟩
      simpa using List.find?_eq_none.1 hfd d hd
    | some d =>
      have hd := List.mem_of_find?_eq_some hfd
      have hdu : 2 * d.1 ∉ reachedOf R0 L := by simpa using List.find?_some hfd
      obtain ⟨hdv, hdC, hdconn⟩ := hPd d hd
      have hinv := (hL.rinv hQ hR0).1
      obtain ⟨E, hE⟩ := turnEar_exists hP hQ hN hinv.sub hinv.nodup hinv.root hdu
        (mem_nodesQ.2 (Or.inl ⟨d.1, hdv, rfl⟩))
        (fun p hp ↦ ⟨(hdC p hp).1, (hdC p hp).2.1⟩) hdconn
      obtain ⟨hear, p, hp, hpE⟩ := turnEar_spec hP hQ hdu hdC hE
      simp only [hE]
      have hI : SInv Q ρ R0 Pd d L E := ⟨hL, hear, ⟨p, hp, Or.inl hpE⟩, hd, hdu⟩
      obtain ⟨j, h1, h2, h3, -, h5⟩ := settle_spec hP hQ hR0 _ L E (Nat.lt_add_one _) hI
      have hgood := good_append_iff.2 ⟨h2.good, h2.appOK h3⟩
      refine ih _ hgood ?_
      have hlt := phi_lt (p := Pd.length) (x := ⟨(settle P Q ρ R0 (pnodes Pd) (L.length + 1) L
        E).2, clsOf (pnodes Pd) (inner (settle P Q ρ R0 (pnodes Pd) (L.length + 1) L E).2),
        2 * d.1⟩) (fun k hk hjk ↦ ⟨(hL.app hk).pos, h5 k hk hjk⟩) (hL.length_le hQ hR0)
      rw [← h1] at hlt
      omega

/-- **The second stage** (Lemma 5.22): good ears reaching every pair vertex. -/
theorem stage2_spec (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF)
    (hN : Conn2 Q (· ∈ nodesQ Q)) (hR0 : RInv Q ρ R0) (hPd : PdOK Q Pd) :
    Good Q ρ R0 Pd (stage2 P Q ρ R0 Pd) ∧
      ∀ d ∈ Pd, 2 * d.1 ∈ reachedOf R0 (stage2 P Q ρ R0 Pd) :=
  stage2Loop_spec hP hQ hN hR0 hPd _ [] good_nil (by simp [phi])

/-! ### Counting the ears of the second stage -/

theorem ear_pred_infix {a b m : ℕ} {I₁ I₂ : List ℕ} :
    ∃ x, [x, m] <:+: a :: ((I₁ ++ m :: I₂) ++ [b]) ∧ ((I₁ = [] ∧ x = a) ∨ x ∈ I₁) := by
  rcases I₁.eq_nil_or_concat with rfl | ⟨I₀, x, rfl⟩
  · exact ⟨a, ⟨[], I₂ ++ [b], by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨x, ⟨a :: I₀, I₂ ++ [b], by simp⟩, Or.inr (by simp)⟩

theorem ear_succ_infix {a b m : ℕ} {I₁ I₂ : List ℕ} :
    ∃ y, [m, y] <:+: a :: ((I₁ ++ m :: I₂) ++ [b]) ∧ ((I₂ = [] ∧ y = b) ∨ y ∈ I₂) := by
  cases I₂ with
  | nil => exact ⟨b, ⟨a :: I₁, [], by simp⟩, Or.inl ⟨rfl, rfl⟩⟩
  | cons y I₂ => exact ⟨y, ⟨a :: I₁, I₂ ++ [b], by simp⟩, Or.inr (by simp)⟩

/-- **An inner edge node of an ear is next to both of its ends on the ear.** -/
theorem IsEar.edge_nbr {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) {e v : ℕ}
    (hx : 2 * e + 1 ∈ inner E) (hv : IsEnd Q v e) :
    [2 * v, 2 * e + 1] <:+: E ∨ [2 * e + 1, 2 * v] <:+: E := by
  obtain ⟨a, I, b, rfl, -, hc, ha, hb, hIR, hnd, hab⟩ := hE
  rw [inner_eq] at hx
  obtain ⟨I₁, I₂, rfl⟩ := List.append_of_mem hx
  obtain ⟨x, hx1, hx'⟩ := ear_pred_infix (a := a) (b := b) (m := 2 * e + 1) (I₁ := I₁) (I₂ := I₂)
  obtain ⟨y, hy1, hy'⟩ := ear_succ_infix (a := a) (b := b) (m := 2 * e + 1) (I₁ := I₁) (I₂ := I₂)
  have hxs : SA Q x (2 * e + 1) := List.isChain_pair.1 (hc.infix hx1)
  have hys : SA Q (2 * e + 1) y := List.isChain_pair.1 (hc.infix hy1)
  obtain ⟨w₁, rfl, he₁⟩ := sa_edge_eq hxs
  obtain ⟨w₂, rfl, he₂⟩ := sa_edge_eq hys.symm
  have hin : ∀ z, z ∈ I₁ ∨ z ∈ I₂ → z ∈ I₁ ++ (2 * e + 1) :: I₂ := by
    rintro z (hz | hz) <;> simp [hz]
  have hne : w₁ ≠ w₂ := by
    rintro rfl
    rcases hx' with ⟨rfl, hxa⟩ | hx' <;> rcases hy' with ⟨rfl, hyb⟩ | hy'
    · rcases hab with hab | ⟨h3, -⟩
      · exact hab (hxa.symm.trans hyb)
      · simp at h3
    · exact hIR _ (hin _ (Or.inr hy')) (hxa ▸ ha)
    · exact hIR _ (hin _ (Or.inl hx')) (hyb ▸ hb)
    · rw [List.nodup_append] at hnd
      exact hnd.2.2 _ hx' _ (List.mem_cons_of_mem _ hy') rfl
  rcases IsEnd.eq_or_eq he₁ he₂ hne hv with rfl | rfl
  · exact Or.inl hx1
  · exact Or.inr hy1

/-- An inner node occurs once on its ear. -/
theorem IsEar.count_one {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E) {u : ℕ}
    (hu : u ∈ inner E) : E.count u = 1 := by
  obtain ⟨a, I, b, rfl, -, -, ha, hb, hIR, hnd, -⟩ := hE
  rw [inner_eq] at hu
  have hau : a ≠ u := fun h ↦ hIR u hu (h ▸ ha)
  have hbu : b ≠ u := fun h ↦ hIR u hu (h ▸ hb)
  simp [List.count_append, hau, hbu, List.count_eq_one_of_mem hnd hu]

theorem IsEar.mem_ends_or_inner {R : List ℕ} {ρ : ℕ} {E : List ℕ} (hE : IsEar Q R ρ E)
    {y : ℕ} (hy : y ∈ E) : y ∈ ends E ∨ y ∈ inner E := by
  obtain ⟨a, I, b, rfl, -⟩ := hE
  rw [inner_eq, mem_ends]
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | hy | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr hy
  · refine Or.inl (Or.inr ?_)
    rw [List.getLastD_eq_getLast?, ← List.cons_append, List.getLast?_concat]
    rfl

theorem split_unique {u : ℕ} :
    ∀ {C D C' D' : List ℕ}, C ++ u :: D = C' ++ u :: D' → u ∉ C → u ∉ C' → C = C' ∧ D = D'
  | [], D, [], D', h, _, _ => by simpa using h
  | [], D, c' :: C', D', h, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | c :: C, D, [], D', h, hC, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hC
  | c :: C, D, c' :: C', D', h, hC, hC' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := split_unique h (fun hu ↦ hC (List.mem_cons_of_mem _ hu))
      (fun hu ↦ hC' (List.mem_cons_of_mem _ hu))
    exact ⟨rfl, rfl⟩

/-- **The neighbors of a node occurring once** on a list are those of any of its triples. -/
theorem nbr_eq {E : List ℕ} {u p q y : ℕ} (hc : E.count u = 1) (h1 : [p, u, q] <:+: E)
    (h2 : [u, y] <:+: E ∨ [y, u] <:+: E) : y = p ∨ y = q := by
  obtain ⟨A, B, hAB⟩ := h1
  have hE1 : E = (A ++ [p]) ++ u :: (q :: B) := by rw [← hAB]; simp
  have hnot : ∀ C D, E = C ++ u :: D → u ∉ C := by
    intro C D h hu
    have h1 := List.count_pos_iff.2 hu
    have : E.count u = C.count u + (D.count u + 1) := by
      rw [h, List.count_append, List.count_cons_self]
    omega
  rcases h2 with ⟨C, D, hCD⟩ | ⟨C, D, hCD⟩
  · have hE2 : E = C ++ u :: (y :: D) := by rw [← hCD]; simp
    obtain ⟨-, h⟩ := split_unique (hE1.symm.trans hE2) (hnot _ _ hE1) (hnot _ _ hE2)
    simp only [List.cons.injEq] at h
    exact Or.inr h.1.symm
  · have hE2 : E = (C ++ [y]) ++ u :: D := by rw [← hCD]; simp
    obtain ⟨h, -⟩ := split_unique (hE1.symm.trans hE2) (hnot _ _ hE1) (hnot _ _ hE2)
    obtain ⟨-, h'⟩ := List.append_inj' h rfl
    exact Or.inl (List.singleton_inj.1 h').symm

theorem eq_of_mem_flatMap {α β : Type*} {L : List α} {f : α → List β}
    (hnd : (L.flatMap f).Nodup) {a b : α} (ha : a ∈ L) (hb : b ∈ L) {y : β} (hya : y ∈ f a)
    (hyb : y ∈ f b) : a = b := by
  induction L with
  | nil => simp at ha
  | cons c L ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨-, hnL, hdisj⟩ := hnd
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd rfl (hdisj y hya y (List.mem_flatMap.2 ⟨b, hb', hyb⟩))
    · exact absurd rfl (hdisj y hyb y (List.mem_flatMap.2 ⟨a, ha', hya⟩))
    · exact ih hnL ha' hb'

theorem nodup_marks {q : ERec → Bool} {L : List ERec}
    (hnd : (L.flatMap fun e ↦ inner e.nodes).Nodup)
    (hm : ∀ e ∈ L, q e = true → e.mark ∈ inner e.nodes) : ((L.filter q).map ERec.mark).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨-, hnL, hdisj⟩ := hnd
    have ih' := ih hnL fun e he hq ↦ hm e (List.mem_cons_of_mem _ he) hq
    rw [List.filter_cons]
    split_ifs with hqa
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ ?_, ih'⟩
      obtain ⟨b, hb, hba⟩ := List.mem_map.1 hmem
      obtain ⟨hbL, hqb⟩ := List.mem_filter.1 hb
      exact hdisj _ (hm a (by simp) hqa) _
        (List.mem_flatMap.2 ⟨b, hbL, hm b (List.mem_cons_of_mem _ hbL) hqb⟩) hba.symm
    · exact ih'

theorem countP_split {α : Type*} (l : List α) (p q : α → Bool) :
    l.countP p = l.countP (fun x ↦ p x && q x) + l.countP (fun x ↦ p x && !q x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases p a <;> cases q a <;> simp <;> omega

/-- The nodes of the ears lie in the reached list. -/
theorem Good.nodes_sub {L : List ERec} (h : Good Q ρ R0 Pd L) {e : ERec} (he : e ∈ L) {y : ℕ}
    (hy : y ∈ e.nodes) : y ∈ reachedOf R0 L := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hA := h.app hk
  by_cases hyR : y ∈ reachedOf R0 (L.take k)
  · exact reachedOf_take_sub' L k hyR
  · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨_, he, hA.ear.mem_inner hy hyR⟩)

/-- An ear of class at most `2` **survives** in `L` if its mark is no end of an ear of `L`. -/
def survB (L : List ERec) (e : ERec) : Bool :=
  decide (e.cls ≤ 2 ∧ ∀ e' ∈ L, e.mark ∉ ends e'.nodes)

/-- The number of surviving ears. -/
def nSurv (L : List ERec) : ℕ := L.countP (survB L)

/-- The number of surviving ears of class `2`. -/
def nSurv2 (L : List ERec) : ℕ := L.countP fun e ↦ survB L e && decide (e.cls = 2)

theorem survB_append {L : List ERec} {e x : ERec} :
    survB (L ++ [e]) x = (survB L x && !decide (x.mark ∈ ends e.nodes)) := by
  rw [Bool.eq_iff_iff]
  simp only [survB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.mem_append, List.mem_singleton, or_imp, forall_and,
    forall_eq]
  tauto

/-- **One ear more**: how the survivors change when an ear `e` follows `L`. -/
theorem Good.count_step (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec} {e : ERec}
    (hL : Good Q ρ R0 Pd L) (he : AppOK Q ρ R0 Pd L e) :
    nSurv (L ++ [e]) + L.countP (fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)) =
        nSurv L + (if e.cls ≤ 2 then 1 else 0) ∧
      nSurv2 (L ++ [e]) + L.countP (fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)) =
        nSurv2 L + (if e.cls = 2 then 1 else 0) ∧
      L.countP (fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)) ≤
        (if e.cls = 1 then 1 else 0) := by
  have hself : survB (L ++ [e]) e = decide (e.cls ≤ 2) := by
    rw [Bool.eq_iff_iff]
    simp only [survB, decide_eq_true_eq, and_iff_left_iff_imp]
    intro hc e' he' hm
    have hR : ∀ y ∈ ends e'.nodes, y ∈ reachedOf R0 L := by
      rcases List.mem_append.1 he' with he' | he'
      · exact fun y hy ↦ hL.nodes_sub he' (by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
          exact ((hL.app hi).ear.ends_mem hy).1)
      · rw [List.mem_singleton] at he'
        subst he'
        exact fun y hy ↦ (he.ear.ends_mem hy).2
    exact he.ear.inner_not_mem (he.mark hc).1 (hR _ hm)
  have hkill : ∀ x ∈ L, survB L x = true → decide (x.mark ∈ ends e.nodes) = true →
      x.cls = 2 ∧ e.cls = 1 := by
    intro x hx hs hkx
    simp only [survB, decide_eq_true_eq] at hs hkx
    exact he.kill x hx hs.1 hkx
  refine ⟨?_, ?_, ?_⟩
  · have e1 : nSurv (L ++ [e]) =
        L.countP (fun x ↦ survB L x && !decide (x.mark ∈ ends e.nodes)) +
          (if e.cls ≤ 2 then 1 else 0) := by
      rw [nSurv, List.countP_append, List.countP_singleton, hself]
      congr 1
      · exact List.countP_congr fun x _ ↦ by rw [survB_append]
      · simp
    have e2 : nSurv L = L.countP (fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)) +
        L.countP (fun x ↦ survB L x && !decide (x.mark ∈ ends e.nodes)) := countP_split _ _ _
    omega
  · have e1 : nSurv2 (L ++ [e]) = L.countP (fun x ↦ (survB L x && decide (x.cls = 2)) &&
        !decide (x.mark ∈ ends e.nodes)) + (if e.cls = 2 then 1 else 0) := by
      rw [nSurv2, List.countP_append, List.countP_singleton, hself]
      congr 1
      · refine List.countP_congr fun x _ ↦ ?_
        rw [survB_append]
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        tauto
      · by_cases h2 : e.cls = 2 <;> simp [h2]
    have e2 : nSurv2 L = L.countP (fun x ↦ (survB L x && decide (x.cls = 2)) &&
          decide (x.mark ∈ ends e.nodes)) +
        L.countP (fun x ↦ (survB L x && decide (x.cls = 2)) && !decide (x.mark ∈ ends e.nodes)) :=
      countP_split _ _ _
    have e3 : L.countP (fun x ↦ (survB L x && decide (x.cls = 2)) &&
        decide (x.mark ∈ ends e.nodes)) =
        L.countP (fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)) := by
      refine List.countP_congr fun x hx ↦ ?_
      simp only [Bool.and_eq_true]
      constructor
      · exact fun h ↦ ⟨h.1.1, h.2⟩
      · exact fun h ↦ ⟨⟨h.1, by simpa using (hkill x hx h.1 h.2).1⟩, h.2⟩
    omega
  · by_cases hc : e.cls = 1
    · simp only [hc, ↓reduceIte]
      rw [List.countP_eq_length_filter, ← List.length_map (f := ERec.mark)]
      have hnd : (L.flatMap fun e ↦ inner e.nodes).Nodup :=
        (List.nodup_append.1 (hL.rinv hQ hR0).1.nodup).2.1
      have hM := nodup_marks (q := fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)) hnd (by
        intro x hx hq
        simp only [Bool.and_eq_true, survB, decide_eq_true_eq] at hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        exact ((hL.app hi).mark hq.1.1).1)
      have hmem : ∀ m ∈ (L.filter fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)).map
          ERec.mark, ∃ x ∈ L, x.cls = 2 ∧ x.mark = m ∧ m ∈ ends e.nodes := by
        intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
        obtain ⟨hxL, hq⟩ := List.mem_filter.1 hx
        simp only [Bool.and_eq_true] at hq
        refine ⟨x, hxL, (hkill x hxL hq.1 hq.2).1, rfl, ?_⟩
        simpa using hq.2
      generalize (L.filter fun x ↦ survB L x && decide (x.mark ∈ ends e.nodes)).map
        ERec.mark = M at hM hmem
      match M, hM, hmem with
      | [], _, _ => simp
      | [_], _, _ => simp
      | m₁ :: m₂ :: M, hM, hmem =>
        exfalso
        obtain ⟨x₁, hx₁, hc₁, rfl, h₁⟩ := hmem m₁ (by simp)
        obtain ⟨x₂, hx₂, hc₂, rfl, h₂⟩ := hmem m₂ (by simp)
        have hne : x₁.mark ≠ x₂.mark := fun h ↦ by simp [h] at hM
        apply he.two hc
        rw [mem_ends] at h₁ h₂
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact (hne (h₁.trans h₂.symm)).elim
        · exact ⟨⟨x₁, hx₁, hc₁, h₁⟩, x₂, hx₂, hc₂, h₂⟩
        · exact ⟨⟨x₂, hx₂, hc₂, h₂⟩, x₁, hx₁, hc₁, h₁⟩
        · exact (hne (h₁.trans h₂.symm)).elim
    · simp only [hc, ↓reduceIte, Nat.le_zero, List.countP_eq_zero]
      intro x hx hq
      simp only [Bool.and_eq_true] at hq
      exact hc (hkill x hx hq.1 hq.2).2

/-- The survivors' invariant: `3 |L| + 2 s₂ ≤ Σ cls + 3 s`. -/
theorem Good.count_inv (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec}
    (h : Good Q ρ R0 Pd L) :
    3 * L.length + 2 * nSurv2 L ≤ (L.map ERec.cls).sum + 3 * nSurv L := by
  induction L using List.reverseRecOn with
  | nil => simp [nSurv, nSurv2]
  | append_singleton L e ih =>
    rw [good_append_iff] at h
    have h0 := ih h.1
    obtain ⟨h1, h2, h3⟩ := h.1.count_step hQ hR0 h.2
    have hc1 := h.2.pos
    have hc3 := ERec_cls_le_three h.2
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    split_ifs at h1 h2 h3 <;> omega

/-- The pair vertex `d` keeps exactly the two edge nodes of one of its compatible pairs in `R`. -/
def markB (Q : MGraph) (R : List ℕ) (d : ℕ × List (ℕ × ℕ)) : Bool :=
  d.2.any fun p ↦ decide (p.1 ∈ R ∧ p.2 ∈ R ∧ ∀ x ∈ fanT Q d.1, x ∈ R → x = p.1 ∨ x = p.2)

/-- **Survivors are marked pair vertices**: the reached edge nodes at the mark of a surviving ear
are exactly the two of its turn. -/
theorem Good.surv_le (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec}
    (h : Good Q ρ R0 Pd L) : nSurv L ≤ (Pd.filter (markB Q (reachedOf R0 L))).length := by
  have hnd : (L.flatMap fun e ↦ inner e.nodes).Nodup :=
    (List.nodup_append.1 (h.rinv hQ hR0).1.nodup).2.1
  have hM := nodup_marks (q := survB L) hnd (by
    intro x hx hq
    simp only [survB, decide_eq_true_eq] at hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ((h.app hi).mark hq.1).1)
  rw [nSurv, List.countP_eq_length_filter, ← List.length_map (f := ERec.mark)]
  refine ((hM.subperm (l₂ := (Pd.filter (markB Q (reachedOf R0 L))).map fun d ↦ 2 * d.1)
    ?_).length_le).trans (by simp)
  intro m hm
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  obtain ⟨hxL, hxs⟩ := List.mem_filter.1 hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxL
  have hA := h.app hk
  simp only [survB, decide_eq_true_eq] at hxs
  obtain ⟨hc, hnot⟩ := hxs
  obtain ⟨hmin, d, hd, hmd, p, hp, hturn⟩ := hA.mark hc
  refine List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, hmd.symm⟩
  rw [hmd] at hmin
  have hsub : ∀ y ∈ [p.1, 2 * d.1, p.2], y ∈ reachedOf R0 L := by
    intro y hy
    refine h.nodes_sub hxL ?_
    rcases hturn with ht | ht
    · exact ht.subset hy
    · exact ht.subset (by simp at hy ⊢; tauto)
  refine List.any_eq_true.2 ⟨p, hp, decide_eq_true ⟨hsub _ (by simp), hsub _ (by simp), ?_⟩⟩
  intro y hy hyR
  obtain ⟨e', rfl, he'⟩ := mem_fanT_iff.1 hy
  rcases List.mem_append.1 hyR with hy0 | hy1
  · exact absurd (List.mem_append_left _ (hR0.closed e' d.1 he' hy0)) (hA.ear.inner_not_mem hmin)
  · obtain ⟨e'', he'', hy''⟩ := List.mem_flatMap.1 hy1
    obtain ⟨k'', hk'', rfl⟩ := List.getElem_of_mem he''
    have hA'' := h.app hk''
    have hnb := hA''.ear.edge_nbr hy'' he'
    have hwin : 2 * d.1 ∈ L[k''].nodes := by
      rcases hnb with h1 | h1 <;> exact h1.subset (by simp)
    rcases hA''.ear.mem_ends_or_inner hwin with hend | hinn
    · exact absurd (by rw [hmd]; exact hend) (hnot _ he'')
    · have heq : L[k''] = L[k] := eq_of_mem_flatMap hnd he'' hxL hinn hmin
      rw [heq] at hnb
      have hcount := hA.ear.count_one hmin
      rcases hturn with ht | ht
      · exact nbr_eq hcount ht hnb
      · rcases nbr_eq hcount ht hnb with h1 | h1
        exacts [Or.inr h1, Or.inl h1]

/-- **The ear count of the second stage** (Lemma 5.23): `3 r₂ ≤ p + 3 t` for `p` pair
vertices of which `t` keep exactly a compatible pair. -/
theorem Good.earcount (hQ : Q.WF) (hR0 : RInv Q ρ R0) {L : List ERec}
    (h : Good Q ρ R0 Pd L) :
    3 * L.length ≤ Pd.length + 3 * (Pd.filter (markB Q (reachedOf R0 L))).length := by
  have h1 := h.count_inv hQ hR0
  have h2 := h.sum_cls_le hQ hR0
  have h3 := h.surv_le hQ hR0
  omega

end Stage2

/-! ### Growing trees -/

section Grow

variable (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek : ℕ → Bool) (X : ℕ → Bool)

/-- One growing step: an allowed edge (index `k < ne`, ends `en k`) from a vertex `a ∈ T` to a
vertex `b ∉ T` with `X b`, as `(k, a, b)`. -/
def growStep (T : List ℕ) : Option (ℕ × ℕ × ℕ) :=
  (List.range ne).findSome? fun k ↦
    if Ek k = true ∧ (en k).1 ∈ T ∧ (en k).2 ∉ T ∧ X (en k).2 = true then
      some (k, (en k).1, (en k).2)
    else if Ek k = true ∧ (en k).2 ∈ T ∧ (en k).1 ∉ T ∧ X (en k).1 = true then
      some (k, (en k).2, (en k).1)
    else none

/-- **Growing** a forest from `T` (fuel `f`): the steps `(k, a, b)`, each adding `b` by the edge
`k` from `a`. -/
def grow : ℕ → List ℕ → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | f + 1, T =>
    match growStep ne en Ek X T with
    | none => []
    | some t => t :: grow f (T ++ [t.2.2])

variable {ne en Ek X}

/-- The edge `k` joins `a` and `b`. -/
def Joins (en : ℕ → ℕ × ℕ) (k a b : ℕ) : Prop := en k = (a, b) ∨ en k = (b, a)

theorem growStep_some {T : List ℕ} {t : ℕ × ℕ × ℕ} (h : growStep ne en Ek X T = some t) :
    t.1 < ne ∧ Ek t.1 = true ∧ Joins en t.1 t.2.1 t.2.2 ∧ t.2.1 ∈ T ∧ t.2.2 ∉ T ∧
      X t.2.2 = true := by
  obtain ⟨k, hk, hk'⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_range] at hk
  split_ifs at hk' with h1 h2
  · obtain rfl := Option.some_inj.1 hk'
    exact ⟨hk, h1.1, Or.inl rfl, h1.2.1, h1.2.2.1, h1.2.2.2⟩
  · obtain rfl := Option.some_inj.1 hk'
    exact ⟨hk, h2.1, Or.inr rfl, h2.2.1, h2.2.2.1, h2.2.2.2⟩

theorem growStep_none {T : List ℕ} (h : growStep ne en Ek X T = none) {k a b : ℕ} (hk : k < ne)
    (hE : Ek k = true) (hj : Joins en k a b) (ha : a ∈ T) (hX : X b = true) : b ∈ T := by
  by_contra hb
  have := List.findSome?_eq_none_iff.1 h k (List.mem_range.2 hk)
  rcases hj with hj | hj <;> rw [hj] at this <;> simp [hE, ha, hb, hX] at this

/-- A step of a growth: an allowed edge from a vertex reached before it to a new vertex. -/
def GStep (ne : ℕ) (en : ℕ → ℕ × ℕ) (Ek X : ℕ → Bool) (T : List ℕ) (F : List (ℕ × ℕ × ℕ))
    (i : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < ne ∧ Ek t.1 = true ∧ Joins en t.1 t.2.1 t.2.2 ∧ t.2.1 ∈ T ++ (F.take i).map (·.2.2) ∧
    t.2.2 ∉ T ++ (F.take i).map (·.2.2) ∧ X t.2.2 = true

theorem grow_spec : ∀ (f : ℕ) (T : List ℕ) (i : ℕ) (t : ℕ × ℕ × ℕ),
    (grow ne en Ek X f T)[i]? = some t → GStep ne en Ek X T (grow ne en Ek X f T) i t := by
  intro f
  induction f with
  | zero => intro T i t h; simp [grow] at h
  | succ f ih =>
    intro T i t h
    cases hs : growStep ne en Ek X T with
    | none => simp [grow, hs] at h
    | some t₀ =>
      have hg : grow ne en Ek X (f + 1) T = t₀ :: grow ne en Ek X f (T ++ [t₀.2.2]) := by
        simp [grow, hs]
      rw [hg] at h ⊢
      cases i with
      | zero =>
        obtain rfl : t₀ = t := by simpa using h
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := growStep_some hs
        simpa [GStep] using ⟨h1, h2, h3, h4, h5, h6⟩
      | succ i =>
        have := ih (T ++ [t₀.2.2]) i t (by simpa using h)
        simp only [GStep, List.take_succ_cons, List.map_cons] at this ⊢
        simpa using this

theorem grow_spec' {f : ℕ} {T : List ℕ} {i : ℕ} (hi : i < (grow ne en Ek X f T).length) :
    GStep ne en Ek X T (grow ne en Ek X f T) i (grow ne en Ek X f T)[i] :=
  grow_spec f T i _ (List.getElem?_eq_getElem hi)

theorem nodup_of_getElem_not_mem_take {l : List ℕ}
    (h : ∀ i (hi : i < l.length), l[i] ∉ l.take i) : l.Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  exact h j hj (heq ▸ List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)

/-- The vertices added by a growth are new and distinct. -/
theorem grow_new (f : ℕ) (T : List ℕ) :
    ((grow ne en Ek X f T).map (·.2.2)).Nodup ∧ ∀ t ∈ grow ne en Ek X f T, t.2.2 ∉ T := by
  refine ⟨nodup_of_getElem_not_mem_take fun i hi ↦ ?_, fun t ht ↦ ?_⟩
  · have := (grow_spec' (f := f) (T := T) (i := i) (by simpa using hi)).2.2.2.2.1
    simp only [List.getElem_map, List.mem_append, not_or] at this ⊢
    rw [← List.map_take]
    exact this.2
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    exact fun h ↦ (grow_spec' hi).2.2.2.2.1 (List.mem_append_left _ h)

/-- **With enough fuel, a growth stops only when no step applies.** -/
theorem grow_done {U : List ℕ} (hXU : ∀ b, X b = true → b ∈ U) :
    ∀ (f : ℕ) (T : List ℕ), U.countP (fun b ↦ decide (b ∉ T)) < f →
      growStep ne en Ek X (T ++ (grow ne en Ek X f T).map (·.2.2)) = none := by
  intro f
  induction f with
  | zero => intro T h; omega
  | succ f ih =>
    intro T hf
    simp only [grow]
    cases hs : growStep ne en Ek X T with
    | none => simpa using hs
    | some t =>
      obtain ⟨-, -, -, -, hb, hX⟩ := growStep_some hs
      simp only [List.map_cons]
      rw [show T ++ t.2.2 :: (grow ne en Ek X f (T ++ [t.2.2])).map (·.2.2) =
        (T ++ [t.2.2]) ++ (grow ne en Ek X f (T ++ [t.2.2])).map (·.2.2) by simp]
      refine ih _ ?_
      have hlt : U.countP (fun b ↦ decide (b ∉ T ++ [t.2.2])) <
          U.countP (fun b ↦ decide (b ∉ T)) := by
        have h1 : U.countP (fun b ↦ decide (b ∉ T ++ [t.2.2])) + 1 ≤
            U.countP (fun b ↦ decide (b ∉ T)) := by
          have := countP_split U (fun b ↦ decide (b ∉ T)) (fun b ↦ decide (b = t.2.2))
          have h2 : U.countP (fun b ↦ decide (b ∉ T) && !decide (b = t.2.2)) =
              U.countP (fun b ↦ decide (b ∉ T ++ [t.2.2])) := by
            refine List.countP_congr fun b _ ↦ ?_
            simp
          have h3 : 0 < U.countP (fun b ↦ decide (b ∉ T) && decide (b = t.2.2)) :=
            List.countP_pos_iff.2 ⟨t.2.2, hXU _ hX, by simp [hb]⟩
          omega
        omega
      omega

/-- **The grown set is closed**: after a finished growth, an allowed edge from the grown set leads
into it, unless its other end fails `X`. -/
theorem grow_closed {U : List ℕ} (hXU : ∀ b, X b = true → b ∈ U) (T : List ℕ) {f : ℕ}
    (hf : U.length < f) {k a b : ℕ} (hk : k < ne) (hE : Ek k = true) (hj : Joins en k a b)
    (ha : a ∈ T ++ (grow ne en Ek X f T).map (·.2.2)) (hX : X b = true) :
    b ∈ T ++ (grow ne en Ek X f T).map (·.2.2) :=
  growStep_none (grow_done hXU f T (lt_of_le_of_lt (List.countP_le_length) hf)) hk hE hj ha hX

/-- The edges of a growth are distinct. -/
theorem grow_edges_nodup (f : ℕ) (T : List ℕ) : ((grow ne en Ek X f T).map (·.1)).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij heq
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map] at heq
  obtain ⟨-, -, hJi, hai, -, -⟩ := grow_spec' (ne := ne) (en := en) (Ek := Ek) (X := X) hi
  obtain ⟨-, -, hJj, -, hbj, -⟩ := grow_spec' (ne := ne) (en := en) (Ek := Ek) (X := X) hj
  rw [← heq] at hJj
  have hmem : ∀ x, x = (grow ne en Ek X f T)[i].2.1 ∨ x = (grow ne en Ek X f T)[i].2.2 →
      x ∈ T ++ ((grow ne en Ek X f T).take j).map (·.2.2) := by
    rintro x (rfl | rfl)
    · rcases List.mem_append.1 hai with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ ((List.map_subset _ (List.take_subset_take_left _
          (by omega))) h)
    · refine List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_iff_getElem.2
        ⟨i, by simp; omega, by simp⟩, rfl⟩)
  apply hbj
  apply hmem
  rcases hJi with h1 | h1 <;> rcases hJj with h2 | h2 <;> rw [h1] at h2 <;>
    simp only [Prod.mk.injEq] at h2 <;> tauto

end Grow

/-! ### Anchors of a forest -/

section Anchors

variable (T0 : List ℕ) (F : List (ℕ × ℕ × ℕ))

/-- The anchor of `v` in the forest `F` grown from `T0` (fuel `f`): the vertex of `T0` at the
root of its tree, and the vertex of its tree next to the root. -/
def anchorF : ℕ → ℕ → ℕ × ℕ
  | 0, v => (0, v)
  | f + 1, v =>
    match F.find? (fun t ↦ t.2.2 == v) with
    | none => (0, v)
    | some t => if t.2.1 ∈ T0 then (t.2.1, v) else anchorF f t.2.1

/-- The anchor of `v` in the forest `F`. -/
def anchor (v : ℕ) : ℕ × ℕ := anchorF T0 F F.length v

variable {T0 F}

theorem find_new (hnd : (F.map (·.2.2)).Nodup) {i : ℕ} (hi : i < F.length) :
    F.find? (fun t ↦ t.2.2 == F[i].2.2) = some F[i] := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hji ↦ ?_⟩
  have := (List.Nodup.getElem_inj_iff hnd (i := j) (j := i) (hi := by simp; omega)
    (hj := by simpa using hi)).not.2 (by omega)
  simpa using this

/-- The anchor does not depend on the fuel once it exceeds the position. -/
theorem anchorF_eq (hnd : (F.map (·.2.2)).Nodup) :
    ∀ i (hi : i < F.length) f, i < f →
      anchorF T0 F f F[i].2.2 = if F[i].2.1 ∈ T0 then (F[i].2.1, F[i].2.2)
        else anchorF T0 F (f - 1) F[i].2.1 := by
  intro i hi f hf
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  rw [anchorF, find_new hnd hi]
  simp

theorem anchorF_fuel (hnd : (F.map (·.2.2)).Nodup)
    (hpar : ∀ i (hi : i < F.length), F[i].2.1 ∈ T0 ∨ F[i].2.1 ∈ (F.take i).map (·.2.2)) :
    ∀ i (hi : i < F.length) f f', i < f → i < f' →
      anchorF T0 F f F[i].2.2 = anchorF T0 F f' F[i].2.2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi f f' hf hf'
    rw [anchorF_eq hnd i hi f hf, anchorF_eq hnd i hi f' hf']
    split_ifs with h
    · rfl
    · obtain ⟨t, ht, hta⟩ := List.mem_map.1 ((hpar i hi).resolve_left h)
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      simp only [List.length_take] at hj
      rw [List.getElem_take] at hta
      rw [← hta]
      exact ih j (by omega) (by omega) _ _ (by omega) (by omega)

/-- **The anchors of a forest**: a vertex attached to `T0` is its own top; otherwise it has the
anchor of its parent, which comes earlier. -/
theorem anchor_spec (hnd : (F.map (·.2.2)).Nodup)
    (hpar : ∀ i (hi : i < F.length), F[i].2.1 ∈ T0 ∨ F[i].2.1 ∈ (F.take i).map (·.2.2))
    {i : ℕ} (hi : i < F.length) :
    (F[i].2.1 ∈ T0 ∧ anchor T0 F F[i].2.2 = (F[i].2.1, F[i].2.2)) ∨
      (F[i].2.1 ∉ T0 ∧ ∃ j, ∃ hj : j < i, F[j].2.2 = F[i].2.1 ∧
        anchor T0 F F[j].2.2 = anchor T0 F F[i].2.2) := by
  unfold anchor
  rw [anchorF_eq hnd i hi _ hi]
  by_cases h : F[i].2.1 ∈ T0
  · exact Or.inl ⟨h, by simp [h]⟩
  · refine Or.inr ⟨h, ?_⟩
    obtain ⟨t, ht, hta⟩ := List.mem_map.1 ((hpar i hi).resolve_left h)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    simp only [List.length_take] at hj
    rw [List.getElem_take] at hta
    refine ⟨j, by omega, hta, ?_⟩
    simp only [h, ↓reduceIte]
    rw [← hta]
    exact anchorF_fuel hnd hpar j (by omega) _ _ (by omega) (by omega)

/-- The root of every anchor lies in `T0`. -/
theorem anchor_root (hnd : (F.map (·.2.2)).Nodup)
    (hpar : ∀ i (hi : i < F.length), F[i].2.1 ∈ T0 ∨ F[i].2.1 ∈ (F.take i).map (·.2.2)) :
    ∀ i (hi : i < F.length), (anchor T0 F F[i].2.2).1 ∈ T0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases anchor_spec hnd hpar hi with ⟨h, h'⟩ | ⟨-, j, hj, -, h'⟩
    · rw [h']; exact h
    · rw [← h']; exact ih j hj _

end Anchors

/-! ### The trees of a block -/

section Trees

variable (Q : MGraph) (ρ : ℕ)

/-- The reached vertices other than the parent. -/
def kidsOf (R : List ℕ) : List ℕ := Q.verts.filter fun v ↦ decide (2 * v ∈ R ∧ v ≠ ρ)

/-- The allowed edges of the spanning tree: reached edges avoiding the parent. -/
def spanEk (R : List ℕ) (k : ℕ) : Bool := decide (2 * k + 1 ∈ R ∧ (qe Q k).1 ≠ ρ ∧ (qe Q k).2 ≠ ρ)

/-- The vertices of the spanning tree: reached vertices other than the parent. -/
def spanX (R : List ℕ) (b : ℕ) : Bool := decide (2 * b ∈ R ∧ b ≠ ρ)

/-- **The spanning tree** of the reached vertices other than the parent, by reached edges avoiding
the parent, grown from the first of them. -/
def spanT (R : List ℕ) : List (ℕ × ℕ × ℕ) :=
  grow Q.edges.length (qe Q) (spanEk Q ρ R) (spanX ρ R) (Q.verts.length + 1)
    [(kidsOf Q ρ R).headD 0]

/-- The reached vertices. -/
def reachedV (R : List ℕ) : List ℕ := Q.verts.filter fun v ↦ decide (2 * v ∈ R)

/-- The vertices of the forest: unreached vertices. -/
def forestX (R : List ℕ) (b : ℕ) : Bool := decide (b ∈ Q.verts ∧ 2 * b ∉ R)

/-- **The forest of the unreached vertices** (§5.7), grown from the reached ones by
any edges. -/
def forestT (R : List ℕ) : List (ℕ × ℕ × ℕ) :=
  grow Q.edges.length (qe Q) (fun _ ↦ true) (forestX Q R) (Q.verts.length + 1) (reachedV Q R)

variable {Q ρ}

theorem joins_of_isEnd {k a b : ℕ} (ha : IsEnd Q a k) (hb : IsEnd Q b k) (hab : a ≠ b) :
    Joins (qe Q) k a b := by
  obtain ⟨-, ha⟩ := ha
  obtain ⟨-, hb⟩ := hb
  unfold Joins
  generalize qe Q k = p at ha hb ⊢
  obtain ⟨x, y⟩ := p
  simp only [Prod.mk.injEq] at ha hb ⊢
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact absurd rfl hab
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hab

theorem isEnd_of_joins {k a b : ℕ} (hk : k < Q.edges.length) (h : Joins (qe Q) k a b) :
    IsEnd Q a k ∧ IsEnd Q b k := by
  rcases h with h | h <;> simp [IsEnd, hk, h]

theorem mem_verts_of_two_mem {R : List ℕ} (hR : ∀ x ∈ R, x ∈ nodesQ Q) {v : ℕ}
    (hv : 2 * v ∈ R) : v ∈ Q.verts := by
  rcases mem_nodesQ.1 (hR _ hv) with ⟨w, hw, h⟩ | ⟨e, -, h⟩
  · obtain rfl : v = w := by omega
    exact hw
  · omega

/-- **The spanning tree** (§5.7): its steps join reached vertices other than the
parent by reached edges, and it reaches all of them from the first one. -/
theorem spanT_spec (hQ : Q.WF) {R : List ℕ} (hR : RInv Q ρ R) (hne : kidsOf Q ρ R ≠ []) :
    (∀ v ∈ kidsOf Q ρ R, v ∈ (kidsOf Q ρ R).headD 0 :: (spanT Q ρ R).map (·.2.2)) ∧
      (spanT Q ρ R).length + 1 = (kidsOf Q ρ R).length := by
  unfold spanT
  generalize hu : (kidsOf Q ρ R).headD 0 = u₀
  have hu₀ : u₀ ∈ kidsOf Q ρ R := hu ▸ headD_mem hne
  set S := grow Q.edges.length (qe Q) (spanEk Q ρ R) (spanX ρ R) (Q.verts.length + 1) [u₀]
    with hS
  have hu₀' : 2 * u₀ ∈ R ∧ u₀ ≠ ρ := by simpa [kidsOf] using (List.mem_filter.1 hu₀).2
  have hXU : ∀ b, spanX ρ R b = true → b ∈ Q.verts := fun b hb ↦
    mem_verts_of_two_mem hR.sub (show 2 * b ∈ R ∧ b ≠ ρ by simpa [spanX] using hb).1
  have hcl : ∀ {k a b : ℕ}, k < Q.edges.length → spanEk Q ρ R k = true → Joins (qe Q) k a b →
      a ∈ u₀ :: S.map (·.2.2) → spanX ρ R b = true → b ∈ u₀ :: S.map (·.2.2) :=
    fun hk hE hj ha hX ↦ grow_closed (U := Q.verts) hXU [u₀] (by omega) hk hE hj ha hX
  have hcomp : ∀ v ∈ kidsOf Q ρ R, v ∈ u₀ :: S.map (·.2.2) := by
    intro v hv
    have hv' : 2 * v ∈ R ∧ v ≠ ρ := by simpa [kidsOf] using (List.mem_filter.1 hv).2
    have hL := hR.conn2.2 (2 * ρ) _ _ ⟨hu₀'.1, by omega⟩ ⟨hv'.1, by omega⟩
    suffices h : ∀ x, Lk Q (del (· ∈ R) (2 * ρ)) (2 * u₀) x →
        (∀ w, x = 2 * w → w ∈ u₀ :: S.map (·.2.2)) ∧
          (∀ k w, x = 2 * k + 1 → IsEnd Q w k → w ≠ ρ → w ∈ u₀ :: S.map (·.2.2)) from
      (h _ hL).1 v rfl
    intro x hx
    induction hx with
    | refl =>
      refine ⟨fun w hw ↦ ?_, fun k w hk ↦ absurd hk (by omega)⟩
      obtain rfl : w = u₀ := by omega
      exact List.mem_cons_self
    | tail _ hyz ih =>
      obtain ⟨⟨hy, hyρ⟩, ⟨hz, hzρ⟩, hs⟩ := hyz
      obtain ⟨k, a, ha, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := sa_iff.1 hs
      · refine ⟨fun w hw ↦ absurd hw (by omega), fun k' w hk' hw hwρ ↦ ?_⟩
        have hkk : k' = k := by omega
        rw [hkk] at hw
        by_cases hwa : w = a
        · rw [hwa]; exact ih.1 a rfl
        · have haρ : a ≠ ρ := fun h ↦ hyρ (by rw [h])
          have hj := joins_of_isEnd ha hw (Ne.symm hwa)
          have hE : spanEk Q ρ R k = true := by
            simp only [spanEk, decide_eq_true_eq]
            rcases hj with h | h <;> rw [h]
            · exact ⟨hz, haρ, hwρ⟩
            · exact ⟨hz, hwρ, haρ⟩
          exact hcl ha.lt hE hj (ih.1 a rfl) (by simp [spanX, hR.closed k w hw hz, hwρ])
      · refine ⟨fun w hw ↦ ?_, fun k' w hk' ↦ absurd hk' (by omega)⟩
        obtain rfl : w = a := by omega
        exact ih.2 k w rfl ha (fun h ↦ hzρ (by rw [h]))
  refine ⟨hcomp, ?_⟩
  obtain ⟨hnd, hnew⟩ := grow_new (ne := Q.edges.length) (en := qe Q) (Ek := spanEk Q ρ R)
    (X := spanX ρ R) (Q.verts.length + 1) [u₀]
  have hnd' : (u₀ :: S.map (·.2.2)).Nodup := by
    refine List.nodup_cons.2 ⟨fun h ↦ ?_, hnd⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
    exact hnew t ht (by simp)
  have hsub : ∀ x ∈ u₀ :: S.map (·.2.2), x ∈ kidsOf Q ρ R := by
    intro x hx
    rcases List.mem_cons.1 hx with h | hx
    · rw [h]; exact hu₀
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      have hX := (grow_spec' (ne := Q.edges.length) (en := qe Q) (Ek := spanEk Q ρ R)
        (X := spanX ρ R) hi).2.2.2.2.2
      have hX' : 2 * S[i].2.2 ∈ R ∧ S[i].2.2 ≠ ρ := by simpa [spanX] using hX
      exact List.mem_filter.2 ⟨mem_verts_of_two_mem hR.sub hX'.1, by simpa using hX'⟩
  have hperm : (u₀ :: S.map (·.2.2)).Perm (kidsOf Q ρ R) :=
    (List.perm_ext_iff_of_nodup hnd' (hQ.1.filter _)).2 fun x ↦ ⟨hsub x, hcomp x⟩
  simpa using hperm.length_eq

/-- **The forest** (§5.7): every unreached vertex is added. -/
theorem forestT_spec (hQ : Q.WF) (hc : Q.IsConnected) {R : List ℕ} (hR : RInv Q ρ R) {v : ℕ}
    (hv : v ∈ Q.verts) (hvR : 2 * v ∉ R) : v ∈ (forestT Q R).map (·.2.2) := by
  have hρ : ρ ∈ Q.verts := mem_verts_of_two_mem hR.sub hR.root
  have hXU : ∀ b, forestX Q R b = true → b ∈ Q.verts := fun b hb ↦
    (by simpa [forestX] using hb : b ∈ Q.verts ∧ 2 * b ∉ R).1
  set T' := reachedV Q R ++ (forestT Q R).map (·.2.2)
  have hcl : ∀ a b k, k < Q.edges.length → Joins (qe Q) k a b → a ∈ T' → b ∈ T' := by
    intro a b k hk hj ha
    have hb : b ∈ Q.verts := by
      have hmem := hQ.2 _ (List.getElem_mem hk)
      have hqe : qe Q k = Q.edges[k] := List.getD_eq_getElem _ _ hk
      rcases hj with h | h <;> rw [hqe] at h <;> rw [h] at hmem
      · exact hmem.2.1
      · exact hmem.1
    by_cases hbR : 2 * b ∈ R
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨hb, by simpa using hbR⟩)
    · exact grow_closed (U := Q.verts) hXU _ (by omega) hk rfl hj ha
        (by simp [forestX, hb, hbR])
  have hlink : ∀ u w, Q.Linked (fun _ ↦ True) u w → (u ∈ T' ↔ w ∈ T') := by
    intro u w h
    induction h with
    | rel a b hab =>
      obtain ⟨e, -, he⟩ := hab
      have hj : Joins (qe Q) e.val a b := Or.inl (by
        change Q.edges.getD e.val (0, 0) = (a, b)
        rw [List.getD_eq_getElem _ _ e.isLt]
        exact he)
      exact ⟨hcl a b e.val e.isLt hj, hcl b a e.val e.isLt (by
        rcases hj with h | h
        · exact Or.inr h
        · exact Or.inl h)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hρT : ρ ∈ T' := List.mem_append_left _ (List.mem_filter.2 ⟨hρ, by simpa using hR.root⟩)
  have hvT := (hlink v ρ (hc v hv ρ hρ)).2 hρT
  rcases List.mem_append.1 hvT with h | h
  · exact absurd (by simpa using (List.mem_filter.1 h).2) hvR
  · exact h

end Trees

/-! ### Both stages -/

/-- **The ears of a block** (Lemma 5.24): the first stage on the split data `Sd`, then the
second stage on the pair data `Pd`; the reached list and the number of ears. -/
def reach (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph) (ρ : ℕ)
    (Sd : List (ℕ × List ℕ × List ℕ)) (Pd : List (ℕ × List (ℕ × ℕ))) : List ℕ × ℕ :=
  let s1 := stage1 P Q ρ Sd
  let L := stage2 P Q ρ s1.1 Pd
  (reachedOf s1.1 L, s1.2 + L.length)

theorem reach_nil (P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))) (Q : MGraph)
    (ρ : ℕ) : reach P Q ρ [] [] = ([2 * ρ], 0) := by
  simp [reach, stage1, stage2, stage2Loop, reachedOf]

/-- **The two stages** (Lemma 5.24): the reached list satisfies the invariant, reaches every
split vertex with edges on both sides and every pair vertex, has one more edge node than vertex
nodes per ear, and `3 r ≤ 3 s + p + 3 t` for `r` ears, `s` split and `p` pair vertices of which
`t` keep exactly a compatible pair. -/
theorem reach_spec {P : MGraph × List ℕ × List ℕ → Option (List (List ℕ))} {Q : MGraph}
    {ρ : ℕ} (hP : IsDisjointPathsAlg 2 P) (hQ : Q.WF) {Sd : List (ℕ × List ℕ × List ℕ)}
    {Pd : List (ℕ × List (ℕ × ℕ))}
    (hN : Conn2 Q (· ∈ nodesQ Q) ∨ (Sd = [] ∧ Pd = [])) (hρ : ρ ∈ Q.verts)
    (hSd : ∀ sv ∈ Sd, SOK Q ρ sv) (hPd : PdOK Q Pd) :
    RInv Q ρ (reach P Q ρ Sd Pd).1 ∧ (∀ sv ∈ Sd, SDone (reach P Q ρ Sd Pd).1 sv) ∧
      (∀ d ∈ Pd, 2 * d.1 ∈ (reach P Q ρ Sd Pd).1) ∧
      oddCount (reach P Q ρ Sd Pd).1 + 1 =
        evenCount (reach P Q ρ Sd Pd).1 + (reach P Q ρ Sd Pd).2 ∧
      3 * (reach P Q ρ Sd Pd).2 ≤
        3 * Sd.length + Pd.length + 3 * (Pd.filter (markB Q (reach P Q ρ Sd Pd).1)).length := by
  rcases hN with hN | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2, h3, h4⟩ := stage1_spec hP hQ hN hρ hSd
    obtain ⟨hg, hall⟩ := stage2_spec hP hQ hN h1 hPd
    obtain ⟨hinv, hcount⟩ := hg.rinv hQ h1
    have hec := hg.earcount hQ h1
    refine ⟨hinv, fun sv hsv ↦ (h2 sv hsv).mono fun x hx ↦ List.mem_append_left _ hx, hall,
      ?_, ?_⟩
    · simp only [reach]
      omega
    · simp only [reach]
      omega
  · rw [reach_nil]
    refine ⟨rInv_single hρ, by simp, by simp, ?_, by simp⟩
    simp [oddCount, evenCount]

end Ears

end GraphicTSP
