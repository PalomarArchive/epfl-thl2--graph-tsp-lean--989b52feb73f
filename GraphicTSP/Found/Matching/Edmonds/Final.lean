module

public import GraphicTSP.Found.Matching.Edmonds.Inv

/-!
# The final expansion and the certificate

Once the matching of `G/Ω` is perfect (`isPerfect`), `finalMate` (`Edmonds/Defs.lean`) expands the
final state vertex by vertex: the edge reaching a node is the mate edge for a surface node, and
`descend` of the edge reaching its parent otherwise. This file proves that the result `output` is
a perfect matching of tight edges meeting the cut of every node of `Ω` exactly once, so that the
dual solution `certHalf` certifies it for the costs `I.half = w / 2`.

* `finalMate_of_par_eq_none`, `finalMate_of_par_eq_some`: `finalMate` of any node is the edge
  reaching it in the walk down from its surface node.
* `descend_spec`: if `e` reaches the alive blossom `X` (a tight edge with exactly one end in
  `X`, `Final.Reaches`), then `descend` gives an edge reaching each child of `X`: `e` itself for
  the child containing its end, a circuit edge of `X` otherwise. Hence `reaches_finalMate`: the
  edge `finalMate x` reaches every alive node `x`.
* `finalMate_of_end`: an edge reaching a node keeps reaching every node below on the way to its
  end, down to the end itself. `finalMate_eq_or_inner`: below a node `x`, the walk uses only the
  edge reaching `x` and circuit edges inside `x`.
* `finalMate_symm`: `finalMate` is symmetric (the two ends of `finalMate u` both choose it);
  inside a blossom by the pairing of the circuit (`Final.descend_cases`), between surface nodes by
  the matching of `G/Ω`.
* `card_cross_output`: the output meets the cut of every alive node exactly once;
  `isPerfectMatching_output`, `tight_output`.
* **`isCertFor_output`**: `certHalf I s` certifies the output for the costs `I.half`, the form
  in which `isCertFor_toInst` (`Edmonds/Relabel.lean`) transfers it to the input graph.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open Finset State

variable {I : Inst} {s : State}

namespace Final

/-- The edge `e` **reaches** the node `x`: a tight edge of the graph with exactly one end in the
vertex set of `x`. -/
def Reaches (I : Inst) (s : State) (e x : ℕ) : Prop :=
  e < I.m ∧ slack I s e = 0 ∧ ((I.edge e).1 ∈ s.vertsOf I x ↔ (I.edge e).2 ∉ s.vertsOf I x)

/-- `z` is an end of the edge `j`. -/
def IsEnd (I : Inst) (j z : ℕ) : Prop := (I.edge j).1 = z ∨ (I.edge j).2 = z

/-! ### Small facts -/

theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem ne_succ_mod {p L : ℕ} (hp : p < L) (hL : 2 ≤ L) : p ≠ (p + 1) % L := by
  rcases Nat.lt_or_ge (p + 1) L with h' | h'
  · rw [Nat.mod_eq_of_lt h']
    omega
  · rw [show p + 1 = L by omega, Nat.mod_self]
    omega

theorem ends_of_isEnd {j u v : ℕ} (hu : IsEnd I j u) (hv : IsEnd I j v) (huv : u ≠ v) :
    ((I.edge j).1 = u ∧ (I.edge j).2 = v) ∨ ((I.edge j).1 = v ∧ (I.edge j).2 = u) := by
  unfold IsEnd at hu hv
  rcases hu with h1 | h1 <;> rcases hv with h2 | h2
  · exact absurd (h1.symm.trans h2) huv
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩
  · exact absurd (h1.symm.trans h2) huv

/-- An edge joining two disjoint sets crosses each of them. -/
theorem cross_of_joinsSets {j : ℕ} {A B : Finset ℕ} (h : JoinsSets I j A B)
    (hAB : Disjoint A B) :
    ((I.edge j).1 ∈ A ↔ (I.edge j).2 ∉ A) ∧ ((I.edge j).1 ∈ B ↔ (I.edge j).2 ∉ B) := by
  have hd := Finset.disjoint_left.1 hAB
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (I.edge j).1 ∉ B := hd h1
    have h2' : (I.edge j).2 ∉ A := fun h ↦ hd h h2
    tauto
  · have h1' : (I.edge j).1 ∉ A := fun h ↦ hd h h1
    have h2' : (I.edge j).2 ∉ B := hd h2
    tauto

/-- An edge crossing `B` with an end in `A ⊆ B` crosses `A`. -/
theorem cross_of_subset {j : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B)
    (hc : (I.edge j).1 ∈ B ↔ (I.edge j).2 ∉ B) (hA : (I.edge j).1 ∈ A ∨ (I.edge j).2 ∈ A) :
    ((I.edge j).1 ∈ A ↔ (I.edge j).2 ∉ A) := by
  rcases hA with h | h
  · have h2 := hc.1 (hAB h)
    exact ⟨fun _ h' ↦ h2 (hAB h'), fun _ ↦ h⟩
  · have h1 : (I.edge j).1 ∉ B := fun h' ↦ hc.1 h' (hAB h)
    exact ⟨fun h' ↦ absurd (hAB h') h1, fun h' ↦ absurd h h'⟩

theorem crosses_iff (e : I.graph.Edge) (A : Finset ℕ) :
    Crosses I.graph A.sort e ↔ ((I.edge e).1 ∈ A ↔ (I.edge e).2 ∉ A) := by
  simp only [Crosses, Inst.ends_eq, Finset.mem_sort]

theorem vertsOf_subset (hs : s.ParLt) {x y : ℕ} (hxy : y ∈ s.anc x) :
    s.vertsOf I x ⊆ s.vertsOf I y := by
  intro w hw
  rw [mem_vertsOf] at hw ⊢
  exact ⟨hw.1, mem_anc_trans hs hw.2 hxy⟩

/-- The end of an edge crossing `x` that lies in `x`. -/
theorem endIn_mem {e x : ℕ} (hu : (I.edge e).1 < I.n)
    (hc : (I.edge e).1 ∈ s.vertsOf I x ↔ (I.edge e).2 ∉ s.vertsOf I x) :
    endIn I s e x ∈ s.vertsOf I x := by
  unfold endIn
  split_ifs with h
  · exact mem_vertsOf.2 ⟨hu, h⟩
  · by_contra h2
    exact h (mem_vertsOf.1 (hc.2 h2)).2

/-- `endIn` of an edge crossing `x` is any of its ends lying in `x`. -/
theorem endIn_eq {e x z : ℕ} (hu : (I.edge e).1 < I.n)
    (hc : (I.edge e).1 ∈ s.vertsOf I x ↔ (I.edge e).2 ∉ s.vertsOf I x)
    (hz : z ∈ s.vertsOf I x) (he : IsEnd I e z) : endIn I s e x = z := by
  unfold endIn
  rcases he with rfl | rfl
  · rw [ite_eq_left (mem_vertsOf.1 hz).2]
  · rw [ite_eq_right]
    intro h
    exact hc.1 (mem_vertsOf.2 ⟨hu, h⟩) hz

theorem isEnd_of_reaches (hl : Laminar I s) {e u : ℕ} (hu : u < I.n) (hr : Reaches I s e u) :
    IsEnd I e u := by
  have hc := hr.2.2
  rw [hl.vertsOf_of_lt hu, Finset.mem_singleton, Finset.mem_singleton] at hc
  unfold IsEnd
  tauto

theorem mateE_of_isPerfect (hp : isPerfect I s = true) {X : ℕ} (hX : s.isSurf I X) :
    ∃ j, s.mateE X = some j := by
  rw [isPerfect, List.all_eq_true] at hp
  have h := hp X (mem_surface.2 hX)
  simp only [ne_eq, decide_eq_true_eq] at h
  exact ⟨s.mate.getD X 0 - 1, by rw [mateE, ptr_eq_some_iff]; omega⟩

/-- Circuit edges of an alive blossom have both ends inside it. -/
theorem inner_of_mem_circ (h : Inv I s) {X j : ℕ} (hX : I.n ≤ X) (hXa : s.isAlive X = true)
    (hj : j ∈ s.circOf X) :
    (I.edge j).1 ∈ s.vertsOf I X ∧ (I.edge j).2 ∈ s.vertsOf I X := by
  obtain ⟨⟨hlen, hjoin⟩, -⟩ := h.circ_tight X hX hXa
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
  have hiK : i < (s.kidsOf X).length := hlen ▸ hi
  have hJ := hjoin i hiK
  rw [List.getD_eq_getElem _ _ hi] at hJ
  have hsub : ∀ c ∈ s.kidsOf X, s.vertsOf I c ⊆ s.vertsOf I X := fun c hc ↦
    vertsOf_subset h.parLt (mem_anc_of_par_eq_some h.parLt (h.kids_par X hX hXa c hc))
  have hm1 := hsub _ (getD_mem_of_lt hiK)
  have hm2 := hsub _ (getD_mem_of_lt (Nat.mod_lt (i + 1) (show 0 < (s.kidsOf X).length by omega)))
  rcases hJ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨hm1 h1, hm2 h2⟩
  · exact ⟨hm2 h1, hm1 h2⟩

/-! ### The recursion of `finalMate` -/

private theorem zip_tail_append_pair : ∀ (T : List ℕ) (a b : ℕ),
    (T ++ [a, b]).zip (T ++ [a, b]).tail = (T ++ [a]).zip (T ++ [a]).tail ++ [(a, b)]
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | c :: d :: T, a, b => by
    have ih := zip_tail_append_pair (d :: T) a b
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]

end Final

open Final

/-- `finalMate` of a surface node is its mate edge. -/
theorem finalMate_of_par_eq_none {x : ℕ} (h : s.par x = none) :
    finalMate I s x = (s.mateE x).getD 0 := by
  simp [finalMate, anc_of_par_eq_none h, top_of_par_eq_none h]

/-- `finalMate` of a child is `descend` of `finalMate` of its parent. -/
theorem finalMate_of_par_eq_some (hs : s.ParLt) {x p : ℕ} (h : s.par x = some p) :
    finalMate I s x = descend I s (finalMate I s p) p x := by
  have hp : (s.anc p).reverse = (s.anc p).tail.reverse ++ [p] := by
    conv_lhs => rw [anc_eq_cons p]
    rw [List.reverse_cons]
  have hx : (s.anc x).reverse = (s.anc p).tail.reverse ++ [p, x] := by
    rw [anc_of_par_eq_some hs h, List.reverse_cons, hp, List.append_assoc]
    rfl
  unfold finalMate
  rw [hx, hp, zip_tail_append_pair, List.foldl_append, top_of_par_eq_some hs h]
  rfl

/-! ### One step of the walk: `descend` -/

namespace Final

/-- The child entered by `e` keeps `e`. -/
theorem descend_self (e X : ℕ) : descend I s e X (childToward s X (endIn I s e X)) = e := by
  simp [descend]

theorem descend_eq_or_mem {e X d : ℕ} (hlen : (s.circOf X).length = (s.kidsOf X).length)
    (hL : 0 < (s.kidsOf X).length) :
    descend I s e X d = e ∨ descend I s e X d ∈ s.circOf X := by
  simp only [descend]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (getD_mem_of_lt (by rw [hlen]; exact Nat.mod_lt _ hL))

/-- `descend` at the relative position `k ≠ 0` from the child entered by `e`. -/
theorem descend_at {e X i₀ L k : ℕ} (hnd : (s.kidsOf X).Nodup) (hL : (s.kidsOf X).length = L)
    (hi₀ : (s.kidsOf X).idxOf (childToward s X (endIn I s e X)) = i₀) (hi : i₀ < L)
    (hk : k < L) (hk0 : k ≠ 0) :
    descend I s e X ((s.kidsOf X).getD ((i₀ + k) % L) 0) =
      (s.circOf X).getD ((i₀ + pairPos k) % L) 0 := by
  subst hL hi₀
  simp only [descend]
  rw [idxOf_getD hnd (Nat.mod_lt _ (by omega)), relPos_add hi hk, ite_eq_right hk0]

/-- **The two cases of `descend`**: the child entered by `e` keeps `e`; every other child gets
the circuit edge at a position `p`, which joins the children at `p` and `p + 1`, and both of these
get the same edge. -/
theorem descend_cases (hE : EdgesIn I) (h : Inv I s) {e X d : ℕ} (hX : I.n ≤ X)
    (hXa : s.isAlive X = true) (hr : Reaches I s e X) (hd : d ∈ s.kidsOf X) :
    (d = childToward s X (endIn I s e X) ∧ descend I s e X d = e) ∨
      ∃ p < (s.kidsOf X).length, descend I s e X d = (s.circOf X).getD p 0 ∧
        (d = (s.kidsOf X).getD p 0 ∨
          d = (s.kidsOf X).getD ((p + 1) % (s.kidsOf X).length) 0) ∧
        descend I s e X ((s.kidsOf X).getD p 0) = (s.circOf X).getD p 0 ∧
        descend I s e X ((s.kidsOf X).getD ((p + 1) % (s.kidsOf X).length) 0) =
          (s.circOf X).getD p 0 := by
  obtain ⟨hnd, hodd, h3⟩ := h.kids_odd X hX hXa
  obtain ⟨hu, -, -⟩ := hE e hr.1
  have hc0K := (h.childToward_mem hX (endIn_mem hu hr.2.2)).1
  obtain ⟨L, hL⟩ : ∃ L, (s.kidsOf X).length = L := ⟨_, rfl⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (s.kidsOf X).idxOf (childToward s X (endIn I s e X)) = i₀ :=
    ⟨_, rfl⟩
  have hi : i₀ < L := hL ▸ hi₀ ▸ idxOf_lt_length hc0K
  have ha : (s.kidsOf X).idxOf d < L := hL ▸ idxOf_lt_length hd
  have hodd' : L % 2 = 1 := hL ▸ Nat.odd_iff.1 hodd
  rw [hL]
  by_cases hk0 : ((s.kidsOf X).idxOf d + L - i₀) % L = 0
  · left
    have hdc : d = childToward s X (endIn I s e X) := by
      have := (relPos_eq_zero_iff ha hi).1 hk0
      rw [← hi₀] at this
      exact (List.idxOf_inj hd).1 this
    refine ⟨hdc, ?_⟩
    rw [hdc]
    exact descend_self e X
  · right
    obtain ⟨k, hk⟩ : ∃ k, ((s.kidsOf X).idxOf d + L - i₀) % L = k := ⟨_, rfl⟩
    have hmem := pairPos_mem ha hi hk0
    rw [hk] at hk0 hmem
    have hkL : k < L := hk ▸ Nat.mod_lt _ (by omega)
    have hpk1 : pairPos k % 2 = 1 := pairPos_odd (by omega)
    have hpkL : pairPos k + 1 < L := pairPos_add_one_lt hodd' (by omega) hkL
    have hpp : pairPos (pairPos k) = pairPos k := by
      unfold pairPos at hpk1 ⊢
      split_ifs at hpk1 ⊢ <;> omega
    have hdk : d = (s.kidsOf X).getD ((i₀ + k) % L) 0 := by
      rw [← hk, add_relPos ha hi, getD_idxOf hd]
    refine ⟨(i₀ + pairPos k) % L, Nat.mod_lt _ (by omega), ?_, ?_, ?_, ?_⟩
    · rw [hdk]
      exact descend_at hnd hL hi₀ hi hkL hk0
    · rcases hmem with h' | h'
      · left
        rw [h', getD_idxOf hd]
      · right
        rw [Nat.mod_add_mod, h', getD_idxOf hd]
    · have := descend_at hnd hL hi₀ hi (k := pairPos k) (by omega) (by omega)
      rwa [hpp] at this
    · have := descend_at hnd hL hi₀ hi (k := pairPos k + 1) hpkL (by omega)
      rw [pairPos_pairPos_add_one (by omega), ← Nat.add_assoc] at this
      rwa [Nat.mod_add_mod]

end Final

/-- **One step of the final expansion**: if `e` reaches the alive blossom `X`, then `descend` gives
an edge reaching the child `d`, namely `e` or a circuit edge of `X`. -/
theorem descend_spec (hE : EdgesIn I) (h : Inv I s) {e X d : ℕ} (hX : I.n ≤ X)
    (hXa : s.isAlive X = true) (hr : Reaches I s e X) (hd : d ∈ s.kidsOf X) :
    Reaches I s (descend I s e X d) d ∧
      (descend I s e X d = e ∨ descend I s e X d ∈ s.circOf X) := by
  obtain ⟨hnd, -, h3⟩ := h.kids_odd X hX hXa
  obtain ⟨⟨hlen, hjoin⟩, htight⟩ := h.circ_tight X hX hXa
  refine ⟨?_, descend_eq_or_mem hlen (by omega)⟩
  rcases descend_cases hE h hX hXa hr hd with ⟨hdc, heq⟩ | ⟨p, hp, heq, hdp, -, -⟩
  · rw [heq]
    obtain ⟨hu, -, -⟩ := hE e hr.1
    have hc0v := (h.childToward_mem hX (endIn_mem hu hr.2.2)).2
    rw [← hdc] at hc0v
    have hsub : s.vertsOf I d ⊆ s.vertsOf I X :=
      vertsOf_subset h.parLt (mem_anc_of_par_eq_some h.parLt (h.kids_par X hX hXa d hd))
    refine ⟨hr.1, hr.2.1, cross_of_subset hsub hr.2.2 ?_⟩
    rcases endIn_eq_or (I := I) (s := s) e X with h' | h' <;> rw [h'] at hc0v
    · exact Or.inl hc0v
    · exact Or.inr hc0v
  · rw [heq]
    obtain ⟨hm, h0⟩ := htight _ (getD_mem_of_lt (hlen ▸ hp))
    refine ⟨hm, h0, ?_⟩
    have hq : (p + 1) % (s.kidsOf X).length < (s.kidsOf X).length := Nat.mod_lt _ (by omega)
    have hne : (s.kidsOf X).getD p 0 ≠
        (s.kidsOf X).getD ((p + 1) % (s.kidsOf X).length) 0 := by
      intro heq'
      have := congrArg (s.kidsOf X).idxOf heq'
      rw [idxOf_getD hnd hp, idxOf_getD hnd hq] at this
      exact ne_succ_mod hp (by omega) this
    have hdisj := disjoint_vertsOf_of_par_eq (I := I) h.parLt
      (h.kids_par X hX hXa _ (getD_mem_of_lt hp)) (h.kids_par X hX hXa _ (getD_mem_of_lt hq)) hne
    have hc := cross_of_joinsSets (hjoin p hp) hdisj
    rcases hdp with rfl | rfl
    · exact hc.1
    · exact hc.2

/-! ### The walk down a chain -/

/-- **The edge `finalMate x` reaches every alive node `x`**: a tight edge with exactly one end in
`x`. -/
theorem reaches_finalMate (hE : EdgesIn I) (h : Inv I s) (hp : isPerfect I s = true) {x : ℕ}
    (hx : s.isAlive x = true) : Reaches I s (finalMate I s x) x := by
  induction x using h.parLt.induction with
  | h0 x hx0 =>
    have hX : s.isSurf I x := ⟨h.alive_lt hx, hx, hx0⟩
    obtain ⟨j, hj⟩ := mateE_of_isPerfect hp hX
    rw [finalMate_of_par_eq_none hx0, hj, Option.getD_some]
    obtain ⟨hjm, hj0, hin, hne, -, -⟩ := h.mate_ok x hX j hj
    obtain ⟨hu, hv, -⟩ := hE j hjm
    refine ⟨hjm, hj0, ?_⟩
    rw [mem_vertsOf_of_par_eq_none h.parLt hx0, mem_vertsOf_of_par_eq_none h.parLt hx0]
    rw [endIn_mem_vertsOf_iff h.parLt hx0 hu hv] at hin
    rw [other_eq_ite h.parLt hx0] at hne
    simp only [hu, hv, true_and]
    split_ifs at hne with h1 <;> tauto
  | h1 x p hxp ih =>
    obtain ⟨-, -, hpn, hpa, -, hxK⟩ := h.par_gt x p hxp
    rw [finalMate_of_par_eq_some h.parLt hxp]
    exact (descend_spec hE h hpn hpa (ih hpa) hxK).1

/-- **The edge stays**: if `z` is an end of the edge `finalMate y` reaching an ancestor `y` of the
vertex `z`, then the walk keeps this edge down to `z`. -/
theorem finalMate_of_end (hE : EdgesIn I) (h : Inv I s) (hp : isPerfect I s = true) {y z : ℕ}
    (hz : z < I.n) (hy : y ∈ s.anc z) (hend : IsEnd I (finalMate I s y) z) :
    finalMate I s z = finalMate I s y := by
  have key : ∀ x, x ∈ s.anc z → y ∈ s.anc x → finalMate I s x = finalMate I s y := by
    intro x
    induction x using h.parLt.induction with
    | h0 x hx0 =>
      intro _ hyx
      rw [anc_of_par_eq_none hx0, List.mem_singleton] at hyx
      rw [hyx]
    | h1 x p hxp ih =>
      intro hxz hyx
      rw [anc_of_par_eq_some h.parLt hxp, List.mem_cons] at hyx
      rcases hyx with rfl | hyp
      · rfl
      have hpz : p ∈ s.anc z := mem_anc_trans h.parLt hxz (mem_anc_of_par_eq_some h.parLt hxp)
      have ihp := ih hpz hyp
      obtain ⟨-, -, -, hpa, -, -⟩ := h.par_gt x p hxp
      have hr := reaches_finalMate hE h hp hpa
      rw [ihp] at hr
      obtain ⟨hu, -, -⟩ := hE _ hr.1
      have hendIn : endIn I s (finalMate I s y) p = z :=
        endIn_eq hu hr.2.2 (mem_vertsOf.2 ⟨hz, hpz⟩) hend
      have hc : childToward s p (endIn I s (finalMate I s y) p) = x := by
        rw [hendIn]
        exact childToward_eq h.parLt hxp hxz
      rw [finalMate_of_par_eq_some h.parLt hxp, ihp]
      have := descend_self (I := I) (s := s) (finalMate I s y) p
      rwa [hc] at this
  exact key z (mem_anc_self z) hy

namespace Final

/-- Below an ancestor `x` of the vertex `z`, the walk uses only the edge reaching `x` and edges
inside `x`. -/
theorem finalMate_eq_or_inner (h : Inv I s) {x z : ℕ} (hx : x ∈ s.anc z) :
    finalMate I s z = finalMate I s x ∨
      ((I.edge (finalMate I s z)).1 ∈ s.vertsOf I x ∧
        (I.edge (finalMate I s z)).2 ∈ s.vertsOf I x) := by
  have key : ∀ y, y ∈ s.anc z → x ∈ s.anc y → finalMate I s y = finalMate I s x ∨
      ((I.edge (finalMate I s y)).1 ∈ s.vertsOf I x ∧
        (I.edge (finalMate I s y)).2 ∈ s.vertsOf I x) := by
    intro y
    induction y using h.parLt.induction with
    | h0 y hy0 =>
      intro _ hxy
      rw [anc_of_par_eq_none hy0, List.mem_singleton] at hxy
      exact Or.inl (by rw [hxy])
    | h1 y p hyp ih =>
      intro hyz hxy
      rw [anc_of_par_eq_some h.parLt hyp, List.mem_cons] at hxy
      rcases hxy with rfl | hxp
      · exact Or.inl rfl
      have hpz := mem_anc_trans h.parLt hyz (mem_anc_of_par_eq_some h.parLt hyp)
      obtain ⟨-, -, hpn, hpa, -, -⟩ := h.par_gt y p hyp
      obtain ⟨-, -, h3⟩ := h.kids_odd p hpn hpa
      have hlen := (h.circ_tight p hpn hpa).1.1
      rw [finalMate_of_par_eq_some h.parLt hyp]
      rcases descend_eq_or_mem (I := I) (e := finalMate I s p) (d := y) hlen (by omega) with
        heq | hmem
      · rw [heq]
        exact ih hpz hxp
      · right
        obtain ⟨h1, h2⟩ := inner_of_mem_circ h hpn hpa hmem
        have hsub := vertsOf_subset (I := I) h.parLt hxp
        exact ⟨hsub h1, hsub h2⟩
  exact key z (mem_anc_self z) hx

/-- Symmetry inside an alive node `x`, by induction on `x`: if the other end `v` of
`finalMate u` lies in the same child of `x` as `u`, induction; otherwise `finalMate u` is the
circuit edge chosen for the child of `u`, which is also chosen for the child of `v`. -/
theorem sym_below (hE : EdgesIn I) (h : Inv I s) (hp : isPerfect I s = true) (x : ℕ) :
    s.isAlive x = true → ∀ u v, u ∈ s.vertsOf I x → v ∈ s.vertsOf I x → u ≠ v →
      IsEnd I (finalMate I s u) v → finalMate I s v = finalMate I s u := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro hxa u v hux hvx huv hve
  rcases Nat.lt_or_ge x I.n with hxn | hxn
  · rw [h.vertsOf_of_lt hxn, Finset.mem_singleton] at hux hvx
    exact absurd (hux.trans hvx.symm) huv
  have hu := (mem_vertsOf.1 hux).1
  have hv := (mem_vertsOf.1 hvx).1
  obtain ⟨hcuK, hucu⟩ := h.childToward_mem hxn hux
  generalize childToward s x u = cu at hcuK hucu
  have hcux : s.par cu = some x := h.kids_par x hxn hxa cu hcuK
  obtain ⟨hlt, -, -, -, hcua, -⟩ := h.par_gt cu x hcux
  by_cases hvcu : v ∈ s.vertsOf I cu
  · exact ih cu hlt hcua u v hucu hvcu huv hve
  have hjcu : finalMate I s cu = finalMate I s u := by
    rcases finalMate_eq_or_inner h (mem_vertsOf.1 hucu).2 with h' | ⟨h1, h2⟩
    · exact h'.symm
    · exfalso
      rcases hve with h' | h'
      · exact hvcu (h' ▸ h1)
      · exact hvcu (h' ▸ h2)
  have hre := reaches_finalMate hE h hp hxa
  have hue : IsEnd I (finalMate I s u) u :=
    isEnd_of_reaches h.toLaminar hu (reaches_finalMate hE h hp (h.vert_alive u hu))
  rcases descend_cases hE h hxn hxa hre hcuK with ⟨-, heq⟩ | ⟨p, hpL, heq, -, h1, h2⟩
  · exfalso
    rw [← finalMate_of_par_eq_some h.parLt hcux, hjcu] at heq
    rw [← heq] at hre
    obtain ⟨-, -, hc⟩ := hre
    rcases ends_of_isEnd hue hve huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hc
      exact hc.1 hux hvx
    · rw [e1, e2] at hc
      exact hc.1 hvx hux
  · rw [← finalMate_of_par_eq_some h.parLt hcux, hjcu] at heq
    obtain ⟨⟨-, hjoin⟩, -⟩ := h.circ_tight x hxn hxa
    have hJ := hjoin p hpL
    rw [← heq] at hJ
    have hK1 := getD_mem_of_lt hpL
    have hK2 := getD_mem_of_lt (Nat.mod_lt (p + 1) (show 0 < (s.kidsOf x).length by omega))
    have hex : ∃ d' ∈ s.kidsOf x, v ∈ s.vertsOf I d' ∧
        descend I s (finalMate I s x) x d' = finalMate I s u := by
      rcases hJ with ⟨j1, j2⟩ | ⟨j1, j2⟩ <;> rcases hve with hv' | hv' <;> subst hv'
      · exact ⟨_, hK1, j1, h1.trans heq.symm⟩
      · exact ⟨_, hK2, j2, h2.trans heq.symm⟩
      · exact ⟨_, hK2, j1, h2.trans heq.symm⟩
      · exact ⟨_, hK1, j2, h1.trans heq.symm⟩
    obtain ⟨d', hd'K, hvd', hd'⟩ := hex
    rw [← finalMate_of_par_eq_some h.parLt (h.kids_par x hxn hxa d' hd'K)] at hd'
    rw [← hd'] at hve ⊢
    exact finalMate_of_end hE h hp hv (mem_vertsOf.1 hvd').2 hve

end Final

/-- **`finalMate` is symmetric**: the other end `v` of the edge `finalMate u` chooses the same
edge. -/
theorem finalMate_symm (hE : EdgesIn I) (h : Inv I s) (hp : isPerfect I s = true) {u v : ℕ}
    (hu : u < I.n) (hv : v < I.n) (huv : u ≠ v) (hve : IsEnd I (finalMate I s u) v) :
    finalMate I s v = finalMate I s u := by
  by_cases htop : s.top u = s.top v
  · refine sym_below hE h hp (s.top u) (h.isSurf_top_of_lt hu).2.1 u v (h.mem_vertsOf_top hu)
      ?_ huv hve
    rw [htop]
    exact h.mem_vertsOf_top hv
  have hT := h.isSurf_top_of_lt hu
  have hvT : v ∉ s.vertsOf I (s.top u) := by
    rw [mem_vertsOf_of_par_eq_none h.parLt hT.2.2]
    exact fun h' ↦ htop h'.2.symm
  have hj : finalMate I s u = finalMate I s (s.top u) := by
    rcases finalMate_eq_or_inner h (top_mem_anc h.parLt u) with h' | ⟨h1, h2⟩
    · exact h'
    · exfalso
      rcases hve with h' | h'
      · exact hvT (h' ▸ h1)
      · exact hvT (h' ▸ h2)
  obtain ⟨j, hmj⟩ := mateE_of_isPerfect hp hT
  have hfj : finalMate I s (s.top u) = j := by
    rw [finalMate_of_par_eq_none hT.2.2, hmj]
    rfl
  obtain ⟨-, -, -, -, hoS, hom⟩ := h.mate_ok _ hT j hmj
  have hue : IsEnd I (finalMate I s u) u :=
    isEnd_of_reaches h.toLaminar hu (reaches_finalMate hE h hp (h.vert_alive u hu))
  rw [hj, hfj] at hue hve
  have hoth : other I s j (s.top u) = s.top v := by
    rw [other_eq_ite h.parLt hT.2.2]
    rcases ends_of_isEnd hue hve huv with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, ite_eq_left rfl]
    · rw [e1, e2, ite_eq_right (Ne.symm htop)]
  rw [hoth] at hom hoS
  have hfv : finalMate I s (s.top v) = j := by
    rw [finalMate_of_par_eq_none hoS.2.2, hom]
    rfl
  rw [hj, hfj, ← hfv]
  refine finalMate_of_end hE h hp hv (top_mem_anc h.parLt v) ?_
  rw [hfv]
  exact hve

/-! ### The output -/

namespace Final

theorem output_getD {j : ℕ} (hj : j < I.m) :
    (output I s).getD j false = true ↔ ∃ v < I.n, finalMate I s v = j := by
  have hlen : j < (output I s).length := by simp [output, hj]
  rw [List.getD_eq_getElem _ _ hlen]
  simp [output]

/-- An output edge crossing an alive node `x` is the edge reaching `x`. -/
theorem eq_finalMate_of_cross (hE : EdgesIn I) (h : Inv I s) (hp : isPerfect I s = true)
    {x j u : ℕ} (hj : j < I.m) (hu : u < I.n) (huj : finalMate I s u = j)
    (hc : (I.edge j).1 ∈ s.vertsOf I x ↔ (I.edge j).2 ∉ s.vertsOf I x) :
    j = finalMate I s x := by
  obtain ⟨he1, he2, hne⟩ := hE j hj
  have hue : IsEnd I j u := by
    rw [← huj]
    exact isEnd_of_reaches h.toLaminar hu (reaches_finalMate hE h hp (h.vert_alive u hu))
  -- an end `z` of `j` inside `x` with `finalMate z = j`
  obtain ⟨z, hzx, hzj⟩ : ∃ z, z ∈ s.vertsOf I x ∧ finalMate I s z = j := by
    by_cases hux : u ∈ s.vertsOf I x
    · exact ⟨u, hux, huj⟩
    rcases hue with h1 | h1
    · have h2 : (I.edge j).2 ∈ s.vertsOf I x := by
        by_contra h2
        exact hux (h1 ▸ hc.2 h2)
      refine ⟨_, h2, (finalMate_symm hE h hp hu he2 (by rw [← h1]; exact hne) ?_).trans huj⟩
      rw [huj]
      exact Or.inr rfl
    · have h2 : (I.edge j).1 ∈ s.vertsOf I x := by
        by_contra h2
        exact hux (h1 ▸ (not_not.1 (fun h' ↦ h2 (hc.2 h'))))
      refine ⟨_, h2,
        (finalMate_symm hE h hp hu he1 (by rw [← h1]; exact Ne.symm hne) ?_).trans huj⟩
      rw [huj]
      exact Or.inl rfl
  rcases finalMate_eq_or_inner h (mem_vertsOf.1 hzx).2 with h' | ⟨h1, h2⟩
  · rw [← hzj, h']
  · rw [hzj] at h1 h2
    exact absurd h2 (hc.1 h1)

end Final

open Classical in
/-- **The output meets the cut of every alive node exactly once**: the only output edge crossing
`x` is `finalMate x`. -/
theorem card_cross_output (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = true) {x : ℕ}
    (hx : s.isAlive x = true) :
    (univ.filter fun e : I.graph.Edge ↦ I.graph.edgeSet (output I s) e ∧
      Crosses I.graph (s.vertsOf I x).sort e).card = 1 := by
  have hE := hI.edgesIn
  have hr := reaches_finalMate hE h hp hx
  rw [Finset.card_eq_one]
  refine ⟨⟨finalMate I s x, hr.1⟩, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, (crosses_iff _ _).2 hr.2.2⟩
    change (output I s).getD (finalMate I s x) false = true
    rw [output_getD hr.1]
    obtain ⟨hu, -, -⟩ := hE _ hr.1
    have hin := endIn_mem hu hr.2.2
    refine ⟨_, (mem_vertsOf.1 hin).1, ?_⟩
    refine finalMate_of_end hE h hp (mem_vertsOf.1 hin).1 (mem_vertsOf.1 hin).2 ?_
    exact (endIn_eq_or _ _).imp Eq.symm Eq.symm
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨-, hN, hc⟩ := he
    have hem : (e : ℕ) < I.m := e.isLt
    have hN' : (output I s).getD e false = true := hN
    obtain ⟨u, hu, hue⟩ := (output_getD hem).1 hN'
    exact Fin.ext (eq_finalMate_of_cross hE h hp hem hu hue ((crosses_iff _ _).1 hc))

/-- The output is a **perfect matching** of the internal graph. -/
theorem isPerfectMatching_output (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = true) :
    IsPerfectMatching I.graph (I.graph.edgeSet (output I s)) := by
  classical
  intro v hv
  have hvn : v < I.n := List.mem_range.1 hv
  have hc := card_cross_output hI h hp (h.vert_alive v hvn)
  rw [h.vertsOf_of_lt hvn, Finset.sort_singleton] at hc
  rw [degIn, ← hc]
  congr 1
  refine Finset.filter_congr fun e _ ↦ ?_
  rw [crosses_singleton hI.wf.fst_ne_snd]

/-- The output consists of **tight edges**. -/
theorem tight_output (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = true) (e : I.graph.Edge)
    (he : I.graph.edgeSet (output I s) e) : slack I s e = 0 := by
  have hem : (e : ℕ) < I.m := e.isLt
  have he' : (output I s).getD e false = true := he
  obtain ⟨u, hu, hue⟩ := (output_getD hem).1 he'
  rw [← hue]
  exact (reaches_finalMate hI.edgesIn h hp (h.vert_alive u hu)).2.1

/-! ### The certificate -/

namespace Final

theorem half_getD (hI : Hyp I) (j : ℕ) : (I.half.getD j 0 : ℚ) = (I.w.getD j 0 : ℚ) / 2 := by
  obtain ⟨k, hk⟩ := hI.even j
  have : I.half.getD j 0 = I.w.getD j 0 / 2 := by
    unfold Inst.half
    rcases Nat.lt_or_ge j I.w.length with hj | hj
    · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ hj]
  rw [this, hk, show (k + k) / 2 = k by omega]
  push_cast
  ring

theorem total_certHalf : total (certHalf I s) = total (certOf I s) / 2 := by
  rw [total, total, certHalf, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  rfl

theorem load_certHalf (e : I.graph.Edge) :
    load I.graph (certHalf I s) e = load I.graph (certOf I s) e / 2 := by
  rw [load, load, certHalf, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ ↦ ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp [div_eq_mul_inv]

theorem isDualFeasible_certHalf (hI : Hyp I) (h : Inv I s) :
    IsDualFeasible I.graph I.half (certHalf I s) := by
  obtain ⟨h1, h2⟩ := h.isDualFeasible_certOf hI.edgesIn
  refine ⟨fun p hp ↦ ?_, fun e ↦ ?_⟩
  · rw [certHalf, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨hodd, hnn⟩ := h1 q hq
    exact ⟨hodd, fun h3 ↦ div_nonneg (hnn h3) (by norm_num)⟩
  · rw [load_certHalf, half_getD hI]
    have := h2 e
    linarith

end Final

/-- **The certificate of the final state**: on a perfect state satisfying the invariant, the output
is a perfect matching certified by `certHalf I s` for the costs `I.half`. Its weight is
`∑_{e ∈ N} w_e / 2 = ∑_{e ∈ N} load e / 2` (tightness) `= ∑_x π_x |N ∩ δ(x)| / 2` (`sum_load`)
`= ∑_x π_x / 2` (`card_cross_output`). -/
theorem isCertFor_output (hI : Hyp I) (h : Inv I s) (hp : isPerfect I s = true) :
    IsCertFor I.graph I.half (I.graph.edgeSet (output I s)) (certHalf I s) := by
  classical
  have hE := hI.edgesIn
  refine ⟨isPerfectMatching_output hI h hp, isDualFeasible_certHalf hI h, ?_⟩
  have htight : ∀ e ∈ univ.filter (I.graph.edgeSet (output I s)),
      (I.half.getD e 0 : ℚ) = load I.graph (certOf I s) e * 2⁻¹ := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [half_getD hI, h.load_certOf hE, tight_output hI h hp e he.2]
    simp [div_eq_mul_inv]
  rw [weight_cast, Finset.sum_congr rfl htight, ← Finset.sum_mul, sum_load, total_certHalf,
    total, div_eq_mul_inv]
  congr 1
  rw [certOf, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun x hx ↦ ?_
  simp only [Function.comp_apply]
  rw [Finset.filter_filter, card_cross_output hI h hp (h.mem_omega_iff.1 hx)]
  simp

end GraphicTSP.Matching.Edmonds
