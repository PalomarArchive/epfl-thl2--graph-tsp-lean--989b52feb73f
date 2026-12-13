module

public import GraphicTSP.Found.Matching.Edmonds.RootPath

/-!
# The augmentation preserves the invariant

`augment I s j` flips the matching along the two root paths of the ends of the tight even–even
edge `j` (which lie in different trees, `sameTree I s j = false`), joined by `j`, and resets the
forest: exposed nodes become even roots, all other nodes free. Main results:

* **`inv_augment`**: the new state satisfies the invariant;
* **`exposed_augment`**: the number of exposed surface nodes drops by exactly two.

Proof. The two root paths `P` (of `X = top u`) and `Q` (of `Y = top v`) satisfy `RootPathSpec`
(`rootPath_spec`). On a root path every node but the last is matched and the last one is exposed
(`mateE_ne_none`, `mateE_last`, `eq_last`), and the path is closed under `partner` (`partner_mem`).
Two root paths with a common node agree from there on (`eq_of_follows`), so the paths `P`, `Q` of
different trees are disjoint (`disjoint`). After the flip the node at position `i` of `P` has the
mate edge `flipEdge j P x`, entry `i + i % 2` of `j :: P.2` (`mateE_augment`): the head gets `j`,
which joins it to the head of `Q`, and the other nodes are paired along the tree edges of `P`
(`flip_pair`). So every new mate edge is a tight edge whose other end has the same new mate edge
(`mateOk_flip`); off the two paths nothing changes. The reset forest holds with any depth; the
parity clause is inherited, as the new exposed nodes were exposed (so even) before. The two exposed
nodes that disappear are the two (distinct) roots.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

open State

namespace Augment

variable {I : Inst} {s : State}

theorem getD_mem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) : l.getD i 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-! ### Root paths -/

section Path

variable {X : ℕ} {P : List ℕ × List ℕ}

theorem eq_cons (hP : RootPathSpec I s X P) : P.1 = X :: P.1.tail := by
  obtain ⟨T, hT⟩ := List.head?_eq_some_iff.1 hP.head
  rw [hT]
  rfl

theorem head_mem (hP : RootPathSpec I s X P) : X ∈ P.1 := by
  rw [eq_cons hP]
  exact List.mem_cons_self

theorem getD_zero (hP : RootPathSpec I s X P) : P.1.getD 0 0 = X := by
  rw [eq_cons hP]
  rfl

theorem length_edges (hP : RootPathSpec I s X P) : P.2.length + 1 = P.1.length := hP.joins.1

/-- Every node of a root path but the last is matched. -/
theorem mateE_ne_none (h : Inv I s) (hP : RootPathSpec I s X P) {i : ℕ}
    (hi : i + 1 < P.1.length) : s.mateE (P.1.getD i 0) ≠ none := by
  have hl := length_edges hP
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · have hm := (hP.edges i (by omega)).2.2
    rw [ite_eq_left h2] at hm
    rw [hm]
    simp
  · have hlab := hP.lab_eq i (by omega)
    rw [ite_eq_right (by omega)] at hlab
    exact (h.of_lab_eq_two (hP.surf _ (getD_mem_of_lt (by omega))) hlab).1

theorem getLast?_eq (hP : RootPathSpec I s X P) :
    P.1.getLast? = some (P.1.getLast?.getD X) := by
  rw [eq_cons hP, List.getLast?_cons]
  rfl

theorem last_mem (hP : RootPathSpec I s X P) : P.1.getLast?.getD X ∈ P.1 :=
  List.mem_of_getLast? (getLast?_eq hP)

theorem getLast_eq_getD (hP : RootPathSpec I s X P) :
    P.1.getLast?.getD X = P.1.getD (P.1.length - 1) 0 := by
  have hpos : 0 < P.1.length := List.length_pos_of_mem (head_mem hP)
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem _ _ (by omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- The last node of a root path is exposed. -/
theorem mateE_last (hP : RootPathSpec I s X P) {i : ℕ} (hi : i + 1 = P.1.length) :
    s.mateE (P.1.getD i 0) = none := by
  have hr := hP.root
  rwa [getLast_eq_getD hP, show P.1.length - 1 = i by omega] at hr

/-- The only exposed node of a root path is its last node. -/
theorem eq_last (h : Inv I s) (hP : RootPathSpec I s X P) {x : ℕ} (hx : x ∈ P.1)
    (hn : s.mateE x = none) : x = P.1.getLast?.getD X := by
  have hi := idxOf_lt_length hx
  have hxi := getD_idxOf hx
  by_cases hlt : P.1.idxOf x + 1 < P.1.length
  · exact absurd (by rw [hxi]; exact hn) (mateE_ne_none h hP hlt)
  · rw [getLast_eq_getD hP]
    conv_lhs => rw [← hxi]
    congr 1
    omega

/-- A root path is closed under `partner`: the partner of an even node is the next node, the
partner of an odd node the previous one. -/
theorem partner_mem (hE : EdgesIn I) (h : Inv I s) (hP : RootPathSpec I s X P) {x e : ℕ}
    (hx : x ∈ P.1) (hm : s.mateE x = some e) : partner I s x ∈ P.1 := by
  have hl := length_edges hP
  obtain ⟨i, hi⟩ : ∃ i, i = P.1.idxOf x := ⟨_, rfl⟩
  have hil : i < P.1.length := by rw [hi]; exact idxOf_lt_length hx
  have hxi : P.1.getD i 0 = x := by rw [hi]; exact getD_idxOf hx
  have hi1 : i + 1 < P.1.length := by
    by_contra hc
    have hn := mateE_last hP (i := i) (by omega)
    rw [hxi, hm] at hn
    cases hn
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · have hf := hP.follows i hi1
    have hlab := hP.lab_eq i hil
    rw [ite_eq_left h2, hxi] at hlab
    rw [hxi, rootSucc, ite_eq_left hlab] at hf
    rw [← hf]
    exact getD_mem_of_lt hi1
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hf := hP.follows k (by omega)
    have hlab := hP.lab_eq k (by omega)
    rw [ite_eq_left (by omega)] at hlab
    rw [hxi, rootSucc, ite_eq_left hlab] at hf
    have hw := hP.surf _ (getD_mem_of_lt (show k < P.1.length by omega))
    have hmw := (hP.edges k (by omega)).2.2
    rw [ite_eq_left (by omega)] at hmw
    rw [hf, h.partner_partner hE hw hmw]
    exact getD_mem_of_lt (by omega)

/-- Two lists following the same successor function, in which every entry but the last has the
property `p` and the last one has not, are equal if they start with the same entry. -/
theorem eq_of_follows {f : ℕ → ℕ} {p : ℕ → Prop} :
    ∀ {Q R : List ℕ}, Follows f Q → Follows f R →
      (∀ i, i + 1 < Q.length → p (Q.getD i 0)) → (∀ i, i + 1 = Q.length → ¬ p (Q.getD i 0)) →
      (∀ i, i + 1 < R.length → p (R.getD i 0)) → (∀ i, i + 1 = R.length → ¬ p (R.getD i 0)) →
      Q ≠ [] → R ≠ [] → Q.getD 0 0 = R.getD 0 0 → Q = R
  | [], _, _, _, _, _, _, _, hQn, _, _ => absurd rfl hQn
  | _ :: _, [], _, _, _, _, _, _, _, hRn, _ => absurd rfl hRn
  | [a], [b], _, _, _, _, _, _, _, _, hh => by simpa using hh
  | [a], b :: r :: R, _, _, _, hQl, hRm, _, _, _, hh => by
    simp only [List.getD_cons_zero] at hh
    subst hh
    exact absurd (by simpa using hRm 0 (by simp)) (by simpa using hQl 0 (by simp))
  | a :: q :: Q, [b], _, _, hQm, _, _, hRl, _, _, hh => by
    simp only [List.getD_cons_zero] at hh
    subst hh
    exact absurd (by simpa using hQm 0 (by simp)) (by simpa using hRl 0 (by simp))
  | a :: q :: Q, b :: r :: R, hQ, hR, hQm, hQl, hRm, hRl, _, _, hh => by
    simp only [List.getD_cons_zero] at hh
    subst hh
    have hq : q = f a := by simpa using hQ 0 (by simp)
    have hr : r = f a := by simpa using hR 0 (by simp)
    rw [eq_of_follows hQ.tail hR.tail
      (fun i hi ↦ by simpa using hQm (i + 1) (by simp at hi ⊢; omega))
      (fun i hi ↦ by simpa using hQl (i + 1) (by simp at hi ⊢; omega))
      (fun i hi ↦ by simpa using hRm (i + 1) (by simp at hi ⊢; omega))
      (fun i hi ↦ by simpa using hRl (i + 1) (by simp at hi ⊢; omega))
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) (by simp [hq, hr])]

/-- **Root paths ending at different roots are disjoint**: from a common node on, two root paths
agree (`eq_of_follows`, with `p` "matched"). -/
theorem disjoint (h : Inv I s) {Y : ℕ} {Q : List ℕ × List ℕ} (hP : RootPathSpec I s X P)
    (hQ : RootPathSpec I s Y Q) (hne : P.1.getLast? ≠ Q.1.getLast?) : ∀ x ∈ P.1, x ∉ Q.1 := by
  intro x hxP hxQ
  apply hne
  have ha := idxOf_lt_length hxP
  have hb := idxOf_lt_length hxQ
  have hdrop : ∀ (l : List ℕ) (a i : ℕ), (l.drop a).getD i 0 = l.getD (a + i) 0 := by
    intro l a i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have key : P.1.drop (P.1.idxOf x) = Q.1.drop (Q.1.idxOf x) := by
    refine eq_of_follows (p := fun y ↦ s.mateE y ≠ none) (hP.follows.drop _)
      (hQ.follows.drop _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [List.length_drop] at hi
      rw [hdrop]
      exact mateE_ne_none h hP (by omega)
    · intro i hi
      rw [List.length_drop] at hi
      rw [hdrop]
      exact not_not.2 (mateE_last hP (by omega))
    · intro i hi
      rw [List.length_drop] at hi
      rw [hdrop]
      exact mateE_ne_none h hQ (by omega)
    · intro i hi
      rw [List.length_drop] at hi
      rw [hdrop]
      exact not_not.2 (mateE_last hQ (by omega))
    · rw [Ne, List.drop_eq_nil_iff]
      omega
    · rw [Ne, List.drop_eq_nil_iff]
      omega
    · rw [hdrop, hdrop, Nat.add_zero, Nat.add_zero, getD_idxOf hxP, getD_idxOf hxQ]
  have h1 : (P.1.drop (P.1.idxOf x)).getLast? = P.1.getLast? := by
    rw [List.getLast?_drop, ite_eq_right (by omega)]
  have h2 : (Q.1.drop (Q.1.idxOf x)).getLast? = Q.1.getLast? := by
    rw [List.getLast?_drop, ite_eq_right (by omega)]
  rw [← h1, key, h2]

end Path

/-! ### The flip along a root path -/

/-- The mate edge of the node `x` of the root path `P` after the flip with `j` attached at the
head: entry `i + i % 2` of `j :: P.2`, where `i` is the position of `x` (as in `flipMates`). -/
def flipEdge (j : ℕ) (P : List ℕ × List ℕ) (x : ℕ) : ℕ :=
  (j :: P.2).getD (P.1.idxOf x + P.1.idxOf x % 2) 0

section Flip

variable {X : ℕ} {P : List ℕ × List ℕ}

theorem flipEdge_head (hP : RootPathSpec I s X P) (j : ℕ) : flipEdge j P X = j := by
  have h0 : P.1.idxOf X = 0 := by
    rw [eq_cons hP]
    exact List.idxOf_cons_self
  simp [flipEdge, h0]

/-- **The pairing along a root path**: a node `x ≠ X` of the root path gets a tight edge of the
path joining it to its neighbor `y` on the path (the next node if `x` is odd, the previous one if
`x` is even), and `y` gets the same edge. -/
theorem flip_pair (hP : RootPathSpec I s X P) (j : ℕ) {x : ℕ} (hx : x ∈ P.1) (hxX : x ≠ X) :
    ∃ y ∈ P.1, y ≠ x ∧ flipEdge j P y = flipEdge j P x ∧ flipEdge j P x < I.m ∧
      slack I s (flipEdge j P x) = 0 ∧ Joins I s (flipEdge j P x) x y := by
  have hl := length_edges hP
  have hodd := hP.odd_length
  obtain ⟨i, hi⟩ : ∃ i, i = P.1.idxOf x := ⟨_, rfl⟩
  have hil : i < P.1.length := by rw [hi]; exact idxOf_lt_length hx
  have hxi : P.1.getD i 0 = x := by rw [hi]; exact getD_idxOf hx
  have hfx : flipEdge j P x = (j :: P.2).getD (i + i % 2) 0 := by rw [flipEdge, ← hi]
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact hxX (hxi.symm.trans (getD_zero hP))
  rcases Nat.mod_two_eq_zero_or_one i with h2 | h2
  · -- `x` even: paired with the previous node by the tree edge of that node
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hyk : P.1.idxOf (P.1.getD k 0) = k := idxOf_getD hP.nodup (by omega)
    have hfe : flipEdge j P x = P.2.getD k 0 := by
      rw [hfx, h2, Nat.add_zero, List.getD_cons_succ]
    refine ⟨P.1.getD k 0, getD_mem_of_lt (by omega), fun hyx ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hyx, ← hi] at hyk
      omega
    · rw [hfe, flipEdge, hyk, show k % 2 = 1 by omega, List.getD_cons_succ]
    · rw [hfe]
      exact (hP.edges k (by omega)).1
    · rw [hfe]
      exact (hP.edges k (by omega)).2.1
    · have hj := hP.joins.2 k (by omega)
      rw [hxi] at hj
      rw [hfe]
      exact hj.symm
  · -- `x` odd: paired with the next node by its own tree edge
    have hi1 : i + 1 < P.1.length := by omega
    have hyk : P.1.idxOf (P.1.getD (i + 1) 0) = i + 1 := idxOf_getD hP.nodup hi1
    have hfe : flipEdge j P x = P.2.getD i 0 := by
      rw [hfx, h2, List.getD_cons_succ]
    refine ⟨P.1.getD (i + 1) 0, getD_mem_of_lt hi1, fun hyx ↦ ?_, ?_, ?_, ?_, ?_⟩
    · rw [hyx, ← hi] at hyk
      omega
    · rw [hfe, flipEdge, hyk, show (i + 1) % 2 = 0 by omega, Nat.add_zero, List.getD_cons_succ]
    · rw [hfe]
      exact (hP.edges i (by omega)).1
    · rw [hfe]
      exact (hP.edges i (by omega)).2.1
    · have hj := hP.joins.2 i hi1
      rw [hxi] at hj
      rw [hfe]
      exact hj

/-- A node `x` of the root path `P` of `X` gets a new mate edge that is tight and joins it to a
surface node `y` with the same new mate edge: `y` is the head `Y` of the other root path `Q` (via
`j`) if `x = X`, and the neighbor of `flip_pair` otherwise. -/
theorem flip_side {Y : ℕ} {Q : List ℕ × List ℕ} (hP : RootPathSpec I s X P)
    (hQ : RootPathSpec I s Y Q) (hXY : X ≠ Y) {j : ℕ} (hj : j < I.m) (h0 : slack I s j = 0)
    (hJ : Joins I s j X Y) {M : ℕ → Option ℕ} (hMP : ∀ x ∈ P.1, M x = some (flipEdge j P x))
    (hMQ : ∀ x ∈ Q.1, M x = some (flipEdge j Q x)) {x : ℕ} (hx : x ∈ P.1) :
    ∃ y, s.isSurf I y ∧ y ≠ x ∧ flipEdge j P x < I.m ∧ slack I s (flipEdge j P x) = 0 ∧
      Joins I s (flipEdge j P x) x y ∧ M y = some (flipEdge j P x) := by
  by_cases hxX : x = X
  · subst hxX
    rw [flipEdge_head hP]
    refine ⟨Y, hQ.surf Y (head_mem hQ), Ne.symm hXY, hj, h0, hJ, ?_⟩
    rw [hMQ Y (head_mem hQ), flipEdge_head hQ]
  · obtain ⟨y, hy, hyx, hfy, hfm, hf0, hJy⟩ := flip_pair hP j hx hxX
    exact ⟨y, hP.surf y hy, hyx, hfm, hf0, hJy, by rw [hMP y hy, hfy]⟩

end Flip

/-- A tight edge `e` joining distinct surface nodes `Z` and `y`, the new mate edge of `y`: the
clause `mate_ok` for `Z` and `e`. -/
theorem ok_of_joins (hE : EdgesIn I) (hl : Laminar I s) {M : ℕ → Option ℕ} {Z y e : ℕ}
    (hZ : s.isSurf I Z) (hy : s.isSurf I y) (hyZ : y ≠ Z) (he : e < I.m) (h0 : slack I s e = 0)
    (hJ : Joins I s e Z y) (hMy : M y = some e) :
    e < I.m ∧ slack I s e = 0 ∧ endIn I s e Z ∈ s.vertsOf I Z ∧ other I s e Z ≠ Z ∧
      s.isSurf I (other I s e Z) ∧ M (other I s e Z) = some e := by
  obtain ⟨hu, hv, -⟩ := hE e he
  obtain ⟨hin, hoth⟩ := leaves_of_joins hl.parLt hZ.2.2 hy.2.2 hu hv (Ne.symm hyZ) hJ
  rw [hoth]
  exact ⟨he, h0, hin, hyZ, hy, hMy⟩

/-- **The flipped matching is a matching of `G/Ω` by tight edges** (the clause `mate_ok`, with
the views of `s`, for the new mate function `M`): flipped along two root paths `P`, `Q` whose
heads are joined by the tight edge `j`, and unchanged elsewhere. (The consistency of `hMP` and
`hMQ` is the disjointness of the paths, used by the caller.) -/
theorem mateOk_flip (hE : EdgesIn I) (h : Inv I s) {M : ℕ → Option ℕ} {j X Y : ℕ}
    {P Q : List ℕ × List ℕ} (hP : RootPathSpec I s X P) (hQ : RootPathSpec I s Y Q)
    (hXY : X ≠ Y) (hj : j < I.m) (h0 : slack I s j = 0) (hJ : Joins I s j X Y)
    (hMP : ∀ x ∈ P.1, M x = some (flipEdge j P x))
    (hMQ : ∀ x ∈ Q.1, M x = some (flipEdge j Q x))
    (hMo : ∀ x, s.isSurf I x → x ∉ P.1 → x ∉ Q.1 → M x = s.mateE x) :
    ∀ Z, s.isSurf I Z → ∀ e, M Z = some e →
      e < I.m ∧ slack I s e = 0 ∧ endIn I s e Z ∈ s.vertsOf I Z ∧ other I s e Z ≠ Z ∧
        s.isSurf I (other I s e Z) ∧ M (other I s e Z) = some e := by
  intro Z hZ e hMe
  by_cases hZP : Z ∈ P.1
  · rw [hMP Z hZP, Option.some.injEq] at hMe
    subst hMe
    obtain ⟨y, hy, hyZ, he, he0, hJy, hMy⟩ := flip_side hP hQ hXY hj h0 hJ hMP hMQ hZP
    exact ok_of_joins hE h.toLaminar hZ hy hyZ he he0 hJy hMy
  by_cases hZQ : Z ∈ Q.1
  · rw [hMQ Z hZQ, Option.some.injEq] at hMe
    subst hMe
    obtain ⟨y, hy, hyZ, he, he0, hJy, hMy⟩ :=
      flip_side hQ hP (Ne.symm hXY) hj h0 hJ.symm hMQ hMP hZQ
    exact ok_of_joins hE h.toLaminar hZ hy hyZ he he0 hJy hMy
  rw [hMo Z hZ hZP hZQ] at hMe
  obtain ⟨he, he0, hin, hne, hYs, -⟩ := h.mate_ok Z hZ e hMe
  refine ⟨he, he0, hin, hne, hYs, ?_⟩
  rw [← partner_eq hMe]
  have hpm := h.mateE_partner hZ hMe
  have hpp := h.partner_partner hE hZ hMe
  have hpP : partner I s Z ∉ P.1 := fun hm ↦ hZP (hpp ▸ partner_mem hE h hP hm hpm)
  have hpQ : partner I s Z ∉ Q.1 := fun hm ↦ hZQ (hpp ▸ partner_mem hE h hQ hm hpm)
  rw [hMo _ (h.isSurf_partner hZ hMe) hpP hpQ]
  exact hpm

/-! ### The new state -/

theorem length_flipMates (j : ℕ) (P : List ℕ × List ℕ) (mate : List ℕ) :
    (flipMates j P mate).length = mate.length := by
  simp [flipMates]

theorem getD_flipMates {j x : ℕ} {P : List ℕ × List ℕ} {mate : List ℕ} (hx : x < mate.length) :
    (flipMates j P mate).getD x 0 = if x ∈ P.1 then flipEdge j P x + 1 else mate.getD x 0 := by
  simp only [flipMates, List.getD_eq_getElem?_getD, List.getElem?_mapIdx,
    List.getElem?_eq_getElem hx, Option.map_some, Option.getD_some]
  rfl

theorem getD_map_of_lt {f : ℕ → ℕ} {l : List ℕ} {x : ℕ} (hx : x < l.length) :
    (l.map f).getD x 0 = f (l.getD x 0) := by
  have hx' : x < (l.map f).length := by rw [List.length_map]; exact hx
  rw [List.getD_eq_getElem _ _ hx', List.getElem_map, List.getD_eq_getElem _ _ hx]

theorem length_mate_augment (j : ℕ) : (augment I s j).mate.length = s.mate.length := by
  change (flipMates _ _ (flipMates _ _ s.mate)).length = _
  rw [length_flipMates, length_flipMates]

/-- The new mate edges: flipped on the two root paths, unchanged elsewhere. -/
theorem mateE_augment (hl : Laminar I s) {j x : ℕ} (hx : x < s.size I) :
    (augment I s j).mateE x =
      if x ∈ (rootPath I s (s.top (I.edge j).2)).1 then
        some (flipEdge j (rootPath I s (s.top (I.edge j).2)) x)
      else if x ∈ (rootPath I s (s.top (I.edge j).1)).1 then
        some (flipEdge j (rootPath I s (s.top (I.edge j).1)) x)
      else s.mateE x := by
  have hx' : x < s.mate.length := by rw [hl.len_mate]; exact hx
  have hx'' : x < (flipMates j (rootPath I s (s.top (I.edge j).1)) s.mate).length := by
    rw [length_flipMates]
    exact hx'
  have hm : (augment I s j).mate = flipMates j (rootPath I s (s.top (I.edge j).2))
      (flipMates j (rootPath I s (s.top (I.edge j).1)) s.mate) := rfl
  rw [State.mateE, hm, getD_flipMates hx'', getD_flipMates hx']
  split_ifs <;> rfl

/-- The new labels: exposed nodes are even, all others free. -/
theorem lab_augment (hl : Laminar I s) {j x : ℕ} (hx : x < s.size I) :
    (augment I s j).lab x = if (augment I s j).mateE x = none then 1 else 0 := by
  have hx' : x < (augment I s j).mate.length := by
    rw [length_mate_augment, hl.len_mate]
    exact hx
  have hlab : (augment I s j).label =
      (augment I s j).mate.map fun e ↦ if e = 0 then 1 else 0 := rfl
  rw [State.lab, hlab, getD_map_of_lt hx', State.mateE]
  by_cases h0 : (augment I s j).mate.getD x 0 = 0
  · rw [ite_eq_left h0, ite_eq_left (ptr_eq_none_iff.2 h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt ptr_eq_none_iff.1 h0)]

/-- The common setting of `inv_augment` and `exposed_augment`: the two root paths, their
disjointness, the joining edge and the new mate edges. -/
theorem setup (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (he : evenEven I s j)
    (hd : sameTree I s j = false) :
    ∃ X Y : ℕ, ∃ P Q : List ℕ × List ℕ, RootPathSpec I s X P ∧ RootPathSpec I s Y Q ∧
      (∀ x ∈ P.1, x ∉ Q.1) ∧ P.1.getLast? ≠ Q.1.getLast? ∧ X ≠ Y ∧ Joins I s j X Y ∧
      (∀ x ∈ P.1, (augment I s j).mateE x = some (flipEdge j P x)) ∧
      (∀ x ∈ Q.1, (augment I s j).mateE x = some (flipEdge j Q x)) ∧
      (∀ x, s.isSurf I x → x ∉ P.1 → x ∉ Q.1 → (augment I s j).mateE x = s.mateE x) := by
  obtain ⟨hu, hv, -⟩ := hI.edgesIn j hj
  obtain ⟨hne, hX1, hY1⟩ := he
  have hX0 : s.isSurf I (s.top (I.edge j).1) := h.isSurf_top_of_lt hu
  have hY0 : s.isSurf I (s.top (I.edge j).2) := h.isSurf_top_of_lt hv
  have hPX := rootPath_spec hI h hX0 hX1
  have hPY := rootPath_spec hI h hY0 hY1
  have hlast : (rootPath I s (s.top (I.edge j).1)).1.getLast? ≠
      (rootPath I s (s.top (I.edge j).2)).1.getLast? := by
    simpa [sameTree] using hd
  have hdisj := disjoint h hPX hPY hlast
  refine ⟨_, _, _, _, hPX, hPY, hdisj, hlast, hne,
    (joins_iff h.parLt hX0.2.2 hY0.2.2 hu hv).2 (Or.inl ⟨rfl, rfl⟩), fun x hx ↦ ?_,
    fun x hx ↦ ?_, fun x hx hxP hxQ ↦ ?_⟩
  · rw [mateE_augment h.toLaminar (hPX.surf x hx).1, ite_eq_right (hdisj x hx), ite_eq_left hx]
  · rw [mateE_augment h.toLaminar (hPY.surf x hx).1, ite_eq_left hx]
  · rw [mateE_augment h.toLaminar hx.1, ite_eq_right hxQ, ite_eq_right hxP]

end Augment

open Augment

variable {I : Inst} {s : State}

/-- **The augmentation preserves the invariant.** The flipped matching consists of tight edges
(`mateOk_flip`), the reset forest (exposed nodes even, all others free) holds with any depth, and
the new exposed nodes were exposed, hence even, before (parity). -/
theorem inv_augment (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m) (he : evenEven I s j)
    (h0 : slack I s j = 0) (hd : sameTree I s j = false) : Inv I (augment I s j) := by
  have hE := hI.edgesIn
  obtain ⟨X, Y, P, Q, hP, hQ, -, -, hXY, hJ, hMP, hMQ, hMo⟩ := setup hI h hj he hd
  have hok := mateOk_flip hE h hP hQ hXY hj h0 hJ hMP hMQ hMo
  have hpar : (augment I s j).parent = s.parent := rfl
  have hsurf : (augment I s j).isSurf I = s.isSurf I := isSurf_congr rfl rfl rfl
  have hlab : ∀ x, s.isSurf I x →
      (augment I s j).lab x = if (augment I s j).mateE x = none then 1 else 0 :=
    fun x hx ↦ lab_augment h.toLaminar hx.1
  refine
    { toLaminar := ?_, circ_tight := ?_, dual_nonneg := ?_, feasible := ?_, obj_nonneg := ?_,
      mate_ok := ?_, forest := ?_, parity := ?_ }
  · refine h.toLaminar.congr rfl rfl rfl rfl rfl rfl (length_mate_augment j) ?_ ?_
    · change (List.map _ (augment I s j).mate).length = _
      rw [List.length_map, length_mate_augment, h.len_mate, h.len_label]
    · change (List.map _ s.tedge).length = _
      rw [List.length_map]
  · intro U hU hUa
    have hJ' : Joins I (augment I s j) = Joins I s := by
      funext e a b
      simp only [Joins, vertsOf_congr hpar]
    rw [hJ', slack_congr hpar rfl]
    exact h.circ_tight U hU hUa
  · exact h.dual_nonneg
  · intro j' hj'
    rw [slack_congr hpar rfl]
    exact h.feasible j' hj'
  · exact h.obj_nonneg
  · intro Z hZ e hMe
    rw [hsurf] at hZ
    rw [slack_congr hpar rfl, endIn_congr hpar, vertsOf_congr hpar, other_congr hpar, hsurf]
    exact hok Z hZ e hMe
  · refine ⟨fun _ ↦ 0, fun Z hZ ↦ ?_⟩
    rw [hsurf] at hZ
    by_cases hn : (augment I s j).mateE Z = none
    · exact Or.inl ⟨by rw [hlab Z hZ, ite_eq_left hn], Or.inl hn⟩
    · obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.1 hn
      obtain ⟨-, -, -, -, hYs, hYm⟩ := hok Z hZ e he
      refine Or.inr (Or.inr ⟨by rw [hlab Z hZ, ite_eq_right hn], hn, ?_⟩)
      rw [partner_eq he, other_congr hpar, hlab _ hYs, hYm, ite_eq_right (by simp)]
  · obtain ⟨p, hp1, hp2⟩ := h.parity
    refine ⟨p, fun v hv hl ↦ ?_, ?_⟩
    swap
    · rw [vertsOf_congr hpar, pot_congr hpar rfl]
      exact hp2
    have hT : s.isSurf I (s.top v) := h.isSurf_top_of_lt hv
    rw [top_congr hpar, hlab _ hT] at hl
    have hn : (augment I s j).mateE (s.top v) = none := by
      by_contra hc
      rw [ite_eq_right hc] at hl
      exact hl rfl
    have hnP : s.top v ∉ P.1 := fun hm ↦ by
      rw [hMP _ hm] at hn
      cases hn
    have hnQ : s.top v ∉ Q.1 := fun hm ↦ by
      rw [hMQ _ hm] at hn
      cases hn
    rw [hMo _ hT hnP hnQ] at hn
    rw [pot_congr hpar rfl]
    exact hp1 v hv (by rw [h.lab_eq_one_of_mateE_eq_none hT hn]; omega)

set_option linter.unusedVariables false in
/-- **The augmentation matches two exposed nodes**: the exposed surface nodes after the
augmentation are those before it except the two roots of the root paths, which are distinct.
(The tightness `h0` of `j` is not needed; it is kept for the uniform form of the event lemmas.)
-/
theorem exposed_augment (hI : Hyp I) (h : Inv I s) {j : ℕ} (hj : j < I.m)
    (he : evenEven I s j) (h0 : slack I s j = 0) (hd : sameTree I s j = false) :
    exposed I (augment I s j) + 2 = exposed I s := by
  obtain ⟨X, Y, P, Q, hP, hQ, -, hlast, -, -, hMP, hMQ, hMo⟩ := setup hI h hj he hd
  obtain ⟨rX, hrX⟩ : ∃ r, r = P.1.getLast?.getD X := ⟨_, rfl⟩
  obtain ⟨rY, hrY⟩ : ∃ r, r = Q.1.getLast?.getD Y := ⟨_, rfl⟩
  have hrXP : rX ∈ P.1 := hrX ▸ last_mem hP
  have hrYQ : rY ∈ Q.1 := hrY ▸ last_mem hQ
  have hrXY : rX ≠ rY := fun heq ↦ hlast (by rw [getLast?_eq hP, getLast?_eq hQ, ← hrX, ← hrY,
    heq])
  set A := ((s.surface I).filter fun Z ↦ (augment I s j).mateE Z = none).toFinset with hAdef
  have hA : ∀ Z, Z ∈ A ↔ s.isSurf I Z ∧ (augment I s j).mateE Z = none := by
    intro Z
    simp [hAdef, mem_surface]
  have hB : ∀ Z, Z ∈ ((s.surface I).filter fun Z ↦ s.mateE Z = none).toFinset ↔
      s.isSurf I Z ∧ s.mateE Z = none := by
    intro Z
    simp [mem_surface]
  have key : ((s.surface I).filter fun Z ↦ s.mateE Z = none).toFinset =
      insert rX (insert rY A) := by
    ext Z
    rw [hB, Finset.mem_insert, Finset.mem_insert, hA]
    constructor
    · rintro ⟨hZ, hn⟩
      by_cases hZP : Z ∈ P.1
      · exact Or.inl (hrX ▸ eq_last h hP hZP hn)
      by_cases hZQ : Z ∈ Q.1
      · exact Or.inr (Or.inl (hrY ▸ eq_last h hQ hZQ hn))
      exact Or.inr (Or.inr ⟨hZ, by rw [hMo Z hZ hZP hZQ]; exact hn⟩)
    · rintro (rfl | rfl | ⟨hZ, hn⟩)
      · exact ⟨hP.surf _ hrXP, hrX ▸ hP.root⟩
      · exact ⟨hQ.surf _ hrYQ, hrY ▸ hQ.root⟩
      · have hZP : Z ∉ P.1 := fun hm ↦ by
          rw [hMP Z hm] at hn
          cases hn
        have hZQ : Z ∉ Q.1 := fun hm ↦ by
          rw [hMQ Z hm] at hn
          cases hn
        exact ⟨hZ, by rw [← hMo Z hZ hZP hZQ]; exact hn⟩
  have hYA : rY ∉ A := by
    rw [hA]
    rintro ⟨-, hn⟩
    rw [hMQ _ hrYQ] at hn
    cases hn
  have hXA : rX ∉ insert rY A := by
    rw [Finset.mem_insert, hA]
    rintro (heq | ⟨-, hn⟩)
    · exact hrXY heq
    · rw [hMP _ hrXP] at hn
      cases hn
  unfold exposed
  rw [surface_congr (s := s) (s' := augment I s j) rfl rfl rfl,
    ← List.toFinset_card_of_nodup (nodup_surface.filter _),
    ← List.toFinset_card_of_nodup (nodup_surface.filter _), key,
    Finset.card_insert_of_notMem hXA, Finset.card_insert_of_notMem hYA]

end GraphicTSP.Matching.Edmonds
