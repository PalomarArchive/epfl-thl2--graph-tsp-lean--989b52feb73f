module

public import GraphicTSP.Ring.Circle

/-!
# Simplifying the groups (§6.3)

The groups attached to the circle are simplified into a configuration `Ring.Cfg` (Definition 6.5,
Lemmas 6.6–6.8):

* a **fixed part** `fixd` on the vertices `fixU`: even at every vertex of the piece and attached
  to the circle (fixed groups, one-site groups fixed at a cheapest selection, two-site groups
  fixed at parity zero, cycles of binary links fixed in their selected state);
* **binary links** (`Ring.Bin`): two-site groups with their realizations `m0`, `m1` at common
  parity `0` and `1` at the two sites, of sizes `C1 < C0`, valued `(C0 + 2 C1) / 3`
  (Definition 6.5(ii));
* the remaining **variable groups**, each with at least three sites.

The simplified charge `F'` (`Cfg.F`) is at most the charge `F` of the groups.

The construction `Ring.simplify` (with a minimum join algorithm as a parameter) fixes the fixed and
one-site groups, turns the two-site groups into binary links via the fixed-bit two-state form of
the 2/3 theorem on their split graphs, and then simplifies the binary links (`Ring.binLoop`):
parallel pairs are fixed when at most two sites are used, and while every segment between
consecutive used sites is spanned by a binary link, one spanning link per segment is fixed.
`Ring.simplify_spec`: the result is valid, `F' ≤ F`, and it is simplified (`Ring.Cfg.Simple`).
-/

@[expose] public section

namespace GraphicTSP

open Finset MGraph

namespace Ring

/-- A multiset given as a list aligned with the edges has size the sum of the list. -/
theorem size_mult {Gx : MGraph} {m : List ℕ} (hm : m.length = Gx.edges.length) :
    Gx.size (Gx.mult m) = m.sum := by
  unfold MGraph.size MGraph.mult
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ m.getD i 0), ← hm]
  clear hm
  induction m with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih]; ring

/-- A **binary link** (Definition 6.5(ii)): a group using exactly two sites, at positions `x ≠ y`,
with vertices `U` and realizations `m0`, `m1` (aligned with the host edges) at common parity `0` and
`1` at the two sites. -/
structure Bin where
  x : ℕ
  y : ℕ
  U : List ℕ
  m0 : List ℕ
  m1 : List ℕ

namespace Bin

variable (b : Bin)

/-- The cost at parity `0`. -/
def C0 : ℕ := b.m0.sum

/-- The cost at parity `1`. -/
def C1 : ℕ := b.m1.sum

/-- The value of the binary link `C0 - (C0 - C1) y'` at `y' = 2/3` (Definition 6.5(ii)). -/
def val : ℚ := ((b.C0 : ℚ) + 2 * b.C1) / 3

/-- The realization at parity `β`. -/
def m (β : Bool) : List ℕ := if β then b.m1 else b.m0

/-- The cost at parity `β`. -/
def C (β : Bool) : ℕ := (b.m β).sum

/-- The binary link is **valid** on the ring input `ri`: distinct sites on the circle, vertices in
the piece off the circle, `C1 < C0`, and both realizations inside the group and its sites, even
on the group, with parity `β` exactly at the two sites, attached to the circle, and for `β = 1`
joining the two sites. -/
def OK (Gx : MGraph) (ri : RingIn) : Prop :=
  b.x < ri.k ∧ b.y < ri.k ∧ b.x ≠ b.y ∧ b.U ⊆ ri.W ∧ b.U.Disjoint ri.cyc ∧ b.C1 < b.C0 ∧
    ∀ β : Bool, (b.m β).length = Gx.edges.length ∧
      Gx.InsideOn (Gx.mult (b.m β)) (b.U ++ ri.cyc) ∧
      (∀ u ∈ b.U, Even (Gx.degOf (Gx.mult (b.m β)) u)) ∧
      (∀ i < ri.k, Gx.degOf (Gx.mult (b.m β)) (ri.pos i) % 2 =
        if β && (i == b.x || i == b.y) then 1 else 0) ∧
      AttOn Gx (Gx.mult (b.m β)) b.U ri.cyc ∧
      (β = true → Gx.Linked (fun e ↦ 0 < Gx.mult (b.m β) e) (ri.pos b.x) (ri.pos b.y))

theorem C_false : b.C false = b.C0 := rfl
theorem C_true : b.C true = b.C1 := rfl

end Bin

/-- A **simplified configuration** of the groups at a circle. -/
structure Cfg where
  fixU : List ℕ
  fixd : List ℕ
  bins : List Bin
  vars : List Group

namespace Cfg

variable (cf : Cfg)

/-- The simplified charge `F'`: the fixed cost, the values of the binary links and the charges
of the remaining variable groups. -/
def F : ℚ := (cf.fixd.sum : ℚ) + (cf.bins.map Bin.val).sum + (cf.vars.map Group.charge).sum

/-- The sites (positions) of a variable group. -/
def sites (ri : RingIn) (g : Group) : List ℕ := (g.net.inc.map fun j ↦ ri.cyc.idxOf j.far).dedup

/-- The used sites: those of the binary links and of the remaining variable groups. -/
def used (ri : RingIn) : List ℕ :=
  ((cf.bins.flatMap fun b ↦ [b.x, b.y]) ++ cf.vars.flatMap (sites ri)).dedup

/-- The configuration is **valid** on the ring input `ri`. -/
def OK (Gx : MGraph) (ri : RingIn) : Prop :=
  cf.fixd.length = Gx.edges.length ∧ cf.fixU ⊆ ri.W ∧
    Gx.InsideOn (Gx.mult cf.fixd) ri.W ∧ (∀ v ∈ ri.W, Even (Gx.degOf (Gx.mult cf.fixd) v)) ∧
    AttOn Gx (Gx.mult cf.fixd) cf.fixU ri.cyc ∧
    (∀ b ∈ cf.bins, b.OK Gx ri) ∧
    (∀ g ∈ cf.vars, g.var = true ∧ g.Valid Gx ri.cyc ∧ g.U ⊆ ri.W ∧ 3 ≤ (sites ri g).length) ∧
    ri.W ⊆ ri.cyc ++ cf.fixU ++ cf.bins.flatMap Bin.U ++ cf.vars.flatMap Group.U

end Cfg

/-! ### Edge sets of group graphs as selections -/

/-- The number of selected entries of the edge list `E` (selection read from `l` at offset `off`)
incident with `v`. -/
def cntInc (E : List (ℕ × ℕ)) (l : List Bool) (off v : ℕ) : ℕ :=
  ∑ i ∈ range E.length,
    if ((E.getD i (0, 0)).1 == v || (E.getD i (0, 0)).2 == v) && l.getD (off + i) false then 1
    else 0

theorem degOf_bits (K : MGraph) (l : List Bool) (v : ℕ) :
    K.degOf (K.ind (K.bits l)) v = cntInc K.edges l 0 v := by
  unfold MGraph.degOf cntInc
  have : ∀ e : K.Edge, (if K.Incident e v then K.ind (K.bits l) e else 0) =
      (fun i ↦ if ((K.edges.getD i (0, 0)).1 == v || (K.edges.getD i (0, 0)).2 == v) &&
        l.getD (0 + i) false then 1 else 0) e.val := by
    intro e
    have he : K.ends e = K.edges.getD e.val (0, 0) := by
      rw [List.getD_eq_getElem _ _ e.isLt]; rfl
    simp only [MGraph.Incident, he, MGraph.ind, MGraph.bits, Nat.zero_add]
    generalize K.edges.getD e.val (0, 0) = p
    by_cases h1 : p.1 = v <;> by_cases h2 : p.2 = v <;> simp [h1, h2]
  rw [Finset.sum_congr rfl fun e _ ↦ this e]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if ((K.edges.getD i (0, 0)).1 == v ||
    (K.edges.getD i (0, 0)).2 == v) && l.getD (0 + i) false then 1 else 0) K.edges.length

theorem cntInc_append (E₁ E₂ : List (ℕ × ℕ)) (l : List Bool) (off v : ℕ) :
    cntInc (E₁ ++ E₂) l off v = cntInc E₁ l off v + cntInc E₂ l (off + E₁.length) v := by
  unfold cntInc
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by omega), show E₁.length + i - E₁.length = i by omega,
      Nat.add_assoc]

theorem length_filter_zip {α β : Type*} (A : List α) (B : List β) (a₀ : α) (b₀ : β)
    (q : α × β → Bool) (hAB : A.length = B.length) :
    ((A.zip B).filter q).length =
      ∑ i ∈ range A.length, if q (A.getD i a₀, B.getD i b₀) then 1 else 0 := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp at hAB
    | cons b B =>
      simp only [List.zip_cons_cons, List.filter_cons, List.length_cons, Finset.sum_range_succ',
        List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih B (by simpa using hAB)]
      by_cases h : q (a, b) = true <;> simp [h]

theorem sum_map_zip {α β : Type*} (A : List α) (B : List β) (a₀ : α) (b₀ : β)
    (f : α × β → ℚ) (hAB : A.length = B.length) :
    ((A.zip B).map f).sum = ∑ i ∈ range A.length, f (A.getD i a₀, B.getD i b₀) := by
  induction A generalizing B with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp at hAB
    | cons b B =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons,
        Finset.sum_range_succ', List.getD_cons_succ, List.getD_cons_zero]
      rw [ih B (by simpa using hAB)]; ring

/-- The selection of a network read from a Boolean list aligned with `H.edges ++ links`: the
auxiliary names from the first entries, the incidence names from the next ones. -/
def selOf (N : Net) (l : List Bool) (s : ℕ) : Bool :=
  if s ∈ N.aux then l.getD (N.aux.idxOf s) false
  else if s ∈ N.ext then l.getD (N.aux.length + N.ext.idxOf s) false else false

theorem selOf_aux {N : Net} (hnd : (N.aux ++ N.ext).Nodup) (l : List Bool) {i : ℕ}
    (hi : i < N.aux.length) : selOf N l (N.aux.getD i 0) = l.getD i false := by
  have hnd' := (List.nodup_append.1 hnd).1
  rw [List.getD_eq_getElem _ _ hi]
  simp [selOf, hnd']

theorem selOf_ext {N : Net} (hnd : (N.aux ++ N.ext).Nodup) (l : List Bool) {t : ℕ}
    (ht : t < N.ext.length) : selOf N l (N.ext.getD t 0) = l.getD (N.aux.length + t) false := by
  obtain ⟨h1, h2, h3⟩ := List.nodup_append.1 hnd
  rw [List.getD_eq_getElem _ _ ht]
  have hmem : N.ext[t] ∉ N.aux := fun h ↦ h3 _ h _ (List.getElem_mem ht) rfl
  simp [selOf, hmem, h2]

/-- The shape of a **group graph** `K` of the network `N`: the auxiliary edges, then one link
per incidence from its attachment to a vertex outside `H`, then extra edges outside `H`. -/
structure GrpGraph (N : Net) (K : MGraph) (lk ex : List (ℕ × ℕ)) : Prop where
  edges : K.edges = N.H.edges ++ lk ++ ex
  lk_len : lk.length = N.inc.length
  lk_fst : lk.map Prod.fst = N.att
  lk_snd : ∀ p ∈ lk, p.2 ∉ N.H.verts
  ex_out : ∀ p ∈ ex, p.1 ∉ N.H.verts ∧ p.2 ∉ N.H.verts

variable {N : Net} {K : MGraph} {lk ex : List (ℕ × ℕ)}

theorem GrpGraph.lk_getD (hK : GrpGraph N K lk ex) (t : ℕ) :
    (lk.getD t (0, 0)).1 = N.att.getD t 0 := by
  have : (lk.map Prod.fst).getD t 0 = N.att.getD t 0 := by rw [hK.lk_fst]
  rw [← this, show (0 : ℕ) = Prod.fst ((0, 0) : ℕ × ℕ) from rfl, List.getD_map]

theorem getD_mem' {α : Type*} {l : List α} {i : ℕ} (d : α) (hi : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-- An even edge set of a group graph is an even selection of its network. -/
theorem evenSel_of_even (hN : N.WF) (hK : GrpGraph N K lk ex) {l : List Bool}
    (hev : ∀ v ∈ N.H.verts, Even (K.degOf (K.ind (K.bits l)) v)) : N.EvenSel (selOf N l) := by
  obtain ⟨-, haux, -, hatt, -, -, hext, hnd⟩ := hN
  intro x hx
  have h := hev x hx
  rw [degOf_bits, hK.edges, cntInc_append, cntInc_append] at h
  have h3 : cntInc ex l (0 + (N.H.edges ++ lk).length) x = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := hK.ex_out _ (getD_mem' (0, 0) (Finset.mem_range.1 hi))
    have e1 : ((ex.getD i (0, 0)).1 == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro h; exact this.1 (h ▸ hx)
    have e2 : ((ex.getD i (0, 0)).2 == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro h; exact this.2 (h ▸ hx)
    rw [e1, e2]; simp
  have hlen : N.ext.length = N.att.length := by rw [hext, List.length_map, hatt]
  have h1 : ((N.H.edges.zip N.aux).filter fun p ↦ (p.1.1 == x || p.1.2 == x) &&
      selOf N l p.2).length = cntInc N.H.edges l 0 x := by
    rw [length_filter_zip _ _ (0, 0) 0 _ haux.symm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [selOf_aux hnd l (by rw [haux]; exact Finset.mem_range.1 hi), Nat.zero_add]
  have h2 : ((N.att.zip N.ext).filter fun p ↦ p.1 == x && selOf N l p.2).length =
      cntInc lk l (0 + N.H.edges.length) x := by
    rw [length_filter_zip _ _ 0 0 _ hlen.symm]
    unfold cntInc
    rw [hK.lk_len, ← hatt]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht' : t < N.ext.length := by rw [hlen]; exact Finset.mem_range.1 ht
    have htl : t < lk.length := by
      have := Finset.mem_range.1 ht; rw [hK.lk_len]; omega
    have hout := hK.lk_snd _ (getD_mem' (0, 0) htl)
    have e2 : ((lk.getD t (0, 0)).2 == x) = false := by
      rw [beq_eq_false_iff_ne]; rintro h; exact hout (h ▸ hx)
    rw [selOf_ext hnd l ht', hK.lk_getD, e2, Bool.or_false, Nat.zero_add, haux]
  rw [h3, Nat.add_zero, ← h1, ← h2] at h
  exact h

/-! ### The group graphs: `closeAt` and the split graph -/

theorem le_foldr_max {L : List ℕ} {v : ℕ} (hv : v ∈ L) : v ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hv
  | cons a L ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hv with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- The closing vertex of a network (`ρ` of `Net.closeAt`). -/
def root (N : Net) : ℕ := N.H.verts.foldr max 0 + 1

theorem lt_root {v : ℕ} (hv : v ∈ N.H.verts) : v < root N := by
  have := le_foldr_max hv; unfold root; omega

theorem root_not_mem : root N ∉ N.H.verts := fun h ↦ lt_irrefl _ (lt_root h)

theorem root_succ_not_mem : root N + 1 ∉ N.H.verts := fun h ↦ by have := lt_root h; omega

theorem closeAt_eq (N : Net) :
    N.closeAt = ⟨root N :: N.H.verts, N.H.edges ++ N.att.map fun a ↦ (a, root N)⟩ := rfl

theorem grpGraph_closeAt (hN : N.WF) :
    GrpGraph N N.closeAt (N.att.map fun a ↦ (a, root N)) [] where
  edges := by rw [closeAt_eq, List.append_nil]
  lk_len := by rw [List.length_map]; exact hN.2.2.2.1
  lk_fst := by rw [List.map_map]; exact List.map_id' _
  lk_snd := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hp
    exact root_not_mem
  ex_out := by simp

/-- The **split graph** of a network with a side for each incidence (Lemma 6.7): `H`, each link
to the root `ρ` or (side `true`) to `ρ + 1`, and last the extra edge `ρ (ρ + 1)`. -/
def splitAt (N : Net) (side : List Bool) : MGraph :=
  ⟨root N :: (root N + 1) :: N.H.verts,
    N.H.edges ++ (N.att.zip side).map (fun p ↦ (p.1, if p.2 then root N + 1 else root N)) ++
      [(root N, root N + 1)]⟩

/-- The links of the split graph. -/
def splitLinks (N : Net) (side : List Bool) : List (ℕ × ℕ) :=
  (N.att.zip side).map fun p ↦ (p.1, if p.2 then root N + 1 else root N)

theorem grpGraph_splitAt (hN : N.WF) {side : List Bool} (hs : side.length = N.inc.length) :
    GrpGraph N (splitAt N side) (splitLinks N side) [(root N, root N + 1)] where
  edges := rfl
  lk_len := by
    simp only [splitLinks, List.length_map, List.length_zip, hs, hN.2.2.2.1, min_self]
  lk_fst := by
    rw [splitLinks, List.map_map]
    exact List.map_fst_zip (by rw [hs, hN.2.2.2.1])
  lk_snd := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    split_ifs
    · exact root_succ_not_mem
    · exact root_not_mem
  ex_out := by simp [root_not_mem, root_succ_not_mem]

theorem closeAt_wf (hN : N.WF) : N.closeAt.WF := by
  obtain ⟨hH, -, -, -, -, hatt, -⟩ := hN
  refine ⟨List.nodup_cons.2 ⟨root_not_mem, hH.1⟩, fun p hp ↦ ?_⟩
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨h1, h2, h3⟩ := hH.2 p hp
    exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hp
    exact ⟨List.mem_cons_of_mem _ (hatt a ha), List.mem_cons_self, fun h ↦ by
      simp only at h; exact root_not_mem (h ▸ hatt a ha)⟩

theorem splitAt_wf (hN : N.WF) (side : List Bool) : (splitAt N side).WF := by
  obtain ⟨hH, -, -, -, -, hatt, -⟩ := hN
  refine ⟨?_, fun p hp ↦ ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨root_succ_not_mem, hH.1⟩⟩
    simp only [List.mem_cons, not_or]
    exact ⟨by omega, root_not_mem⟩
  · simp only [splitAt, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with (hp | ⟨q, hq, rfl⟩) | rfl
    · obtain ⟨h1, h2, h3⟩ := hH.2 p hp
      exact ⟨by simp [splitAt, h1], by simp [splitAt, h2], h3⟩
    · have ha := hatt _ (List.of_mem_zip hq).1
      refine ⟨by simp [splitAt, ha], by split_ifs <;> simp [splitAt], fun h ↦ ?_⟩
      simp only at h
      split_ifs at h
      · exact root_succ_not_mem (h ▸ ha)
      · exact root_not_mem (h ▸ ha)
    · exact ⟨by simp [splitAt], by simp [splitAt], by simp⟩

theorem noBridge_of_isBridgeless {K : MGraph} (hK : K.WF) (hb : K.IsBridgeless) : K.NoBridge := by
  intro f
  have hf := hK.2 _ (List.get_mem K.edges f)
  exact hb.2 f _ hf.1 _ hf.2.1

theorem ends_eq_getD {K : MGraph} (e : K.Edge) : K.ends e = K.edges.getD e.val (0, 0) := by
  rw [List.getD_eq_getElem _ _ e.isLt]; rfl

/-- Edges of a prefix graph link in the larger graph. -/
theorem linked_of_prefix {H K : MGraph} {rest : List (ℕ × ℕ)} (hK : K.edges = H.edges ++ rest)
    {a b : ℕ} (h : H.Linked (fun _ ↦ True) a b) :
    K.Linked (fun e ↦ e.val < H.edges.length) a b := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, -, he⟩ := hab
    have hlt : e.val < K.edges.length := by rw [hK, List.length_append]; have := e.isLt; omega
    have hg : K.edges.getD e.val (0, 0) = H.edges.getD e.val (0, 0) := by
      rw [hK, List.getD_append _ _ _ _ e.isLt]
    have hends : K.ends ⟨e.val, hlt⟩ = (a, b) := by
      rw [ends_eq_getD]; change K.edges.getD e.val (0, 0) = (a, b)
      rw [hg, ← ends_eq_getD, he]
    exact Relation.EqvGen.rel _ _ ⟨⟨e.val, hlt⟩, e.isLt, hends⟩
  | refl => exact MGraph.Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem splitAt_getD (hN : N.WF) {side : List Bool} (hs : side.length = N.inc.length) (i : ℕ) :
    (splitAt N side).edges.getD i (0, 0) =
      if i < N.H.edges.length then N.H.edges.getD i (0, 0)
      else if i < N.H.edges.length + N.inc.length then
        (N.att.getD (i - N.H.edges.length) 0,
          if side.getD (i - N.H.edges.length) false then root N + 1 else root N)
      else if i = N.H.edges.length + N.inc.length then (root N, root N + 1) else (0, 0) := by
  have hatt := hN.2.2.2.1
  have hlk : (splitLinks N side).length = N.inc.length := (grpGraph_splitAt hN hs).lk_len
  change (N.H.edges ++ splitLinks N side ++ [(root N, root N + 1)]).getD i (0, 0) = _
  by_cases h1 : i < N.H.edges.length
  · simp only [h1, ↓reduceIte]
    rw [List.getD_append _ _ _ _ (by simp [hlk]; omega), List.getD_append _ _ _ _ h1]
  · by_cases h2 : i < N.H.edges.length + N.inc.length
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getD_append _ _ _ _ (by simp [hlk]; omega),
        List.getD_append_right _ _ _ _ (by omega)]
      have ht : i - N.H.edges.length < (N.att.zip side).length := by
        simp only [List.length_zip, hs, hatt, min_self]; omega
      have ha : N.att.getD (i - N.H.edges.length) 0 = N.att[i - N.H.edges.length] :=
        List.getD_eq_getElem _ _ (by omega)
      have hsd : side.getD (i - N.H.edges.length) false = side[i - N.H.edges.length] :=
        List.getD_eq_getElem _ _ (by omega)
      rw [splitLinks, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
        List.getElem_zip, ha, hsd]
    · by_cases h3 : i = N.H.edges.length + N.inc.length
      · subst h3
        simp only [h1, h2, ↓reduceIte]
        rw [List.getD_append_right _ _ _ _ (by simp [hlk])]
        simp [hlk]
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [List.getD_append_right _ _ _ _ (by simp [hlk]; omega)]
        rw [List.getD_eq_default _ _ (by simp [hlk]; omega)]

theorem closeAt_getD (hN : N.WF) (i : ℕ) :
    N.closeAt.edges.getD i (0, 0) =
      if i < N.H.edges.length then N.H.edges.getD i (0, 0)
      else if i < N.H.edges.length + N.inc.length then
        (N.att.getD (i - N.H.edges.length) 0, root N)
      else (0, 0) := by
  have hatt := hN.2.2.2.1
  rw [closeAt_eq]
  change (N.H.edges ++ N.att.map fun a ↦ (a, root N)).getD i (0, 0) = _
  by_cases h1 : i < N.H.edges.length
  · simp only [h1, ↓reduceIte]; rw [List.getD_append _ _ _ _ h1]
  · by_cases h2 : i < N.H.edges.length + N.inc.length
    · simp only [h1, h2, ↓reduceIte]
      have ha : N.att.getD (i - N.H.edges.length) 0 = N.att[i - N.H.edges.length] :=
        List.getD_eq_getElem _ _ (by omega)
      rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_eq_getElem _ _ (by simp [hatt]; omega), List.getElem_map, ha]
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getD_eq_default _ _ (by simp [hatt]; omega)]

/-- Identifying `ρ + 1` with the root `ρ` (contracting the extra edge of the split graph). -/
def phiR (N : Net) (v : ℕ) : ℕ := if v = root N + 1 then root N else v

/-- **The split graph is bridgeless** (Lemma 6.7(a)): the extra edge lies on a cycle through the
connected `H` (both sides are used), and cycles of the bridgeless `closeAt` lift, through the
extra edge where they pass the root. -/
theorem noBridge_splitAt (hN : N.WF) (hbr : N.closeAt.IsBridgeless) (hconn : N.H.IsConnected)
    {side : List Bool} (hs : side.length = N.inc.length) {t₀ t₁ : ℕ}
    (ht₀ : t₀ < N.inc.length) (ht₁ : t₁ < N.inc.length) (hs₀ : side.getD t₀ false = false)
    (hs₁ : side.getD t₁ false = true) : (splitAt N side).NoBridge := by
  have hH := hN.1
  have hatt := hN.2.2.2.1
  have hattv := hN.2.2.2.2.2.1
  have hSlen : (splitAt N side).edges.length = N.H.edges.length + N.inc.length + 1 := by
    simp [splitAt, hs, hatt]; omega
  have hClen : N.closeAt.edges.length = N.H.edges.length + N.inc.length := by
    simp [closeAt_eq, hatt]
  have hHv : ∀ i < N.H.edges.length, (N.H.edges.getD i (0, 0)).1 ∈ N.H.verts ∧
      (N.H.edges.getD i (0, 0)).2 ∈ N.H.verts := fun i hi ↦
    ⟨(hH.2 _ (getD_mem' _ hi)).1, (hH.2 _ (getD_mem' _ hi)).2.1⟩
  have hne : ∀ v ∈ N.H.verts, v ≠ root N + 1 := fun v hv h ↦ root_succ_not_mem (h ▸ hv)
  have E1 : ∀ i < N.H.edges.length + N.inc.length, N.closeAt.edges.getD i (0, 0) =
      (phiR N ((splitAt N side).edges.getD i (0, 0)).1,
        phiR N ((splitAt N side).edges.getD i (0, 0)).2) := by
    intro i hi
    rw [closeAt_getD hN, splitAt_getD hN hs]
    by_cases h1 : i < N.H.edges.length
    · simp only [h1, ↓reduceIte, phiR, hne _ (hHv i h1).1, hne _ (hHv i h1).2]
    · have hav : N.att.getD (i - N.H.edges.length) 0 ∈ N.H.verts :=
        hattv _ (getD_mem' _ (by rw [hatt]; omega))
      simp only [h1, hi, ↓reduceIte, phiR, hne _ hav]
      by_cases hsd : side.getD (i - N.H.edges.length) false = true
      · simp only [hsd, ↓reduceIte]
      · simp only [hsd, Bool.false_eq_true, ↓reduceIte, (Nat.succ_ne_self (root N)).symm]
  have hstar : N.H.edges.length + N.inc.length < (splitAt N side).edges.length := by omega
  have hSstar : (splitAt N side).ends ⟨N.H.edges.length + N.inc.length, hstar⟩ =
      (root N, root N + 1) := by
    rw [ends_eq_getD]
    change (splitAt N side).edges.getD (N.H.edges.length + N.inc.length) (0, 0) = _
    have a1 : ¬ (N.H.edges.length + N.inc.length < N.H.edges.length) := by omega
    rw [splitAt_getD hN hs]
    simp only [a1, lt_irrefl, ↓reduceIte]
  -- the root and `root N + 1` are linked by the extra edge
  have hφ : ∀ (fi : ℕ), fi ≠ N.H.edges.length + N.inc.length → ∀ v,
      (splitAt N side).Linked (fun e ↦ e.val ≠ fi) v (phiR N v) := by
    intro fi hfi v
    by_cases hv : v = root N + 1
    · simp only [hv, phiR, ↓reduceIte]
      have := linked_ends (G := splitAt N side) (S := fun e ↦ e.val ≠ fi)
        (e := ⟨N.H.edges.length + N.inc.length, hstar⟩)
        (Ne.symm hfi)
      rw [hSstar] at this; exact this.symm
    · simp only [hv, phiR, ↓reduceIte]; exact MGraph.Linked.refl _ _
  have lift : ∀ (fi : ℕ), fi ≠ N.H.edges.length + N.inc.length → ∀ a b,
      N.closeAt.Linked (fun e ↦ e.val ≠ fi) a b →
      (splitAt N side).Linked (fun e ↦ e.val ≠ fi) a b := by
    intro fi hfi a b h
    induction h with
    | rel a b hab =>
      obtain ⟨e, he, hends⟩ := hab
      have hi : e.val < N.H.edges.length + N.inc.length := hClen ▸ e.isLt
      have hiS : e.val < (splitAt N side).edges.length := by omega
      have h1 := linked_ends (G := splitAt N side) (S := fun e ↦ e.val ≠ fi) (e := ⟨e.val, hiS⟩) he
      have h2 : (phiR N ((splitAt N side).ends ⟨e.val, hiS⟩).1,
          phiR N ((splitAt N side).ends ⟨e.val, hiS⟩).2) = (a, b) := by
        rw [ends_eq_getD, ← E1 _ hi, ← hends, ends_eq_getD]
      simp only [Prod.mk.injEq] at h2
      rw [← h2.1, ← h2.2]
      exact (hφ fi hfi _).symm.trans (h1.trans (hφ fi hfi _))
    | refl => exact MGraph.Linked.refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hCnb := noBridge_of_isBridgeless (closeAt_wf hN) hbr
  intro f
  by_cases hf : f.val = N.H.edges.length + N.inc.length
  · -- the extra edge: around through `H`
    have hfe : f = ⟨N.H.edges.length + N.inc.length, hstar⟩ := Fin.ext hf
    rw [hfe, hSstar]
    have hl : ∀ t (ht : t < N.inc.length),
        (splitAt N side).ends ⟨N.H.edges.length + t, by rw [hSlen]; omega⟩ =
        (N.att.getD t 0, if side.getD t false then root N + 1 else root N) := by
      intro t ht
      rw [ends_eq_getD]; change (splitAt N side).edges.getD (N.H.edges.length + t) (0, 0) = _
      rw [splitAt_getD hN hs]
      simp [ht, show ¬ N.H.edges.length + t < N.H.edges.length by omega]
    have l₀ := linked_ends (G := splitAt N side)
      (S := fun e ↦ e ≠ ⟨N.H.edges.length + N.inc.length, hstar⟩)
      (e := ⟨N.H.edges.length + t₀, by omega⟩) (fun h ↦ by simp [Fin.ext_iff] at h; omega)
    have l₁ := linked_ends (G := splitAt N side)
      (S := fun e ↦ e ≠ ⟨N.H.edges.length + N.inc.length, hstar⟩)
      (e := ⟨N.H.edges.length + t₁, by omega⟩) (fun h ↦ by simp [Fin.ext_iff] at h; omega)
    rw [hl t₀ ht₀, hs₀] at l₀
    rw [hl t₁ ht₁, hs₁] at l₁
    simp only [Bool.false_eq_true, ↓reduceIte] at l₀ l₁
    have hmid := linked_of_prefix (K := splitAt N side) (H := N.H)
      (rest := splitLinks N side ++ [(root N, root N + 1)])
      (by change N.H.edges ++ splitLinks N side ++ _ = _; rw [List.append_assoc])
      (hconn _ (hattv _ (getD_mem' 0 (by rw [hatt]; exact ht₀))) _
        (hattv _ (getD_mem' 0 (by rw [hatt]; exact ht₁))))
    have hmid' := hmid.mono (T := fun e ↦ e ≠ ⟨N.H.edges.length + N.inc.length, hstar⟩)
        fun e he h ↦ by
      have := congrArg Fin.val h; simp only at this; omega
    exact l₀.symm.trans (hmid'.trans l₁)
  · have hfC : f.val < N.closeAt.edges.length := by have := f.isLt; omega
    have h0 := hCnb ⟨f.val, hfC⟩
    have h0' : N.closeAt.Linked (fun e ↦ e.val ≠ f.val) _ _ := h0.mono fun e he h ↦ he (Fin.ext h)
    have h1 := lift f.val hf _ _ h0'
    have hE : N.closeAt.ends ⟨f.val, hfC⟩ =
        (phiR N ((splitAt N side).ends f).1, phiR N ((splitAt N side).ends f).2) := by
      rw [ends_eq_getD, ends_eq_getD]; exact E1 _ (by omega)
    rw [hE] at h1
    have h2 := (hφ f.val hf _).trans (h1.trans (hφ f.val hf _).symm)
    exact h2.mono fun e he h ↦ he (congrArg Fin.val h)

/-! ### Weights, costs and parities of selections read from group graphs -/

/-- The weights of the links: `cExt + 1`, less `2` on the designated link `0` (its provision is
paid when it is unselected). -/
def linkW (N : Net) : List ℚ :=
  (List.range N.inc.length).map fun t ↦ N.cExt.getD t 0 + 1 - if t = 0 then 2 else 0

theorem length_linkW (N : Net) : (linkW N).length = N.inc.length := by simp [linkW]

theorem jcost_eq (q : JoinQuery) (l : List Bool) :
    q.cost (q.G.bits l) =
      ∑ i ∈ range q.G.edges.length, if l.getD i false then q.w.getD i 0 else 0 := by
  unfold JoinQuery.cost MGraph.bits
  exact Fin.sum_univ_eq_sum_range (fun i ↦ if l.getD i false then q.w.getD i 0 else 0) _

/-- The selected links of `selOf N l` satisfying `P`, counted by the link entries of `l`. -/
theorem count_selP (hN : N.WF) (l : List Bool) (P : Inc → Bool) :
    (N.inc.filter fun j ↦ selOf N l (extName j.edge) && P j).length =
      ∑ t ∈ range N.inc.length,
        if l.getD (N.H.edges.length + t) false && P (N.inc.getD t ⟨0, 0, 0⟩) then 1 else 0 := by
  obtain ⟨-, haux, -, -, -, -, hext, hnd⟩ := hN
  have h := length_filter_zip N.inc N.inc ⟨0, 0, 0⟩ ⟨0, 0, 0⟩
    (fun p ↦ selOf N l (extName p.1.edge) && P p.1) rfl
  have hz : ((N.inc.zip N.inc).filter fun p ↦ selOf N l (extName p.1.edge) && P p.1).length =
      (N.inc.filter fun j ↦ selOf N l (extName j.edge) && P j).length := by
    have := length_filter_zip_map N.inc id fun j _ ↦ selOf N l (extName j.edge) && P j
    simpa using this
  rw [← hz, h]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hti : t < N.inc.length := Finset.mem_range.1 ht
  have ht' : t < N.ext.length := by rw [hext, List.length_map]; exact hti
  have he : extName (N.inc.getD t ⟨0, 0, 0⟩).edge = N.ext.getD t 0 := by
    rw [hext, List.getD_eq_getElem _ _ hti, List.getD_eq_getElem _ _ (by simpa using hti),
      List.getElem_map]
  rw [he, selOf_ext hnd l ht', haux]

theorem count_sel (hN : N.WF) (l : List Bool) :
    ((N.inc.filter fun j ↦ selOf N l (extName j.edge)).length : ℚ) =
      ∑ t ∈ range N.inc.length, if l.getD (N.H.edges.length + t) false then 1 else 0 := by
  have := count_selP hN l fun _ ↦ true
  simp only [Bool.and_true] at this
  rw [this]; push_cast; rfl

/-- **The cost identity**: the cost of `selOf N l`, plus one per selected link, plus the
provision of the designated link `0`, is `c₀ + 2` plus the weight of `l` in a group graph with
weights `cAux ++ linkW ++ wex`, where `wex` vanishes. -/
theorem cost_selOf (hN : N.WF) (hK : GrpGraph N K lk ex) {wex : List ℚ}
    (hw0 : ∀ i, wex.getD i 0 = 0) (l : List Bool)
    (hL : 0 < N.inc.length) (T : List ℕ) (fix : List (ℕ × Bool)) :
    N.cost (selOf N l) + ((N.inc.filter fun j ↦ selOf N l (extName j.edge)).length : ℚ) +
        (if !selOf N l (extName (N.inc.getD 0 ⟨0, 0, 0⟩).edge) then 2 else 0) =
      N.c0 + 2 + (⟨K, T, N.cAux ++ linkW N ++ wex, fix⟩ : JoinQuery).cost (K.bits l) := by
  have hN' := hN
  obtain ⟨-, haux, hcaux, -, hcext, -, hext, hnd⟩ := hN'
  rw [jcost_eq, count_sel hN l]
  simp only
  rw [hK.edges, List.length_append, List.length_append, Finset.sum_range_add,
    Finset.sum_range_add, hK.lk_len]
  have hex0 : ∑ i ∈ range ex.length, (if l.getD (N.H.edges.length + N.inc.length + i) false then
      (N.cAux ++ linkW N ++ wex).getD (N.H.edges.length + N.inc.length + i) 0 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [List.getD_append_right _ _ _ _ (by simp [length_linkW, hcaux]), hw0]
    simp
  rw [hex0, add_zero]
  have hA : ∑ i ∈ range N.H.edges.length, (if l.getD i false then
      (N.cAux ++ linkW N ++ wex).getD i 0 else 0) =
      ((N.aux.zip N.cAux).map fun p ↦ if selOf N l p.1 then p.2 else 0).sum := by
    rw [sum_map_zip _ _ 0 0 _ (haux.trans hcaux.symm), haux]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [selOf_aux hnd l (by rw [haux]; exact hi'), List.append_assoc,
      List.getD_append _ _ _ _ (by rw [hcaux]; exact hi')]
  have hE : ∑ t ∈ range N.inc.length, (if l.getD (N.H.edges.length + t) false then
      (N.cAux ++ linkW N ++ wex).getD (N.H.edges.length + t) 0 else 0) =
      ((N.ext.zip N.cExt).map fun p ↦ if selOf N l p.1 then p.2 else 0).sum +
        (∑ t ∈ range N.inc.length, if l.getD (N.H.edges.length + t) false then 1 else 0) -
        (if l.getD N.H.edges.length false then 2 else 0) := by
    have hlen : N.ext.length = N.inc.length := by rw [hext, List.length_map]
    rw [sum_map_zip _ _ 0 0 _ (hlen.trans hcext.symm), hlen]
    have : ∀ t ∈ range N.inc.length, (if l.getD (N.H.edges.length + t) false then
        (N.cAux ++ linkW N ++ wex).getD (N.H.edges.length + t) 0 else 0) =
        (if selOf N l (N.ext.getD t 0) then N.cExt.getD t 0 else 0) +
          (if l.getD (N.H.edges.length + t) false then 1 else 0) -
          (if t = 0 ∧ l.getD N.H.edges.length false = true then 2 else 0) := by
      intro t ht
      have ht' := Finset.mem_range.1 ht
      have hlw : (linkW N).getD t 0 = N.cExt.getD t 0 + 1 - if t = 0 then 2 else 0 := by
        rw [linkW, List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_map,
          List.getElem_range]
      rw [selOf_ext hnd l (by rw [hlen]; exact ht'), haux, List.append_assoc,
        List.getD_append_right _ _ _ _ (by rw [hcaux]; omega),
        show N.H.edges.length + t - N.cAux.length = t by rw [hcaux]; omega,
        List.getD_append _ _ _ _ (by rw [length_linkW]; exact ht'), hlw]
      by_cases h0 : t = 0
      · subst h0; cases l.getD (N.H.edges.length + 0) false <;> simp
      · cases l.getD (N.H.edges.length + t) false <;> simp [h0]
    have h2 : ∑ t ∈ range N.inc.length, (if t = 0 ∧ l.getD N.H.edges.length false = true then
        (2 : ℚ) else 0) = if l.getD N.H.edges.length false then 2 else 0 := by
      rw [Finset.sum_eq_single 0 (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_range.2 hL) h)]
      simp
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, h2]
  have hσ0 : selOf N l (extName (N.inc.getD 0 ⟨0, 0, 0⟩).edge) =
      l.getD N.H.edges.length false := by
    have ht' : 0 < N.ext.length := by rw [hext, List.length_map]; exact hL
    have he : extName (N.inc.getD 0 ⟨0, 0, 0⟩).edge = N.ext.getD 0 0 := by
      rw [hext, List.getD_eq_getElem _ _ hL, List.getD_eq_getElem _ _ (by simpa using hL),
        List.getElem_map]
    rw [he, selOf_ext hnd l ht', haux, Nat.add_zero]
  rw [hσ0, hA, hE]
  unfold Net.cost
  cases l.getD N.H.edges.length false <;> simp <;> ring

theorem degOf_out (hN : N.WF) (hK : GrpGraph N K lk ex) (l : List Bool) {v : ℕ}
    (hv : v ∉ N.H.verts) :
    K.degOf (K.ind (K.bits l)) v =
      cntInc lk l N.H.edges.length v + cntInc ex l (N.H.edges.length + lk.length) v := by
  rw [degOf_bits, hK.edges, cntInc_append, cntInc_append]
  have h0 : cntInc N.H.edges l 0 v = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have := hN.1.2 _ (getD_mem' (0, 0) (Finset.mem_range.1 hi))
    have e1 : ((N.H.edges.getD i (0, 0)).1 == v) = false := by
      rw [beq_eq_false_iff_ne]; rintro h; exact hv (h ▸ this.1)
    have e2 : ((N.H.edges.getD i (0, 0)).2 == v) = false := by
      rw [beq_eq_false_iff_ne]; rintro h; exact hv (h ▸ this.2.1)
    rw [e1, e2]; simp
  rw [h0, Nat.zero_add]; simp only [Nat.zero_add, List.length_append]

theorem cntInc_nil (l : List Bool) (off v : ℕ) : cntInc [] l off v = 0 := by simp [cntInc]

/-- At the root of `closeAt` every link entry counts. -/
theorem cntInc_closeAt (hN : N.WF) (l : List Bool) (off : ℕ) :
    cntInc (N.att.map fun a ↦ (a, root N)) l off (root N) =
      ∑ t ∈ range N.inc.length, if l.getD (off + t) false then 1 else 0 := by
  unfold cntInc
  rw [List.length_map, hN.2.2.2.1]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < N.att.length := by rw [hN.2.2.2.1]; exact Finset.mem_range.1 ht
  rw [List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_map]
  simp

theorem sum_range_getD (l : List ℚ) : ∑ i ∈ range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]; ring

theorem wsum_true (K : MGraph) (wl : List ℚ) (hw : wl.length = K.edges.length) :
    K.wsum (fun e ↦ wl.getD e.val 0) (fun _ ↦ true) = wl.sum := by
  unfold MGraph.wsum
  simp only [↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ wl.getD i 0), ← hw, sum_range_getD]

theorem sum_linkW (hN : N.WF) (hL : 0 < N.inc.length) :
    (linkW N).sum = N.cExt.sum + N.inc.length - 2 := by
  rw [← sum_range_getD, length_linkW, ← sum_range_getD N.cExt, hN.2.2.2.2.1]
  have : ∀ t ∈ range N.inc.length,
      (linkW N).getD t 0 = N.cExt.getD t 0 + 1 - if t = 0 then 2 else 0 := by
    intro t ht
    rw [linkW, List.getD_eq_getElem _ _ (by simpa using Finset.mem_range.1 ht),
      List.getElem_map, List.getElem_range]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp [hL]

/-! ### One-site groups -/

/-- The weights of `closeAt`: auxiliary coefficients, then the link weights. -/
def wOne (N : Net) : List ℚ := N.cAux ++ linkW N ++ []

/-- The join query of a one-site group: even edge sets of `closeAt`. -/
def qOne (N : Net) : JoinQuery := ⟨N.closeAt, [], wOne N, []⟩

/-- The selection of a one-site group: a minimum even edge set of `closeAt`. -/
def selOne (A : JoinQuery → Option (List Bool)) (N : Net) : ℕ → Bool :=
  selOf N ((A (qOne N)).getD [])

theorem charge_var {g : Group} (hvar : g.var = true) :
    g.charge = g.net.c0 + 2 / 3 * (g.net.cAux.sum + g.net.cExt.sum) +
      2 / 3 * ((g.net.inc.length : ℚ) + 1) := by
  simp [Group.charge, hvar, Net.value]

/-- **One-site groups** (Lemma 6.6): the minimum even edge set of `closeAt` is an even selection
with an even number of selected links, and its attached realization (with the provision for the
designated link `0`) costs at most the charge (the 2/3 theorem on the bridgeless `closeAt`). -/
theorem selOne_spec {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) {Gx : MGraph} {g : Group} {V : List ℕ} (hv : g.Valid Gx V)
    (hvar : g.var = true) :
    g.net.EvenSel (selOne A g.net) ∧
      Even (g.net.inc.filter fun j ↦ selOne A g.net (extName j.edge)).length ∧
      (Gx.size (grpReal Gx g (selOne A g.net) 0 true) : ℚ) ≤ g.charge := by
  obtain ⟨-, -, -, -, hN, -, hne, -, -, hbr, -⟩ := valid_var hv hvar
  have hL : 0 < g.net.inc.length := List.length_pos_iff.2 hne
  have hK := grpGraph_closeAt hN
  have hwf := closeAt_wf hN
  have hnb := noBridge_of_isBridgeless hwf hbr
  have hwlen : (wOne g.net).length = g.net.closeAt.edges.length := by
    simp [wOne, length_linkW, closeAt_eq, hN.2.2.1, hN.2.2.2.1]
  obtain ⟨⟨C, hC, hCw⟩, -⟩ := hTT g.net.closeAt (fun e ↦ (wOne g.net).getD e.val 0) [] hwf
    hnb (by simp)
  have hfeasC : (qOne g.net).Feasible C := by
    refine ⟨fun v hv ↦ ?_, by simp [qOne]⟩
    have := Nat.even_iff.1 (hC.1 v hv)
    simp only [qOne, List.not_mem_nil, iff_false]
    omega
  have hspec := hA.2 (qOne g.net) hwf hwlen
  cases hAq : A (qOne g.net) with
  | none => rw [hAq] at hspec; exact absurd hfeasC (hspec C)
  | some l =>
    rw [hAq] at hspec
    obtain ⟨hfeas, hmin⟩ := hspec
    have hsel : selOne A g.net = selOf g.net l := by simp [selOne, hAq]
    rw [hsel]
    have hev : ∀ v ∈ g.net.closeAt.verts, Even (g.net.closeAt.degOf
        (g.net.closeAt.ind (g.net.closeAt.bits l)) v) := fun v hv ↦ by
      have := hfeas.1 v hv
      simp only [qOne, List.not_mem_nil, iff_false] at this
      exact Nat.even_iff.2 (by omega)
    have hσ := evenSel_of_even hN hK fun v hv ↦ hev v (List.mem_cons_of_mem _ hv)
    refine ⟨hσ, ?_, ?_⟩
    · have h := hev (root g.net) List.mem_cons_self
      rw [degOf_out hN hK l root_not_mem, cntInc_closeAt hN, cntInc_nil, Nat.add_zero] at h
      have hc := count_selP hN l fun _ ↦ true
      simp only [Bool.and_true] at hc
      rw [hc]; exact h
    · have hsz := grpReal_size (d := 0) (prov := true) hv hvar hσ hL
      have hid := cost_selOf hN hK (wex := []) (fun _ ↦ by simp) l hL [] []
      have hm : (qOne g.net).cost (g.net.closeAt.bits l) ≤ (qOne g.net).cost C := hmin C hfeasC
      have hcostC : (qOne g.net).cost C = g.net.closeAt.wsum
          (fun e ↦ (wOne g.net).getD e.val 0) C := rfl
      rw [wsum_true _ _ hwlen] at hCw
      have hsum : (wOne g.net).sum = g.net.cAux.sum + (g.net.cExt.sum + g.net.inc.length - 2) := by
        simp [wOne, sum_linkW hN hL]
      rw [selLinks, List.length_map] at hsz
      simp only [provOn, dLink, Bool.true_and] at hsz
      rw [charge_var hvar]
      have : (qOne g.net).cost (g.net.closeAt.bits l) =
          (⟨g.net.closeAt, [], g.net.cAux ++ linkW g.net ++ [], []⟩ : JoinQuery).cost
            (g.net.closeAt.bits l) := rfl
      linarith

/-! ### Two-site groups -/

/-- The far end of the designated link `0`. -/
def farD (N : Net) : ℕ := (N.inc.getD 0 ⟨0, 0, 0⟩).far

/-- The sides of the links of a two-site group: `true` for the links away from `farD`. -/
def sideOf (N : Net) : List Bool := N.inc.map fun j ↦ j.far != farD N

/-- The weights of the split graph: auxiliary coefficients, link weights, `0` on the extra edge. -/
def wTwo (N : Net) : List ℚ := N.cAux ++ linkW N ++ [0]

/-- The join query of a two-site group at common parity `β`: even edge sets of the split graph
with the extra edge fixed to `β`. -/
def qTwo (N : Net) (β : Bool) : JoinQuery :=
  ⟨splitAt N (sideOf N), [], wTwo N, [(N.H.edges.length + N.inc.length, β)]⟩

/-- The selection of a two-site group at common parity `β`. -/
def selTwo (A : JoinQuery → Option (List Bool)) (N : Net) (β : Bool) : ℕ → Bool :=
  selOf N ((A (qTwo N β)).getD [])

theorem cntInc_split (hN : N.WF) {side : List Bool} (hs : side.length = N.inc.length)
    (l : List Bool) (off : ℕ) (b : Bool) :
    cntInc (splitLinks N side) l off (if b then root N + 1 else root N) =
      ∑ t ∈ range N.inc.length,
        if l.getD (off + t) false && (side.getD t false == b) then 1 else 0 := by
  have hatt := hN.2.2.2.1
  have hattv := hN.2.2.2.2.2.1
  unfold cntInc
  rw [(grpGraph_splitAt hN hs).lk_len]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < N.inc.length := Finset.mem_range.1 ht
  have hz : t < (N.att.zip side).length := by simp [hatt, hs, ht']
  have ha : N.att[t]'(by omega) ∈ N.H.verts := hattv _ (List.getElem_mem _)
  rw [splitLinks, List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map,
    List.getElem_zip, List.getD_eq_getElem _ _ (by omega : t < side.length)]
  have h1 : (N.att[t]'(by omega) == if b then root N + 1 else root N) = false := by
    rw [beq_eq_false_iff_ne]; rintro h
    split_ifs at h
    · exact root_succ_not_mem (h ▸ ha)
    · exact root_not_mem (h ▸ ha)
  simp only [h1, Bool.false_or]
  cases b <;> cases side[t] <;> simp

theorem cntInc_extra (l : List Bool) (off : ℕ) (b : Bool) :
    cntInc [(root N, root N + 1)] l off (if b then root N + 1 else root N) =
      if l.getD off false then 1 else 0 := by
  unfold cntInc
  simp only [List.length_singleton, Finset.sum_range_one, List.getD_cons_zero, Nat.add_zero]
  cases b <;> simp

theorem bne_beq_false (a b : ℕ) : ((a != b) == false) = (a == b) := by
  simp only [bne]; cases a == b <;> rfl

theorem bne_beq_true (a b : ℕ) : ((a != b) == true) = (a != b) := by
  cases a != b <;> rfl

/-- **Two-site groups** (Lemma 6.7(b)): for each common parity `β` the minimum even edge set
of the split graph with the extra edge fixed to `β` is an even selection with parity `β` on the
links at `farD` and on the others, and the attached realizations at the two parities satisfy
`C₀ + 2 C₁ ≤ 3 F` (the fixed-bit two-state form of the 2/3 theorem on the bridgeless split
graph). -/
theorem selTwo_spec {A : JoinQuery → Option (List Bool)} (hA : IsMinJoinAlg A)
    (hTT : TwoThirdsSpec) {Gx : MGraph} {g : Group} {V : List ℕ} (hv : g.Valid Gx V)
    (hvar : g.var = true) {t₁ : ℕ} (ht₁ : t₁ < g.net.inc.length)
    (hfar : (g.net.inc.getD t₁ ⟨0, 0, 0⟩).far ≠ farD g.net) :
    (∀ β, g.net.EvenSel (selTwo A g.net β) ∧
      (g.net.inc.filter fun j ↦ selTwo A g.net β (extName j.edge) && (j.far == farD g.net)).length
        % 2 = (if β then 1 else 0) ∧
      (g.net.inc.filter fun j ↦ selTwo A g.net β (extName j.edge) && (j.far != farD g.net)).length
        % 2 = (if β then 1 else 0)) ∧
    (Gx.size (grpReal Gx g (selTwo A g.net false) 0 true) : ℚ) +
      2 * Gx.size (grpReal Gx g (selTwo A g.net true) 0 true) ≤ 3 * g.charge := by
  obtain ⟨-, -, -, -, hN, -, hne, -, -, hbr, hconn⟩ := valid_var hv hvar
  have hL : 0 < g.net.inc.length := List.length_pos_iff.2 hne
  have hs : (sideOf g.net).length = g.net.inc.length := by simp [sideOf]
  have hsd : ∀ t < g.net.inc.length, (sideOf g.net).getD t false =
      ((g.net.inc.getD t ⟨0, 0, 0⟩).far != farD g.net) := by
    intro t ht
    rw [sideOf, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map,
      List.getD_eq_getElem _ _ ht]
  have hs₀ : (sideOf g.net).getD 0 false = false := by rw [hsd 0 hL]; simp [farD]
  have hs₁ : (sideOf g.net).getD t₁ false = true := by rw [hsd t₁ ht₁]; simpa using hfar
  have hK := grpGraph_splitAt hN hs
  have hwf := splitAt_wf hN (sideOf g.net)
  have hnb := noBridge_splitAt hN hbr hconn hs hL ht₁ hs₀ hs₁
  have hlen : (splitAt g.net (sideOf g.net)).edges.length =
      g.net.H.edges.length + g.net.inc.length + 1 := by
    simp [splitAt, sideOf, hN.2.2.2.1]; omega
  have hwlen : (wTwo g.net).length = (splitAt g.net (sideOf g.net)).edges.length := by
    rw [hlen]; simp [wTwo, length_linkW, hN.2.2.1]; omega
  have hstar : g.net.H.edges.length + g.net.inc.length <
      (splitAt g.net (sideOf g.net)).edges.length := by omega
  obtain ⟨-, h2⟩ := hTT (splitAt g.net (sideOf g.net)) (fun e ↦ (wTwo g.net).getD e.val 0) []
    hwf hnb (by simp)
  obtain ⟨C₀, C₁, hC₀, hC₁, hC₀f, hC₁f, hCw⟩ := h2 ⟨_, hstar⟩
  have hfeas : ∀ (β : Bool) (C : (splitAt g.net (sideOf g.net)).Edge → Bool),
      (splitAt g.net (sideOf g.net)).EvenOn [] C → C ⟨_, hstar⟩ = β →
        (qTwo g.net β).Feasible C := by
    intro β C hC hCf
    refine ⟨fun v hv ↦ ?_, fun p hp e he ↦ ?_⟩
    · have := Nat.even_iff.1 (hC.1 v hv)
      simp only [qTwo, List.not_mem_nil, iff_false]
      omega
    · simp only [qTwo, List.mem_singleton] at hp
      subst hp
      have : e = ⟨_, hstar⟩ := Fin.ext he
      exact (congrArg C this).trans hCf
  -- each parity: the minimum and its facts
  have key : ∀ (β : Bool) (C : (splitAt g.net (sideOf g.net)).Edge → Bool),
      (qTwo g.net β).Feasible C → ∃ l : List Bool, selTwo A g.net β = selOf g.net l ∧
        (qTwo g.net β).Feasible ((splitAt g.net (sideOf g.net)).bits l) ∧
        (qTwo g.net β).cost ((splitAt g.net (sideOf g.net)).bits l) ≤ (qTwo g.net β).cost C := by
    intro β C hC
    have hspec := hA.2 (qTwo g.net β) hwf hwlen
    cases hAq : A (qTwo g.net β) with
    | none => rw [hAq] at hspec; exact absurd hC (hspec C)
    | some l =>
      rw [hAq] at hspec
      exact ⟨l, by simp [selTwo, hAq], hspec.1, hspec.2 C hC⟩
  have facts : ∀ (β : Bool) (l : List Bool),
      (qTwo g.net β).Feasible ((splitAt g.net (sideOf g.net)).bits l) →
      g.net.EvenSel (selOf g.net l) ∧
      (g.net.inc.filter fun j ↦ selOf g.net l (extName j.edge) && (j.far == farD g.net)).length
        % 2 = (if β then 1 else 0) ∧
      (g.net.inc.filter fun j ↦ selOf g.net l (extName j.edge) && (j.far != farD g.net)).length
        % 2 = (if β then 1 else 0) := by
    intro β l hf
    have hev : ∀ v ∈ (splitAt g.net (sideOf g.net)).verts,
        Even ((splitAt g.net (sideOf g.net)).degOf ((splitAt g.net (sideOf g.net)).ind
          ((splitAt g.net (sideOf g.net)).bits l)) v) := fun v hv ↦ by
      have := hf.1 v hv
      simp only [qTwo, List.not_mem_nil, iff_false] at this
      exact Nat.even_iff.2 (by omega)
    have hbit : l.getD (g.net.H.edges.length + g.net.inc.length) false = β :=
      hf.2 (g.net.H.edges.length + g.net.inc.length, β) (by simp [qTwo]) ⟨_, hstar⟩ rfl
    have hpar : ∀ b : Bool, Even ((∑ t ∈ range g.net.inc.length,
        if l.getD (g.net.H.edges.length + t) false && ((sideOf g.net).getD t false == b)
        then 1 else 0) + if β then 1 else 0) := by
      intro b
      have hmem : (if b then root g.net + 1 else root g.net) ∈
          (splitAt g.net (sideOf g.net)).verts := by
        cases b <;> simp [splitAt]
      have h := hev _ hmem
      rw [degOf_out hN hK l (by cases b <;> simp [root_not_mem, root_succ_not_mem]),
        cntInc_split hN hs, hK.lk_len, cntInc_extra, hbit] at h
      simpa using h
    refine ⟨evenSel_of_even hN hK fun v hv ↦ hev v (by simp [splitAt, hv]), ?_, ?_⟩
    · have e1 : ∀ t ∈ range g.net.inc.length,
          (if l.getD (g.net.H.edges.length + t) false &&
            ((sideOf g.net).getD t false == false) then 1 else 0) =
          (if l.getD (g.net.H.edges.length + t) false &&
            ((g.net.inc.getD t ⟨0, 0, 0⟩).far == farD g.net) then 1 else 0) := by
        intro t ht
        rw [hsd t (Finset.mem_range.1 ht), bne_beq_false]
      obtain ⟨r, hr⟩ := hpar false
      rw [Finset.sum_congr rfl e1] at hr
      rw [count_selP hN l]
      cases β <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;> omega
    · have e1 : ∀ t ∈ range g.net.inc.length,
          (if l.getD (g.net.H.edges.length + t) false &&
            ((sideOf g.net).getD t false == true) then 1 else 0) =
          (if l.getD (g.net.H.edges.length + t) false &&
            ((g.net.inc.getD t ⟨0, 0, 0⟩).far != farD g.net) then 1 else 0) := by
        intro t ht
        rw [hsd t (Finset.mem_range.1 ht), bne_beq_true]
      obtain ⟨r, hr⟩ := hpar true
      rw [Finset.sum_congr rfl e1] at hr
      rw [count_selP hN l]
      cases β <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢ <;> omega
  obtain ⟨l₀, hsel₀, hf₀, hm₀⟩ := key false C₀ (hfeas false C₀ hC₀ hC₀f)
  obtain ⟨l₁, hsel₁, hf₁, hm₁⟩ := key true C₁ (hfeas true C₁ hC₁ hC₁f)
  refine ⟨fun β ↦ ?_, ?_⟩
  · cases β
    · rw [hsel₀]; exact facts false l₀ hf₀
    · rw [hsel₁]; exact facts true l₁ hf₁
  · rw [hsel₀, hsel₁]
    have hsz : ∀ (l : List Bool) (β : Bool),
        (qTwo g.net β).Feasible ((splitAt g.net (sideOf g.net)).bits l) →
        (Gx.size (grpReal Gx g (selOf g.net l) 0 true) : ℚ) ≤
          g.net.c0 + 2 + (qTwo g.net β).cost ((splitAt g.net (sideOf g.net)).bits l) := by
      intro l β hf
      have h1 := grpReal_size (d := 0) (prov := true) hv hvar (facts β l hf).1 hL
      have hid := cost_selOf hN hK (wex := [0]) (fun i ↦ by cases i <;> simp) l hL []
        [(g.net.H.edges.length + g.net.inc.length, β)]
      rw [selLinks, List.length_map] at h1
      simp only [provOn, dLink, Bool.true_and] at h1
      have : (qTwo g.net β).cost ((splitAt g.net (sideOf g.net)).bits l) =
          (⟨splitAt g.net (sideOf g.net), [], g.net.cAux ++ linkW g.net ++ [0],
            [(g.net.H.edges.length + g.net.inc.length, β)]⟩ : JoinQuery).cost
            ((splitAt g.net (sideOf g.net)).bits l) := rfl
      linarith
    have s₀ := hsz l₀ false hf₀
    have s₁ := hsz l₁ true hf₁
    have hc₀ : (qTwo g.net false).cost C₀ = (splitAt g.net (sideOf g.net)).wsum
        (fun e ↦ (wTwo g.net).getD e.val 0) C₀ := rfl
    have hc₁ : (qTwo g.net true).cost C₁ = (splitAt g.net (sideOf g.net)).wsum
        (fun e ↦ (wTwo g.net).getD e.val 0) C₁ := rfl
    rw [wsum_true _ _ hwlen] at hCw
    have hsum : (wTwo g.net).sum =
        g.net.cAux.sum + (g.net.cExt.sum + g.net.inc.length - 2) := by
      simp [wTwo, sum_linkW hN hL]
    rw [charge_var hvar]
    linarith

end Ring

open RingIn

namespace Ring

variable {Gx : MGraph} {ri : RingIn}

/-! ### Lists aligned with the host edges, fixed pieces -/

theorem insideOn_add {m₁ m₂ : Gx.Edge → ℕ} {U : List ℕ} (h₁ : Gx.InsideOn m₁ U)
    (h₂ : Gx.InsideOn m₂ U) : Gx.InsideOn (m₁ + m₂) U := by
  intro e he
  simp only [Pi.add_apply] at he
  by_cases h : 0 < m₁ e
  · exact h₁ e h
  · exact h₂ e (by omega)

theorem insideOn_mono {m : Gx.Edge → ℕ} {U U' : List ℕ} (h : Gx.InsideOn m U)
    (hsub : U ⊆ U') : Gx.InsideOn m U' :=
  fun e he ↦ ⟨hsub (h e he).1, hsub (h e he).2⟩

/-- A multiset inside `U` has degree zero outside `U`. -/
theorem degOf_eq_zero_of_insideOn {m : Gx.Edge → ℕ} {U : List ℕ} (h : Gx.InsideOn m U) {v : ℕ}
    (hv : v ∉ U) : Gx.degOf m v = 0 := by
  rw [MGraph.degOf_eq_zero_iff]
  intro e he
  by_contra hpos
  have := h e (Nat.pos_of_ne_zero hpos)
  rw [MGraph.incident_iff] at he
  rcases he with he | he
  · exact hv (he ▸ this.1)
  · exact hv (he ▸ this.2)

/-- Pointwise sum of two lists aligned with the `n` host edges. -/
def addL (n : ℕ) (a b : List ℕ) : List ℕ := (List.range n).map fun i ↦ a.getD i 0 + b.getD i 0

theorem length_addL (n : ℕ) (a b : List ℕ) : (addL n a b).length = n := by simp [addL]

theorem mult_addL (a b : List ℕ) :
    Gx.mult (addL Gx.edges.length a b) = Gx.mult a + Gx.mult b := by
  funext e
  simp only [MGraph.mult, addL, Pi.add_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

theorem sum_addL {a b : List ℕ} (ha : a.length = Gx.edges.length)
    (hb : b.length = Gx.edges.length) : (addL Gx.edges.length a b).sum = a.sum + b.sum := by
  rw [← size_mult (length_addL _ _ _), mult_addL, MGraph.size_add, size_mult ha, size_mult hb]

/-- The attached realization of a variable group as a list aligned with the host edges. -/
def grpSol (Gx : MGraph) (g : Group) (σ : ℕ → Bool) (d : ℕ) (prov : Bool) : List ℕ :=
  (List.range Gx.edges.length).map fun i ↦ (g.net.realize σ i).toNat + (selLinks g σ).count i +
    if provOn g σ d prov then 2 * [(dLink g d).edge].count i else 0

theorem mult_grpSol (g : Group) (σ : ℕ → Bool) (d : ℕ) (prov : Bool) :
    Gx.mult (grpSol Gx g σ d prov) = grpReal Gx g σ d prov := by
  funext e
  simp only [MGraph.mult, grpSol]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rfl

theorem length_grpSol (g : Group) (σ : ℕ → Bool) (d : ℕ) (prov : Bool) :
    (grpSol Gx g σ d prov).length = Gx.edges.length := by simp [grpSol]

/-- A **fixed piece**: a multiset aligned with the host edges, inside the piece, even at every
vertex of the piece, attaching the vertices `U'` to the circle. -/
def FixPiece (Gx : MGraph) (ri : RingIn) (m U' : List ℕ) : Prop :=
  m.length = Gx.edges.length ∧ U' ⊆ ri.W ∧ Gx.InsideOn (Gx.mult m) ri.W ∧
    (∀ v ∈ ri.W, Even (Gx.degOf (Gx.mult m) v)) ∧ AttOn Gx (Gx.mult m) U' ri.cyc

theorem FixPiece.add {m₁ m₂ U₁ U₂ : List ℕ} (h₁ : FixPiece Gx ri m₁ U₁)
    (h₂ : FixPiece Gx ri m₂ U₂) : FixPiece Gx ri (addL Gx.edges.length m₁ m₂) (U₁ ++ U₂) := by
  obtain ⟨l₁, s₁, i₁, e₁, a₁⟩ := h₁
  obtain ⟨l₂, s₂, i₂, e₂, a₂⟩ := h₂
  refine ⟨length_addL _ _ _, List.append_subset.2 ⟨s₁, s₂⟩, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [mult_addL]; exact insideOn_add i₁ i₂
  · rw [mult_addL, MGraph.degOf_add]; exact (e₁ v hv).add (e₂ v hv)
  · rw [mult_addL]
    exact (a₁.mono le_add_left_pos).append (a₂.mono le_add_right_pos)

theorem fixPiece_zero : FixPiece Gx ri (List.replicate Gx.edges.length 0) [] := by
  have h0 : Gx.mult (List.replicate Gx.edges.length 0) = 0 := by
    funext e; simp [MGraph.mult]
  refine ⟨by simp, by simp, ?_, fun v _ ↦ ?_, fun u hu ↦ by simp at hu⟩
  · intro e he; rw [h0] at he; simp at he
  · rw [h0]; simp [MGraph.degOf]

/-- A fixed group is a fixed piece. -/
theorem fixPiece_fixed (hOK : ri.OK Gx) {g : Group} (hg : g ∈ ri.gs) (hvar : g.var = false) :
    FixPiece Gx ri g.fix g.U := by
  have hv := hOK.group_valid hg
  obtain ⟨-, -, -, hdisj, hrest⟩ := hv
  simp only [hvar, Bool.false_eq_true, ↓reduceIte] at hrest
  obtain ⟨hlen, hin, hconn, ⟨e, he, hV⟩, hev⟩ := hrest
  have hUW : g.U ⊆ ri.W := fun u hu ↦
    List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩)
  have hsub : g.U ++ ri.cyc ⊆ ri.W := List.append_subset.2 ⟨hUW, List.subset_append_left _ _⟩
  have hinside : Gx.InsideOn (Gx.mult g.fix) (g.U ++ ri.cyc) := fun e he ↦ (hin e he).2
  refine ⟨hlen, hUW, insideOn_mono hinside hsub, fun v hv ↦ ?_, ?_⟩
  · by_cases hv' : v ∈ g.U ++ ri.cyc
    · exact hev v hv'
    · rw [degOf_eq_zero_of_insideOn hinside hv']; exact ⟨0, rfl⟩
  · obtain ⟨hU, -⟩ := hin e he
    rcases hV with h1 | h2
    · have h2U : (Gx.ends e).2 ∈ g.U := by
        rcases hU with h | h
        · exact absurd h1 (hdisj h)
        · exact h
      exact AttOn.of_connOn hconn h2U h1 (linked_ends' (S := fun e ↦ 0 < Gx.mult g.fix e) he)
    · have h1U : (Gx.ends e).1 ∈ g.U := by
        rcases hU with h | h
        · exact h
        · exact absurd h2 (hdisj h)
      exact AttOn.of_connOn hconn h1U h2 (linked_ends (S := fun e ↦ 0 < Gx.mult g.fix e) he)

/-- A variable group with an even selection, even at every circle vertex, attached with the
provision for the designated link `0`, is a fixed piece. -/
theorem fixPiece_var (hOK : ri.OK Gx) {g : Group} (hg : g ∈ ri.gs) (hvar : g.var = true)
    {σ : ℕ → Bool} (hσ : g.net.EvenSel σ)
    (hpar : ∀ v ∈ ri.cyc, (g.net.inc.filter fun j ↦ σ (extName j.edge) && j.far == v).length
      % 2 = 0) :
    FixPiece Gx ri (grpSol Gx g σ 0 true) g.U := by
  have hv := hOK.group_valid hg
  obtain ⟨-, -, -, -, -, -, hne, -⟩ := valid_var hv hvar
  have hL : 0 < g.net.inc.length := List.length_pos_iff.2 hne
  have hUW : g.U ⊆ ri.W := fun u hu ↦
    List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩)
  have hsub : g.U ++ ri.cyc ⊆ ri.W := List.append_subset.2 ⟨hUW, List.subset_append_left _ _⟩
  have hinside := grpReal_insideOn (prov := true) hv hvar hσ hL
  rw [FixPiece, mult_grpSol]
  refine ⟨length_grpSol _ _ _ _, hUW, insideOn_mono hinside hsub, fun v hv' ↦ ?_, ?_⟩
  · by_cases hvU : v ∈ g.U
    · exact grpReal_even hv hvar hσ hvU
    · by_cases hvc : v ∈ ri.cyc
      · have := grpReal_mod_two (d := 0) (prov := true) hv hvar hσ hvc
        rw [hpar v hvc] at this
        exact Nat.even_iff.2 this
      · rw [degOf_eq_zero_of_insideOn hinside (by simp [hvU, hvc])]; exact ⟨0, rfl⟩
  · refine grpReal_attOn hv hvar hσ hL ?_
    cases hd : σ (extName (dLink g 0).edge)
    · left; simp [provOn, hd]
    · right; exact ⟨_, dLink_mem hL, hd⟩

/-! ### Classifying the variable groups by their sites -/

/-- The far end of the first link away from `farD` (`farD` if there is none). -/
def farE (N : Net) : ℕ := ((N.inc.find? fun j ↦ j.far != farD N).map Inc.far).getD (farD N)

/-- Every link of the group ends at `farD` or at `farE`. -/
def twoFar (N : Net) : Bool := N.inc.all fun j ↦ j.far == farD N || j.far == farE N

theorem far_eq_of_farE {N : Net} (h : farE N = farD N) : ∀ j ∈ N.inc, j.far = farD N := by
  intro j hj
  unfold farE at h
  cases hf : N.inc.find? (fun j ↦ j.far != farD N) with
  | none =>
    have := List.find?_eq_none.1 hf j hj
    simpa using this
  | some j' =>
    rw [hf] at h
    have := List.find?_some hf
    simp only [Option.map_some, Option.getD_some] at h
    simp [h] at this

theorem exists_farE {N : Net} (h : farE N ≠ farD N) :
    ∃ j ∈ N.inc, j.far = farE N ∧ j.far ≠ farD N := by
  unfold farE at h ⊢
  cases hf : N.inc.find? (fun j ↦ j.far != farD N) with
  | none => rw [hf] at h; simp at h
  | some j' =>
    refine ⟨j', List.mem_of_find?_eq_some hf, by simp, ?_⟩
    have := List.find?_some hf
    simpa using this

theorem far_two {N : Net} (h : twoFar N = true) : ∀ j ∈ N.inc, j.far = farD N ∨ j.far = farE N := by
  intro j hj
  have := List.all_eq_true.1 h j hj
  simpa using this

theorem exists_third {N : Net} (h : twoFar N = false) :
    ∃ j ∈ N.inc, j.far ≠ farD N ∧ j.far ≠ farE N := by
  unfold twoFar at h
  rw [List.all_eq_false] at h
  obtain ⟨j, hj, h'⟩ := h
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h'
  exact ⟨j, hj, h'⟩

theorem farD_mem {N : Net} (hne : N.inc ≠ []) : ∃ j ∈ N.inc, j.far = farD N := by
  obtain ⟨j, l, hjl⟩ := List.exists_cons_of_ne_nil hne
  refine ⟨j, by simp [hjl], ?_⟩
  simp [farD, hjl]

/-- Three distinct far ends on the circle give at least three sites. -/
theorem three_sites (hOK : ri.OK Gx) {g : Group} (hg : g ∈ ri.gs) (hvar : g.var = true)
    {a b c : Inc} (ha : a ∈ g.net.inc) (hb : b ∈ g.net.inc) (hc : c ∈ g.net.inc)
    (hab : a.far ≠ b.far) (hac : a.far ≠ c.far) (hbc : b.far ≠ c.far) :
    3 ≤ (Cfg.sites ri g).length := by
  have hv := hOK.group_valid hg
  obtain ⟨-, -, -, -, -, -, -, -, hfar, -⟩ := valid_var hv hvar
  have hinj : ∀ {u w : Inc}, u ∈ g.net.inc → w ∈ g.net.inc → u.far ≠ w.far →
      ri.cyc.idxOf u.far ≠ ri.cyc.idxOf w.far := by
    intro u w hu hw hne heq
    apply hne
    rw [← pos_idxOf (hfar u hu), ← pos_idxOf (hfar w hw), heq]
  have hsub : [ri.cyc.idxOf a.far, ri.cyc.idxOf b.far, ri.cyc.idxOf c.far] ⊆ Cfg.sites ri g := by
    intro x hx
    simp only [Cfg.sites, List.mem_dedup, List.mem_map]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨a, ha, rfl⟩
    · exact ⟨b, hb, rfl⟩
    · exact ⟨c, hc, rfl⟩
  have hnd : [ri.cyc.idxOf a.far, ri.cyc.idxOf b.far, ri.cyc.idxOf c.far].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true]
    exact ⟨⟨hinj ha hb hab, hinj ha hc hac⟩, hinj hb hc hbc, not_false⟩
  have := (List.subperm_of_subset hnd hsub).length_le
  simpa using this

theorem exists_idx_farE {N : Net} (h : farE N ≠ farD N) :
    ∃ t < N.inc.length, (N.inc.getD t ⟨0, 0, 0⟩).far ≠ farD N := by
  obtain ⟨j, hj, -, hne⟩ := exists_farE h
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hj
  exact ⟨t, ht, by rwa [List.getD_eq_getElem _ _ ht]⟩

theorem pos_eq_iff (hOK : ri.OK Gx) {i v : ℕ} (hi : i < ri.k) (hv : v ∈ ri.cyc) :
    ri.pos i = v ↔ i = ri.cyc.idxOf v := by
  constructor
  · rintro rfl; exact (idxOf_pos hOK hi).symm
  · rintro rfl; exact pos_idxOf hv

theorem pos_beq (hOK : ri.OK Gx) {i v : ℕ} (hi : i < ri.k) (hv : v ∈ ri.cyc) :
    (ri.pos i == v) = (i == ri.cyc.idxOf v) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact pos_eq_iff hOK hi hv

/-! ### One-site and two-site groups -/

variable {A : JoinQuery → Option (List Bool)}

/-- A one-site group, fixed at its minimum selection, is a fixed piece within its charge. -/
theorem one_fix (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) {g : Group}
    (hg : g ∈ ri.gs) (hvar : g.var = true) (h1 : farE g.net = farD g.net) :
    FixPiece Gx ri (grpSol Gx g (selOne A g.net) 0 true) g.U ∧
      ((grpSol Gx g (selOne A g.net) 0 true).sum : ℚ) ≤ g.charge := by
  have hv := hOK.group_valid hg
  obtain ⟨hσ, hev, hsz⟩ := selOne_spec hA hTT hv hvar
  have hall := far_eq_of_farE h1
  refine ⟨fixPiece_var hOK hg hvar hσ fun v _ ↦ ?_, ?_⟩
  · by_cases hD : v = farD g.net
    · subst hD
      have : (g.net.inc.filter fun j ↦ selOne A g.net (extName j.edge) && j.far == farD g.net) =
          g.net.inc.filter fun j ↦ selOne A g.net (extName j.edge) := by
        apply List.filter_congr; intro j hj; simp [hall j hj]
      rw [this]; exact Nat.even_iff.1 hev
    · have : (g.net.inc.filter fun j ↦ selOne A g.net (extName j.edge) && j.far == v) = [] := by
        rw [List.filter_eq_nil_iff]; intro j hj; simp [hall j hj, Ne.symm hD]
      rw [this]; rfl
  · rw [← size_mult (length_grpSol g (selOne A g.net) 0 true), mult_grpSol]; exact hsz

/-- The parities of the minimum selections of a two-site group at the circle vertices. -/
theorem two_par (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) {g : Group}
    (hg : g ∈ ri.gs) (hvar : g.var = true) (hne : farE g.net ≠ farD g.net)
    (htwo : twoFar g.net = true) (β : Bool) (v : ℕ) :
    (g.net.inc.filter fun j ↦ selTwo A g.net β (extName j.edge) && j.far == v).length % 2 =
      if β && (v == farD g.net || v == farE g.net) then 1 else 0 := by
  have hv := hOK.group_valid hg
  obtain ⟨t₁, ht₁, hfar⟩ := exists_idx_farE hne
  obtain ⟨h1, h2⟩ := ((selTwo_spec hA hTT hv hvar ht₁ hfar).1 β).2
  have h2f := far_two htwo
  by_cases hD : v = farD g.net
  · subst hD
    simpa using h1
  · by_cases hE : v = farE g.net
    · subst hE
      have : (g.net.inc.filter fun j ↦ selTwo A g.net β (extName j.edge) &&
          j.far == farE g.net) = g.net.inc.filter fun j ↦
            selTwo A g.net β (extName j.edge) && (j.far != farD g.net) := by
        apply List.filter_congr
        intro j hj
        rcases h2f j hj with h | h
        · simp [h, Ne.symm hne]
        · simp [h, hne]
      rw [this, h2]
      simp
    · have : (g.net.inc.filter fun j ↦ selTwo A g.net β (extName j.edge) && j.far == v) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        rcases h2f j hj with h | h <;> simp [h, Ne.symm hD, Ne.symm hE]
      rw [this]
      simp [hD, hE]

/-- The binary link of a two-site group: its sites `farD`, `farE`, and the attached realizations
of the minimum selections at the two common parities. -/
def twoBin (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (g : Group) : Bin :=
  ⟨ri.cyc.idxOf (farD g.net), ri.cyc.idxOf (farE g.net), g.U,
    grpSol Gx g (selTwo A g.net false) 0 true, grpSol Gx g (selTwo A g.net true) 0 true⟩

theorem twoBin_m (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (g : Group)
    (β : Bool) : (twoBin A Gx ri g).m β = grpSol Gx g (selTwo A g.net β) 0 true := by
  cases β <;> rfl

/-- The two costs of a two-site group satisfy `C₀ + 2 C₁ ≤ 3 F` (Lemma 6.7(b)). -/
theorem twoBin_cost (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) {g : Group}
    (hg : g ∈ ri.gs) (hvar : g.var = true) (hne : farE g.net ≠ farD g.net) :
    ((twoBin A Gx ri g).C0 : ℚ) + 2 * (twoBin A Gx ri g).C1 ≤ 3 * g.charge := by
  have hv := hOK.group_valid hg
  obtain ⟨t₁, ht₁, hfar₁⟩ := exists_idx_farE hne
  have h := (selTwo_spec hA hTT hv hvar ht₁ hfar₁).2
  have e : ∀ β, ((twoBin A Gx ri g).C β : ℚ) =
      Gx.size (grpReal Gx g (selTwo A g.net β) 0 true) := by
    intro β
    rw [← mult_grpSol, size_mult (length_grpSol _ _ _ _), Bin.C, twoBin_m]
  rw [← Bin.C_false, ← Bin.C_true, e, e]; exact h

/-- A two-site group fixed at common parity `0` is a fixed piece. -/
theorem two_fix0 (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) {g : Group}
    (hg : g ∈ ri.gs) (hvar : g.var = true) (hne : farE g.net ≠ farD g.net)
    (htwo : twoFar g.net = true) : FixPiece Gx ri (twoBin A Gx ri g).m0 g.U := by
  have hv := hOK.group_valid hg
  obtain ⟨t₁, ht₁, hfar₁⟩ := exists_idx_farE hne
  have hσ := ((selTwo_spec hA hTT hv hvar ht₁ hfar₁).1 false).1
  exact fixPiece_var hOK hg hvar hσ fun v _ ↦ by
    rw [two_par hA hTT hOK hg hvar hne htwo]; simp

/-- **Binary links** (Lemma 6.7): a two-site group with `C₁ < C₀` gives a valid binary link. -/
theorem twoBin_ok (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) {g : Group}
    (hg : g ∈ ri.gs) (hvar : g.var = true) (hne : farE g.net ≠ farD g.net)
    (htwo : twoFar g.net = true) (hlt : (twoBin A Gx ri g).C1 < (twoBin A Gx ri g).C0) :
    (twoBin A Gx ri g).OK Gx ri := by
  have hv := hOK.group_valid hg
  obtain ⟨-, -, -, hdisj, -, -, hincne, hinc, hfar, -⟩ := valid_var hv hvar
  have hL : 0 < g.net.inc.length := List.length_pos_iff.2 hincne
  obtain ⟨t₁, ht₁, hfar₁⟩ := exists_idx_farE hne
  have hspec := (selTwo_spec hA hTT hv hvar ht₁ hfar₁).1
  obtain ⟨jD, hjD, hjDf⟩ := farD_mem hincne
  obtain ⟨jE, hjE, hjEf, -⟩ := exists_farE hne
  have hDc : farD g.net ∈ ri.cyc := hjDf ▸ hfar jD hjD
  have hEc : farE g.net ∈ ri.cyc := hjEf ▸ hfar jE hjE
  have hUW : g.U ⊆ ri.W := fun u hu ↦
    List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩)
  refine ⟨idxOf_lt hDc, idxOf_lt hEc, fun h ↦ hne ?_, hUW, hdisj, hlt, fun β ↦ ?_⟩
  · rw [← pos_idxOf hEc, ← pos_idxOf hDc]; exact congrArg ri.pos h.symm
  obtain ⟨hσ, -⟩ := hspec β
  rw [twoBin_m, mult_grpSol]
  refine ⟨length_grpSol _ _ _ _, grpReal_insideOn hv hvar hσ hL,
    fun u hu ↦ grpReal_even hv hvar hσ hu, fun i hi ↦ ?_, ?_, fun hβ ↦ ?_⟩
  · rw [grpReal_mod_two hv hvar hσ (pos_mem _ hi), two_par hA hTT hOK hg hvar hne htwo,
      pos_beq hOK hi hDc, pos_beq hOK hi hEc]
    rfl
  · refine grpReal_attOn hv hvar hσ hL ?_
    cases hd : selTwo A g.net β (extName (dLink g 0).edge)
    · left; simp [provOn, hd]
    · right; exact ⟨_, dLink_mem hL, hd⟩
  · subst hβ
    have hex : ∀ v, (v == farD g.net || v == farE g.net) = true → ∃ j ∈ g.net.inc,
        selTwo A g.net true (extName j.edge) = true ∧ j.far = v := by
      intro v hv'
      have hp := two_par hA hTT hOK hg hvar hne htwo true v
      simp only [Bool.true_and, hv', ↓reduceIte] at hp
      obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (by omega : 0 < (g.net.inc.filter
        fun j ↦ selTwo A g.net true (extName j.edge) && j.far == v).length)
      simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at hj
      exact ⟨j, hj.1, hj.2⟩
    obtain ⟨j₁, hj₁, hs₁, hf₁⟩ := hex (farD g.net) (by simp)
    obtain ⟨j₂, hj₂, hs₂, hf₂⟩ := hex (farE g.net) (by simp)
    change Gx.Linked _ (ri.pos (ri.cyc.idxOf (farD g.net))) (ri.pos (ri.cyc.idxOf (farE g.net)))
    rw [pos_idxOf hDc, pos_idxOf hEc, ← hf₁, ← hf₂]
    have hc := grpReal_connOn (d := 0) (prov := true) hv hvar hσ
    exact (grpReal_linked_sel hv hvar hj₁ hs₁).symm.trans
      ((hc _ (hinc.2 j₁ hj₁).2.1 _ (hinc.2 j₂ hj₂).2.1).trans
        (grpReal_linked_sel hv hvar hj₂ hs₂))

/-! ### The configuration of the groups -/

/-- Adds one group to a configuration (step (1) of Lemma 6.8): fixed and one-site groups are fixed,
a two-site group becomes a binary link (or is fixed at parity `0` when `C₀ ≤ C₁`), and the other
variable groups remain. -/
def addGroup (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) (g : Group)
    (cf : Cfg) : Cfg :=
  if g.var then
    if farE g.net = farD g.net then
      ⟨cf.fixU ++ g.U, addL Gx.edges.length cf.fixd (grpSol Gx g (selOne A g.net) 0 true),
        cf.bins, cf.vars⟩
    else if twoFar g.net then
      if (twoBin A Gx ri g).C1 < (twoBin A Gx ri g).C0 then
        ⟨cf.fixU, cf.fixd, twoBin A Gx ri g :: cf.bins, cf.vars⟩
      else ⟨cf.fixU ++ g.U, addL Gx.edges.length cf.fixd (twoBin A Gx ri g).m0, cf.bins, cf.vars⟩
    else ⟨cf.fixU, cf.fixd, cf.bins, g :: cf.vars⟩
  else ⟨cf.fixU ++ g.U, addL Gx.edges.length cf.fixd g.fix, cf.bins, cf.vars⟩

/-- The empty configuration. -/
def Cfg.init (Gx : MGraph) : Cfg := ⟨[], List.replicate Gx.edges.length 0, [], []⟩

/-- The configuration of all groups, before the binary links are simplified. -/
def cfgOf (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Cfg :=
  ri.gs.foldr (addGroup A Gx ri) (Cfg.init Gx)

/-- The invariant of a configuration built from the groups `l`. -/
def Cfg.Inv (Gx : MGraph) (ri : RingIn) (cf : Cfg) (l : List Group) : Prop :=
  FixPiece Gx ri cf.fixd cf.fixU ∧ (∀ b ∈ cf.bins, b.OK Gx ri) ∧
    (∀ g ∈ cf.vars, g.var = true ∧ g.Valid Gx ri.cyc ∧ g.U ⊆ ri.W ∧
      3 ≤ (Cfg.sites ri g).length) ∧
    l.flatMap Group.U ⊆ cf.fixU ++ cf.bins.flatMap Bin.U ++ cf.vars.flatMap Group.U ∧
    cf.F ≤ (l.map Group.charge).sum

theorem F_fix (cf : Cfg) (U m : List ℕ) (h₁ : cf.fixd.length = Gx.edges.length)
    (h₂ : m.length = Gx.edges.length) :
    (⟨cf.fixU ++ U, addL Gx.edges.length cf.fixd m, cf.bins, cf.vars⟩ : Cfg).F =
      cf.F + m.sum := by
  simp only [Cfg.F, sum_addL h₁ h₂]; push_cast; ring

theorem init_inv : (Cfg.init Gx).Inv Gx ri [] := by
  refine ⟨fixPiece_zero, by simp [Cfg.init], by simp [Cfg.init], by simp, ?_⟩
  simp [Cfg.F, Cfg.init]

theorem addGroup_inv (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) {g : Group}
    (hg : g ∈ ri.gs) {cf : Cfg} {l : List Group} (h : cf.Inv Gx ri l) :
    (addGroup A Gx ri g cf).Inv Gx ri (g :: l) := by
  obtain ⟨hfix, hbins, hvars, hcov, hF⟩ := h
  have hv := hOK.group_valid hg
  have hUW : g.U ⊆ ri.W := fun u hu ↦
    List.mem_append_right _ (List.mem_flatMap.2 ⟨g, hg, hu⟩)
  have hcovFix : (g :: l).flatMap Group.U ⊆
      (cf.fixU ++ g.U) ++ cf.bins.flatMap Bin.U ++ cf.vars.flatMap Group.U := by
    intro u hu
    simp only [List.flatMap_cons, List.mem_append] at hu ⊢
    rcases hu with hu | hu
    · tauto
    · have := hcov hu; simp only [List.mem_append] at this; tauto
  have hsum : ((g :: l).map Group.charge).sum = g.charge + (l.map Group.charge).sum := by simp
  unfold addGroup
  by_cases hvar : g.var = true
  · simp only [hvar, ↓reduceIte]
    by_cases h1 : farE g.net = farD g.net
    · simp only [h1, ↓reduceIte]
      obtain ⟨hp, hc⟩ := one_fix hA hTT hOK hg hvar h1
      refine ⟨hfix.add hp, hbins, hvars, hcovFix, ?_⟩
      rw [F_fix cf _ _ hfix.1 hp.1, hsum]; linarith
    simp only [h1, ↓reduceIte]
    have hcost := twoBin_cost hA hTT hOK hg hvar h1
    by_cases htwo : twoFar g.net = true
    · simp only [htwo, ↓reduceIte]
      by_cases hlt : (twoBin A Gx ri g).C1 < (twoBin A Gx ri g).C0
      · simp only [hlt, ↓reduceIte]
        refine ⟨hfix, ?_, hvars, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.1 hb with rfl | hb
          · exact twoBin_ok hA hTT hOK hg hvar h1 htwo hlt
          · exact hbins b hb
        · intro u hu
          have hb : ∀ {x}, x ∈ g.U → x ∈ (twoBin A Gx ri g).U := fun h ↦ h
          simp only [List.flatMap_cons, List.mem_append] at hu ⊢
          rcases hu with hu | hu
          · have := hb hu; tauto
          · have := hcov hu; simp only [List.mem_append] at this; tauto
        · simp only [Cfg.F, List.map_cons, List.sum_cons] at hF ⊢
          have : (twoBin A Gx ri g).val ≤ g.charge := by
            rw [Bin.val, div_le_iff₀ (by norm_num)]; linarith
          linarith
      · simp only [hlt, ↓reduceIte]
        have hp := two_fix0 hA hTT hOK hg hvar h1 htwo
        refine ⟨hfix.add hp, hbins, hvars, hcovFix, ?_⟩
        rw [F_fix cf _ _ hfix.1 hp.1, hsum]
        have h0 : ((twoBin A Gx ri g).C0 : ℚ) ≤ (twoBin A Gx ri g).C1 := by
          exact_mod_cast Nat.le_of_not_lt hlt
        have : ((twoBin A Gx ri g).m0.sum : ℚ) = (twoBin A Gx ri g).C0 := rfl
        linarith
    · simp only [htwo, Bool.false_eq_true, ↓reduceIte]
      have hne := Bool.eq_false_iff.2 htwo
      obtain ⟨-, -, -, -, -, -, hincne, -⟩ := valid_var hv hvar
      obtain ⟨jD, hjD, hjDf⟩ := farD_mem hincne
      obtain ⟨jE, hjE, hjEf, hED⟩ := exists_farE h1
      obtain ⟨j₃, hj₃, h₃D, h₃E⟩ := exists_third hne
      refine ⟨hfix, hbins, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_cons.1 hg' with rfl | hg'
        · refine ⟨hvar, hv, hUW, three_sites hOK hg hvar hjD hjE hj₃ ?_ ?_ ?_⟩
          · rw [hjDf, hjEf]; exact Ne.symm h1
          · rw [hjDf]; exact Ne.symm h₃D
          · rw [hjEf]; exact Ne.symm h₃E
        · exact hvars g' hg'
      · intro u hu
        simp only [List.flatMap_cons, List.mem_append] at hu ⊢
        rcases hu with hu | hu
        · right; left; exact hu
        · have := hcov hu; simp only [List.mem_append] at this; tauto
      · simp only [Cfg.F, List.map_cons, List.sum_cons] at hF ⊢
        linarith
  · simp only [hvar, Bool.false_eq_true, ↓reduceIte]
    have hvf := Bool.eq_false_iff.2 hvar
    have hp := fixPiece_fixed hOK hg hvf
    refine ⟨hfix.add hp, hbins, hvars, hcovFix, ?_⟩
    rw [F_fix cf _ _ hfix.1 hp.1, hsum]
    simp only [Group.charge, hvf, Bool.false_eq_true, ↓reduceIte]
    linarith

theorem cfgOf_inv (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) :
    (cfgOf A Gx ri).Inv Gx ri ri.gs := by
  have key : ∀ l : List Group, (∀ g ∈ l, g ∈ ri.gs) →
      (l.foldr (addGroup A Gx ri) (Cfg.init Gx)).Inv Gx ri l := by
    intro l
    induction l with
    | nil => intro _; exact init_inv
    | cons g l ih =>
      intro hl
      rw [List.foldr_cons]
      exact addGroup_inv hA hTT hOK (hl g List.mem_cons_self)
        (ih fun g' hg' ↦ hl g' (List.mem_cons_of_mem _ hg'))
  exact key ri.gs fun _ h ↦ h

/-- The invariant for all groups gives a valid configuration within the charge `F`. -/
theorem Cfg.Inv.ok {cf : Cfg} (h : cf.Inv Gx ri ri.gs) : cf.OK Gx ri ∧ cf.F ≤ ri.F := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hbins, hvars, hcov, hF⟩ := h
  refine ⟨⟨h1, h2, h3, h4, h5, hbins, hvars, ?_⟩, hF⟩
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · simp [hv]
  · have := hcov hv; simp only [List.mem_append] at this ⊢; tauto

/-! ### Counting -/

theorem length_filter_range (q : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter q).length = ∑ i ∈ range n, if q i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases h : q n <;> simp [h]

theorem sum_two (x y n : ℕ) (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    (∑ p ∈ range n, if (p == x || p == y) then 1 else 0) = 2 := by
  have : ∀ p ∈ range n, (if (p == x || p == y) then 1 else 0) =
      (if p = x then 1 else 0) + (if p = y then 1 else 0) := by
    intro p _
    by_cases h1 : p = x
    · subst h1; simp [hxy]
    · by_cases h2 : p = y <;> simp [h1, h2, Ne.symm hxy]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hx, hy]

/-- Each position of a cycle of length `m ≥ 2` ends exactly two of its segments. -/
theorem sum_seg {m p : ℕ} (hm : 2 ≤ m) (hp : p < m) :
    (∑ j ∈ range m, if (j == p || (j + 1) % m == p) then 1 else 0) = 2 := by
  have hq : ∀ j < m, ((j + 1) % m == p) = (j == if p = 0 then m - 1 else p - 1) := by
    intro j hj
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · rw [Nat.mod_eq_of_lt h]; split_ifs <;> omega
    · have : j + 1 = m := by omega
      rw [this, Nat.mod_self]; split_ifs <;> omega
  have : ∀ j ∈ range m, (if (j == p || (j + 1) % m == p) then 1 else 0) =
      if (j == p || j == if p = 0 then m - 1 else p - 1) then 1 else 0 := by
    intro j hj
    rw [hq j (Finset.mem_range.1 hj)]
  rw [Finset.sum_congr rfl this]
  exact sum_two _ _ _ hp (by split_ifs <;> omega) (by split_ifs <;> omega)

theorem not_swap {m j j' : ℕ} (hm : 3 ≤ m) (hj' : j' < m) (h1 : j = (j' + 1) % m)
    (h2 : (j + 1) % m = j') : False := by
  rcases Nat.lt_or_ge (j' + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h] at h1
    subst h1
    rcases Nat.lt_or_ge (j' + 1 + 1) m with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h2; omega
    · have : j' + 1 + 1 = m := by omega
      rw [this, Nat.mod_self] at h2; omega
  · have : j' + 1 = m := by omega
    rw [this, Nat.mod_self] at h1
    subst h1
    rw [Nat.mod_eq_of_lt (by omega)] at h2; omega

theorem sum_map_getD {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → M) (d : α) :
    (l.map f).sum = ∑ t ∈ range l.length, f (l.getD t d) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

theorem sum_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n : ℕ} {ps : List ℕ}
    (hnd : ps.Nodup) (hlt : ∀ t ∈ ps, t < n) :
    (ps.map f).sum + (((List.range n).filter fun t ↦ t ∉ ps).map f).sum = ∑ t ∈ range n, f t := by
  rw [← List.sum_toFinset f hnd, ← List.sum_toFinset f (List.nodup_range.filter _),
    ← Finset.sum_filter_add_sum_filter_not (range n) (· ∈ ps)]
  congr 2
  · ext t
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h ↦ ⟨hlt t h, h⟩, fun h ↦ h.2⟩
  · ext t
    simp

/-! ### Binary links fixed at their selected states -/

/-- A placeholder binary link. -/
def Bin.dflt : Bin := ⟨0, 0, [], [], []⟩

theorem Bin.m_true (b : Bin) : b.m true = b.m1 := rfl

theorem Bin.C1_le_val {b : Bin} (h : b.C1 < b.C0) : (b.C1 : ℚ) ≤ b.val := by
  rw [Bin.val, le_div_iff₀ (by norm_num)]
  have : (b.C1 : ℚ) < b.C0 := by exact_mod_cast h
  linarith

theorem sum_C1_le {bs : List Bin} (h : ∀ b ∈ bs, b.C1 < b.C0) :
    ((bs.map Bin.C1).sum : ℚ) ≤ (bs.map Bin.val).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, List.sum_cons]
    push_cast
    have := Bin.C1_le_val (h b List.mem_cons_self)
    have := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    push_cast at this
    linarith

/-- The selected states of a list of binary links, added up. -/
def fixBins (n : ℕ) : List Bin → List ℕ
  | [] => List.replicate n 0
  | b :: bs => addL n b.m1 (fixBins n bs)

theorem fixBins_spec {bs : List Bin} (hbs : ∀ b ∈ bs, b.OK Gx ri) :
    (fixBins Gx.edges.length bs).length = Gx.edges.length ∧
      (fixBins Gx.edges.length bs).sum = (bs.map Bin.C1).sum ∧
      bs.flatMap Bin.U ⊆ ri.W ∧
      Gx.InsideOn (Gx.mult (fixBins Gx.edges.length bs)) ri.W ∧
      (∀ v ∈ ri.W, v ∉ ri.cyc → Even (Gx.degOf (Gx.mult (fixBins Gx.edges.length bs)) v)) ∧
      (∀ i < ri.k, Gx.degOf (Gx.mult (fixBins Gx.edges.length bs)) (ri.pos i) % 2 =
        (bs.filter fun b ↦ i == b.x || i == b.y).length % 2) ∧
      AttOn Gx (Gx.mult (fixBins Gx.edges.length bs)) (bs.flatMap Bin.U) ri.cyc := by
  induction bs with
  | nil =>
    simp only [fixBins]
    obtain ⟨hl, -, hin, hev, -⟩ := fixPiece_zero (Gx := Gx) (ri := ri)
    refine ⟨hl, by simp, by simp, hin, fun v hv _ ↦ hev v hv, fun i hi ↦ ?_,
      fun u hu ↦ by simp at hu⟩
    have := Nat.even_iff.1 (hev _ (List.mem_append_left _ (pos_mem _ hi)))
    simpa using this
  | cons b bs ih =>
    obtain ⟨hl, hs, hU, hin, hev, hpar, hatt⟩ :=
      ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem _ hb')
    obtain ⟨-, -, -, hUW, -, -, hβ⟩ := hbs b List.mem_cons_self
    obtain ⟨hbl, hbin, hbev, hbpar, hbatt, -⟩ := hβ true
    rw [Bin.m_true] at hbl hbin hbev hbpar hbatt
    have hsubW : b.U ++ ri.cyc ⊆ ri.W :=
      List.append_subset.2 ⟨hUW, List.subset_append_left _ _⟩
    simp only [fixBins, mult_addL]
    refine ⟨length_addL _ _ _, ?_, ?_, insideOn_add (insideOn_mono hbin hsubW) hin,
      fun v hv hvc ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rw [sum_addL hbl hl, hs]; simp [Bin.C1]
    · simp only [List.flatMap_cons]; exact List.append_subset.2 ⟨hUW, hU⟩
    · rw [MGraph.degOf_add]
      refine Even.add ?_ (hev v hv hvc)
      by_cases hvU : v ∈ b.U
      · exact hbev v hvU
      · rw [degOf_eq_zero_of_insideOn hbin (by simp [hvU, hvc])]; exact ⟨0, rfl⟩
    · rw [MGraph.degOf_add, Nat.add_mod, hbpar i hi, hpar i hi, List.filter_cons]
      cases (i == b.x || i == b.y)
      · simp
      · simp; omega
    · simp only [List.flatMap_cons]
      exact (hbatt.mono le_add_left_pos).append (hatt.mono le_add_right_pos)

/-- Binary links whose sites have even multiplicity everywhere form a fixed piece. -/
theorem fixPiece_bins {bs : List Bin} (hbs : ∀ b ∈ bs, b.OK Gx ri)
    (hev : ∀ i < ri.k, (bs.filter fun b ↦ i == b.x || i == b.y).length % 2 = 0) :
    FixPiece Gx ri (fixBins Gx.edges.length bs) (bs.flatMap Bin.U) := by
  obtain ⟨hl, -, hU, hin, hevW, hpar, hatt⟩ := fixBins_spec hbs
  refine ⟨hl, hU, hin, fun v hv ↦ ?_, hatt⟩
  by_cases hvc : v ∈ ri.cyc
  · rw [← pos_idxOf hvc]
    have hi := idxOf_lt hvc
    rw [Nat.even_iff, hpar _ hi, hev _ hi]
  · exact hevW v hv hvc

/-! ### Used sites and segments -/

/-- The used sites in increasing order. -/
def Cfg.us (cf : Cfg) (ri : RingIn) : List ℕ := (List.range ri.k).filter fun i ↦ i ∈ cf.used ri

/-- The segment `j`: the used sites `j` and `j + 1` (cyclically) in increasing order. -/
def Cfg.seg (cf : Cfg) (ri : RingIn) (j : ℕ) : ℕ × ℕ :=
  ((cf.us ri).getD j 0, (cf.us ri).getD ((j + 1) % (cf.us ri).length) 0)

/-- The binary link joins the two ends of `s`. -/
def Bin.spans (b : Bin) (s : ℕ × ℕ) : Bool :=
  (b.x == s.1 && b.y == s.2) || (b.x == s.2 && b.y == s.1)

/-- The configuration is **simplified** (Definition 6.5(iv)): with at most two used sites there is
no variable group and at most one binary link; with at least three, some segment is not spanned by a
binary link. -/
def Cfg.Simple (cf : Cfg) (ri : RingIn) : Prop :=
  ((cf.us ri).length ≤ 2 → cf.vars = [] ∧ cf.bins.length ≤ 1) ∧
    (3 ≤ (cf.us ri).length →
      ∃ j < (cf.us ri).length, ∀ b ∈ cf.bins, b.spans (cf.seg ri j) = false)

section used

variable {cf : Cfg}

theorem Cfg.OK.fixPiece (hcf : cf.OK Gx ri) : FixPiece Gx ri cf.fixd cf.fixU :=
  ⟨hcf.1, hcf.2.1, hcf.2.2.1, hcf.2.2.2.1, hcf.2.2.2.2.1⟩

theorem us_nodup (cf : Cfg) : (cf.us ri).Nodup := List.nodup_range.filter _

theorem mem_us {i : ℕ} : i ∈ cf.us ri ↔ i < ri.k ∧ i ∈ cf.used ri := by
  simp [Cfg.us]

theorem used_lt (hcf : cf.OK Gx ri) {i : ℕ} (hi : i ∈ cf.used ri) : i < ri.k := by
  simp only [Cfg.used, List.mem_dedup, List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨b, hb, hi⟩ | ⟨g, hg, hi⟩
  · obtain ⟨hx, hy, -⟩ := hcf.2.2.2.2.2.1 b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> assumption
  · obtain ⟨hvar, hv, -⟩ := hcf.2.2.2.2.2.2.1 g hg
    obtain ⟨-, -, -, -, -, -, -, -, hfar, -⟩ := valid_var hv hvar
    simp only [Cfg.sites, List.mem_dedup, List.mem_map] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    exact idxOf_lt (hfar j hj)

theorem mem_us_iff (hcf : cf.OK Gx ri) {i : ℕ} : i ∈ cf.us ri ↔ i ∈ cf.used ri :=
  ⟨fun h ↦ (mem_us.1 h).2, fun h ↦ mem_us.2 ⟨used_lt hcf h, h⟩⟩

theorem us_length_le (cf : Cfg) : (cf.us ri).length ≤ (cf.used ri).length :=
  (List.subperm_of_subset (us_nodup cf) fun _ hi ↦ (mem_us.1 hi).2).length_le

theorem used_length_le (hv : cf.vars = []) : (cf.used ri).length ≤ 2 * cf.bins.length := by
  unfold Cfg.used
  rw [hv]
  refine (List.dedup_sublist _).length_le.trans ?_
  simp [List.length_flatMap]
  omega

theorem bin_mem_us (hcf : cf.OK Gx ri) {b : Bin} (hb : b ∈ cf.bins) :
    b.x ∈ cf.us ri ∧ b.y ∈ cf.us ri := by
  rw [mem_us_iff hcf, mem_us_iff hcf]
  simp only [Cfg.used, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact ⟨Or.inl ⟨b, hb, by simp⟩, Or.inl ⟨b, hb, by simp⟩⟩

theorem sites_le_us (hcf : cf.OK Gx ri) {g : Group} (hg : g ∈ cf.vars) :
    (Cfg.sites ri g).length ≤ (cf.us ri).length := by
  refine (List.subperm_of_subset (List.nodup_dedup _) fun i hi ↦ ?_).length_le
  rw [mem_us_iff hcf]
  simp only [Cfg.used, List.mem_dedup, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨g, hg, hi⟩

theorem vars_nil (hcf : cf.OK Gx ri) (h : (cf.us ri).length ≤ 2) : cf.vars = [] := by
  rcases hv : cf.vars with _ | ⟨g, l⟩
  · rfl
  · have hg : g ∈ cf.vars := by rw [hv]; exact List.mem_cons_self
    have := (hcf.2.2.2.2.2.2.1 g hg).2.2.2
    have := sites_le_us hcf hg
    omega

theorem us_getD_inj (cf : Cfg) {j j' : ℕ} (hj : j < (cf.us ri).length)
    (hj' : j' < (cf.us ri).length) :
    (cf.us ri).getD j 0 = (cf.us ri).getD j' 0 ↔ j = j' := by
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  exact (us_nodup cf).getElem_inj_iff

/-- With exactly one used site the configuration is not simplified. -/
theorem us_ne_one (hcf : cf.OK Gx ri) (hs : cf.Simple ri) : (cf.us ri).length ≠ 1 := by
  intro h1
  obtain ⟨hv, hb⟩ := hs.1 (by omega)
  rcases hbs : cf.bins with _ | ⟨b, l⟩
  · have := (us_length_le (ri := ri) cf).trans (used_length_le hv)
    rw [hbs, List.length_nil] at this; omega
  · have hb' : b ∈ cf.bins := by rw [hbs]; exact List.mem_cons_self
    obtain ⟨hx, hy⟩ := bin_mem_us hcf hb'
    have hxy := (hcf.2.2.2.2.2.1 b hb').2.2.1
    have := (List.subperm_of_subset (l₁ := [b.x, b.y]) (by simp [hxy])
      (fun v hv ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption)).length_le
    simp only [List.length_cons, List.length_nil] at this; omega

end used

/-! ### Simplifying the binary links -/

/-- Fixes the binary links in pairs at their selected states (with at most two used sites, any
two binary links are parallel and form a cycle). -/
def pairOff (n : ℕ) (cf : Cfg) : Cfg :=
  ⟨cf.fixU ++ (cf.bins.take (2 * (cf.bins.length / 2))).flatMap Bin.U,
    addL n cf.fixd (fixBins n (cf.bins.take (2 * (cf.bins.length / 2)))),
    cf.bins.drop (2 * (cf.bins.length / 2)), cf.vars⟩

/-- For each segment, the index of the first binary link spanning it. -/
def picks (cf : Cfg) (ri : RingIn) : List ℕ :=
  (List.range (cf.us ri).length).map fun j ↦ cf.bins.findIdx fun b ↦ b.spans (cf.seg ri j)

/-- Fixes the binary links at the indices `ps` at their selected states. -/
def fixPicks (n : ℕ) (cf : Cfg) (ps : List ℕ) : Cfg :=
  ⟨cf.fixU ++ (ps.map fun t ↦ cf.bins.getD t Bin.dflt).flatMap Bin.U,
    addL n cf.fixd (fixBins n (ps.map fun t ↦ cf.bins.getD t Bin.dflt)),
    ((List.range cf.bins.length).filter fun t ↦ t ∉ ps).map fun t ↦ cf.bins.getD t Bin.dflt,
    cf.vars⟩

/-- **Simplifying the binary links** (step (3) of Lemma 6.8), with fuel: with at most two used sites
fix them in pairs; with at least three, while every segment is spanned by a binary link, fix one
spanning link per segment (they form a cycle). -/
def binLoop (n : ℕ) (ri : RingIn) : ℕ → Cfg → Cfg
  | 0, cf => cf
  | f + 1, cf =>
    if (cf.us ri).length ≤ 2 then pairOff n cf
    else if (picks cf ri).all (· < cf.bins.length) then
      binLoop n ri f (fixPicks n cf (picks cf ri))
    else cf

/-- **The simplified configuration** (Lemma 6.8) of a ring input. -/
def simplify (A : JoinQuery → Option (List Bool)) (Gx : MGraph) (ri : RingIn) : Cfg :=
  binLoop Gx.edges.length ri (cfgOf A Gx ri).bins.length (cfgOf A Gx ri)

section loop

variable {cf : Cfg}

theorem spans_beq {b : Bin} {s : ℕ × ℕ} (h : b.spans s = true) (i : ℕ) :
    (i == b.x || i == b.y) = (i == s.1 || i == s.2) := by
  simp only [Bin.spans, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact Bool.or_comm _ _

theorem pairOff_spec (hcf : cf.OK Gx ri) (h2 : (cf.us ri).length ≤ 2) :
    (pairOff Gx.edges.length cf).OK Gx ri ∧ (pairOff Gx.edges.length cf).F ≤ cf.F ∧
      (pairOff Gx.edges.length cf).Simple ri := by
  have hbins := hcf.2.2.2.2.2.1
  have hsite : ∀ b ∈ cf.bins, ∀ i, (i == b.x || i == b.y) = decide (i ∈ cf.us ri) := by
    intro b hb i
    obtain ⟨hx, hy⟩ := bin_mem_us hcf hb
    have hxy := (hbins b hb).2.2.1
    by_cases hi : i ∈ cf.us ri
    · simp only [hi, decide_true]
      by_contra hne
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hne
      have hsub : [b.x, b.y, i] ⊆ cf.us ri := by
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> assumption
      have hnd : [b.x, b.y, i].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true]
        exact ⟨⟨hxy, Ne.symm hne.1⟩, Ne.symm hne.2, not_false⟩
      have := (List.subperm_of_subset hnd hsub).length_le
      simp only [List.length_cons, List.length_nil] at this
      omega
    · simp only [hi, decide_false]
      cases h : (i == b.x || i == b.y)
      · rfl
      · simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl <;> contradiction
  have htk : ∀ b ∈ cf.bins.take (2 * (cf.bins.length / 2)), b.OK Gx ri :=
    fun b hb ↦ hbins b (List.mem_of_mem_take hb)
  have hev : ∀ i < ri.k, ((cf.bins.take (2 * (cf.bins.length / 2))).filter
      fun b ↦ i == b.x || i == b.y).length % 2 = 0 := by
    intro i _
    rw [List.filter_congr fun b hb ↦ hsite b (List.mem_of_mem_take hb) i]
    by_cases hi : i ∈ cf.us ri
    · simp only [hi, decide_true, List.filter_true, List.length_take]
      omega
    · simp [hi]
  have hp := fixPiece_bins htk hev
  obtain ⟨-, hsum, -⟩ := fixBins_spec htk
  have hv := vars_nil hcf h2
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun b hb ↦ hbins b (List.mem_of_mem_drop hb),
    hcf.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
  · exact (hcf.fixPiece.add hp).1
  · exact (hcf.fixPiece.add hp).2.1
  · exact (hcf.fixPiece.add hp).2.2.1
  · exact (hcf.fixPiece.add hp).2.2.2.1
  · exact (hcf.fixPiece.add hp).2.2.2.2
  · intro v hv'
    have := hcf.2.2.2.2.2.2.2 hv'
    have hb : cf.bins.flatMap Bin.U = (cf.bins.take (2 * (cf.bins.length / 2))).flatMap Bin.U ++
        (cf.bins.drop (2 * (cf.bins.length / 2))).flatMap Bin.U := by
      rw [← List.flatMap_append, List.take_append_drop]
    rw [hb] at this
    simp only [pairOff, List.mem_append] at this ⊢
    tauto
  · have hF := sum_addL hcf.1 hp.1
    have hle := sum_C1_le fun b hb ↦ (htk b hb).2.2.2.2.2.1
    have hsplit : (cf.bins.map Bin.val).sum =
        ((cf.bins.take (2 * (cf.bins.length / 2))).map Bin.val).sum +
          ((cf.bins.drop (2 * (cf.bins.length / 2))).map Bin.val).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    simp only [Cfg.F, pairOff]
    rw [hF, hsum, Nat.cast_add, hsplit]
    linarith
  · refine ⟨fun _ ↦ ⟨hv, ?_⟩, fun h3 ↦ ?_⟩
    · simp only [pairOff, List.length_drop]; omega
    · have := (us_length_le (ri := ri) (pairOff Gx.edges.length cf)).trans
        (used_length_le (cf := pairOff Gx.edges.length cf) hv)
      simp only [pairOff, List.length_drop] at this h3
      omega

theorem picks_spec (h3 : 3 ≤ (cf.us ri).length)
    (hall : ∀ t ∈ picks cf ri, t < cf.bins.length) :
    (picks cf ri).Nodup ∧ (picks cf ri).length = (cf.us ri).length ∧
      ∀ j < (cf.us ri).length,
        (cf.bins.getD (cf.bins.findIdx fun b ↦ b.spans (cf.seg ri j)) Bin.dflt).spans
          (cf.seg ri j) = true := by
  have hm : 0 < (cf.us ri).length := by omega
  have hsp : ∀ j < (cf.us ri).length,
      (cf.bins.getD (cf.bins.findIdx fun b ↦ b.spans (cf.seg ri j)) Bin.dflt).spans
        (cf.seg ri j) = true := by
    intro j hj
    have hlt := hall _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.findIdx_getElem (w := hlt)
  refine ⟨List.Nodup.map_on ?_ List.nodup_range, by simp [picks], hsp⟩
  intro j hj j' hj' heq
  have hj := List.mem_range.1 hj
  have hj' := List.mem_range.1 hj'
  have h1 := hsp j hj
  have h2 := hsp j' hj'
  rw [heq] at h1
  generalize (cf.bins.getD (cf.bins.findIdx fun b ↦ b.spans (cf.seg ri j')) Bin.dflt) = b at h1 h2
  have hlt₁ := Nat.mod_lt (j + 1) hm
  have hlt₂ := Nat.mod_lt (j' + 1) hm
  simp only [Bin.spans, Cfg.seg, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
  rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact (us_getD_inj cf hj hj').1 (a1.symm.trans b1)
  · exact absurd ((us_getD_inj cf hlt₁ hj').1 (a2.symm.trans b2))
      fun h ↦ not_swap h3 hj' ((us_getD_inj cf hj hlt₂).1 (a1.symm.trans b1)) h
  · exact absurd ((us_getD_inj cf hj hlt₂).1 (a2.symm.trans b2))
      fun h ↦ not_swap h3 hj' h ((us_getD_inj cf hlt₁ hj').1 (a1.symm.trans b1))
  · exact (us_getD_inj cf hj hj').1 (a2.symm.trans b2)

theorem fixPicks_spec (hcf : cf.OK Gx ri) (h3 : 3 ≤ (cf.us ri).length)
    (hall : ∀ t ∈ picks cf ri, t < cf.bins.length) :
    (fixPicks Gx.edges.length cf (picks cf ri)).OK Gx ri ∧
      (fixPicks Gx.edges.length cf (picks cf ri)).F ≤ cf.F ∧
      (fixPicks Gx.edges.length cf (picks cf ri)).bins.length + 3 ≤ cf.bins.length := by
  obtain ⟨hnd, hlen, hsp⟩ := picks_spec h3 hall
  have hbins := hcf.2.2.2.2.2.1
  have hmem : ∀ t < cf.bins.length, cf.bins.getD t Bin.dflt ∈ cf.bins := fun t ht ↦ by
    rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _
  have hfx : ∀ b ∈ (picks cf ri).map fun t ↦ cf.bins.getD t Bin.dflt, b.OK Gx ri := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    exact hbins _ (hmem t (hall t ht))
  have hev : ∀ i < ri.k, (((picks cf ri).map fun t ↦ cf.bins.getD t Bin.dflt).filter
      fun b ↦ i == b.x || i == b.y).length % 2 = 0 := by
    intro i _
    have hc : ∀ j ∈ List.range (cf.us ri).length,
        ((fun b : Bin ↦ i == b.x || i == b.y) ∘ (fun t ↦ cf.bins.getD t Bin.dflt) ∘
          fun j ↦ cf.bins.findIdx fun b ↦ b.spans (cf.seg ri j)) j =
        (i == (cf.seg ri j).1 || i == (cf.seg ri j).2) :=
      fun j hj ↦ spans_beq (hsp j (List.mem_range.1 hj)) i
    rw [picks, List.map_map, List.filter_map, List.length_map, List.filter_congr hc,
      length_filter_range]
    simp only [Cfg.seg]
    by_cases hi : i ∈ cf.us ri
    · obtain ⟨p, hp, hpi⟩ := List.mem_iff_getElem.1 hi
      have hpi' : (cf.us ri).getD p 0 = i := by rw [List.getD_eq_getElem _ _ hp]; exact hpi
      have : ∀ j ∈ range (cf.us ri).length,
          (if (i == (cf.us ri).getD j 0 || i == (cf.us ri).getD ((j + 1) %
            (cf.us ri).length) 0) then 1 else 0) =
          if (j == p || (j + 1) % (cf.us ri).length == p) then 1 else 0 := by
        intro j hj
        have hj := Finset.mem_range.1 hj
        have e : ∀ q < (cf.us ri).length, (i == (cf.us ri).getD q 0) = (q == p) := by
          intro q hq
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← hpi', us_getD_inj cf hp hq]
          exact eq_comm
        rw [e j hj, e _ (Nat.mod_lt _ (by omega))]
      have hs := (Finset.sum_congr rfl this).trans (sum_seg (by omega) hp)
      exact (congrArg (· % 2) hs).trans rfl
    · have : ∀ j ∈ range (cf.us ri).length,
          (if (i == (cf.us ri).getD j 0 || i == (cf.us ri).getD ((j + 1) %
            (cf.us ri).length) 0) then 1 else 0) = 0 := by
        intro j hj
        have hj := Finset.mem_range.1 hj
        have hne : ∀ q < (cf.us ri).length, (i == (cf.us ri).getD q 0) = false := by
          intro q hq
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact hi (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem _)
        rw [hne j hj, hne _ (Nat.mod_lt _ (by omega))]
        rfl
      have hs := (Finset.sum_congr rfl this).trans Finset.sum_const_zero
      exact (congrArg (· % 2) hs).trans rfl
  have hp := fixPiece_bins hfx hev
  obtain ⟨-, hsum, -⟩ := fixBins_spec hfx
  have hlt : ∀ t ∈ picks cf ri, t < cf.bins.length := hall
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, hcf.2.2.2.2.2.2.1, ?_⟩, ?_, ?_⟩
  · exact (hcf.fixPiece.add hp).1
  · exact (hcf.fixPiece.add hp).2.1
  · exact (hcf.fixPiece.add hp).2.2.1
  · exact (hcf.fixPiece.add hp).2.2.2.1
  · exact (hcf.fixPiece.add hp).2.2.2.2
  · intro b hb
    simp only [fixPicks, List.mem_map, List.mem_filter, List.mem_range] at hb
    obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hb
    exact hbins _ (hmem t ht)
  · intro v hv'
    have := hcf.2.2.2.2.2.2.2 hv'
    simp only [List.mem_append, List.mem_flatMap] at this
    simp only [fixPicks, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range]
    rcases this with ((h | h) | ⟨b, hb, hvb⟩) | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hb
      have hgt : cf.bins.getD t Bin.dflt = cf.bins[t] := List.getD_eq_getElem _ _ ht
      by_cases htp : t ∈ picks cf ri
      · exact Or.inl (Or.inl (Or.inr (Or.inr ⟨_, ⟨t, htp, hgt⟩, hvb⟩)))
      · exact Or.inl (Or.inr ⟨_, ⟨t, ⟨ht, by simpa using htp⟩, hgt⟩, hvb⟩)
    · exact Or.inr h
  · have hF := sum_addL hcf.1 hp.1
    have hle := sum_C1_le fun b hb ↦ (hfx b hb).2.2.2.2.2.1
    have hsplit := sum_split (fun t ↦ (cf.bins.getD t Bin.dflt).val) hnd hlt
    rw [← sum_map_getD cf.bins Bin.val Bin.dflt] at hsplit
    simp only [Cfg.F, fixPicks]
    rw [hF, hsum, Nat.cast_add]
    simp only [List.map_map] at hle hsplit ⊢
    have e : (Bin.val ∘ fun t ↦ cf.bins.getD t Bin.dflt) = fun t ↦ (cf.bins.getD t Bin.dflt).val :=
      rfl
    rw [e] at hle ⊢
    linarith
  · have h1 := sum_split (fun _ ↦ (1 : ℕ)) hnd hlt
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_range] at h1
    simp only [fixPicks, List.length_map]
    omega

theorem binLoop_spec {F₀ : ℚ} (f : ℕ) :
    ∀ cf : Cfg, cf.OK Gx ri → cf.F ≤ F₀ → cf.bins.length ≤ f →
      (binLoop Gx.edges.length ri f cf).OK Gx ri ∧ (binLoop Gx.edges.length ri f cf).F ≤ F₀ ∧
        (binLoop Gx.edges.length ri f cf).Simple ri := by
  induction f with
  | zero =>
    intro cf hcf hF hlen
    have hb : cf.bins = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [binLoop]
    exact ⟨hcf, hF, fun h2 ↦ ⟨vars_nil hcf h2, by simp [hb]⟩,
      fun h3 ↦ ⟨0, by omega, by simp [hb]⟩⟩
  | succ f ih =>
    intro cf hcf hF hlen
    simp only [binLoop]
    by_cases h2 : (cf.us ri).length ≤ 2
    · simp only [h2, ↓reduceIte]
      obtain ⟨h1, h2', h3⟩ := pairOff_spec hcf h2
      exact ⟨h1, h2'.trans hF, h3⟩
    · simp only [h2, ↓reduceIte]
      by_cases hall : ((picks cf ri).all fun t ↦ decide (t < cf.bins.length)) = true
      · simp only [hall, ↓reduceIte]
        have hall' : ∀ t ∈ picks cf ri, t < cf.bins.length := fun t ht ↦ by
          simpa using List.all_eq_true.1 hall t ht
        obtain ⟨h1, h2', h3⟩ := fixPicks_spec hcf (by omega) hall'
        exact ih _ h1 (h2'.trans hF) (by omega)
      · simp only [hall, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hcf, hF, fun h ↦ absurd h h2, fun _ ↦ ?_⟩
        simp only [List.all_eq_true, decide_eq_true_eq, not_forall] at hall
        obtain ⟨t, ht, hge⟩ := hall
        simp only [picks, List.mem_map, List.mem_range] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        refine ⟨j, hj, fun b hb ↦ ?_⟩
        have heq : cf.bins.findIdx (fun b ↦ b.spans (cf.seg ri j)) = cf.bins.length :=
          le_antisymm List.findIdx_le_length (by omega)
        exact List.findIdx_eq_length.1 heq b hb

end loop

/-- **Simplification** (Lemma 6.8): the simplified configuration is valid, its charge is at most
`F`, and it is simplified. -/
theorem simplify_spec (hA : IsMinJoinAlg A) (hTT : TwoThirdsSpec) (hOK : ri.OK Gx) :
    (simplify A Gx ri).OK Gx ri ∧ (simplify A Gx ri).F ≤ ri.F ∧
      (simplify A Gx ri).Simple ri := by
  obtain ⟨hcf, hF⟩ := (cfgOf_inv hA hTT hOK).ok
  exact binLoop_spec _ _ hcf hF le_rfl

end Ring

end GraphicTSP
