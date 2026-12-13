module

public import GraphicTSP.Block.Spec
public import GraphicTSP.Found.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The tree of blocks of a cover (Lemma 5.10)

The algorithm `blockTree B` behind `IsBlockTreeAlg` (`Block/Spec.lean`), and its correctness
`BlockTree.blockTree_ok`: on a reduced graph `G` with a cover `C`, given a rooted-blocks algorithm
`B` (`IsBlocksAlg`), the output satisfies every clause of `BTree.OK`. The polynomial time is in
`Block/TreePolyTime.lean`.

**Algorithm.** The quotient `quot G C` has a vertex per unit and an edge per host edge between
different units (`qIdx` lists those host edges). For a unit `r`, `treeAt B G C r` turns the
rooted blocks `B (quot G C, r)` into `BBlock`s (parent = attachment, kids = the other units, edges
read back through `qIdx`). The root is the first unit whose tree passes `centroidOK`: every nonroot
piece has at most half of the vertices. The test computes pieces through `descSet`, a closure
whose states are sublists of the units, so it is polynomial on every input.

**Proof.**
* *Linkage avoiding a vertex* (`Off`): the first-hit lemma `linked_first_hit` and the split
  `linked_split`, and `not_linked_off_of_separates`, which turns the separation clause of
  `BlocksOK` into a statement about linkage (through Mathlib's paths).
* *Shape of a tree* (`Shape`, `Kid`, `Desc`, `rank`): ranks grow towards the root (children
  first), so `BTree.descF` with fuel the number of units computes the descendants
  (`Shape.mem_descF_iff`) without repetition (`Shape.nodup_descF`).
* *Descendants as separation* (`desc_iff`): below a nonroot unit `u` lie exactly the units cut off
  from the root by `u` in the quotient. Hence an edge leaving a piece starts at its unit and lies in
  its parent block (`cross_block`), and the pieces of a re-rooting are comparable, which gives the
  weighted centroid (`exists_centroid`, by descent on a lightest heavy cut).
* *Two ports* (`two_le_bdry`): a sole boundary vertex of a nonsingleton piece would be a cut vertex
  of `G` (`ReducedProps.twoConn`).

Every clause of `BTree.OK` follows from `ReducedProps` (only the simple, connected and no-cut-vertex
clauses are used) and `CoverOK` (U1, U3: units are nonempty and partition the vertices).
-/

@[expose] public section

namespace GraphicTSP

namespace BlockTree

open MGraph

/-! ### Linkage avoiding a vertex -/

/-- The edges of `G` with no end at `z`. -/
def Off (G : MGraph) (z : ℕ) (e : G.Edge) : Prop := (G.ends e).1 ≠ z ∧ (G.ends e).2 ≠ z

variable {G : MGraph}

/-- Avoiding `z`, the vertex `z` is linked only to itself. -/
theorem linked_off_self {z y : ℕ} (h : G.Linked (Off G z) z y) : y = z :=
  (h.iff_of_forall (P := fun x ↦ x = z) fun _ he ↦ iff_of_false he.1 he.2).1 rfl

/-- A linkage by `S` either avoids `z` or passes through `z`. -/
theorem linked_split {S : G.Edge → Prop} {x y : ℕ} (z : ℕ) (h : G.Linked S x y) :
    G.Linked (fun e ↦ S e ∧ Off G z e) x y ∨ G.Linked S x z := by
  have key := h.iff_of_forall
    (P := fun v ↦ G.Linked (fun e ↦ S e ∧ Off G z e) x v ∨ G.Linked S x z) fun e he ↦ by
      by_cases ho : Off G z e
      · have hl := G.linked_ends (S := fun e ↦ S e ∧ Off G z e) ⟨he, ho⟩
        exact or_congr_left ⟨fun h' ↦ h'.trans hl, fun h' ↦ h'.trans hl.symm⟩
      · have hz : (G.ends e).1 = z ∨ (G.ends e).2 = z := by
          unfold Off at ho
          tauto
        have hl := G.linked_ends (S := S) he
        have hm : ∀ v, G.Linked (fun e ↦ S e ∧ Off G z e) x v → G.Linked S x v :=
          fun v h' ↦ h'.mono fun _ h ↦ h.1
        constructor
        · rintro (h1 | h1)
          · right
            rcases hz with hz | hz
            · rw [← hz]; exact hm _ h1
            · rw [← hz]; exact (hm _ h1).trans hl
          · exact Or.inr h1
        · rintro (h1 | h1)
          · right
            rcases hz with hz | hz
            · rw [← hz]; exact (hm _ h1).trans hl.symm
            · rw [← hz]; exact hm _ h1
          · exact Or.inr h1
  exact key.1 (Or.inl (Linked.refl _ x))

/-- One step of the first-hit argument. -/
theorem first_hit_step {u y a b : ℕ} (hu : u ≠ y)
    (hab : ∀ z, a ≠ z → b ≠ z → G.Linked (Off G z) a b) :
    (G.Linked (Off G u) a y ∨ G.Linked (Off G y) a u) →
      (G.Linked (Off G u) b y ∨ G.Linked (Off G y) b u) := by
  rintro (h | h)
  · by_cases ha : a = u
    · subst ha
      exact absurd (linked_off_self h).symm hu
    by_cases hb : b = u
    · subst hb
      exact Or.inr (Linked.refl _ _)
    exact Or.inl ((hab u ha hb).symm.trans h)
  · by_cases ha : a = y
    · subst ha
      exact absurd (linked_off_self h) hu
    by_cases hb : b = y
    · subst hb
      exact Or.inl (Linked.refl _ _)
    exact Or.inr ((hab y ha hb).symm.trans h)

/-- **First hit.** If `x` is linked to `y` and `u ≠ y`, then `x` reaches `y` avoiding `u`, or
reaches `u` avoiding `y`. -/
theorem linked_first_hit {S : G.Edge → Prop} {x y u : ℕ} (hu : u ≠ y) (h : G.Linked S x y) :
    G.Linked (Off G u) x y ∨ G.Linked (Off G y) x u := by
  have key := h.iff_of_forall
    (P := fun v ↦ G.Linked (Off G u) v y ∨ G.Linked (Off G y) v u) fun e _ ↦
      ⟨first_hit_step hu fun z h1 h2 ↦ G.linked_ends (S := Off G z) ⟨h1, h2⟩,
        first_hit_step hu fun z h1 h2 ↦ G.linked_ends' (S := Off G z) ⟨h2, h1⟩⟩
  exact key.2 (Or.inl (Linked.refl _ y))

/-- A linkage from inside `A` to outside `A` crosses `A` along an edge. -/
theorem exists_cross {S : G.Edge → Prop} {A : ℕ → Prop} {x y : ℕ} (h : G.Linked S x y)
    (hx : A x) (hy : ¬ A y) : ∃ e, S e ∧ (A (G.ends e).1 ↔ ¬ A (G.ends e).2) := by
  by_contra hno
  have key := h.iff_of_forall (P := A) fun e he ↦ by
    by_contra hne
    exact hno ⟨e, he, by tauto⟩
  exact hy (key.1 hx)

/-- Linkage transported along a vertex map that links the ends of every edge used. -/
theorem linked_map {H : MGraph} {S : H.Edge → Prop} {T : G.Edge → Prop} (φ : ℕ → ℕ)
    (hφ : ∀ e, S e → G.Linked T (φ (H.ends e).1) (φ (H.ends e).2)) {x y : ℕ}
    (h : H.Linked S x y) : G.Linked T (φ x) (φ y) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, he, hends⟩ := hab
    have := hφ e he
    rwa [hends] at this
  | refl => exact Linked.refl _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ends of a listed edge are linked by any `S` containing the edges with these ends. -/
theorem linked_of_mem {S : G.Edge → Prop} {p : ℕ × ℕ} (hp : p ∈ G.edges)
    (hS : ∀ e, G.ends e = p → S e) : G.Linked S p.1 p.2 := by
  obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hp
  have hends : G.ends ⟨j, hj⟩ = p := by simp [MGraph.ends, hjp]
  have := G.linked_ends (S := S) (hS _ hends)
  rwa [hends] at this

/-- The ends of a listed edge avoiding `z` are linked avoiding `z`. -/
theorem linked_off_of_mem {p : ℕ × ℕ} (hp : p ∈ G.edges) {z : ℕ} (h1 : p.1 ≠ z)
    (h2 : p.2 ≠ z) : G.Linked (Off G z) p.1 p.2 :=
  linked_of_mem hp fun e he ↦ by rw [Off, he]; exact ⟨h1, h2⟩

/-- A linkage in a graph whose edges are edges of `G` avoiding `z` is a linkage of `G`
avoiding `z`. -/
theorem linked_off_of_subset {K : MGraph} {z : ℕ}
    (hK : ∀ p ∈ K.edges, p ∈ G.edges ∧ p.1 ≠ z ∧ p.2 ≠ z) {S : K.Edge → Prop} {x y : ℕ}
    (h : K.Linked S x y) : G.Linked (Off G z) x y :=
  linked_map (H := K) id (fun e _ ↦ by
    obtain ⟨h1, h2, h3⟩ := hK _ (K.ends_mem e)
    exact linked_off_of_mem h1 h2 h3) h

/-! ### Paths from linkages -/

/-- In a chain whose steps avoid `a`, starting away from `a`, no entry is `a`. -/
theorem chain_avoid {R : ℕ → ℕ → Prop} {a : ℕ} (hR : ∀ x y, R x y → x ≠ a ∧ y ≠ a) :
    ∀ {l : List ℕ}, l.IsChain R → ∀ x ∈ l.head?, x ≠ a → ∀ z ∈ l, z ≠ a := by
  intro l hl
  induction hl with
  | nil => simp
  | singleton b => simp
  | cons_cons hr _ ih =>
    intro x hx _ z hz
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rcases List.mem_cons.1 hz with rfl | hz
    · exact (hR _ _ hr).1
    · exact ih _ rfl (hR _ _ hr).2 z hz

/-- A separating vertex `a` of `v` from `r` blocks every linkage avoiding `a`. -/
theorem not_linked_off_of_separates {a v r : ℕ} (hsep : G.Separates [a] [v] [r])
    (hva : v ≠ a) : ¬ G.Linked (Off G a) v r := by
  classical
  intro hl
  let A : SimpleGraph ℕ := SimpleGraph.fromRel fun x y ↦ ∃ e, Off G a e ∧ G.ends e = (x, y)
  have hreach : A.Reachable v r := by
    clear hsep hva
    induction hl with
    | rel x y hxy =>
      by_cases hxy' : x = y
      · subst hxy'; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hxy', Or.inl hxy⟩)
    | refl => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨p⟩ := hreach
  let q := p.bypass
  have hadj : ∀ x y, A.Adj x y → G.Adj x y ∧ x ≠ a ∧ y ≠ a := by
    intro x y hxy
    obtain ⟨_, ⟨e, he, hends⟩ | ⟨e, he, hends⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
    · rw [Off, hends] at he
      exact ⟨⟨e, Or.inl hends⟩, he.1, he.2⟩
    · rw [Off, hends] at he
      exact ⟨⟨e, Or.inr hends⟩, he.2, he.1⟩
  have hchain := q.isChain_adj_support
  have hhead : q.support.head? = some v := by
    rw [List.head?_eq_some_head q.support_ne_nil, q.head_support]
  have hlast : q.support.getLast? = some r := by
    rw [List.getLast?_eq_some_getLast q.support_ne_nil, q.getLast_support]
  have hpath : G.PathFrom [v] [r] q.support :=
    ⟨⟨q.support_ne_nil, p.bypass_isPath.support_nodup,
        hchain.imp fun x y h ↦ (hadj x y h).1⟩,
      fun x hx ↦ by rw [hhead] at hx; simp_all,
      fun x hx ↦ by rw [hlast] at hx; simp_all⟩
  obtain ⟨y, hy, hyq⟩ := hsep _ hpath
  rw [List.mem_singleton] at hy
  subst hy
  exact chain_avoid (fun x y h ↦ (hadj x y h).2) hchain v (by rw [hhead]; rfl) hva _ hyq rfl

/-! ### The shape of a tree of blocks -/

/-- `c` is a kid of `p` in `T`: some block with parent unit `p` has `c` among its other units. -/
def Kid (T : BTree) (c p : ℕ) : Prop := ∃ b ∈ T.blocks, b.par = p ∧ c ∈ b.kids

/-- `x` is `u` or a descendant of `u` in `T`. -/
def Desc (T : BTree) : ℕ → ℕ → Prop := Relation.ReflTransGen fun p c ↦ Kid T c p

/-- The shape of a rooted tree of blocks on the units `0, …, n − 1`: the clauses of `BTree.OK`
about the root, the parents, the kids and the order of the blocks. -/
structure Shape (T : BTree) (n : ℕ) : Prop where
  root_lt : T.root < n
  par_lt : ∀ b ∈ T.blocks, b.par < n
  kids_ne : ∀ b ∈ T.blocks, b.kids ≠ []
  perm : (T.blocks.flatMap BBlock.kids).Perm ((List.range n).erase T.root)
  order : ∀ i j : ℕ, ∀ (hi : i < T.blocks.length) (hj : j < T.blocks.length),
    T.blocks[j].par ∈ T.blocks[i].kids → j < i

/-- The rank of a unit: the index of the block in which it is a kid (the root gets the number of
blocks). Ranks grow towards the root. -/
def rank (T : BTree) (x : ℕ) : ℕ :=
  if x = T.root then T.blocks.length else T.blocks.findIdx fun b ↦ b.kids.contains x

theorem length_le_length_flatMap {l : List BBlock} (h : ∀ b ∈ l, b.kids ≠ []) :
    l.length ≤ (l.flatMap BBlock.kids).length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := List.length_pos_of_ne_nil (h b List.mem_cons_self)
    have h2 := ih fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb')
    omega

namespace Shape

variable {T : BTree} {n : ℕ} (hT : Shape T n)
include hT

theorem nodup_kids : (T.blocks.flatMap BBlock.kids).Nodup :=
  hT.perm.nodup_iff.2 (List.nodup_range.erase _)

theorem mem_kids_iff {x : ℕ} : x ∈ T.blocks.flatMap BBlock.kids ↔ x < n ∧ x ≠ T.root := by
  rw [hT.perm.mem_iff, List.nodup_range.mem_erase_iff, List.mem_range]
  tauto

theorem kid_lt {c p : ℕ} (h : Kid T c p) : c < n ∧ c ≠ T.root := by
  obtain ⟨b, hb, _, hc⟩ := h
  exact hT.mem_kids_iff.1 (List.mem_flatMap.2 ⟨b, hb, hc⟩)

theorem kid_par_lt {c p : ℕ} (h : Kid T c p) : p < n := by
  obtain ⟨b, hb, rfl, _⟩ := h
  exact hT.par_lt b hb

theorem kid_unique {c p p' : ℕ} (h : Kid T c p) (h' : Kid T c p') : p = p' := by
  obtain ⟨b, hb, rfl, hc⟩ := h
  obtain ⟨b', hb', rfl, hc'⟩ := h'
  by_cases hbb : b = b'
  · rw [hbb]
  · have hpw := (List.nodup_flatMap.1 hT.nodup_kids).2
    have : Std.Symm (Function.onFun List.Disjoint BBlock.kids) := ⟨fun _ _ h ↦ h.symm⟩
    exact absurd hc' (List.disjoint_left.1 (hpw.forall hb hb' hbb) hc)

omit hT in
theorem rank_of_ne {x : ℕ} (h : x ≠ T.root) :
    rank T x = T.blocks.findIdx fun b ↦ b.kids.contains x := by
  simp [rank, h]

omit hT in
theorem rank_root : rank T T.root = T.blocks.length := by
  simp [rank]

omit hT in
theorem rank_le (x : ℕ) : rank T x ≤ T.blocks.length := by
  unfold rank
  split_ifs
  · exact le_rfl
  · exact List.findIdx_le_length

omit hT in
theorem findIdx_le {x i : ℕ} (hi : i < T.blocks.length) (hx : x ∈ T.blocks[i].kids) :
    T.blocks.findIdx (fun b ↦ b.kids.contains x) ≤ i := by
  by_contra h
  have := List.not_of_lt_findIdx (not_le.1 h)
  simp [hx] at this

theorem rank_kid {c p : ℕ} (h : Kid T c p) : rank T c < rank T p := by
  have hcr := (hT.kid_lt h).2
  obtain ⟨b, hb, rfl, hc⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have h1 : rank T c ≤ i := by rw [rank_of_ne hcr]; exact findIdx_le hi hc
  by_cases hpr : T.blocks[i].par = T.root
  · rw [hpr, rank_root]
    omega
  · rw [rank_of_ne hpr]
    have hmem : T.blocks[i].par ∈ T.blocks.flatMap BBlock.kids :=
      hT.mem_kids_iff.2 ⟨hT.par_lt _ hb, hpr⟩
    have hex : ∃ b ∈ T.blocks, (b.kids.contains T.blocks[i].par) = true := by
      obtain ⟨b, hb', hk⟩ := List.mem_flatMap.1 hmem
      exact ⟨b, hb', by simpa using hk⟩
    have hlt := List.findIdx_lt_length_of_exists hex
    have hk := List.findIdx_getElem (w := hlt)
    have := hT.order _ i hlt hi (by simpa using hk)
    omega

theorem blocks_length_le : T.blocks.length ≤ n := by
  have h1 := length_le_length_flatMap hT.kids_ne
  rw [hT.perm.length_eq, List.length_erase_of_mem (List.mem_range.2 hT.root_lt),
    List.length_range] at h1
  omega

theorem desc_rank_le {u x : ℕ} (h : Desc T u x) : rank T x ≤ rank T u := by
  induction h with
  | refl => exact le_rfl
  | tail _ hk ih => exact (hT.rank_kid hk).le.trans ih

theorem desc_rank_lt {u x : ℕ} (h : Desc T u x) (hne : x ≠ u) : rank T x < rank T u := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail y x _ hk ih =>
    by_cases hy : y = u
    · subst hy
      exact hT.rank_kid hk
    · exact (hT.rank_kid hk).trans (ih hy)

theorem desc_antisymm {u x : ℕ} (h : Desc T u x) (h' : Desc T x u) : u = x := by
  by_contra hne
  have := hT.desc_rank_lt h (Ne.symm hne)
  have := hT.desc_rank_le h'
  omega

/-- The parent of a proper descendant of `c` is a descendant of `c`. -/
theorem desc_of_kid {c y p : ℕ} (h : Desc T c y) (hne : y ≠ c) (hk : Kid T y p) :
    Desc T c p := by
  cases h with
  | refl => exact absurd rfl hne
  | tail h' hk' =>
    rw [hT.kid_unique hk hk']
    exact h'

/-- The ancestors of a unit are totally ordered. -/
theorem desc_total {a b x : ℕ} (ha : Desc T a x) (hb : Desc T b x) :
    Desc T a b ∨ Desc T b a := by
  induction hb with
  | refl => exact Or.inl ha
  | @tail y x hby hk ih =>
    by_cases hxa : x = a
    · subst hxa
      exact Or.inr (hby.tail hk)
    · exact ih (hT.desc_of_kid ha hxa hk)

/-- Two kids of a unit have no common descendant. -/
theorem disjoint_kids {u c₁ c₂ x : ℕ} (h₁ : Kid T c₁ u) (h₂ : Kid T c₂ u) (hne : c₁ ≠ c₂)
    (hx₁ : Desc T c₁ x) (hx₂ : Desc T c₂ x) : False := by
  have key : ∀ {c c'}, Kid T c u → Kid T c' u → c ≠ c' → Desc T c c' → False := by
    intro c c' hc hc' hne' hd
    have hdu := hT.desc_of_kid hd (Ne.symm hne') hc'
    have hud : Desc T u c := Relation.ReflTransGen.single hc
    have := hT.desc_antisymm hud hdu
    subst this
    exact lt_irrefl _ (hT.rank_kid hc)
  rcases hT.desc_total hx₁ hx₂ with h | h
  · exact key h₁ h₂ hne h
  · exact key h₂ h₁ (Ne.symm hne) h

theorem desc_lt {u x : ℕ} (h : Desc T u x) (hu : u < n) : x < n := by
  cases h with
  | refl => exact hu
  | tail _ hk => exact (hT.kid_lt hk).1

omit hT in
theorem desc_of_mem_descF {f u x : ℕ} (h : x ∈ T.descF f u) : Desc T u x := by
  induction f generalizing u with
  | zero =>
    simp only [BTree.descF, List.mem_singleton] at h
    subst h
    exact .refl
  | succ f ih =>
    simp only [BTree.descF, List.mem_cons, List.mem_flatMap, List.mem_filter, beq_iff_eq] at h
    rcases h with rfl | ⟨b, ⟨hb, hpar⟩, c, hc, hx⟩
    · exact .refl
    · exact Relation.ReflTransGen.head ⟨b, hb, hpar, hc⟩ (ih hx)

theorem mem_descF_of_desc {u x : ℕ} (h : Desc T u x) :
    ∀ f, rank T u ≤ f → x ∈ T.descF f u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro f _
    cases f <;> simp [BTree.descF]
  | @head a c hk _ ih =>
    intro f hf
    have hlt := hT.rank_kid hk
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    obtain ⟨b, hb, hpar, hc⟩ := hk
    simp only [BTree.descF, List.mem_cons, List.mem_flatMap, List.mem_filter, beq_iff_eq]
    exact Or.inr ⟨b, ⟨hb, hpar⟩, c, hc, ih f (by omega)⟩

theorem mem_descF_iff {u x : ℕ} : x ∈ T.descF n u ↔ Desc T u x :=
  ⟨desc_of_mem_descF, fun h ↦
    hT.mem_descF_of_desc h n ((rank_le u).trans hT.blocks_length_le)⟩

theorem nodup_descF (f u : ℕ) : (T.descF f u).Nodup := by
  induction f generalizing u with
  | zero => simp [BTree.descF]
  | succ f ih =>
    rw [BTree.descF, List.nodup_cons]
    have hflat : ((T.blocks.filter (·.par == u)).flatMap fun b ↦ b.kids.flatMap (T.descF f)) =
        ((T.blocks.filter (·.par == u)).flatMap BBlock.kids).flatMap (T.descF f) :=
      List.flatMap_assoc.symm
    rw [hflat]
    have hkid : ∀ c ∈ (T.blocks.filter (·.par == u)).flatMap BBlock.kids, Kid T c u := by
      intro c hc
      obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc
      rw [List.mem_filter, beq_iff_eq] at hb
      exact ⟨b, hb.1, hb.2, hc⟩
    constructor
    · intro hu
      obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hu
      have h1 := hT.desc_rank_le (desc_of_mem_descF hx)
      have h2 := hT.rank_kid (hkid c hc)
      omega
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ ↦ ih c, ?_⟩
      have hnd : ((T.blocks.filter (·.par == u)).flatMap BBlock.kids).Nodup :=
        List.Nodup.sublist (List.filter_sublist.flatMap _) hT.nodup_kids
      refine hnd.pairwise_of_forall_ne fun c₁ h₁ c₂ h₂ hne ↦ ?_
      intro x hx₁ hx₂
      exact hT.disjoint_kids (hkid c₁ h₁) (hkid c₂ h₂) hne (desc_of_mem_descF hx₁)
        (desc_of_mem_descF hx₂)

end Shape

/-! ### Rooted blocks as a tree of blocks -/

/-- The tree of blocks given by rooted blocks `bs` at `r` (entries `(a, vs, es)` of
`BlocksOK`): the parent is the attachment `a`, the kids are the other vertices, and the block
edges are the indices `es` read through `g`. -/
def toTree (r : ℕ) (bs : List (ℕ × List ℕ × List ℕ)) (g : ℕ → ℕ) : BTree :=
  ⟨r, bs.map fun b ↦ ⟨b.1, b.2.1.erase b.1, b.2.2.map g⟩⟩

theorem three_le_length {l : List ℕ} {a b c : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ l.length := by
  have hs : [a, b, c].Subperm l :=
    List.Nodup.subperm (by simp [hab, hac, hbc]) (by simp [ha, hb, hc])
  simpa using hs.length_le

theorem mem_sub_edges {Q : MGraph} {vs es : List ℕ} (hes : ∀ j ∈ es, j < Q.edges.length)
    {p : ℕ × ℕ} (hp : p ∈ (Q.sub vs es).edges) : p ∈ Q.edges := by
  simp only [MGraph.sub, List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [List.getD_eq_getElem _ _ (hes j hj)]
  exact List.getElem_mem _

theorem mem_induce_edges {H : MGraph} {U : List ℕ} {p : ℕ × ℕ} (hp : p ∈ (H.induce U).edges) :
    p ∈ H.edges ∧ p.1 ∈ U ∧ p.2 ∈ U := by
  simp only [MGraph.induce, MGraph.insideIdx, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hp
  obtain ⟨i, ⟨hi, h1, h2⟩, rfl⟩ := hp
  refine ⟨?_, h1, h2⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

section Blocks

variable {Q : MGraph} {r n : ℕ} {bs : List (ℕ × List ℕ × List ℕ)} {g : ℕ → ℕ}

theorem kid_toTree {c p : ℕ} :
    Kid (toTree r bs g) c p ↔ ∃ b ∈ bs, b.1 = p ∧ c ∈ b.2.1.erase b.1 := by
  simp [Kid, toTree]

theorem shape_toTree (hv : Q.verts = List.range n) (hr : r ∈ Q.verts) (hbs : BlocksOK Q r bs) :
    Shape (toTree r bs g) n where
  root_lt := by
    rw [hv] at hr
    exact List.mem_range.1 hr
  par_lt := by
    intro b hb
    simp only [toTree, List.mem_map] at hb
    obtain ⟨b, hb', rfl⟩ := hb
    obtain ⟨ha, -, hsub, -⟩ := hbs.1 b hb'
    have := hsub ha
    rw [hv] at this
    exact List.mem_range.1 this
  kids_ne := by
    intro b hb
    simp only [toTree, List.mem_map] at hb
    obtain ⟨b, hb', rfl⟩ := hb
    obtain ⟨ha, -, -, hlen, -⟩ := hbs.1 b hb'
    intro h
    have h1 := List.length_erase_of_mem ha
    rw [show (b.2.1.erase b.1) = [] from h] at h1
    simp at h1
    omega
  perm := by
    have := hbs.2.2.1
    rw [hv] at this
    simpa [toTree, List.flatMap_map] using this
  order := by
    intro i j hi hj h
    have hi' : i < bs.length := by simpa [toTree] using hi
    have hj' : j < bs.length := by simpa [toTree] using hj
    simp only [toTree, List.getElem_map] at h
    obtain ⟨-, hnd, -⟩ := hbs.1 _ (List.getElem_mem hi')
    obtain ⟨hne, hmem⟩ := hnd.mem_erase_iff.1 h
    have := hbs.2.2.2.2 i j hi' hj' hmem hne
    simpa [toTree] using this

/-- Two vertices of a block are linked inside the block avoiding any third vertex. -/
theorem linked_in_block (hbs : BlocksOK Q r bs) {b : ℕ × List ℕ × List ℕ} (hb : b ∈ bs)
    {x p z : ℕ} (hx : x ∈ b.2.1) (hp : p ∈ b.2.1) (hxz : x ≠ z) (hpz : p ≠ z) :
    Q.Linked (Off Q z) x p := by
  obtain ⟨-, hnd, -, -, hedges, hcon, hsep⟩ := hbs.1 b hb
  have hes : ∀ j ∈ b.2.2, j < Q.edges.length := fun j hj ↦ (hedges j hj).1
  have hsubE : ∀ q ∈ (Q.sub b.2.1 b.2.2).edges, q ∈ Q.edges ∧ q.1 ∈ b.2.1 ∧ q.2 ∈ b.2.1 := by
    intro q hq
    refine ⟨mem_sub_edges hes hq, ?_⟩
    simp only [MGraph.sub, List.mem_map] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact ⟨(hedges j hj).2.1, (hedges j hj).2.2⟩
  by_cases hz : z ∈ b.2.1 ∧ 3 ≤ b.2.1.length
  · have hI := hsep hz.2 z hz.1
    have hmemI : ∀ v ∈ b.2.1, v ≠ z →
        v ∈ ((Q.sub b.2.1 b.2.2).induce ((Q.sub b.2.1 b.2.2).verts.erase z)).verts := by
      intro v hv hvz
      simp only [MGraph.induce, MGraph.sub, List.mem_filter]
      exact ⟨hv, decide_eq_true ((List.mem_erase_of_ne hvz).2 hv)⟩
    have hl := hI x (hmemI x hx hxz) p (hmemI p hp hpz)
    refine linked_off_of_subset (fun q hq ↦ ?_) hl
    obtain ⟨hq1, hq2, hq3⟩ := mem_induce_edges hq
    exact ⟨(hsubE q hq1).1, (hnd.mem_erase_iff.1 hq2).1, (hnd.mem_erase_iff.1 hq3).1⟩
  · have hl := hcon x hx p hp
    by_cases hxp : x = p
    · subst hxp
      exact Linked.refl _ _
    have hzv : z ∉ b.2.1 := fun hzv ↦ hz ⟨hzv, three_le_length hx hp hzv hxp hxz hpz⟩
    refine linked_off_of_subset (fun q hq ↦ ?_) hl
    obtain ⟨h1, h2, h3⟩ := hsubE q hq
    exact ⟨h1, fun h ↦ hzv (h ▸ h2), fun h ↦ hzv (h ▸ h3)⟩

/-- **Descendants as separation** (Lemma 5.10): below a nonroot unit `u` lie exactly the units
that every path to the root meets at `u`. -/
theorem desc_iff (hv : Q.verts = List.range n) (hr : r ∈ Q.verts) (hbs : BlocksOK Q r bs)
    {u x : ℕ} (hu : u ≠ r) (hx : x < n) :
    Desc (toTree r bs g) u x ↔ ¬ Q.Linked (Off Q u) x r := by
  have hT := shape_toTree (g := g) hv hr hbs
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun hl ↦ hu (linked_off_self hl).symm
    | @head a c hk _ ih =>
      have hcr : c ≠ r := (hT.kid_lt hk).2
      obtain ⟨b, hb, rfl, hc⟩ := kid_toTree.1 hk
      obtain ⟨hcb, hcv⟩ := (hbs.1 b hb).2.1.mem_erase_iff.1 hc
      have hsep := not_linked_off_of_separates (hbs.2.2.2.1 b hb c hcv hcb) hcb
      intro hl
      rcases linked_split c hl with h1 | h1
      · exact ih hcr (h1.mono fun _ h ↦ h.2)
      · exact hsep (h1.symm.trans hl)
  · intro hnl
    suffices H : ∀ m x, (toTree r bs g).blocks.length - rank (toTree r bs g) x = m → x < n →
        ¬ Q.Linked (Off Q u) x r → Desc (toTree r bs g) u x from H _ x rfl hx hnl
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hm hx hnl
      by_cases hxu : x = u
      · subst hxu
        exact .refl
      have hxr : x ≠ r := fun h ↦ hnl (h ▸ Linked.refl _ _)
      have hmem := hT.mem_kids_iff.2 ⟨hx, hxr⟩
      obtain ⟨b', hb', hxk⟩ := List.mem_flatMap.1 hmem
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      have hk : Kid (toTree r bs g) x b.1 := ⟨_, hb', rfl, hxk⟩
      by_cases hpu : b.1 = u
      · rw [← hpu]
        exact .single hk
      have hxv : x ∈ b.2.1 := List.mem_of_mem_erase hxk
      have hl := linked_in_block hbs hb hxv (hbs.1 b hb).1 hxu hpu
      have hpnl : ¬ Q.Linked (Off Q u) b.1 r := fun h ↦ hnl (hl.trans h)
      have hrk := hT.rank_kid hk
      have hrl := Shape.rank_le (T := toTree r bs g) b.1
      exact (ih _ (by omega) b.1 rfl (hT.kid_par_lt hk) hpnl).tail hk

end Blocks

/-! ### Connectivity helpers -/

theorem isConnected_congr {H H' : MGraph} (hv : ∀ x, x ∈ H'.verts → x ∈ H.verts)
    (he : H.edges = H'.edges) (h : H.IsConnected) : H'.IsConnected := by
  obtain ⟨V, E⟩ := H
  obtain ⟨V', E'⟩ := H'
  simp only at he
  subst he
  exact fun u hu v hv' ↦ h u (hv u hu) v (hv v hv')

/-- Nonseparability does not depend on the order of the vertex list. -/
theorem nonsep_perm {V V' : List ℕ} {E : List (ℕ × ℕ)} (h : (⟨V, E⟩ : MGraph).Nonsep)
    (hp : V.Perm V') : (⟨V', E⟩ : MGraph).Nonsep := by
  obtain ⟨hc, hs⟩ := h
  refine ⟨isConnected_congr (H := ⟨V, E⟩) (fun x hx ↦ hp.mem_iff.2 hx) rfl hc, fun h3 z hz ↦ ?_⟩
  have h3' : 3 ≤ (⟨V, E⟩ : MGraph).card := by simpa [MGraph.card, hp.length_eq] using h3
  have hI := hs h3' z (hp.mem_iff.2 hz)
  have hpe := hp.erase z
  refine isConnected_congr (H := (⟨V, E⟩ : MGraph).induce ((⟨V, E⟩ : MGraph).verts.erase z))
    ?_ ?_ hI
  · intro x hx
    simp only [MGraph.induce, List.mem_filter, decide_eq_true_eq] at hx ⊢
    exact ⟨hp.mem_iff.2 hx.1, hpe.mem_iff.2 hx.2⟩
  · simp only [MGraph.induce, MGraph.insideIdx]
    congr 1
    apply List.filter_congr
    intro i _
    simp only [hpe.mem_iff]

theorem mem_bdry {W : List ℕ} {q : ℕ × ℕ} (hq : q ∈ G.edges) (h1 : q.1 ∈ W) (h2 : q.2 ∉ W) :
    q.1 ∈ G.bdry W := by
  simp only [MGraph.bdry, List.mem_filter, List.any_eq_true]
  exact ⟨h1, q, hq, by simp [h2]⟩

theorem mem_bdry' {W : List ℕ} {q : ℕ × ℕ} (hq : q ∈ G.edges) (h1 : q.2 ∈ W) (h2 : q.1 ∉ W) :
    q.2 ∈ G.bdry W := by
  simp only [MGraph.bdry, List.mem_filter, List.any_eq_true]
  exact ⟨h1, q, hq, by simp [h2]⟩

/-- A linkage from inside `W` to outside, along edges of `G`, passes a boundary vertex. -/
theorem exists_bdry {K : MGraph} {S : K.Edge → Prop} (hK : ∀ q ∈ K.edges, q ∈ G.edges)
    {W : List ℕ} {w y : ℕ} (h : K.Linked S w y) (hw : w ∈ W) (hy : y ∉ W) :
    ∃ q ∈ K.edges, q.1 ∈ G.bdry W ∨ q.2 ∈ G.bdry W := by
  obtain ⟨e, -, he⟩ := exists_cross (A := (· ∈ W)) h hw hy
  refine ⟨K.ends e, K.ends_mem e, ?_⟩
  by_cases h1 : (K.ends e).1 ∈ W
  · exact Or.inl (mem_bdry (hK _ (K.ends_mem e)) h1 (he.1 h1))
  · have h2 : (K.ends e).2 ∈ W := by tauto
    exact Or.inr (mem_bdry' (hK _ (K.ends_mem e)) h2 h1)

/-- **Two ports** (Lemma 5.10, (B6)): in a connected graph with no cut vertex, a proper vertex set
with at least two vertices has at least two boundary vertices (a sole one would be a cut
vertex). -/
theorem two_le_bdry (hG : G.WF) (hconn : G.IsConnected)
    (htwo : ∀ v ∈ G.verts, (G.induce (G.verts.erase v)).IsConnected) {W : List ℕ}
    (hW : W ⊆ G.verts) (hnd : W.Nodup) (h2 : 2 ≤ W.length) {y : ℕ} (hy : y ∈ G.verts)
    (hyW : y ∉ W) : 2 ≤ (G.bdry W).length := by
  obtain ⟨w, hw⟩ := List.length_pos_iff_exists_mem.1 (by omega : 0 < W.length)
  obtain ⟨q, hq, hq'⟩ :=
    exists_bdry (K := G) (fun q hq ↦ hq) (hconn w (hW hw) y hy) hw hyW
  obtain ⟨p, hp, hpv⟩ : ∃ p ∈ G.bdry W, p ∈ G.verts := by
    rcases hq' with h | h
    · exact ⟨_, h, (hG.2 q hq).1⟩
    · exact ⟨_, h, (hG.2 q hq).2.1⟩
  have hpW : p ∈ W := (List.mem_filter.1 hp).1
  have hlen := List.length_erase_of_mem hpW
  obtain ⟨w', hw'⟩ := List.length_pos_iff_exists_mem.1 (by omega : 0 < (W.erase p).length)
  obtain ⟨hw'p, hw'W⟩ := hnd.mem_erase_iff.1 hw'
  have hyp : y ≠ p := fun h ↦ hyW (h ▸ hpW)
  have hmem : ∀ v ∈ G.verts, v ≠ p → v ∈ (G.induce (G.verts.erase p)).verts := by
    intro v hv hvp
    simp only [MGraph.induce, List.mem_filter]
    exact ⟨hv, decide_eq_true ((List.mem_erase_of_ne hvp).2 hv)⟩
  have hl := htwo p hpv w' (hmem w' (hW hw'W) hw'p) y (hmem y hy hyp)
  obtain ⟨q', hq', hq''⟩ := exists_bdry (fun q hq ↦ (mem_induce_edges hq).1) hl hw'W hyW
  obtain ⟨-, hq1, hq2⟩ := mem_induce_edges hq'
  obtain ⟨p', hp', hp'p⟩ : ∃ p' ∈ G.bdry W, p' ≠ p := by
    rcases hq'' with h | h
    · exact ⟨_, h, (hG.1.mem_erase_iff.1 hq1).1⟩
    · exact ⟨_, h, (hG.1.mem_erase_iff.1 hq2).1⟩
  have hs : [p, p'].Subperm (G.bdry W) :=
    List.Nodup.subperm (by simp [Ne.symm hp'p]) (by simp [hp, hp'])
  simpa using hs.length_le

/-! ### Edges leaving a piece -/

section Cross

variable {Q : MGraph} {r n : ℕ} {bs : List (ℕ × List ℕ × List ℕ)} {g : ℕ → ℕ}

/-- An edge of `Q` from a descendant `x` of the nonroot unit `u` to a non-descendant `x'`
starts at `u` and lies in the parent block of `u` ((B5) of Lemma 5.10: the incidences toward the
parent block are exactly the edges leaving the piece). -/
theorem cross_block (hv : Q.verts = List.range n) (hr : r ∈ Q.verts) (hbs : BlocksOK Q r bs)
    {u x x' j : ℕ} (hu : u < n) (hur : u ≠ r) (hj : j < Q.edges.length)
    (hends : Q.edges.getD j (0, 0) = (x, x') ∨ Q.edges.getD j (0, 0) = (x', x))
    (hx : Desc (toTree r bs g) u x) (hx' : ¬ Desc (toTree r bs g) u x') (hx'n : x' < n) :
    x = u ∧ ∃ b ∈ bs, u ∈ b.2.1.erase b.1 ∧ j ∈ b.2.2 := by
  have hT := shape_toTree (g := g) hv hr hbs
  have hxn := hT.desc_lt hx hu
  have hxr := (desc_iff (g := g) hv hr hbs hur hxn).1 hx
  have hx'r : Q.Linked (Off Q u) x' r := by
    by_contra h
    exact hx' ((desc_iff hv hr hbs hur hx'n).2 h)
  have hx'u : x' ≠ u := by
    rintro rfl
    exact hur (linked_off_self hx'r).symm
  have hp : Q.edges.getD j (0, 0) ∈ Q.edges := by
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  have hxu : x = u := by
    by_contra hxu
    have hl : Q.Linked (Off Q u) x x' := by
      rcases hends with h | h
      · rw [h] at hp
        exact linked_off_of_mem hp hxu hx'u
      · rw [h] at hp
        exact (linked_off_of_mem hp hx'u hxu).symm
    exact hxr (hl.trans hx'r)
  subst hxu
  have hjm : j ∈ bs.flatMap fun b ↦ b.2.2 := hbs.2.1.mem_iff.2 (List.mem_range.2 hj)
  obtain ⟨b, hb, hjb⟩ := List.mem_flatMap.1 hjm
  obtain ⟨-, hnd, -, -, hedges, -⟩ := hbs.1 b hb
  obtain ⟨-, he1, he2⟩ := hedges j hjb
  have hmem : x ∈ b.2.1 ∧ x' ∈ b.2.1 := by
    rcases hends with h | h
    · rw [h] at he1 he2
      exact ⟨he1, he2⟩
    · rw [h] at he1 he2
      exact ⟨he2, he1⟩
  refine ⟨rfl, b, hb, hnd.mem_erase_iff.2 ⟨fun hxb ↦ ?_, hmem.1⟩, hjb⟩
  have hsep := hbs.2.2.2.1 b hb x' hmem.2 (hxb ▸ hx'u)
  exact not_linked_off_of_separates hsep (hxb ▸ hx'u) (hxb ▸ hx'r)

end Cross

/-! ### The weighted centroid -/

section Centroid

variable {Q : MGraph} {n : ℕ}

open Classical in
/-- The units among `0, …, n − 1` cut off from `r` by `u`: every path to `r` meets `u`. -/
noncomputable def cut (Q : MGraph) (n r u : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun x ↦ ¬ Q.Linked (Off Q u) x r

theorem mem_cut {r u x : ℕ} : x ∈ cut Q n r u ↔ x < n ∧ ¬ Q.Linked (Off Q u) x r := by
  simp [cut]

/-- Re-rooting at `u`: a cut of `u'` that meets the cut of `u` (from `r`) lies inside it,
without `u`. -/
theorem cut_subset (hconn : ∀ x < n, ∀ y < n, Q.Linked (fun _ ↦ True) x y) {r u u' : ℕ}
    (hu : u < n) (hu' : u' ≠ u) (hne : (cut Q n u u' ∩ cut Q n r u).Nonempty) :
    cut Q n u u' ⊆ (cut Q n r u).erase u := by
  obtain ⟨x, hx⟩ := hne
  rw [Finset.mem_inter, mem_cut, mem_cut] at hx
  have key : ∀ y, y < n → ¬ Q.Linked (Off Q u') y u → Q.Linked (Off Q u) y u' := by
    intro y hy hnl
    rcases linked_first_hit hu' (hconn y hy u hu) with h | h
    · exact absurd h hnl
    · exact h
  have hxu' := key x hx.1.1 hx.1.2
  intro y hy
  rw [mem_cut] at hy
  have hyu' := key y hy.1 hy.2
  rw [Finset.mem_erase, mem_cut]
  refine ⟨?_, hy.1, fun hyr ↦ hx.2.2 (hxu'.trans (hyu'.symm.trans hyr))⟩
  rintro rfl
  exact hy.2 (Linked.refl _ _)

/-- **The weighted centroid** (Lemma 5.10): with positive weights on the units of a connected
graph, some unit `r` leaves every other unit `u` a cut of at most half the total weight. -/
theorem exists_centroid (hconn : ∀ x < n, ∀ y < n, Q.Linked (fun _ ↦ True) x y) (hn : 0 < n)
    (w : ℕ → ℕ) (hw : ∀ x < n, 0 < w x) :
    ∃ r < n, ∀ u < n, u ≠ r → 2 * ∑ x ∈ cut Q n r u, w x ≤ ∑ x ∈ Finset.range n, w x := by
  set W := ∑ x ∈ Finset.range n, w x
  have hcut : ∀ r u, cut Q n r u ⊆ Finset.range n :=
    fun r u x hx ↦ Finset.mem_range.2 (mem_cut.1 hx).1
  have key : ∀ m r u, r < n → u < n → u ≠ r → ∑ x ∈ cut Q n r u, w x = m → W < 2 * m →
      ∃ r < n, ∀ u < n, u ≠ r → 2 * ∑ x ∈ cut Q n r u, w x ≤ W := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro r u hr hu hur hm hW
      by_cases hgood : ∀ u' < n, u' ≠ u → 2 * ∑ x ∈ cut Q n u u', w x ≤ W
      · exact ⟨u, hu, hgood⟩
      push Not at hgood
      obtain ⟨u', hu'n, hu'u, hheavy⟩ := hgood
      have hne : (cut Q n u u' ∩ cut Q n r u).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        have hdisj : Disjoint (cut Q n u u') (cut Q n r u) :=
          Finset.disjoint_iff_inter_eq_empty.2 hemp
        have h1 := Finset.sum_union (f := w) hdisj
        have h2 := Finset.sum_le_sum_of_subset (f := w)
          (Finset.union_subset (hcut u u') (hcut r u))
        omega
      have hsub := cut_subset hconn hu hu'u hne
      have huin : u ∈ cut Q n r u := mem_cut.2 ⟨hu, fun h ↦ hur (linked_off_self h).symm⟩
      have h1 := Finset.sum_le_sum_of_subset (f := w) hsub
      have h2 := Finset.add_sum_erase (cut Q n r u) w huin
      have h3 := hw u hu
      exact ih _ (by omega) u u' hu hu'n hu'u rfl (by omega)
  by_cases h0 : ∀ u < n, u ≠ 0 → 2 * ∑ x ∈ cut Q n 0 u, w x ≤ W
  · exact ⟨0, hn, h0⟩
  push Not at h0
  obtain ⟨u, hu, hu0, hheavy⟩ := h0
  exact key _ 0 u hn hu hu0 rfl hheavy

end Centroid

/-! ### Units of a cover -/

section Cover

variable {G : MGraph} {C : Cover}

theorem V_of_lt {x : ℕ} (hx : x < C.units.length) : C.V x = C.units[x].V := by
  rw [Cover.V, List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map]

theorem V_of_le {x : ℕ} (hx : C.units.length ≤ x) : C.V x = [] := by
  rw [Cover.V, List.getD_eq_default _ _ (by simpa using hx)]

theorem flatMap_range_V :
    (List.range C.units.length).flatMap C.V = C.units.flatMap UnitW.V := by
  have : (List.range C.units.length).map C.V = C.units.map UnitW.V := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact V_of_lt (by simpa using h2)
  rw [List.flatMap_def, List.flatMap_def, this]

theorem lt_of_mem_V {v x : ℕ} (h : v ∈ C.V x) : x < C.units.length := by
  by_contra hx
  rw [V_of_le (not_lt.1 hx)] at h
  simp at h

variable (hG : G.WF) (hC : CoverOK G C)
include hC

theorem perm_V : ((List.range C.units.length).flatMap C.V).Perm G.verts := by
  rw [flatMap_range_V]
  exact hC.2.2.1

theorem mem_verts_of_mem_V {v x : ℕ} (h : v ∈ C.V x) : v ∈ G.verts :=
  (perm_V hC).mem_iff.1 (List.mem_flatMap.2 ⟨x, List.mem_range.2 (lt_of_mem_V h), h⟩)

theorem exists_V {v : ℕ} (hv : v ∈ G.verts) : ∃ x, v ∈ C.V x := by
  obtain ⟨x, -, h⟩ := List.mem_flatMap.1 ((perm_V hC).mem_iff.2 hv)
  exact ⟨x, h⟩

theorem mem_V_unitOf {v : ℕ} (hv : v ∈ G.verts) : v ∈ C.V (C.unitOf v) := by
  obtain ⟨x, hx⟩ := exists_V hC hv
  have hxn := lt_of_mem_V hx
  have hex : ∃ U ∈ C.units, (U.V.contains v) = true :=
    ⟨C.units[x], List.getElem_mem _, by rw [← V_of_lt hxn]; simpa using hx⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hget := List.findIdx_getElem (w := hlt)
  change v ∈ C.V (C.units.findIdx fun U ↦ U.V.contains v)
  rw [V_of_lt hlt]
  simpa using hget

theorem unitOf_lt {v : ℕ} (hv : v ∈ G.verts) : C.unitOf v < C.units.length :=
  lt_of_mem_V (mem_V_unitOf hC hv)

theorem V_ne_nil {x : ℕ} (hx : x < C.units.length) : C.V x ≠ [] := by
  rw [V_of_lt hx, UnitW.V, Ne, List.dedup_eq_nil]
  have := (hC.1 _ (List.getElem_mem hx)).2
  intro h
  rw [UnitW.k, h] at this
  simp at this

theorem sum_V : ((List.range C.units.length).map fun x ↦ (C.V x).length).sum = G.card := by
  rw [← List.length_flatMap, (perm_V hC).length_eq]
  rfl

include hG

theorem nodup_V : ((List.range C.units.length).flatMap C.V).Nodup :=
  (perm_V hC).nodup_iff.2 hG.1

theorem V_nodup (x : ℕ) : (C.V x).Nodup := by
  by_cases hx : x < C.units.length
  · exact (List.nodup_flatMap.1 (nodup_V hG hC)).1 x (List.mem_range.2 hx)
  · rw [V_of_le (not_lt.1 hx)]
    exact List.nodup_nil

theorem V_disjoint {x y : ℕ} (hxy : x ≠ y) : (C.V x).Disjoint (C.V y) := by
  intro v hx hy
  have hpw := (List.nodup_flatMap.1 (nodup_V hG hC)).2
  have : Std.Symm (Function.onFun List.Disjoint C.V) := ⟨fun _ _ h ↦ h.symm⟩
  exact hpw.forall (List.mem_range.2 (lt_of_mem_V hx)) (List.mem_range.2 (lt_of_mem_V hy))
    hxy hx hy

theorem unitOf_eq {v x : ℕ} (h : v ∈ C.V x) : C.unitOf v = x := by
  by_contra hne
  exact V_disjoint hG hC hne (mem_V_unitOf hC (mem_verts_of_mem_V hC h)) h

end Cover

/-! ### The quotient of a cover -/

/-- The units of the ends of host edge `i`. -/
def qEnds (G : MGraph) (C : Cover) (i : ℕ) : ℕ × ℕ :=
  (C.unitOf (G.edges.getD i (0, 0)).1, C.unitOf (G.edges.getD i (0, 0)).2)

/-- The host edges between different units, in increasing order. -/
def qIdx (G : MGraph) (C : Cover) : List ℕ :=
  (List.range G.edges.length).filter fun i ↦
    C.unitOf (G.edges.getD i (0, 0)).1 != C.unitOf (G.edges.getD i (0, 0)).2

/-- The **quotient** `Q` of `G` by the units of `C` (§5.3): a vertex per unit, an edge per
host edge between different units (edge `j` of `Q` is host edge `(qIdx G C)[j]`). -/
def quot (G : MGraph) (C : Cover) : MGraph :=
  ⟨List.range C.units.length, (qIdx G C).map (qEnds G C)⟩

section Quot

variable {G : MGraph} {C : Cover}

theorem ends_eq_getD (e : G.Edge) : G.ends e = G.edges.getD e.val (0, 0) := by
  simp [MGraph.ends]

theorem mem_qIdx {i : ℕ} : i ∈ qIdx G C ↔ i < G.edges.length ∧
    C.unitOf (G.edges.getD i (0, 0)).1 ≠ C.unitOf (G.edges.getD i (0, 0)).2 := by
  simp [qIdx]

theorem quot_edges_getD {j : ℕ} (hj : j < (qIdx G C).length) :
    (quot G C).edges.getD j (0, 0) = qEnds G C ((qIdx G C).getD j 0) := by
  rw [List.getD_eq_getElem _ _ (by simpa [quot] using hj), List.getD_eq_getElem _ _ hj]
  simp [quot]

theorem qEnds_mem {i : ℕ} (hi : i < G.edges.length)
    (hne : C.unitOf (G.edges.getD i (0, 0)).1 ≠ C.unitOf (G.edges.getD i (0, 0)).2) :
    qEnds G C i ∈ (quot G C).edges :=
  List.mem_map.2 ⟨i, mem_qIdx.2 ⟨hi, hne⟩, rfl⟩

theorem quot_linked (S : G.Edge → Prop) {a b : ℕ} (h : G.Linked S a b) :
    (quot G C).Linked (fun _ ↦ True) (C.unitOf a) (C.unitOf b) := by
  refine linked_map C.unitOf (fun e _ ↦ ?_) h
  rw [ends_eq_getD]
  by_cases hne : C.unitOf (G.edges.getD e.val (0, 0)).1 = C.unitOf (G.edges.getD e.val (0, 0)).2
  · rw [hne]
    exact Linked.refl _ _
  · exact linked_of_mem (qEnds_mem e.isLt hne) fun _ _ ↦ trivial

variable (hG : G.WF) (hC : CoverOK G C)
include hG hC

theorem quot_wf : (quot G C).WF := by
  refine ⟨List.nodup_range, fun p hp ↦ ?_⟩
  simp only [quot, List.mem_map] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨hi1, hi2⟩ := mem_qIdx.1 hi
  have hmem : G.edges.getD i (0, 0) ∈ G.edges := by
    rw [List.getD_eq_getElem _ _ hi1]
    exact List.getElem_mem _
  obtain ⟨h1, h2, -⟩ := hG.2 _ hmem
  exact ⟨List.mem_range.2 (unitOf_lt hC h1), List.mem_range.2 (unitOf_lt hC h2), hi2⟩

theorem quot_linked_all (hconn : G.IsConnected) {x y : ℕ} (hx : x < C.units.length)
    (hy : y < C.units.length) : (quot G C).Linked (fun _ ↦ True) x y := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (V_ne_nil hC hx)
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (V_ne_nil hC hy)
  have := quot_linked (C := C) _ (hconn v (mem_verts_of_mem_V hC hv) w (mem_verts_of_mem_V hC hw))
  rwa [unitOf_eq hG hC hv, unitOf_eq hG hC hw] at this

theorem quot_conn (hconn : G.IsConnected) : (quot G C).IsConnected := fun _ hx _ hy ↦
  quot_linked_all hG hC hconn (List.mem_range.1 hx) (List.mem_range.1 hy)

end Quot

/-! ### The algorithm -/

/-- One round of the closure: add the kids of the blocks whose parent unit is in `S`. -/
def grow (T : BTree) (n : ℕ) (S : List ℕ) : List ℕ :=
  (List.range n).filter fun x ↦
    S.contains x || T.blocks.any fun b ↦ S.contains b.par && b.kids.contains x

/-- The descendants of `u` among the units `0, …, n − 1`: `n` rounds of `grow` from `u`. Unlike
the fueled recursion `BTree.descF`, its states stay sublists of `0, …, n − 1` on every input. -/
def descSet (T : BTree) (n u : ℕ) : List ℕ :=
  (grow T n)^[n] ((List.range n).filter (· == u))

/-- The number of vertices of the piece of `u`, computed through `descSet`. -/
def pieceSize (G : MGraph) (C : Cover) (T : BTree) (u : ℕ) : ℕ :=
  (G.verts.filter fun v ↦ (descSet T C.units.length u).contains (C.unitOf v)).length

/-- The centroid test: every nonroot unit has a piece with at most half of the vertices. -/
def centroidOK (G : MGraph) (C : Cover) (T : BTree) : Bool :=
  (List.range C.units.length).all fun u ↦
    u == T.root || decide (2 * pieceSize G C T u ≤ G.card)

/-- The tree of blocks rooted at the unit `r`: the rooted blocks of the quotient computed by `B`,
with each block's edges read back as host edge indices. -/
def treeAt (B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)) (G : MGraph) (C : Cover) (r : ℕ) :
    BTree :=
  toTree r (B (quot G C, r)) fun j ↦ (qIdx G C).getD j 0

/-- The root: the first unit whose tree passes the centroid test (`0` if there is none). -/
def rootOf (B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)) (G : MGraph) (C : Cover) : ℕ :=
  ((List.range C.units.length).find? fun r ↦ centroidOK G C (treeAt B G C r)).getD 0

/-! ### Correctness of `descSet` -/

section DescSet

variable {T : BTree} {n u : ℕ}

theorem mem_grow {S : List ℕ} {x : ℕ} :
    x ∈ grow T n S ↔ x < n ∧ (x ∈ S ∨ ∃ b ∈ T.blocks, b.par ∈ S ∧ x ∈ b.kids) := by
  simp [grow]

theorem lt_of_mem_iter {k x : ℕ} (h : x ∈ (grow T n)^[k] ((List.range n).filter (· == u))) :
    x < n := by
  cases k with
  | zero => simpa using (List.mem_filter.1 h).1
  | succ k =>
    rw [Function.iterate_succ_apply'] at h
    exact (mem_grow.1 h).1

theorem mem_iter_succ {k x : ℕ} (h : x ∈ (grow T n)^[k] ((List.range n).filter (· == u))) :
    x ∈ (grow T n)^[k + 1] ((List.range n).filter (· == u)) := by
  rw [Function.iterate_succ_apply']
  exact mem_grow.2 ⟨lt_of_mem_iter h, Or.inl h⟩

theorem mem_iter_mono {k k' x : ℕ} (hk : k ≤ k')
    (h : x ∈ (grow T n)^[k] ((List.range n).filter (· == u))) :
    x ∈ (grow T n)^[k'] ((List.range n).filter (· == u)) := by
  induction k', hk using Nat.le_induction with
  | base => exact h
  | succ k' _ ih => exact mem_iter_succ ih

theorem desc_of_mem_iter {k x : ℕ} (h : x ∈ (grow T n)^[k] ((List.range n).filter (· == u))) :
    Desc T u x := by
  induction k generalizing x with
  | zero =>
    have := (List.mem_filter.1 h).2
    rw [beq_iff_eq] at this
    subst this
    exact .refl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    rcases (mem_grow.1 h).2 with h | ⟨b, hb, hpar, hx⟩
    · exact ih h
    · exact (ih hpar).tail ⟨b, hb, rfl, hx⟩

theorem mem_iter_of_desc (hT : Shape T n) (hu : u < n) {x : ℕ} (h : Desc T u x) :
    ∀ k, rank T u - rank T x ≤ k → x ∈ (grow T n)^[k] ((List.range n).filter (· == u)) := by
  induction h with
  | refl =>
    intro k _
    exact mem_iter_mono (Nat.zero_le k) (List.mem_filter.2 ⟨List.mem_range.2 hu, by simp⟩)
  | @tail y x hy hk ih =>
    intro k hk'
    have h1 := hT.rank_kid hk
    have h2 := hT.desc_rank_le hy
    have hxn := (hT.kid_lt hk).1
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨b, hb, hpar, hxk⟩ := hk
    rw [Function.iterate_succ_apply']
    exact mem_grow.2 ⟨hxn, Or.inr ⟨b, hb, by rw [hpar]; exact ih k (by omega), hxk⟩⟩

theorem mem_descSet_iff (hT : Shape T n) (hu : u < n) {x : ℕ} :
    x ∈ descSet T n u ↔ Desc T u x :=
  ⟨desc_of_mem_iter, fun h ↦ mem_iter_of_desc hT hu h n
    (by have := Shape.rank_le (T := T) u; have := hT.blocks_length_le; omega)⟩

end DescSet

/-! ### Pieces -/

section Pieces

variable {G : MGraph} {C : Cover} {T : BTree}
variable (hT : Shape T C.units.length) (hG : G.WF) (hC : CoverOK G C)

include hT hG hC in
theorem mem_piece_iff {u v : ℕ} (hv : v ∈ G.verts) :
    v ∈ T.piece C u ↔ Desc T u (C.unitOf v) := by
  rw [BTree.piece, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hvx⟩
    rw [unitOf_eq hG hC hvx]
    exact hT.mem_descF_iff.1 hx
  · intro h
    exact ⟨_, hT.mem_descF_iff.2 h, mem_V_unitOf hC hv⟩

include hC in
theorem piece_sub {u v : ℕ} (h : v ∈ T.piece C u) : v ∈ G.verts := by
  obtain ⟨x, -, hvx⟩ := List.mem_flatMap.1 h
  exact mem_verts_of_mem_V hC hvx

include hT hG hC in
theorem piece_nodup (u : ℕ) : (T.piece C u).Nodup := by
  rw [BTree.piece, List.nodup_flatMap]
  exact ⟨fun x _ ↦ V_nodup hG hC x, (hT.nodup_descF _ u).pairwise_of_forall_ne
    fun _ _ _ _ hxy ↦ V_disjoint hG hC hxy⟩

include hT hG hC in
theorem pieceSize_eq {u : ℕ} (hu : u < C.units.length) :
    pieceSize G C T u = (T.piece C u).length := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (hG.1.filter _) (piece_nodup hT hG hC u)).2
  intro v
  rw [List.mem_filter, List.contains_iff_mem, mem_descSet_iff hT hu]
  constructor
  · rintro ⟨hv, hd⟩
    exact (mem_piece_iff hT hG hC hv).2 hd
  · intro hv
    have hv' := piece_sub hC hv
    exact ⟨hv', (mem_piece_iff hT hG hC hv').1 hv⟩

end Pieces

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun j ↦ l.getD j 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]

/-! ### The clauses of `BTree.OK` -/

section OK

variable {G : MGraph} {C : Cover} {r : ℕ} {bs : List (ℕ × List ℕ × List ℕ)}

/-- The edge map of the tree of blocks of the quotient. -/
abbrev gq (G : MGraph) (C : Cover) (j : ℕ) : ℕ := (qIdx G C).getD j 0

theorem piece_length_eq_cut (hr : r < C.units.length)
    (hbs : BlocksOK (quot G C) r bs) {u : ℕ} (hu : u < C.units.length) (hur : u ≠ r) :
    ((toTree r bs (gq G C)).piece C u).length =
      ∑ x ∈ cut (quot G C) C.units.length r u, (C.V x).length := by
  have hrQ : r ∈ (quot G C).verts := List.mem_range.2 hr
  have hT := shape_toTree (g := gq G C) (n := C.units.length) rfl hrQ hbs
  rw [BTree.piece, List.length_flatMap, ← List.sum_toFinset _ (hT.nodup_descF _ u)]
  refine Finset.sum_congr (Finset.ext fun x ↦ ?_) fun _ _ ↦ rfl
  rw [List.mem_toFinset, hT.mem_descF_iff, mem_cut]
  constructor
  · intro h
    have hx := hT.desc_lt h hu
    exact ⟨hx, (desc_iff rfl hrQ hbs hur hx).1 h⟩
  · rintro ⟨hx, h⟩
    exact (desc_iff rfl hrQ hbs hur hx).2 h

/-- **The tree of blocks is valid** when its root passes the centroid test (Lemma 5.10): every
clause of `BTree.OK` but the centroid bound holds for any root, and the test gives that one. -/
theorem ok_of_check (hG : G.WF) (hconn : G.IsConnected)
    (htwo : ∀ v ∈ G.verts, (G.induce (G.verts.erase v)).IsConnected) (hC : CoverOK G C)
    (hr : r < C.units.length) (hbs : BlocksOK (quot G C) r bs)
    (hcheck : centroidOK G C (toTree r bs (gq G C)) = true) :
    (toTree r bs (gq G C)).OK G C := by
  have hrQ : r ∈ (quot G C).verts := List.mem_range.2 hr
  have hT := shape_toTree (g := gq G C) (n := C.units.length) rfl hrQ hbs
  refine ⟨hT.root_lt, ?_, hT.perm, hT.order, ?_, ?_⟩
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨ha, hnd, -, -, hedges, hns⟩ := hbs.1 b hb
    refine ⟨hT.par_lt _ hb', hT.kids_ne _ hb', ?_, fun c hc ↦ (hT.kid_lt ⟨_, hb', rfl, hc⟩).1,
      ?_, ?_⟩
    · exact List.nodup_cons.2 ⟨fun h ↦ (hnd.mem_erase_iff.1 h).1 rfl, hnd.erase _⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
      obtain ⟨hjlen, h1, h2⟩ := hedges j hj
      have hjq : j < (qIdx G C).length := by simpa [quot] using hjlen
      rw [quot_edges_getD hjq] at h1 h2
      exact ⟨(List.perm_cons_erase ha).subset h1, (List.perm_cons_erase ha).subset h2⟩
    · have heq : BBlock.quot ⟨b.1, b.2.1.erase b.1, b.2.2.map (gq G C)⟩ G C =
          ⟨b.1 :: b.2.1.erase b.1, ((quot G C).sub b.2.1 b.2.2).edges⟩ := by
        simp only [BBlock.quot, MGraph.sub, List.map_map, MGraph.mk.injEq, true_and]
        apply List.map_congr_left
        intro j hj
        have hjq : j < (qIdx G C).length := by simpa [quot] using (hedges j hj).1
        simp only [Function.comp_apply]
        rw [quot_edges_getD hjq]
        rfl
      rw [heq]
      exact nonsep_perm hns (List.perm_cons_erase ha)
  · have h1 : ((bs.map fun b ↦ (⟨b.1, b.2.1.erase b.1, b.2.2.map (gq G C)⟩ : BBlock)).flatMap
        BBlock.edges) = (bs.flatMap fun b ↦ b.2.2).map (gq G C) := by
      rw [List.flatMap_map, List.map_flatMap]
    have h3 := hbs.2.1.map (gq G C)
    have hlen : (quot G C).edges.length = (qIdx G C).length := by simp [quot]
    rw [hlen, map_getD_range] at h3
    change ((bs.map fun b ↦ (⟨b.1, b.2.1.erase b.1, b.2.2.map (gq G C)⟩ : BBlock)).flatMap
        BBlock.edges).Perm (qIdx G C)
    rw [h1]
    exact h3
  · intro u hu hur
    have hur' : u ≠ r := hur
    refine ⟨?_, ?_, ?_⟩
    · have := List.all_eq_true.1 hcheck u (List.mem_range.2 hu)
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      rw [← pieceSize_eq hT hG hC hu]
      exact this.resolve_left hur
    · intro e he
      have ha1 := hG.fst_mem e
      have ha2 := hG.snd_mem e
      rw [mem_piece_iff hT hG hC ha1, mem_piece_iff hT hG hC ha2] at he
      have hne : C.unitOf (G.edges.getD e.val (0, 0)).1 ≠
          C.unitOf (G.edges.getD e.val (0, 0)).2 := by
        intro h
        rw [← ends_eq_getD] at h
        rw [h] at he
        tauto
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (mem_qIdx.2 ⟨e.isLt, hne⟩)
      have hjQ : j < (quot G C).edges.length := by simpa [quot] using hj
      have hgj : gq G C j = e.val := by
        change (qIdx G C).getD j 0 = e.val
        rw [List.getD_eq_getElem _ _ hj, hjv]
      have hends : (quot G C).edges.getD j (0, 0) =
          (C.unitOf (G.ends e).1, C.unitOf (G.ends e).2) := by
        rw [quot_edges_getD hj, ← gq, hgj, ends_eq_getD]
        rfl
      have hblock : ∀ b ∈ bs, u ∈ b.2.1.erase b.1 → j ∈ b.2.2 →
          ∃ b' ∈ (toTree r bs (gq G C)).blocks, u ∈ b'.kids ∧ e.val ∈ b'.edges :=
        fun b hb hub hjb ↦ ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, hub,
          List.mem_map.2 ⟨j, hjb, hgj⟩⟩
      by_cases h1 : Desc (toTree r bs (gq G C)) u (C.unitOf (G.ends e).1)
      · have h2 := he.1 h1
        obtain ⟨hx, b, hb, hub, hjb⟩ := cross_block rfl hrQ hbs hu hur' hjQ (Or.inl hends) h1 h2
          (unitOf_lt hC ha2)
        refine ⟨hblock b hb hub hjb, Or.inl ?_⟩
        rw [← hx]
        exact mem_V_unitOf hC ha1
      · have h2 : Desc (toTree r bs (gq G C)) u (C.unitOf (G.ends e).2) := by tauto
        obtain ⟨hx, b, hb, hub, hjb⟩ := cross_block rfl hrQ hbs hu hur' hjQ (Or.inr hends) h2 h1
          (unitOf_lt hC ha1)
        refine ⟨hblock b hb hub hjb, Or.inr ?_⟩
        rw [← hx]
        exact mem_V_unitOf hC ha2
    · intro h2
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (V_ne_nil hC hr)
      have hyv := mem_verts_of_mem_V hC hy
      refine two_le_bdry hG hconn htwo (fun v hv ↦ piece_sub hC hv) (piece_nodup hT hG hC u) h2
        hyv fun hyW ↦ ?_
      have := (mem_piece_iff hT hG hC hyv).1 hyW
      rw [unitOf_eq hG hC hy] at this
      exact (desc_iff rfl hrQ hbs hur' hr).1 this (Linked.refl _ _)

end OK

end BlockTree

open BlockTree in
/-- **The tree of blocks** of a cover (Lemma 5.10): the rooted blocks of the quotient of the cover,
computed by `B` at the first unit passing the centroid test. -/
def blockTree (B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)) (x : MGraph × Cover) : BTree :=
  treeAt B x.1 x.2 (rootOf B x.1 x.2)

namespace BlockTree

/-- **Correctness of the tree of blocks** (Lemma 5.10): for a rooted-blocks algorithm `B`, a
reduced graph `G` and a cover `C` of it, `blockTree B (G, C)` is a valid tree of blocks. Only the
2-connectivity of `G` (and that it is simple and connected) is used. -/
theorem blockTree_ok {B : MGraph × ℕ → List (ℕ × List ℕ × List ℕ)}
    (hB : ∀ (G : MGraph) (r : ℕ), G.WF → G.IsConnected → r ∈ G.verts → BlocksOK G r (B (G, r)))
    {K : ℕ} {G : MGraph} {C : Cover} (hRed : ReducedProps K G) (hC : CoverOK G C) :
    (blockTree B (G, C)).OK G C := by
  obtain ⟨⟨hG, -⟩, hconn, hcard⟩ := hRed.simpleConn
  have hn : 0 < C.units.length := by
    obtain ⟨v, hv⟩ := List.length_pos_iff_exists_mem.1
      (by unfold MGraph.card at hcard; omega : 0 < G.verts.length)
    obtain ⟨x, hx⟩ := exists_V hC hv
    exact (Nat.zero_le x).trans_lt (lt_of_mem_V hx)
  have hbs : ∀ r < C.units.length, BlocksOK (quot G C) r (B (quot G C, r)) := fun r hr ↦
    hB _ r (quot_wf hG hC) (quot_conn hG hC hconn) (List.mem_range.2 hr)
  obtain ⟨r0, hr0, hcent⟩ := exists_centroid (Q := quot G C)
    (fun x hx y hy ↦ quot_linked_all hG hC hconn hx hy) hn (fun x ↦ (C.V x).length)
    (fun x hx ↦ List.length_pos_of_ne_nil (V_ne_nil hC hx))
  have htot : ∑ x ∈ Finset.range C.units.length, (C.V x).length = G.card := by
    rw [← sum_V hC, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hcheck0 : centroidOK G C (treeAt B G C r0) = true := by
    rw [centroidOK, List.all_eq_true]
    intro u hu
    rw [List.mem_range] at hu
    by_cases hur : u = r0
    · simp [treeAt, toTree, hur]
    · have hT := shape_toTree (g := gq G C) (n := C.units.length) rfl
        (List.mem_range.2 hr0) (hbs r0 hr0)
      have h1 := hcent u hu hur
      have h2 := pieceSize_eq hT hG hC hu
      have h3 := piece_length_eq_cut hr0 (hbs r0 hr0) hu hur
      change (u == r0 || decide (2 * pieceSize G C (toTree r0 (B (quot G C, r0)) (gq G C)) u ≤
        G.card)) = true
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      right
      omega
  have hfind : ((List.range C.units.length).find? fun r ↦
      centroidOK G C (treeAt B G C r)).isSome :=
    List.find?_isSome.2 ⟨r0, List.mem_range.2 hr0, hcheck0⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hfind
  have hrmem := List.mem_of_find?_eq_some hr
  have hrchk := List.find?_some hr
  change (treeAt B G C (rootOf B G C)).OK G C
  rw [rootOf, hr, Option.getD_some]
  exact ok_of_check hG hconn hRed.twoConn hC (List.mem_range.1 hrmem)
    (hbs r (List.mem_range.1 hrmem)) hrchk

end BlockTree

end GraphicTSP
