module

public import GraphicTSP.Block.Spec

/-!
# The tree of blocks as a tree of units, shares, marks and requirements (§§7.1, 7.6)

Bookkeeping for the rounding bound (Theorem 7.1), on the types of `GraphicTSP/Block/Spec.lean` and
`GraphicTSP/Covers/Spec.lean`.

* **The tree.** `TreeOK T n` is the combinatorial part of `BTree.OK` (for `n` units). The units
  form a rooted tree: the parent of a nonroot unit `w` is the parent unit of the unique block having
  `w` as a kid (`blkOf`, `parOf`). `desc T u` is the list of descendants of `u` (itself first): it
  agrees with the fueled `BTree.descF` (`descF_eq_desc`), unfolds through the child blocks
  (`desc_eq`), has no repetition (`nodup_desc`), and for the root lists every unit once
  (`perm_desc_root`). Subtree sums `subSum φ u` are sums over `desc T u`.
* **Shares and marks** (Definition 7.12). In the walk case a unit's share is `d/270`; in the cycle
  case it is `1/54` for a nonexceptional unit of length five (a pentagon) and `0` otherwise. A unit
  is *marked* if nonexceptional with a repeated visit (walk case) or a pentagon (cycle case).
* **Small subtrees** (Definition 7.14). A nonroot unit with at most five actual vertices is `small`;
  a unit is `inner` if it is a strict descendant of a small unit; `sroot` (small root) = small and
  not inner; `top` = neither small nor inner (the root is `top`). `cls_kid`: the kids of a `top`
  unit are `top` or `sroot` (Lemma 7.15 (b)).
* **Requirements** (Definition 7.16): `ReqTop` (rest of the tree; Lemma 7.19, Lemmas 8.5 and 8.9 for
  `n_v ≥ 6`, tree credit at exceptional units), `ReqSmall` (small subtrees without exceptional
  units, budget `4 L_W / 3`; Lemma 8.17), `ReqSmallExc` (small subtrees with an exceptional unit;
  the tree bound `2 |W|`).
-/

@[expose] public section

namespace GraphicTSP

namespace Mass

/-! ### Units of a cover -/

/-- The empty unit (default value). -/
def UnitW.empty : UnitW := ⟨[], [], false⟩

/-- Unit number `u` of the cover (the empty unit out of range). -/
def unitAt (C : Cover) (u : ℕ) : UnitW := C.units.getD u UnitW.empty

/-! ### The tree of units -/

/-- The combinatorial part of `BTree.OK` for a tree on `n` units: what the bookkeeping uses. -/
structure TreeOK (T : BTree) (n : ℕ) : Prop where
  root_lt : T.root < n
  par_lt : ∀ b ∈ T.blocks, b.par < n
  kids_ne : ∀ b ∈ T.blocks, b.kids ≠ []
  kids_lt : ∀ b ∈ T.blocks, ∀ u ∈ b.kids, u < n
  perm : (T.blocks.flatMap BBlock.kids).Perm ((List.range n).erase T.root)
  order : ∀ (i j : ℕ) (hi : i < T.blocks.length) (hj : j < T.blocks.length),
    T.blocks[j].par ∈ T.blocks[i].kids → j < i

theorem treeOK_of_OK {T : BTree} {G : MGraph} {C : Cover} (h : T.OK G C) :
    TreeOK T C.units.length where
  root_lt := h.1
  par_lt b hb := (h.2.1 b hb).1
  kids_ne b hb := (h.2.1 b hb).2.1
  kids_lt b hb := (h.2.1 b hb).2.2.2.1
  perm := h.2.2.1
  order := h.2.2.2.1

/-- The index of the block having `w` as a kid (the number of blocks if there is none). -/
def blkOf (T : BTree) (w : ℕ) : ℕ := T.blocks.findIdx fun b ↦ b.kids.contains w

/-- The parent unit of `w`: the parent of the block having `w` as a kid. -/
def parOf (T : BTree) (w : ℕ) : ℕ := (T.blocks.getD (blkOf T w) ⟨0, [], []⟩).par

/-- The child blocks of `u`. -/
def childBlocks (T : BTree) (u : ℕ) : List BBlock := T.blocks.filter (·.par == u)

/-- The descendants of `u`, itself first. -/
def desc (T : BTree) (u : ℕ) : List ℕ := T.descF (blkOf T u + 1) u

variable {T : BTree} {n : ℕ}

theorem blkOf_le (T : BTree) (w : ℕ) : blkOf T w ≤ T.blocks.length := List.findIdx_le_length

theorem mem_kids_blkOf {w : ℕ} (h : blkOf T w < T.blocks.length) :
    w ∈ (T.blocks[blkOf T w]'h).kids := by
  have := List.findIdx_getElem (p := fun b : BBlock ↦ b.kids.contains w) (xs := T.blocks) (w := h)
  simpa [blkOf] using this

theorem blkOf_lt_of_mem {w i : ℕ} (hi : i < T.blocks.length) (hw : w ∈ T.blocks[i].kids) :
    blkOf T w < T.blocks.length :=
  List.findIdx_lt_length_of_exists ⟨T.blocks[i], List.getElem_mem hi, by simpa using hw⟩

theorem blkOf_eq_length {w : ℕ} (h : ∀ b ∈ T.blocks, w ∉ b.kids) :
    blkOf T w = T.blocks.length :=
  List.findIdx_eq_length_of_false fun b hb ↦ by simpa using h b hb

namespace TreeOK

theorem nodup_kids (hT : TreeOK T n) : (T.blocks.flatMap BBlock.kids).Nodup :=
  hT.perm.nodup_iff.2 ((List.nodup_range).erase _)

/-- Distinct positions of the block list have disjoint kid lists. -/
theorem kids_disjoint (hT : TreeOK T n) {i j : ℕ} (hi : i < T.blocks.length)
    (hj : j < T.blocks.length) (hij : i ≠ j) {w : ℕ} (h₁ : w ∈ T.blocks[i].kids)
    (h₂ : w ∈ T.blocks[j].kids) : False := by
  have h := (List.nodup_flatMap.1 hT.nodup_kids).2
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hi hj hlt h₁ h₂
  · exact h j i hj hi hlt h₂ h₁

theorem blkOf_eq (hT : TreeOK T n) {w i : ℕ} (hi : i < T.blocks.length)
    (hw : w ∈ T.blocks[i].kids) : blkOf T w = i := by
  have hl := blkOf_lt_of_mem hi hw
  by_contra hne
  exact hT.kids_disjoint hl hi hne (mem_kids_blkOf hl) hw

theorem not_mem_kids_root (hT : TreeOK T n) {b : BBlock} (hb : b ∈ T.blocks) :
    T.root ∉ b.kids := by
  intro h
  have : T.root ∈ (List.range n).erase T.root :=
    hT.perm.subset (List.mem_flatMap.2 ⟨b, hb, h⟩)
  exact ((List.nodup_range).not_mem_erase) this

theorem blkOf_root (hT : TreeOK T n) : blkOf T T.root = T.blocks.length :=
  blkOf_eq_length fun _ hb ↦ hT.not_mem_kids_root hb

/-- A child block of `u` comes before the block of `u`. -/
theorem lt_blkOf (hT : TreeOK T n) {i : ℕ} (hi : i < T.blocks.length) {u : ℕ}
    (hp : T.blocks[i].par = u) : i < blkOf T u := by
  by_cases hu : blkOf T u < T.blocks.length
  · exact hT.order _ i hu hi (hp ▸ mem_kids_blkOf hu)
  · exact lt_of_lt_of_le hi (not_lt.1 hu)

theorem blkOf_lt_of_child (hT : TreeOK T n) {b : BBlock} (hb : b ∈ T.blocks) {w : ℕ}
    (hw : w ∈ b.kids) : blkOf T w < blkOf T b.par := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  rw [hT.blkOf_eq hi hw]
  exact hT.lt_blkOf hi rfl

theorem parOf_eq (hT : TreeOK T n) {b : BBlock} (hb : b ∈ T.blocks) {w : ℕ} (hw : w ∈ b.kids) :
    parOf T w = b.par := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  unfold parOf
  rw [hT.blkOf_eq hi hw, List.getD_eq_getElem _ _ hi]

theorem length_blocks_lt (hT : TreeOK T n) : T.blocks.length < n := by
  have h1 : (T.blocks.flatMap BBlock.kids).length = n - 1 := by
    rw [hT.perm.length_eq, List.length_erase_of_mem (List.mem_range.2 hT.root_lt),
      List.length_range]
  have h2 : T.blocks.length ≤ (T.blocks.flatMap BBlock.kids).length := by
    rw [List.length_flatMap]
    have : ∀ b ∈ T.blocks, 1 ≤ b.kids.length := fun b hb ↦
      List.length_pos_iff.2 (hT.kids_ne b hb)
    calc T.blocks.length = (T.blocks.map fun _ ↦ 1).sum := by simp
      _ ≤ (T.blocks.map fun b ↦ b.kids.length).sum := List.sum_le_sum this
  have := hT.root_lt
  omega

/-- Fuel stability of `descF`. -/
theorem descF_stable (hT : TreeOK T n) :
    ∀ m u, blkOf T u < m → ∀ f, m ≤ f → T.descF f u = T.descF m u := by
  intro m
  induction m with
  | zero => intro u h; omega
  | succ m ih =>
    intro u hu f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [BTree.descF]
    congr 1
    refine List.flatMap_congr fun b hb ↦ List.flatMap_congr fun w hw ↦ ?_
    have hb' := List.mem_filter.1 hb
    have hlt := hT.blkOf_lt_of_child hb'.1 hw
    rw [show b.par = u by simpa using hb'.2] at hlt
    exact ih w (by omega) f (by omega)

theorem descF_eq_desc (hT : TreeOK T n) {f u : ℕ} (hf : T.blocks.length < f) :
    T.descF f u = desc T u :=
  hT.descF_stable _ u (Nat.lt_succ_self _) f (by have := blkOf_le T u; omega)

/-- The descendants unfold through the child blocks. -/
theorem desc_eq (hT : TreeOK T n) (u : ℕ) :
    desc T u = u :: (childBlocks T u).flatMap fun b ↦ b.kids.flatMap (desc T) := by
  change T.descF (blkOf T u + 1) u = _
  rw [BTree.descF.eq_2]
  congr 1
  refine List.flatMap_congr fun b hb ↦ List.flatMap_congr fun w hw ↦ ?_
  have hb' := List.mem_filter.1 hb
  have hlt := hT.blkOf_lt_of_child hb'.1 hw
  rw [show b.par = u by simpa using hb'.2] at hlt
  exact hT.descF_stable (blkOf T w + 1) w (Nat.lt_succ_self _) (blkOf T u) (by omega)

theorem mem_desc_self (u : ℕ) : u ∈ desc T u := by
  unfold desc; simp [BTree.descF]

theorem mem_desc_iff (hT : TreeOK T n) {x u : ℕ} :
    x ∈ desc T u ↔ x = u ∨ ∃ b ∈ T.blocks, b.par = u ∧ ∃ w ∈ b.kids, x ∈ desc T w := by
  rw [hT.desc_eq u]
  simp [childBlocks, List.mem_flatMap, and_assoc]

theorem desc_subset_of_kid (hT : TreeOK T n) {b : BBlock} (hb : b ∈ T.blocks) {w : ℕ}
    (hw : w ∈ b.kids) : ∀ x ∈ desc T w, x ∈ desc T b.par :=
  fun _ hx ↦ (hT.mem_desc_iff).2 (Or.inr ⟨b, hb, rfl, w, hw, hx⟩)

/-- Descendants have a smaller block index, strictly unless equal. -/
theorem blkOf_lt_of_mem_desc (hT : TreeOK T n) :
    ∀ u x, x ∈ desc T u → x ≠ u → blkOf T x < blkOf T u := by
  intro u
  induction h : blkOf T u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro x hx hne
    rcases (hT.mem_desc_iff).1 hx with rfl | ⟨b, hb, hpar, w, hw, hxw⟩
    · exact absurd rfl hne
    · have hlt := hT.blkOf_lt_of_child hb hw
      rw [hpar, h] at hlt
      by_cases hxw' : x = w
      · subst hxw'; exact hlt
      · exact lt_trans (ih _ hlt w rfl x hxw hxw') hlt

theorem desc_trans (hT : TreeOK T n) :
    ∀ z y x, x ∈ desc T y → y ∈ desc T z → x ∈ desc T z := by
  intro z
  induction h : blkOf T z using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    intro y x hx hy
    rcases (hT.mem_desc_iff).1 hy with rfl | ⟨b, hb, hpar, w, hw, hyw⟩
    · exact hx
    · have hlt := hT.blkOf_lt_of_child hb hw
      rw [hpar, h] at hlt
      exact (hT.mem_desc_iff).2 (Or.inr ⟨b, hb, hpar, w, hw, ih _ hlt w rfl y x hx hyw⟩)

/-- A strict descendant of `u` is a nonroot kid whose parent is a descendant of `u`. -/
theorem parOf_mem_desc (hT : TreeOK T n) :
    ∀ u x, x ∈ desc T u → x ≠ u → parOf T x ∈ desc T u ∧ blkOf T x < T.blocks.length := by
  intro u
  induction h : blkOf T u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    intro x hx hne
    rcases (hT.mem_desc_iff).1 hx with rfl | ⟨b, hb, hpar, w, hw, hxw⟩
    · exact absurd rfl hne
    · have hlt := hT.blkOf_lt_of_child hb hw
      rw [hpar, h] at hlt
      by_cases hxw' : x = w
      · subst hxw'
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        refine ⟨?_, by rw [hT.blkOf_eq hi hw]; exact hi⟩
        rw [hT.parOf_eq (List.getElem_mem hi) hw, hpar]
        exact mem_desc_self u
      · obtain ⟨h1, h2⟩ := ih _ hlt w rfl x hxw hxw'
        exact ⟨(hT.mem_desc_iff).2 (Or.inr ⟨b, hb, hpar, w, hw, h1⟩), h2⟩

theorem blkOf_lt_parOf (hT : TreeOK T n) {x : ℕ} (hx : blkOf T x < T.blocks.length) :
    blkOf T x < blkOf T (parOf T x) := by
  apply hT.lt_blkOf hx
  unfold parOf
  rw [List.getD_eq_getElem _ _ hx]

/-- Two descendant lists meeting in a vertex are nested. -/
theorem desc_comparable (hT : TreeOK T n) :
    ∀ x a b, x ∈ desc T a → x ∈ desc T b → a ∈ desc T b ∨ b ∈ desc T a := by
  intro x
  induction h : T.blocks.length - blkOf T x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    intro a b ha hb
    by_cases hxa : x = a
    · subst hxa; exact Or.inl hb
    by_cases hxb : x = b
    · subst hxb; exact Or.inr ha
    obtain ⟨hpa, hl⟩ := hT.parOf_mem_desc a x ha hxa
    obtain ⟨hpb, -⟩ := hT.parOf_mem_desc b x hb hxb
    have h1 := hT.blkOf_lt_parOf hl
    have h2 := blkOf_le T (parOf T x)
    exact ih _ (by omega) (parOf T x) rfl a b hpa hpb

theorem not_mem_desc_of_child (hT : TreeOK T n) {b : BBlock} (hb : b ∈ T.blocks) {w : ℕ}
    (hw : w ∈ b.kids) : b.par ∉ desc T w := by
  intro h
  have hne : b.par ≠ w := fun he ↦ by
    have := hT.blkOf_lt_of_child hb hw; rw [he] at this; omega
  have := hT.blkOf_lt_of_mem_desc w b.par h hne
  have := hT.blkOf_lt_of_child hb hw
  omega

/-- Descendant lists of two distinct kids of child blocks of the same unit are disjoint. -/
theorem desc_disjoint (hT : TreeOK T n) {b₁ b₂ : BBlock} (hb₁ : b₁ ∈ T.blocks)
    (hb₂ : b₂ ∈ T.blocks) (hpar : b₁.par = b₂.par) {w₁ w₂ : ℕ} (hw₁ : w₁ ∈ b₁.kids)
    (hw₂ : w₂ ∈ b₂.kids) (hne : w₁ ≠ w₂) : (desc T w₁).Disjoint (desc T w₂) := by
  intro x hx₁ hx₂
  rcases hT.desc_comparable x w₁ w₂ hx₁ hx₂ with h | h
  · have hp := (hT.parOf_mem_desc w₂ w₁ h hne).1
    rw [hT.parOf_eq hb₁ hw₁, hpar] at hp
    exact hT.not_mem_desc_of_child hb₂ hw₂ hp
  · have hp := (hT.parOf_mem_desc w₁ w₂ h hne.symm).1
    rw [hT.parOf_eq hb₂ hw₂, ← hpar] at hp
    exact hT.not_mem_desc_of_child hb₁ hw₁ hp

theorem nodup_desc (hT : TreeOK T n) : ∀ u, (desc T u).Nodup := by
  intro u
  induction h : blkOf T u using Nat.strong_induction_on generalizing u with
  | _ k ih =>
    rw [hT.desc_eq u, List.nodup_cons]
    constructor
    · intro hu
      simp only [childBlocks, List.mem_flatMap, List.mem_filter] at hu
      obtain ⟨b, ⟨hb, hpar⟩, w, hw, hx⟩ := hu
      have hpar : b.par = u := by simpa using hpar
      exact hT.not_mem_desc_of_child hb hw (hpar ▸ hx)
    · rw [List.nodup_flatMap]
      have hsub : ∀ b ∈ childBlocks T u, b ∈ T.blocks ∧ b.par = u := fun b hb ↦ by
        have := List.mem_filter.1 hb; exact ⟨this.1, by simpa using this.2⟩
      constructor
      · intro b hb
        obtain ⟨hb, hpar⟩ := hsub b hb
        rw [List.nodup_flatMap]
        constructor
        · intro w hw
          have hlt := hT.blkOf_lt_of_child hb hw
          rw [hpar, h] at hlt
          exact ih _ hlt w rfl
        · have hnd : b.kids.Nodup :=
            (List.nodup_flatMap.1 hT.nodup_kids).1 b hb
          refine hnd.imp_of_mem fun {w₁ w₂} hw₁ hw₂ hne ↦ ?_
          exact hT.desc_disjoint hb hb rfl hw₁ hw₂ hne
      · have hpw : (childBlocks T u).Pairwise fun b₁ b₂ ↦ b₁.kids.Disjoint b₂.kids := by
          have := (List.nodup_flatMap.1 hT.nodup_kids).2
          exact List.Pairwise.filter _ this
        refine hpw.imp_of_mem fun {b₁ b₂} hb₁ hb₂ hd ↦ ?_
        obtain ⟨hb₁, hp₁⟩ := hsub b₁ hb₁
        obtain ⟨hb₂, hp₂⟩ := hsub b₂ hb₂
        intro x hx₁ hx₂
        obtain ⟨w₁, hw₁, hx₁⟩ := List.mem_flatMap.1 hx₁
        obtain ⟨w₂, hw₂, hx₂⟩ := List.mem_flatMap.1 hx₂
        have hne : w₁ ≠ w₂ := fun he ↦ hd hw₁ (he ▸ hw₂)
        exact hT.desc_disjoint hb₁ hb₂ (hp₁.trans hp₂.symm) hw₁ hw₂ hne hx₁ hx₂

theorem lt_of_mem_desc (hT : TreeOK T n) {u : ℕ} (hu : u < n) :
    ∀ x ∈ desc T u, x < n := by
  intro x hx
  by_cases hxu : x = u
  · exact hxu ▸ hu
  obtain ⟨-, hl⟩ := hT.parOf_mem_desc u x hx hxu
  exact hT.kids_lt _ (List.getElem_mem hl) x (mem_kids_blkOf hl)

theorem mem_desc_root (hT : TreeOK T n) : ∀ x, x < n → x ∈ desc T T.root := by
  intro x
  induction h : T.blocks.length - blkOf T x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    intro hx
    by_cases hxr : x = T.root
    · exact hxr ▸ mem_desc_self _
    have hmem : x ∈ T.blocks.flatMap BBlock.kids :=
      hT.perm.symm.subset ((List.mem_erase_of_ne hxr).2 (List.mem_range.2 hx))
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hl : blkOf T x < T.blocks.length := blkOf_lt_of_mem hi hxb
    have h1 := hT.blkOf_lt_parOf hl
    have h2 := blkOf_le T (parOf T x)
    have hp := ih _ (by omega) (parOf T x) rfl (hT.par_lt _ (List.getElem_mem hi) |>
      fun h' ↦ by rw [hT.parOf_eq (List.getElem_mem hi) hxb]; exact h')
    rw [hT.parOf_eq (List.getElem_mem hi) hxb] at hp
    exact hT.desc_trans _ _ _ ((hT.mem_desc_iff).2
      (Or.inr ⟨_, List.getElem_mem hi, rfl, x, hxb, mem_desc_self x⟩)) hp

/-- The descendants of the root are all units, each once. -/
theorem perm_desc_root (hT : TreeOK T n) : (desc T T.root).Perm (List.range n) := by
  refine (List.perm_ext_iff_of_nodup (hT.nodup_desc _) List.nodup_range).2 fun x ↦ ?_
  constructor
  · intro hx; exact List.mem_range.2 (hT.lt_of_mem_desc hT.root_lt x hx)
  · intro hx; exact hT.mem_desc_root x (List.mem_range.1 hx)

/-- The root is not a strict descendant of anything. -/
theorem eq_root_of_root_mem_desc (hT : TreeOK T n) {w : ℕ} (h : T.root ∈ desc T w) :
    w = T.root := by
  by_contra hne
  have := hT.blkOf_lt_of_mem_desc w T.root h (Ne.symm hne)
  have := blkOf_le T w
  rw [hT.blkOf_root] at *
  omega

end TreeOK

/-! ### Subtree sums -/

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (φ : β → ℚ) :
    ((l.flatMap f).map φ).sum = (l.map fun a ↦ ((f a).map φ).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- The sum of `φ` over the descendants of `u`. -/
def subSum (T : BTree) (φ : ℕ → ℚ) (u : ℕ) : ℚ := ((desc T u).map φ).sum

theorem subSum_eq (hT : TreeOK T n) (φ : ℕ → ℚ) (u : ℕ) :
    subSum T φ u =
      φ u + ((childBlocks T u).map fun b ↦ (b.kids.map (subSum T φ)).sum).sum := by
  unfold subSum
  rw [hT.desc_eq u, List.map_cons, List.sum_cons, sum_map_flatMap]
  congr 2
  exact List.map_congr_left fun b _ ↦ sum_map_flatMap _ _ _

theorem subSum_root (hT : TreeOK T n) (φ : ℕ → ℚ) :
    subSum T φ T.root = ((List.range n).map φ).sum :=
  (hT.perm_desc_root.map φ).sum_eq

theorem subSum_add (φ ψ : ℕ → ℚ) (u : ℕ) :
    subSum T (fun x ↦ φ x + ψ x) u = subSum T φ u + subSum T ψ u := by
  unfold subSum; exact List.sum_map_add

theorem subSum_le {φ ψ : ℕ → ℚ} (u : ℕ) (h : ∀ x ∈ desc T u, φ x ≤ ψ x) :
    subSum T φ u ≤ subSum T ψ u :=
  List.sum_le_sum h

/-! ### Pieces -/

theorem cover_V_eq (C : Cover) (u : ℕ) : C.V u = (unitAt C u).V := by
  unfold Cover.V unitAt
  rw [show ([] : List ℕ) = UnitW.empty.V from rfl, List.getD_map]

theorem piece_eq (hT : TreeOK T n) (C : Cover) (hn : n = C.units.length) (u : ℕ) :
    T.piece C u = (desc T u).flatMap fun x ↦ (unitAt C x).V := by
  unfold BTree.piece
  rw [hT.descF_eq_desc (by have := hT.length_blocks_lt; omega)]
  exact List.flatMap_congr fun x _ ↦ cover_V_eq C x

/-! ### Shares and marks (Definition 7.12) -/

/-- The share of the saving carried by a unit: `d/270` in the walk case (`walk = true`); in the
cycle case `1/54` for a nonexceptional unit of length five and `0` otherwise. -/
def share (walk : Bool) (U : UnitW) : ℚ :=
  if walk then (U.d : ℚ) / 270 else if !U.exc && U.k == 5 then 1 / 54 else 0

/-- A unit is **marked** (Definition 7.12): nonexceptional with a repeated visit (walk case), or a
nonexceptional unit of length five (cycle case). -/
def marked (walk : Bool) (U : UnitW) : Bool :=
  !U.exc && if walk then decide (0 < U.d) else U.k == 5

/-- The unit facts the accounting uses (from `CoverOK`, `WalkCaseOK`, `CycleCaseOK`). -/
structure UnitFacts (walk : Bool) (U : UnitW) : Prop where
  four_le_k : 4 ≤ U.k
  small_exc : U.nv ≤ 3 → U.exc = true ∧ U.k = 4
  k_le : 4 ≤ U.nv → U.k ≤ 2 * U.nv
  nonexc_walk : U.exc = false → walk = true → 4 ≤ U.nv
  nonexc_cycle : U.exc = false → walk = false → U.pos.Nodup

namespace UnitFacts

variable {walk : Bool} {U : UnitW}

theorem nv_le_k (U : UnitW) : U.nv ≤ U.k := (List.dedup_sublist _).length_le

theorem one_le_nv (h : UnitFacts walk U) : 1 ≤ U.nv := by
  have := h.four_le_k
  unfold UnitW.nv UnitW.V
  unfold UnitW.k at this
  rcases hp : U.pos with _ | ⟨a, l⟩
  · rw [hp] at this; simp at this
  · exact List.length_pos_iff.2 fun h' ↦ by
      have : a ∈ (a :: l).dedup := List.mem_dedup.2 (List.mem_cons_self ..)
      rw [h'] at this; simp at this

theorem d_le_three_nv (h : UnitFacts walk U) : U.d ≤ 3 * U.nv := by
  unfold UnitW.d
  have := h.one_le_nv
  by_cases hn : U.nv ≤ 3
  · have := (h.small_exc hn).2; omega
  · have := h.k_le (by omega); omega

theorem d_le_nv_of_nonexc (h : UnitFacts walk U) (he : U.exc = false) : U.d ≤ U.nv := by
  unfold UnitW.d
  cases walk with
  | true => have := h.k_le (h.nonexc_walk he rfl); omega
  | false =>
    have hnd := h.nonexc_cycle he rfl
    have : U.nv = U.k := by
      unfold UnitW.nv UnitW.V UnitW.k; rw [hnd.dedup]
    omega

theorem share_nonneg (walk : Bool) (U : UnitW) : 0 ≤ share walk U := by
  unfold share; split_ifs <;> positivity

/-- A nonexceptional unit's share is at most `n_v/270`. -/
theorem share_le_nv (h : UnitFacts walk U) (he : U.exc = false) :
    share walk U ≤ (U.nv : ℚ) / 270 := by
  unfold share
  cases walk with
  | true =>
    have := h.d_le_nv_of_nonexc he
    have : (U.d : ℚ) ≤ U.nv := by exact_mod_cast this
    simp only [↓reduceIte]
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hk
    · have hnd := h.nonexc_cycle he rfl
      have : U.nv = U.k := by unfold UnitW.nv UnitW.V UnitW.k; rw [hnd.dedup]
      have hk5 : U.k = 5 := by simpa [he] using hk
      rw [this, hk5]; norm_num
    · positivity

/-- Every unit's share is at most `n_v/90`. -/
theorem share_le_nv' (h : UnitFacts walk U) : share walk U ≤ (U.nv : ℚ) / 90 := by
  have h0 : (0 : ℚ) ≤ U.nv := by positivity
  cases he : U.exc
  · have := h.share_le_nv he
    linarith
  · unfold share
    cases walk with
    | true =>
      simp only [↓reduceIte]
      have := h.d_le_three_nv
      have : (U.d : ℚ) ≤ 3 * U.nv := by exact_mod_cast this
      linarith
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]
      positivity

/-- A nonexceptional unit with a positive share is marked. -/
theorem marked_of_share_pos (he : U.exc = false) (hs : 0 < share walk U) :
    marked walk U = true := by
  unfold share at hs
  unfold marked
  cases walk with
  | true =>
    simp only [↓reduceIte] at hs
    have : 0 < U.d := by
      rcases Nat.eq_zero_or_pos U.d with h0 | h0
      · rw [h0] at hs; norm_num at hs
      · exact h0
    simp [he, this]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    split_ifs at hs with hk
    · simpa [he] using hk
    · exact absurd hs (lt_irrefl 0)

/-- The share of a nonexceptional unit with at least six actual vertices is at most `d/9`. -/
theorem share_le_top (hn : 5 < U.nv) : share walk U ≤ (U.d : ℚ) / 9 := by
  unfold share
  cases walk with
  | true =>
    simp only [↓reduceIte]
    have : (0 : ℚ) ≤ U.d := by positivity
    linarith
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have := nv_le_k U
    split_ifs with hk
    · simp at hk; omega
    · positivity

/-- The share of an exceptional unit is at most `d/270`. -/
theorem share_le_exc (walk : Bool) (U : UnitW) (he : U.exc = true) :
    share walk U ≤ (U.d : ℚ) / 270 := by
  unfold share
  cases walk
  · simp only [he, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.false_and]; positivity
  · simp

/-- The share of any unit is at most `2(d+1)/3` (what the root saves). -/
theorem share_le_root (walk : Bool) (U : UnitW) : share walk U ≤ 2 / 3 * ((U.d : ℚ) + 1) := by
  unfold share
  have : (0 : ℚ) ≤ U.d := by positivity
  split_ifs <;> linarith

end UnitFacts

/-! ### Subtree quantities -/

section Sub

variable (T : BTree) (C : Cover) (walk : Bool)

/-- `L(W_u)`: the total length of the units of the subtree of `u`. -/
def subL (u : ℕ) : ℚ := subSum T (fun x ↦ ((unitAt C x).k : ℚ)) u

/-- `|W_u|`: the number of actual vertices of the subtree of `u`. -/
def subNv (u : ℕ) : ℚ := subSum T (fun x ↦ ((unitAt C x).nv : ℚ)) u

/-- `exc(W_u)`: the number of exceptional units in the subtree of `u`. -/
def subExc (u : ℕ) : ℚ := subSum T (fun x ↦ if (unitAt C x).exc then 1 else 0) u

/-- `S(W_u)`: the total share of the subtree of `u`. -/
def subShare (u : ℕ) : ℚ := subSum T (fun x ↦ share walk (unitAt C x)) u

/-- Some unit of the subtree of `u` is marked. -/
def subMarked (u : ℕ) : Bool := (desc T u).any fun x ↦ marked walk (unitAt C x)

/-- Some unit of the subtree of `u` is exceptional. -/
def subHasExc (u : ℕ) : Bool := (desc T u).any fun x ↦ (unitAt C x).exc

/-- The bound of the accounting invariant (§7.8, Theorem 7.21):
`4 L(W_u)/3 + 21 exc(W_u) − S(W_u)`. -/
def bound (u : ℕ) : ℚ := 4 / 3 * subL T C u + 21 * subExc T C u - subShare T C walk u

end Sub

/-! ### Small subtrees and the rest of the tree -/

section Cls

variable (T : BTree) (C : Cover)

/-- A nonroot unit with at most five actual vertices. -/
def small (u : ℕ) : Bool := u != T.root && decide ((unitAt C u).nv ≤ 5)

/-- A strict descendant of a small unit. -/
def inner (u : ℕ) : Bool :=
  (List.range C.units.length).any fun w ↦ small T C w && w != u && (desc T w).contains u

/-- The root of a small subtree: small, and not below another small unit. -/
def sroot (u : ℕ) : Bool := small T C u && !inner T C u

/-- A unit of the rest of the tree (the root included): neither small nor below a small unit. -/
def top (u : ℕ) : Bool := !small T C u && !inner T C u

variable {T C}

theorem inner_iff {u : ℕ} : inner T C u = true ↔
    ∃ w < C.units.length, small T C w = true ∧ w ≠ u ∧ u ∈ desc T w := by
  simp [inner, and_assoc]

theorem top_root (hT : TreeOK T C.units.length) : top T C T.root = true := by
  have h1 : small T C T.root = false := by simp [small]
  have h2 : inner T C T.root = false := by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨w, -, -, hne, hw⟩ := inner_iff.1 h
    exact hne (hT.eq_root_of_root_mem_desc hw)
  simp [top, h1, h2]

/-- Kids of a `top` unit are not inner; kids of other units are inner. -/
theorem inner_kid (hT : TreeOK T C.units.length) {b : BBlock} (hb : b ∈ T.blocks) {w : ℕ}
    (hw : w ∈ b.kids) : inner T C w = !top T C b.par := by
  have hpar := hT.parOf_eq hb hw
  have hlt := hT.blkOf_lt_of_child hb hw
  cases ht : top T C b.par
  · -- `b.par` is small or inner
    simp only [Bool.not_false]
    have : small T C b.par = true ∨ inner T C b.par = true := by
      unfold top at ht; cases h1 : small T C b.par <;> cases h2 : inner T C b.par <;> simp_all
    rcases this with hs | hi
    · refine inner_iff.2 ⟨b.par, hT.par_lt b hb, hs, ?_, ?_⟩
      · intro he; rw [he] at hlt; omega
      · exact hT.desc_subset_of_kid hb hw w (TreeOK.mem_desc_self w)
    · obtain ⟨w', hw'n, hs', hne', hd'⟩ := inner_iff.1 hi
      have hwd : w ∈ desc T w' :=
        hT.desc_trans _ _ _ (hT.desc_subset_of_kid hb hw w (TreeOK.mem_desc_self w)) hd'
      refine inner_iff.2 ⟨w', hw'n, hs', ?_, hwd⟩
      intro he
      rw [he] at hd' hne'
      have := hT.blkOf_lt_of_mem_desc w b.par hd' (Ne.symm hne')
      omega
  · simp only [Bool.not_true]
    rw [Bool.eq_false_iff]; intro hi
    obtain ⟨w', hw'n, hs', hne', hd'⟩ := inner_iff.1 hi
    have hp := (hT.parOf_mem_desc w' w hd' (Ne.symm hne')).1
    rw [hpar] at hp
    unfold top at ht
    by_cases he : b.par = w'
    · subst he; simp [hs'] at ht
    · have : inner T C b.par = true := inner_iff.2 ⟨w', hw'n, hs', Ne.symm he, hp⟩
      simp [this] at ht

/-- The kids of a `top` unit are `top` or `sroot`. -/
theorem top_or_sroot_kid (hT : TreeOK T C.units.length) {b : BBlock} (hb : b ∈ T.blocks)
    {w : ℕ} (hw : w ∈ b.kids) (ht : top T C b.par = true) :
    top T C w = true ∨ sroot T C w = true := by
  have := inner_kid hT hb hw
  rw [ht] at this
  unfold top sroot
  cases small T C w <;> simp [this]

theorem nv_of_top {u : ℕ} (ht : top T C u = true) (hu : u ≠ T.root) : 5 < (unitAt C u).nv := by
  unfold top small at ht
  by_contra h
  have : (u != T.root && decide ((unitAt C u).nv ≤ 5)) = true := by
    simp only [bne_iff_ne, ne_eq, hu, not_false_eq_true, decide_eq_true_eq, Bool.and_eq_true,
      true_and]
    omega
  rw [this] at ht
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true] at ht

theorem ne_root_of_sroot {u : ℕ} (h : sroot T C u = true) : u ≠ T.root := by
  unfold sroot small at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.1.1

theorem nv_of_sroot {u : ℕ} (h : sroot T C u = true) : (unitAt C u).nv ≤ 5 := by
  unfold sroot small at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

end Cls

/-! ### Requirements (Definition 7.16) -/

/-- The requirement at a nonroot unit `U` of the rest of the tree, with child charges `F`:
an exceptional unit gives (A) at the tree-credit budget `4k/3 + F + 4/3 − 2d/3`; a
nonexceptional one has effective budget at most `4k/3 + F − d/9` (Lemma 7.19). -/
def ReqTop (U : UnitW) (F : ℚ) (r : Res) : Prop :=
  if U.exc then r.ty = .A ∧ r.beta ≤ 4 / 3 * U.k + F + 4 / 3 - 2 / 3 * U.d
  else r.eff ≤ 4 / 3 * U.k + F - U.d / 9

/-- The requirement in a small subtree without exceptional units at budget `B = 4 L_W / 3`: the
effective budget is at most `B − 1/9` if the piece has a mark (`mk`), at most `B` otherwise; in
the cycle case an unmarked piece is of type (A) (Lemma 8.17). -/
def ReqSmall (walk : Bool) (B : ℚ) (mk : Bool) (r : Res) : Prop :=
  r.eff ≤ B - (if mk then 1 / 9 else 0) ∧ (walk = false → mk = false → r.ty = .A)

/-- The requirement at the root of a small subtree with an exceptional unit, on `m` actual
vertices: the tree bound `2m` (Lemma 8.19 (ii)). -/
def ReqSmallExc (m : ℚ) (r : Res) : Prop := r.beta ≤ 2 * m

theorem eff_le_beta (r : Res) : r.eff ≤ r.beta := by
  unfold Res.eff; split_ifs <;> linarith

/-! ### Unit facts from the cover -/

/-- The cover of the walk case (`walk = true`) or of the cycle case. -/
def CaseOK (walk : Bool) (G : MGraph) (C : Cover) : Prop :=
  if walk then WalkCaseOK G C else CycleCaseOK G C

theorem CaseOK.coverOK {walk : Bool} {G : MGraph} {C : Cover} (h : CaseOK walk G C) :
    CoverOK G C := by
  unfold CaseOK at h
  cases walk
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; exact h.1
  · simp only [↓reduceIte] at h; exact h.1

theorem unitFacts_of_caseOK {walk : Bool} {G : MGraph} {C : Cover} (h : CaseOK walk G C) :
    ∀ U ∈ C.units, UnitFacts walk U := by
  intro U hU
  have hC := h.coverOK
  refine ⟨(hC.1 U hU).2, hC.2.2.2.2.2.1 U hU, hC.2.2.2.2.2.2.1 U hU, ?_, ?_⟩
  · intro he hw; subst hw; unfold CaseOK at h; simp only [↓reduceIte] at h; exact h.2 U hU he
  · intro he hw; subst hw; unfold CaseOK at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h; exact (h.2 U hU he).1

theorem unitAt_mem {C : Cover} {u : ℕ} (hu : u < C.units.length) : unitAt C u ∈ C.units := by
  unfold unitAt; rw [List.getD_eq_getElem _ _ hu]; exact List.getElem_mem hu

theorem unitFacts_unitAt {walk : Bool} {G : MGraph} {C : Cover} (h : CaseOK walk G C) {u : ℕ}
    (hu : u < C.units.length) : UnitFacts walk (unitAt C u) :=
  unitFacts_of_caseOK h _ (unitAt_mem hu)

/-- Sums over unit indices are sums over the units. -/
theorem sum_range_unitAt (C : Cover) (f : UnitW → ℚ) :
    ((List.range C.units.length).map fun u ↦ f (unitAt C u)).sum = (C.units.map f).sum := by
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  unfold unitAt
  rw [List.getD_eq_getElem _ _ (by simpa using h₁)]

end Mass

end GraphicTSP
