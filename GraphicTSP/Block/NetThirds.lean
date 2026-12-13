module

public import GraphicTSP.Block.Circle
public import GraphicTSP.Found.PolyTime.Basic
import CslibFrontier.Foundations.Data.Rat.Basic

/-!
# Constants in thirds, encoded sizes of combined networks, owned circles

The constant and the incidence coefficients of every network are multiples of `1/3`
(`Net.Thirds`), so that the sums formed when networks are combined stay additive in encoded
length, and the auxiliary vertices are owned by vertices of the piece (`Net.Owned`). This file
provides, for the constructions of `Block/Net.lean` and `Block/Circle.lean`:

* **Multiples of `1/3`.** `third_iff` (`(3q).den = 1` iff `3q` is an integer), closure under `+`,
  `-`, negation and list sums (`third_add`, `third_sub`, `third_neg`, `third_sum`), integers
  (`third_intCast`, `third_natCast`).
* **Thirds of networks.** `Net.thirds_zero`, `thirds_add`, `thirds_sum`, `thirds_close` (for a
  closing constant in thirds), `thirds_glue`, `thirds_glue_once` (the standard gluing, constant
  `2|R|`); `Circle.thirds_net`, `Circle.thirds_res` (constant `2k − 4`, incidence coefficients
  `0`; the circle coefficients `4/k − 1` are auxiliary, hence unconstrained).
* **Encoded length of sums of thirds.** `length_encRat_add_third`: `|a + b| ≤ |a| + |b| + 3`;
  `length_encRat_sum_third` for a list.
* **Encoded length of networks.** `Net.length_encNet` (field by field). The rule list of a
  concatenation, closing or gluing is exactly the parts' rule lists plus the new rules
  (`length_rules_add`, `length_rules_sum`, `length_rules_close`, `length_rules_glue`).
  Concatenation is additive (`length_encNet_add_le`, `length_encNet_sum_le`, for constants in
  thirds). Closing and gluing are additive up to the new data (`length_encNet_close_le`,
  `length_encNet_glue_le`): the closing constant, the new rules, and per glued host edge its name,
  its new coefficient, and its new auxiliary edge. The last repeats the attachment numbers of the
  two closed incidences in the graph field (kept incidences only shrink their lists), so that part
  of the excess is bounded by the attachments, not by the glued data alone.
* **Owned circles.** `Circle.ownOf off cyc` relabels the vertex of position `i` as
  `⟪cyc[i], i⟫` (decoding `i` from the fresh vertex); `Circle.ownNet` is the relabeled circle
  network (by definition the relabeling `relabelNet (ownOf off cyc)` of `Mass` applied to
  `Circle.net`), owned by the walk (`owned_ownNet`), with `ownOf` injective on the circle's
  vertices (`ownOf_injOn`) and constants in thirds (`thirds_ownNet`).
-/

@[expose] public section

namespace GraphicTSP

open Turing.MultiTapeTM PolyTime

namespace Net

/-! ### Multiples of `1/3` -/

theorem third_iff {q : ℚ} : (3 * q).den = 1 ↔ ∃ z : ℤ, 3 * q = z := by
  refine ⟨fun h ↦ ⟨(3 * q).num, ((Rat.den_eq_one_iff _).1 h).symm⟩, ?_⟩
  rintro ⟨z, hz⟩
  rw [hz]
  simp

theorem third_intCast (z : ℤ) : (3 * (z : ℚ)).den = 1 :=
  third_iff.2 ⟨3 * z, by push_cast; ring⟩

theorem third_natCast (n : ℕ) : (3 * (n : ℚ)).den = 1 :=
  third_iff.2 ⟨3 * n, by push_cast; ring⟩

theorem third_zero : (3 * (0 : ℚ)).den = 1 := by simp

theorem third_add {a b : ℚ} (ha : (3 * a).den = 1) (hb : (3 * b).den = 1) :
    (3 * (a + b)).den = 1 := by
  obtain ⟨x, hx⟩ := third_iff.1 ha
  obtain ⟨y, hy⟩ := third_iff.1 hb
  exact third_iff.2 ⟨x + y, by push_cast; rw [mul_add, hx, hy]⟩

theorem third_neg {a : ℚ} (ha : (3 * a).den = 1) : (3 * -a).den = 1 := by
  obtain ⟨x, hx⟩ := third_iff.1 ha
  exact third_iff.2 ⟨-x, by push_cast; rw [mul_neg, hx]⟩

theorem third_sub {a b : ℚ} (ha : (3 * a).den = 1) (hb : (3 * b).den = 1) :
    (3 * (a - b)).den = 1 := by
  rw [sub_eq_add_neg]; exact third_add ha (third_neg hb)

theorem third_sum {l : List ℚ} (h : ∀ q ∈ l, (3 * q).den = 1) : (3 * l.sum).den = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact third_add (h a (by simp)) (ih fun q hq ↦ h q (by simp [hq]))

/-! ### Encoded length of sums of thirds -/

theorem eq_divInt_of_third {q : ℚ} (h : (3 * q).den = 1) : q = Rat.divInt (3 * q).num 3 := by
  rw [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 h]; push_cast; ring

theorem natAbs_num_le_of_third {q : ℚ} (h : (3 * q).den = 1) :
    q.num.natAbs ≤ (3 * q).num.natAbs := by
  have := Rat.natAbs_num_divInt_le (3 * q).num 3 (by norm_num)
  rwa [← eq_divInt_of_third h] at this

theorem den_le_of_third {q : ℚ} (h : (3 * q).den = 1) : q.den ≤ 3 := by
  have := Rat.den_divInt_le (3 * q).num 3 (by norm_num)
  rwa [← eq_divInt_of_third h] at this

theorem natAbs_num_three_mul_le (q : ℚ) : (3 * q).num.natAbs ≤ 3 * q.num.natAbs := by
  have := Rat.natAbs_num_mul_le 3 q
  simpa using this

theorem size_three_mul_add_le (x y : ℕ) : (3 * x + 3 * y).size ≤ x.size + y.size + 3 := by
  rw [Nat.size_le]
  have hx := Nat.lt_size_self x
  have hy := Nat.lt_size_self y
  have h1 : 2 ^ x.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right two_pos (by omega)
  have h2 : 2 ^ y.size ≤ 2 ^ (x.size + y.size) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add 2 (x.size + y.size) 3]
  omega

/-- For multiples of `1/3`, encoded lengths add up under `+` (up to `3`). -/
theorem length_encRat_add_third {a b : ℚ} (ha : (3 * a).den = 1) (hb : (3 * b).den = 1) :
    (encRat (a + b)).length ≤ (encRat a).length + (encRat b).length + 3 := by
  have hab := third_add ha hb
  have hn : (a + b).num.natAbs ≤ 3 * a.num.natAbs + 3 * b.num.natAbs := by
    refine (natAbs_num_le_of_third hab).trans ?_
    obtain ⟨x, hx⟩ := third_iff.1 ha
    obtain ⟨y, hy⟩ := third_iff.1 hb
    have e : 3 * (a + b) = ((x + y : ℤ) : ℚ) := by push_cast; rw [mul_add, hx, hy]
    have ex : (3 * a).num = x := by rw [hx]; exact Rat.num_intCast x
    have ey : (3 * b).num = y := by rw [hy]; exact Rat.num_intCast y
    rw [e, Rat.num_intCast]
    have := natAbs_num_three_mul_le a
    have := natAbs_num_three_mul_le b
    have := Int.natAbs_add_le x y
    rw [ex] at *; rw [ey] at *
    omega
  have h1 := length_encRat_le (a + b) hn (den_le_of_third hab)
  have h2 := size_three_mul_add_le a.num.natAbs b.num.natAbs
  have h3 : Nat.size 3 = 2 := by decide
  have ea := length_encRat a
  have eb := length_encRat b
  have da := Nat.size_pos.2 a.pos
  have db := Nat.size_pos.2 b.pos
  omega

theorem length_encRat_zero : (encRat 0).length = 4 := by
  rw [length_encRat]; simp

/-- The encoded length of a sum of multiples of `1/3`. -/
theorem length_encRat_sum_third {l : List ℚ} (h : ∀ q ∈ l, (3 * q).den = 1) :
    (encRat l.sum).length ≤ (l.map fun q ↦ (encRat q).length + 3).sum + 4 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    have hl : ∀ q ∈ l, (3 * q).den = 1 := fun q hq ↦ h q (by simp [hq])
    have := length_encRat_add_third (h a (by simp)) (third_sum hl)
    have := ih hl
    omega

/-! ### Encoded lengths -/

section Sizes

variable {α : Type*}

theorem length_encList_eq (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map fun a ↦ 2 * (e a).length + 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, length_frame]

theorem length_encList_append (e : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length = (encList e l₁).length + (encList e l₂).length := by
  simp

theorem length_encList_le_of_sublist (e : α ↪ List Bool) {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    (encList e l₁).length ≤ (encList e l₂).length := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [encList_cons, List.length_append]; omega
  | cons_cons a _ ih => simp only [encList_cons, List.length_append]; omega

theorem map_fst_zip_sublist {β : Type*} (l₁ : List α) (l₂ : List β) :
    ((l₁.zip l₂).map Prod.fst).Sublist l₁ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simpa using (ih l₂).cons_cons a

theorem map_snd_zip_sublist {β : Type*} (l₁ : List α) (l₂ : List β) :
    ((l₁.zip l₂).map Prod.snd).Sublist l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a l ih =>
    cases l₂ with
    | nil => simp
    | cons b l₂ => simpa using (ih l₂).cons_cons b

end Sizes

theorem length_encMGraph (H : MGraph) :
    (encMGraph H).length =
      2 * (encUnaryList H.verts).length + 1 + (encList encDart H.edges).length := by
  rw [encMGraph_apply, length_encPair]; rfl

section ZipSublists

variable {α β γ : Type*}

theorem zip_map_fst_sublist (f : α → γ) (l₁ : List α) (l₂ : List β) :
    ((l₁.zip l₂).map fun p ↦ f p.1).Sublist (l₁.map f) := by
  have := (map_fst_zip_sublist l₁ l₂).map f
  rw [List.map_map] at this
  exact this

theorem zip_map_snd_sublist (f : β → γ) (l₁ : List α) (l₂ : List β) :
    ((l₁.zip l₂).map fun p ↦ f p.2).Sublist (l₂.map f) := by
  have := (map_snd_zip_sublist l₁ l₂).map f
  rw [List.map_map] at this
  exact this

end ZipSublists

/-! ### Networks with constants in thirds -/

section NetLemmas

variable {N M : Net}

theorem thirds_zero : zero.Thirds := ⟨by simp [zero], by simp [zero]⟩

theorem thirds_add (hN : N.Thirds) (hM : M.Thirds) : (add N M).Thirds := by
  refine ⟨third_add hN.1 hM.1, fun q hq ↦ ?_⟩
  rcases List.mem_append.1 hq with h | h
  exacts [hN.2 q h, hM.2 q h]

theorem thirds_sum {Ns : List Net} (h : ∀ N ∈ Ns, N.Thirds) : (sum Ns).Thirds := by
  induction Ns with
  | nil => exact thirds_zero
  | cons N Ns ih => exact thirds_add (h N (by simp)) (ih fun M hM ↦ h M (by simp [hM]))

theorem mem_cExt_of_mem_keptData {gl : List (ℕ × ℚ)} {t : Inc × ℕ × ℕ × ℚ}
    (ht : t ∈ N.keptData gl) : t.2.2.2 ∈ N.cExt := by
  have h := List.mem_of_mem_filter ht
  exact (List.of_mem_zip (List.of_mem_zip (List.of_mem_zip h).2).2).2

theorem thirds_close (hN : N.Thirds) (gl : List (ℕ × ℚ)) {c : ℚ} (hc : (3 * c).den = 1)
    (rs : List Rule) : (N.close gl c rs).Thirds := by
  refine ⟨third_add hN.1 hc, fun q hq ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
  exact hN.2 _ (mem_cExt_of_mem_keptData ht)

theorem thirds_glue {Ns : List Net} (h : ∀ N ∈ Ns, N.Thirds) (gl : List (ℕ × ℚ)) {c : ℚ}
    (hc : (3 * c).den = 1) (rs : List Rule) : (glue Ns gl c rs).Thirds :=
  thirds_close (thirds_sum h) gl hc rs

theorem thirds_glue_once {Ns : List Net} (h : ∀ N ∈ Ns, N.Thirds) (G R : List ℕ) :
    (glue Ns (onceGlue G R) (2 * R.length) (onceRules G R)).Thirds :=
  thirds_glue h _ (third_iff.2 ⟨6 * R.length, by push_cast; ring⟩) _

theorem cExtOf_eq_zero (h : ∀ q ∈ N.cExt, q = 0) (s : ℕ) : N.cExtOf s = 0 := by
  unfold cExtOf
  refine List.sum_eq_zero fun q hq ↦ ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  exact h _ (List.of_mem_zip (List.mem_of_mem_filter hp)).2

/-- The encoded length of a network, field by field. -/
theorem length_encNet (N : Net) :
    (encNet N).length = 2 * ((encMGraph N.H).length + (encUnaryList N.aux).length +
      (encList encInc N.inc).length + (encUnaryList N.att).length + (encUnaryList N.ext).length +
      (encRat N.c0).length + (encList encRat N.cAux).length + (encList encRat N.cExt).length) +
      (encList encRule N.rules).length + 8 := by
  simp only [encNet_apply, length_encPair]; ring

theorem length_rules_add (N M : Net) :
    (encList encRule (add N M).rules).length =
      (encList encRule N.rules).length + (encList encRule M.rules).length :=
  length_encList_append _ _ _

theorem length_rules_sum (Ns : List Net) :
    (encList encRule (sum Ns).rules).length =
      (Ns.map fun N ↦ (encList encRule N.rules).length).sum := by
  induction Ns with
  | nil => rfl
  | cons N Ns ih => rw [sum_cons, length_rules_add, ih, List.map_cons, List.sum_cons]

theorem length_rules_close (N : Net) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) :
    (encList encRule (N.close gl c rs).rules).length =
      (encList encRule N.rules).length + (encList encRule rs).length :=
  length_encList_append _ _ _

theorem length_rules_glue (Ns : List Net) (gl : List (ℕ × ℚ)) (c : ℚ) (rs : List Rule) :
    (encList encRule (glue Ns gl c rs).rules).length =
      (Ns.map fun N ↦ (encList encRule N.rules).length).sum + (encList encRule rs).length := by
  rw [glue, length_rules_close, length_rules_sum]

theorem keptData_inc_sublist (gl : List (ℕ × ℚ)) :
    ((N.keptData gl).map (·.1)).Sublist N.inc := by
  refine ((List.filter_sublist).map _).trans ?_
  exact map_fst_zip_sublist N.inc _

theorem keptData_att_sublist (gl : List (ℕ × ℚ)) :
    ((N.keptData gl).map (·.2.1)).Sublist N.att := by
  refine ((List.filter_sublist).map _).trans ?_
  refine (zip_map_snd_sublist (fun x ↦ x.1) N.inc (N.att.zip (N.ext.zip N.cExt))).trans ?_
  exact map_fst_zip_sublist N.att _

theorem keptData_ext_sublist (gl : List (ℕ × ℚ)) :
    ((N.keptData gl).map (·.2.2.1)).Sublist N.ext := by
  refine ((List.filter_sublist).map _).trans ?_
  refine (zip_map_snd_sublist (fun x ↦ x.2.1) N.inc (N.att.zip (N.ext.zip N.cExt))).trans ?_
  refine (zip_map_snd_sublist (fun x ↦ x.1) N.att (N.ext.zip N.cExt)).trans ?_
  exact map_fst_zip_sublist N.ext _

theorem keptData_cExt_sublist (gl : List (ℕ × ℚ)) :
    ((N.keptData gl).map (·.2.2.2)).Sublist N.cExt := by
  refine ((List.filter_sublist).map _).trans ?_
  refine (zip_map_snd_sublist (fun x ↦ x.2.2) N.inc (N.att.zip (N.ext.zip N.cExt))).trans ?_
  refine (zip_map_snd_sublist (fun x ↦ x.2) N.att (N.ext.zip N.cExt)).trans ?_
  exact map_snd_zip_sublist N.ext _

theorem third_c0_sum {Ns : List Net} (h : ∀ N ∈ Ns, (3 * N.c0).den = 1) :
    (3 * (sum Ns).c0).den = 1 := by
  induction Ns with
  | nil => simp [zero]
  | cons N Ns ih => exact third_add (h N (by simp)) (ih fun M hM ↦ h M (by simp [hM]))

/-- Concatenation is additive in encoded length, for constants in thirds. -/
theorem length_encNet_add_le (hN : (3 * N.c0).den = 1) (hM : (3 * M.c0).den = 1) :
    (encNet (add N M)).length + 4 ≤ (encNet N).length + (encNet M).length := by
  have h := length_encRat_add_third hN hM
  simp only [length_encNet, length_encMGraph, add, encUnaryList_eq, encList_append,
    List.length_append] at h ⊢
  omega

theorem length_encNet_zero : (encNet zero).length = 18 := by
  simp [length_encMGraph, zero, encUnaryList_eq]

/-- The concatenation of networks with constants in thirds is additive in encoded length. -/
theorem length_encNet_sum_le {Ns : List Net} (h : ∀ N ∈ Ns, (3 * N.c0).den = 1) :
    (encNet (sum Ns)).length ≤ (Ns.map fun N ↦ (encNet N).length).sum + 18 := by
  induction Ns with
  | nil => rw [sum_nil, length_encNet_zero]; simp
  | cons N Ns ih =>
    have hs : ∀ M ∈ Ns, (3 * M.c0).den = 1 := fun M hM ↦ h M (by simp [hM])
    have := length_encNet_add_le (h N (by simp)) (third_c0_sum hs)
    have := ih hs
    rw [sum_cons, List.map_cons, List.sum_cons]
    omega

/-- Closing is additive in encoded length up to the new data: the closing constant, the new
rules, and for the glued host edges their new auxiliary edges, names and coefficients. -/
theorem length_encNet_close_le (gl : List (ℕ × ℚ)) {c : ℚ} (hN : (3 * N.c0).den = 1)
    (hc : (3 * c).den = 1) (rs : List Rule) :
    (encNet (N.close gl c rs)).length ≤ (encNet N).length + 2 * (encRat c).length + 6 +
      2 * (encList encDart (gl.map fun g ↦ N.glueEdge g.1)).length +
      2 * (encUnaryList (glueNames gl)).length +
      2 * (encList encRat (gl.map fun g ↦ g.2 + N.cExtOf (extName g.1))).length +
      (encList encRule rs).length := by
  have h1 := length_encList_le_of_sublist encInc (keptData_inc_sublist (N := N) gl)
  have h2 := length_encList_le_of_sublist encUnary (keptData_att_sublist (N := N) gl)
  have h3 := length_encList_le_of_sublist encUnary (keptData_ext_sublist (N := N) gl)
  have h4 := length_encList_le_of_sublist encRat (keptData_cExt_sublist (N := N) gl)
  have h5 := length_encRat_add_third hN hc
  simp only [length_encNet, length_encMGraph, close, encUnaryList_eq, encList_append,
    List.length_append] at h5 ⊢
  omega

/-- Gluing networks with constants in thirds is additive in encoded length up to the new data. -/
theorem length_encNet_glue_le {Ns : List Net} (h : ∀ N ∈ Ns, (3 * N.c0).den = 1)
    (gl : List (ℕ × ℚ)) {c : ℚ} (hc : (3 * c).den = 1) (rs : List Rule) :
    (encNet (glue Ns gl c rs)).length ≤ (Ns.map fun N ↦ (encNet N).length).sum + 24 +
      2 * (encRat c).length +
      2 * (encList encDart (gl.map fun g ↦ (sum Ns).glueEdge g.1)).length +
      2 * (encUnaryList (glueNames gl)).length +
      2 * (encList encRat (gl.map fun g ↦ g.2 + (sum Ns).cExtOf (extName g.1))).length +
      (encList encRule rs).length := by
  have := length_encNet_close_le (N := sum Ns) gl (third_c0_sum h) hc rs
  have := length_encNet_sum_le h
  rw [glue]
  omega

end NetLemmas

end Net

/-! ### Owned circle networks -/

namespace Circle

open Net

theorem thirds_net (tag off : ℕ) (cyc ces : List ℕ) (inc : List Inc) :
    (net tag off cyc ces inc).Thirds := by
  refine ⟨third_iff.2 ⟨6 * cyc.length - 12, by simp only [net]; push_cast; ring⟩, fun q hq ↦ ?_⟩
  rw [List.eq_of_mem_replicate hq]
  simp

theorem thirds_res (tag off : ℕ) (Gx : MGraph) (cyc ces : List ℕ) (inc : List Inc) :
    (res tag off Gx cyc ces inc).net.Thirds :=
  thirds_net tag off cyc ces inc

/-- The relabeling of the circle's auxiliary vertices that makes it owned by its walk: the vertex
of position `i` (`vert tag off i = freshName tag (off + i)`) becomes `⟪cyc[i], i⟫`. The position is
decoded from the fresh vertex, so the map does not depend on the tag. -/
def ownOf (off : ℕ) (cyc : List ℕ) (x : ℕ) : ℕ :=
  Nat.pair (cyc.getD ((Nat.unpair (x / 2)).2 - off) 0) ((Nat.unpair (x / 2)).2 - off)

theorem ownOf_vert (tag off : ℕ) (cyc : List ℕ) (i : ℕ) :
    ownOf off cyc (vert tag off i) = Nat.pair (cyc.getD i 0) i := by
  have h : vert tag off i / 2 = Nat.pair tag (off + i) := by unfold vert freshName; omega
  simp [ownOf, h]

/-- The circle network with its auxiliary vertices relabeled by `ownOf off cyc` (this is
`relabelNet (ownOf off cyc) (net tag off cyc ces inc)` in the notation of `Mass`, by definition). -/
def ownNet (tag off : ℕ) (cyc ces : List ℕ) (inc : List Inc) : Net :=
  { net tag off cyc ces inc with
    H := ⟨(net tag off cyc ces inc).H.verts.map (ownOf off cyc),
      (net tag off cyc ces inc).H.edges.map (Prod.map (ownOf off cyc) (ownOf off cyc))⟩
    att := (net tag off cyc ces inc).att.map (ownOf off cyc) }

variable (tag off : ℕ) (cyc ces : List ℕ) (inc : List Inc)

theorem ownNet_verts :
    (ownNet tag off cyc ces inc).H.verts =
      (List.range cyc.length).map fun i ↦ Nat.pair (cyc.getD i 0) i := by
  simp only [ownNet, net, List.map_map]
  exact List.map_congr_left fun i _ ↦ ownOf_vert tag off cyc i

/-- The relabeled circle network is owned by its walk: every auxiliary vertex is `⟪v, i⟫` with
`v = cyc[i]`. -/
theorem owned_ownNet : (ownNet tag off cyc ces inc).Owned cyc := by
  intro x hx
  rw [ownNet_verts] at hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  rw [Nat.unpair_pair, List.getD_eq_getElem _ _ (List.mem_range.1 hi)]
  exact List.getElem_mem _

/-- `ownOf off cyc` is injective on the vertices of the circle network (`InjV` of `Mass`). -/
theorem ownOf_injOn : ∀ x ∈ (net tag off cyc ces inc).H.verts,
    ∀ y ∈ (net tag off cyc ces inc).H.verts, ownOf off cyc x = ownOf off cyc y → x = y := by
  intro x hx y hy hxy
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
  rw [ownOf_vert, ownOf_vert] at hxy
  rw [(Nat.pair_eq_pair.1 hxy).2]

theorem thirds_ownNet : (ownNet tag off cyc ces inc).Thirds := thirds_net tag off cyc ces inc

end Circle

end GraphicTSP
