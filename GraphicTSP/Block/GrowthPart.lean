module

public import GraphicTSP.Block.RoundAlg
public import GraphicTSP.Mass.CombineExtra

/-!
# Growth of one block: sums, multisets and part networks

Tools for the additive-growth clause of `IsRoundBlockAlg` (Lemma 5.12), proved in
`Block/Growth.lean`.

* **Sums.** `GR.sum_filter_key_le`: summing, over a list of distinct keys, the filters of a list
  by "has this key" counts every element at most once (an element has at most one key).
* **Binary against unary.** `sixteen_size_le_gr : 16 · size n ≤ n + 256`: a number written in
  binary is paid by the same number written in unary.
* **Multisets of hanging trees.** `sum_fixOf_le_gr`: the multiset of a list of items weighs at most
  the items' closed solutions plus `2` per item.
* **Part networks** (`netSize_partNet_le_gr`): in the measure of Lemma 5.12, the part network of a
  kid's network (aligned, in thirds, distinct incidence names) is at most the kid's network plus
  the binary data of the fixed multiset `F` (its sum in the constant and its rule); the kept
  incidences are a sublist, `dropRule` only shortens rules, and at most one incidence coefficient
  drops by `1`. `part_extra_le_gr`: these binary data cost at most `2 |F|₁` plus a polynomial in
  `|F|`.
-/

@[expose] public section

namespace GraphicTSP.Block

open Turing.MultiTapeTM PolyTime Round Ears Mass

/-! ### Encoded lengths of groups and results -/

theorem length_encGroup_gr (g : Group) : (encGroup g).length =
    2 * (encBool g.var).length + 2 * (encUnaryList g.U).length + 2 * (encNet g.net).length +
      (encSol g.fix).length + 3 := by
  simp only [encGroup_apply, length_encPair]; ring

theorem length_encRes_gr (r : Res) : (encRes r).length =
    2 * (encPieceTy r.ty).length + 2 * (encNet r.net).length + 2 * (encSol r.closed).length +
      2 * (encBoolList r.side).length +
        (encList (encPair encUnary encUnary) r.compat).length + 4 := by
  simp only [encRes_apply, length_encPair]; ring

theorem length_encSol_gr (l : List ℕ) : (encSol l).length = 2 * l.sum + l.length := by
  rw [length_encUnaryList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem length_encUnaryList_flatMap_gr {β : Type*} (l : List β) (f : β → List ℕ) :
    (encUnaryList (l.flatMap f)).length = (l.map fun a ↦ (encUnaryList (f a)).length).sum := by
  induction l with
  | nil => simp [encUnaryList_eq]
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih, encUnaryList_eq, encList_append,
      List.length_append]

theorem length_encList_map_le_gr {β γ : Type*} (e₁ : β ↪ List Bool) (e₂ : γ ↪ List Bool)
    (l : List β) (f : β → γ) (h : ∀ a ∈ l, (e₂ (f a)).length ≤ (e₁ a).length) :
    (encList e₂ (l.map f)).length ≤ (encList e₁ l).length := by
  rw [Net.length_encList_eq, Net.length_encList_eq, List.map_map]
  refine List.sum_le_sum fun a ha ↦ ?_
  have := h a ha
  simp only [Function.comp_apply]
  omega

/-! ### Sums -/

namespace GR

theorem sum_le_of_sublist {β : Type*} {l₁ l₂ : List β} (h : l₁.Sublist l₂) (g : β → ℕ) :
    (l₁.map g).sum ≤ (l₂.map g).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem sum_map_ite_eq (L : List ℕ) (p : ℕ → Bool) (c : ℕ) :
    (L.map fun i ↦ if p i then c else 0).sum = (L.filter p).length * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    cases p a <;> simp [Nat.succ_mul, add_comm]

theorem length_le_one_of_nodup {l : List ℕ} (hl : l.Nodup) {c : ℕ} (h : ∀ a ∈ l, a = c) :
    l.length ≤ 1 := by
  match l, hl, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: l, hl, h =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    exact absurd (ha.trans hb.symm) (by
      have := (List.nodup_cons.1 hl).1
      intro hab
      exact this (by simp [hab]))

theorem length_filter_le_one {L : List ℕ} (hL : L.Nodup) (p : ℕ → Bool)
    (huniq : ∀ i j, p i = true → p j = true → i = j) : (L.filter p).length ≤ 1 := by
  match h : L.filter p, (hL.filter p) with
  | [], _ => simp
  | [_], _ => simp
  | a :: b :: l, hnd =>
    have ha : p a = true := List.of_mem_filter (h ▸ (by simp : a ∈ a :: b :: l))
    have hb : p b = true := List.of_mem_filter (h ▸ (by simp : b ∈ a :: b :: l))
    have := huniq a b ha hb
    subst this
    simp at hnd

theorem sum_map_ite_le (L : List ℕ) (hL : L.Nodup) (p : ℕ → Bool)
    (huniq : ∀ i j, p i = true → p j = true → i = j) (c : ℕ) :
    (L.map fun i ↦ if p i then c else 0).sum ≤ c := by
  rw [sum_map_ite_eq]
  have := length_filter_le_one hL p huniq
  nlinarith

/-- **Every element has at most one key**: the sums over the distinct keys of `L` of the elements
of `S` with that key are at most the sum over `S`. -/
theorem sum_filter_key_le (S : List ℕ) {L : List ℕ} (hL : L.Nodup) (q : ℕ → ℕ → Bool)
    (huniq : ∀ u i j, q u i = true → q u j = true → i = j) (g : ℕ → ℕ) :
    (L.map fun i ↦ ((S.filter fun u ↦ q u i).map g).sum).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons u S ih =>
    have e : (L.map fun i ↦ (((u :: S).filter fun u ↦ q u i).map g).sum) =
        L.map fun i ↦ (if q u i then g u else 0) + ((S.filter fun u ↦ q u i).map g).sum := by
      refine List.map_congr_left fun i _ ↦ ?_
      rw [List.filter_cons]
      cases q u i <;> simp
    rw [e, List.sum_map_add, List.map_cons, List.sum_cons]
    have h1 := sum_map_ite_le L hL (q u) (huniq u) (g u)
    omega

theorem sum_range_getD_le (l : List ℕ) (m : ℕ) :
    ((List.range m).map fun e ↦ l.getD e 0).sum ≤ l.sum := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      have := ih m
      simp only [List.getD_cons_zero, List.sum_cons]
      have e : ((List.range m).map ((fun e ↦ (a :: l).getD e 0) ∘ Nat.succ)) =
          (List.range m).map fun e ↦ l.getD e 0 := by
        refine List.map_congr_left fun e _ ↦ ?_
        simp
      rw [e]
      omega

theorem map_range_getD (l : List ℕ) : (List.range l.length).map (fun e ↦ l.getD e 0) = l := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

end GR

/-! ### Binary against unary -/

theorem sixteen_le_two_pow_gr : ∀ k, 17 ≤ k → 16 * k ≤ 2 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have e : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [e, pow_succ]
    have : 16 ≤ 2 ^ (k - 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

/-- **A number in binary is paid by the same number in unary.** -/
theorem sixteen_size_le_gr (n : ℕ) : 16 * n.size ≤ n + 256 := by
  by_cases h : n.size ≤ 16
  · omega
  · have h1 : 2 ^ (n.size - 1) ≤ n := Nat.lt_size.1 (by omega)
    have h2 := sixteen_le_two_pow_gr n.size (by omega)
    omega

theorem length_encRat_natCast_gr (n : ℕ) : (encRat (n : ℚ)).length = 2 * n.size + 4 := by
  simp only [length_encRat, Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast, Nat.size_one]

theorem length_encRule_fixRule_le_gr (F : List ℕ) :
    (encRule (fixRule F)).length ≤
      F.length * (4 * F.length + 5) + 2 * (F.map Nat.size).sum + 1 := by
  rw [fixRule, length_encRule_const, Net.length_encList_eq, List.map_map]
  have e : ((List.range F.length).map ((fun a ↦ 2 * (encPair encUnary encIntBin a).length + 1) ∘
      fun e ↦ (e, (F.getD e 0 : ℤ)))) =
      (List.range F.length).map fun e ↦ (4 * e + 5) + 2 * (F.getD e 0).size := by
    refine List.map_congr_left fun e _ ↦ ?_
    simp only [Function.comp_apply, length_encPair, encUnary_apply, List.length_replicate,
      length_encIntBin, Int.natAbs_natCast]
    ring
  rw [e, List.sum_map_add]
  have h1 : ((List.range F.length).map fun e ↦ 4 * e + 5).sum ≤ F.length * (4 * F.length + 5) := by
    have := List.sum_le_length_nsmul ((List.range F.length).map fun e ↦ 4 * e + 5)
      (4 * F.length + 5) (by
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
        have := List.mem_range.1 he
        omega)
    simpa using this
  have h2 : ((List.range F.length).map fun e ↦ 2 * (F.getD e 0).size).sum =
      2 * (F.map Nat.size).sum := by
    rw [List.sum_map_mul_left]
    congr 1
    conv_rhs => rw [← GR.map_range_getD F, List.map_map]
    rfl
  omega

theorem sum_size_le_gr (F : List ℕ) : 16 * (F.map Nat.size).sum ≤ F.sum + 256 * F.length := by
  induction F with
  | nil => simp
  | cons a F ih =>
    have := sixteen_size_le_gr a
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- **The binary data of a fixed multiset**: its sum (in the constant) and its rule cost at most
twice its unary weight plus a polynomial in its length. -/
theorem part_extra_le_gr (F : List ℕ) :
    4 * (2 * (encRat (F.sum : ℚ)).length + 2 * (encRule (fixRule F)).length + 43) ≤
      2 * F.sum + 8 * F.length * (4 * F.length + 5) + 256 * F.length + 512 := by
  have h1 := length_encRat_natCast_gr F.sum
  have h2 := length_encRule_fixRule_le_gr F
  have h3 := sixteen_size_le_gr F.sum
  have h4 := sum_size_le_gr F
  have e : 8 * F.length * (4 * F.length + 5) = 8 * (F.length * (4 * F.length + 5)) := by ring
  rw [e]
  omega

/-! ### Multisets of hanging trees -/

theorem sum_fixOf_le_gr (m : ℕ) (its : List (List ℕ × ℕ)) :
    (fixOf m its).sum ≤ (its.map fun it ↦ it.1.sum + 2).sum := by
  induction its with
  | nil => simp [fixOf]
  | cons it its ih =>
    have e : fixOf m (it :: its) = (List.range m).map fun e ↦
        (it.1.getD e 0 + if it.2 = e then 2 else 0) +
          (its.map fun it ↦ it.1.getD e 0 + if it.2 = e then 2 else 0).sum := by
      simp [fixOf]
    rw [e, List.sum_map_add, List.sum_map_add]
    have h1 := GR.sum_range_getD_le it.1 m
    have h2 := GR.sum_map_ite_le (List.range m) List.nodup_range (fun e ↦ decide (it.2 = e))
      (fun i j hi hj ↦ by simp only [decide_eq_true_eq] at hi hj; omega) 2
    have h3 : ((List.range m).map fun e ↦ if it.2 = e then 2 else 0).sum ≤ 2 := by
      simpa using h2
    have h4 : ((List.range m).map fun e ↦
        (its.map fun it ↦ it.1.getD e 0 + if it.2 = e then 2 else 0).sum).sum =
        (fixOf m its).sum := rfl
    rw [h4]
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ### Part networks -/

section Part

variable {N : Net} {E : List ℕ} {mk : Option ℕ} {F : List ℕ}

theorem length_encClause_dropRule_le_gr (D : List ℕ) (c : Clause) :
    (encClause { c with
      sigs := c.sigs.filter (fun s ↦ !D.contains s)
      terms := c.terms.map (fun t ↦ (t.1.filter (fun s ↦ !D.contains s), t.2)) }).length ≤
      (encClause c).length := by
  simp only [encClause_apply, length_encPair]
  have h1 : (encUnaryList (c.sigs.filter fun s ↦ !D.contains s)).length ≤
      (encUnaryList c.sigs).length :=
    Net.length_encList_le_of_sublist _ List.filter_sublist
  have h2 : (encList (encPair encUnaryList encBool)
      (c.terms.map fun t ↦ (t.1.filter (fun s ↦ !D.contains s), t.2))).length ≤
      (encList (encPair encUnaryList encBool) c.terms).length := by
    refine length_encList_map_le_gr _ _ _ _ fun t _ ↦ ?_
    simp only [length_encPair]
    have := Net.length_encList_le_of_sublist encUnary
      (List.filter_sublist (l := t.1) (p := fun s ↦ !D.contains s))
    simp only [encUnaryList_eq] at this ⊢
    omega
  omega

theorem length_encRule_dropRule_le_gr (D : List ℕ) (r : Rule) :
    (encRule (dropRule D r)).length ≤ (encRule r).length := by
  simp only [dropRule, encRule_apply, length_encPair]
  have := length_encList_map_le_gr encClause encClause r.guard _
    fun c _ ↦ length_encClause_dropRule_le_gr D c
  omega

theorem length_rules_dropRule_le_gr (D : List ℕ) (rs : List Rule) :
    (encList encRule (rs.map (dropRule D))).length ≤ (encList encRule rs).length :=
  length_encList_map_le_gr _ _ _ _ fun r _ ↦ length_encRule_dropRule_le_gr D r

theorem aligned_partNet_gr (hA : N.Aligned) : (partNet N E mk F).Aligned := by
  obtain ⟨h1, h2, -, -, -⟩ := hA
  exact ⟨h1, h2, by simp [partNet], by simp [partNet], by simp [partNet]⟩

theorem thirds_partNet_gr (hA : N.Aligned) (hT : N.Thirds) : (partNet N E mk F).Thirds := by
  refine ⟨Net.third_add hT.1 (Net.third_natCast _), fun q hq ↦ ?_⟩
  simp only [partNet, List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have hc : t.2.2.2 ∈ N.cExt := by
    rw [← Mass.incData_map_cExt hA]
    exact List.mem_map_of_mem (mem_incData_of_kept ht)
  have h3 := hT.2 _ hc
  split_ifs
  · exact Net.third_sub h3 (by norm_num)
  · exact h3

theorem attW_partNet_le_gr : (partNet N E mk F).attW ≤ N.attW := by
  unfold Net.attW
  simp only [partNet, encUnaryList_eq]
  refine Net.length_encList_le_of_sublist _ ?_
  refine (List.filter_sublist.map _).trans ?_
  refine (Net.zip_map_snd_sublist (fun x ↦ x.1) N.inc (N.att.zip (N.ext.zip N.cExt))).trans ?_
  exact Net.map_fst_zip_sublist N.att _

/-- The coefficient change of the marked incidence. -/
def modT_gr (mk : Option ℕ) (t : Inc × ℕ × ℕ × ℚ) : Inc × ℕ × ℕ × ℚ :=
  (t.1, t.2.1, t.2.2.1, if mk = some t.2.2.1 then t.2.2.2 - 1 else t.2.2.2)

theorem tupW_modT_le_gr {t : Inc × ℕ × ℕ × ℚ} (hq : (3 * t.2.2.2).den = 1) (mk : Option ℕ) :
    tupW (modT_gr mk t) ≤ tupW t + if mk = some t.2.2.1 then 36 else 0 := by
  unfold modT_gr tupW
  split_ifs with h
  · have h1 := Net.length_encRat_add_third hq (b := -1) (by norm_num)
    have h2 : (encRat (-1 : ℚ)).length = 6 := by simp
    rw [← sub_eq_add_neg] at h1
    simp only
    omega
  · simp

theorem sum_tupW_modT_le_gr (T : List (Inc × ℕ × ℕ × ℚ)) (hq : ∀ t ∈ T, (3 * t.2.2.2).den = 1)
    (mk : Option ℕ) : (T.map fun t ↦ tupW (modT_gr mk t)).sum ≤ (T.map tupW).sum +
      36 * (T.filter fun t ↦ decide (mk = some t.2.2.1)).length := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have h1 := tupW_modT_le_gr (hq t (by simp)) mk
    have h2 := ih fun t' ht' ↦ hq t' (by simp [ht'])
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : mk = some t.2.2.1
    · rw [ite_eq_left h] at h1
      rw [ite_eq_left (by simpa using h), List.length_cons]
      omega
    · rw [ite_eq_right h] at h1
      rw [ite_eq_right (by simpa using h)]
      omega

/-- **The part network in the measure of Lemma 5.12.** -/
theorem netSize_partNet_le_gr (hA : N.Aligned) (hT : N.Thirds) (hnd : N.ext.Nodup)
    (E : List ℕ) (mk : Option ℕ) (F : List ℕ) :
    netSize (partNet N E mk F) ≤ netSize N + 2 * (encRat (F.sum : ℚ)).length +
      2 * (encRule (fixRule F)).length + 43 := by
  set K := kept N E
  have hKs : K.Sublist N.incData := List.filter_sublist
  -- the incidence data
  have hinc : incW (partNet N E mk F) = (K.map fun t ↦ tupW (modT_gr mk t)).sum := by
    rw [incW_of_data _ (K.map (modT_gr mk)), List.map_map]
    · rfl
    all_goals simp [partNet, K, modT_gr, List.map_map]
  have hq : ∀ t ∈ K, (3 * t.2.2.2).den = 1 := by
    intro t ht
    refine hT.2 _ ?_
    rw [← Mass.incData_map_cExt hA]
    exact List.mem_map_of_mem (hKs.subset ht)
  have h1 := sum_tupW_modT_le_gr K hq mk
  have h2 : (K.filter fun t ↦ decide (mk = some t.2.2.1)).length ≤ 1 := by
    have hnK : (K.map (·.2.2.1)).Nodup := by
      refine (hKs.map _).nodup ?_
      rw [Net.incData_map_ext hA]
      exact hnd
    cases mk with
    | none => simp
    | some s =>
      have hsub : ((K.filter fun t ↦ decide (some s = some t.2.2.1)).map (·.2.2.1)).Sublist
          (K.map (·.2.2.1)) := List.filter_sublist.map _
      have := GR.length_le_one_of_nodup (hsub.nodup hnK) (c := s) (by
        intro a ha
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
        have := List.of_mem_filter ht
        simp only [decide_eq_true_eq, Option.some.injEq] at this
        exact this.symm)
      simpa using this
  have h3 : (K.map tupW).sum ≤ (N.incData.map tupW).sum := GR.sum_le_of_sublist hKs tupW
  have h4 := incW_eq hA
  -- the rest
  have h5 := Net.length_encRat_add_third hT.1 (Net.third_natCast F.sum)
  have h6 := length_rules_dropRule_le_gr (dropped N E) N.rules
  have hbase : baseW (partNet N E mk F) ≤ baseW N + 2 * (encRat (F.sum : ℚ)).length + 6 +
      2 * (encRule (fixRule F)).length + 1 := by
    simp only [baseW, partNet, encList_append, List.length_append, encList_cons, encList_nil,
      length_frame, List.length_nil] at h5 h6 ⊢
    omega
  rw [netSize_eq, netSize_eq, hinc]
  omega

end Part

end GraphicTSP.Block
