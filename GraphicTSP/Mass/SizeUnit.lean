module

public import GraphicTSP.Mass.SizeDefs
public import GraphicTSP.Mass.CombineSizeOK

/-!
# Additive size bounds of the unit candidates (tree-credit result)

The pass clamps every unit result to the budget `grpMu gs + K (skelU + 2)^D` (`unitResK`,
`Mass/SizeDefs.lean`). This file proves that the clamp never triggers on the tree-credit result
of a valid input with normalized fixed groups (multiplicities at most `2`), and provides the
machinery for the other candidates (`Mass/SizeUnit2.lean`).

* `PolyOn P s f`: `f ≤ c (s + 2)^d` on the inputs satisfying `P`, closed under sums, products
  and composition with polynomial-time functions (`PolyOn.of_polytime`: the encoded output of a
  polynomial-time function is polynomial in its encoded input).
* `sz_resMu_eq`, `sz_grpMu_ge`: the two measures, field by field. A result and a group frame
  their network at the same depth, so a network costs `4 |enc|` in both.
* `sz_resMu_normRes_le`, `sz_resMu_normRes_mixA_le` (a mixture costs its network part plus
  `20` per host edge), `sz_grpMu_cleanG_le`, `sz_grpMu_normG_le`, `sz_fix_normG_le`.
* `sz_attW_combine_le`: `combine` keeps only the unit network's unglued attachments.
* **`sz_resMu_comb_le`**: closing `combine N gs` costs at most `grpMu gs` plus
  `12 |encNet N| + 800 (combineSkel gs + 1)^2 + 20 |E(Gx)| + 30`.
* `sz_combineSkel_le`: on valid inputs with normalized fixed groups, the skeleton of the groups
  (links, designated links, fixed multisets) is polynomial in the host graph.
* **`resMu_tcN_le`**: the normalized tree-credit result is at most `grpMu gs + c (skelU + 2)^d`.
-/

@[expose] public section

namespace GraphicTSP.Mass

open MGraph Nets Turing.MultiTapeTM PolyTime

/-! ### Polynomial bounds on a set of inputs -/

/-- `f` is bounded by a polynomial in the size `s` on the inputs satisfying `P`. -/
def PolyOn {ι : Type*} (P : ι → Prop) (s f : ι → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ i, P i → f i ≤ c * (s i + 2) ^ d

namespace PolyOn

variable {ι : Type*} {P : ι → Prop} {s f g : ι → ℕ}

theorem of_le (hg : PolyOn P s g) (h : ∀ i, P i → f i ≤ g i) : PolyOn P s f := by
  obtain ⟨c, d, hc⟩ := hg
  exact ⟨c, d, fun i hi ↦ (h i hi).trans (hc i hi)⟩

theorem mono {Q : ι → Prop} (hf : PolyOn P s f) (h : ∀ i, Q i → P i) : PolyOn Q s f := by
  obtain ⟨c, d, hc⟩ := hf
  exact ⟨c, d, fun i hi ↦ hc i (h i hi)⟩

theorem const (c : ℕ) : PolyOn P s fun _ ↦ c := ⟨c, 0, fun _ _ ↦ by simp⟩

theorem self : PolyOn P s s := ⟨1, 1, fun _ _ ↦ by simp⟩

theorem of_le_lin {a b : ℕ} (h : ∀ i, P i → f i ≤ a * s i + b) : PolyOn P s f :=
  ⟨a + b, 1, fun i hi ↦ by
    have := h i hi
    rw [pow_one]
    nlinarith⟩

theorem add (hf : PolyOn P s f) (hg : PolyOn P s g) : PolyOn P s fun i ↦ f i + g i := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max d₁ d₂, fun i hi ↦ ?_⟩
  have e₁ : (s i + 2) ^ d₁ ≤ (s i + 2) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have e₂ : (s i + 2) ^ d₂ ≤ (s i + 2) ^ max d₁ d₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have := h₁ i hi
  have := h₂ i hi
  calc f i + g i ≤ c₁ * (s i + 2) ^ d₁ + c₂ * (s i + 2) ^ d₂ := by omega
    _ ≤ c₁ * (s i + 2) ^ max d₁ d₂ + c₂ * (s i + 2) ^ max d₁ d₂ := by gcongr
    _ = (c₁ + c₂) * (s i + 2) ^ max d₁ d₂ := by ring

theorem mul (hf : PolyOn P s f) (hg : PolyOn P s g) : PolyOn P s fun i ↦ f i * g i := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, d₁ + d₂, fun i hi ↦ ?_⟩
  calc f i * g i ≤ (c₁ * (s i + 2) ^ d₁) * (c₂ * (s i + 2) ^ d₂) :=
        Nat.mul_le_mul (h₁ i hi) (h₂ i hi)
    _ = c₁ * c₂ * (s i + 2) ^ (d₁ + d₂) := by ring

theorem comp (hg : PolyOn P s g) {c d : ℕ} (h : ∀ i, P i → f i ≤ c * (g i + 1) ^ d) :
    PolyOn P s f := by
  obtain ⟨c₁, d₁, h₁⟩ := hg
  refine ⟨c * (c₁ + 1) ^ d, d₁ * d, fun i hi ↦ ?_⟩
  have e : g i + 1 ≤ (c₁ + 1) * (s i + 2) ^ d₁ := by
    have := h₁ i hi
    have : 1 ≤ (s i + 2) ^ d₁ := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc f i ≤ c * (g i + 1) ^ d := h i hi
    _ ≤ c * ((c₁ + 1) * (s i + 2) ^ d₁) ^ d := by gcongr
    _ = c * (c₁ + 1) ^ d * (s i + 2) ^ (d₁ * d) := by rw [mul_pow, ← pow_mul]; ring

end PolyOn

/-- The encoded output of a polynomial-time function is polynomial in its encoded input. -/
theorem sz_length_le_of_polytime {α β : Type*} {F : α → β} {ea : α ↪ List Bool}
    {eb : β ↪ List Bool} (hF : ComputableInPolyTime F ea eb) :
    ∃ c d : ℕ, ∀ a, (eb (F a)).length ≤ c * ((ea a).length + 1) ^ d := by
  obtain ⟨t, s, ht, -, h⟩ := hF.exists_bounds
  obtain ⟨c, d, hc⟩ := Cslib.polynomiallyBounded_iff_le.1 ht
  exact ⟨c, d, fun a ↦ (h.length_le a).trans (hc _)⟩

theorem PolyOn.of_polytime {ι α β : Type*} {P : ι → Prop} {s f : ι → ℕ} {F : α → β}
    {ea : α ↪ List Bool} {eb : β ↪ List Bool} (hF : ComputableInPolyTime F ea eb) (x : ι → α)
    (hx : PolyOn P s fun i ↦ (ea (x i)).length) (h : ∀ i, P i → f i ≤ (eb (F (x i))).length) :
    PolyOn P s f := by
  obtain ⟨c, d, hc⟩ := sz_length_le_of_polytime hF
  exact hx.comp fun i hi ↦ (h i hi).trans (hc (x i))

/-! ### Encoded lengths -/

section Lengths

theorem sz_length_encList_le {α : Type*} (e : α ↪ List Bool) (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, (e a).length ≤ B) : (encList e l).length ≤ l.length * (2 * B + 1) := by
  rw [Net.length_encList_eq]
  have := List.sum_le_length_nsmul (l.map fun a ↦ 2 * (e a).length + 1) (2 * B + 1) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := h a ha
    omega)
  simpa using this

theorem sz_length_le_encList {α : Type*} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  rw [Net.length_encList_eq]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem sz_length_encUnaryList_le (l : List ℕ) (B : ℕ) (h : ∀ a ∈ l, a ≤ B) :
    (encUnaryList l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encUnaryList]
  have := List.sum_le_length_nsmul (l.map fun a ↦ 2 * a + 1) (2 * B + 1) (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := h a ha
    omega)
  simpa using this

theorem sz_le_of_mem_unary {l : List ℕ} {a : ℕ} (h : a ∈ l) :
    2 * a + 1 ≤ (encUnaryList l).length := by
  rw [length_encUnaryList]
  exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a ↦ 2 * a + 1) h)

theorem sz_length_le_of_nodup {l : List ℕ} {n : ℕ} (hl : l.Nodup) (h : ∀ x ∈ l, x < n) :
    l.length ≤ n := by
  have := (hl.subperm fun x hx ↦ List.mem_range.2 (h x hx)).length_le
  simpa using this

theorem sz_length_le_flatMap {α β : Type*} {l : List α} {f : α → List β}
    (h : ∀ a ∈ l, f a ≠ []) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := List.length_pos_of_ne_nil (h a List.mem_cons_self)
    have h2 := ih fun b hb ↦ h b (List.mem_cons_of_mem a hb)
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    omega

/-- The measure of a result, field by field: the network and the closed solution are framed
twice (once in the list, once in the result). -/
theorem sz_resMu_eq (r : Res) : resMu r = 4 * (encNet r.net).length +
    4 * (encSol r.closed).length + 4 * (encPieceTy r.ty).length +
    4 * (encBoolList r.side).length + 2 * (encList (encPair encUnary encUnary) r.compat).length +
    9 + 16 * r.net.attW := by
  simp only [resMu, encList_cons, encList_nil, List.append_nil, length_frame, encRes_apply,
    length_encPair]
  ring

theorem sz_length_encGroup (g : Group) : (encGroup g).length = 2 * (encBool g.var).length +
    2 * (encUnaryList g.U).length + 2 * (encNet g.net).length + (encSol g.fix).length + 3 := by
  simp only [encGroup_apply, length_encPair]
  ring

theorem sz_grpMu_cons (g : Group) (gs : List Group) :
    grpMu (g :: gs) = 2 * (encGroup g).length + 1 + 16 * g.net.attW + grpMu gs := by
  simp only [grpMu, encList_cons, List.length_append, length_frame, List.map_cons, List.sum_cons]
  ring

theorem sz_grpMu_all (gs : List Group) :
    (gs.map fun g ↦ 4 * (encNet g.net).length + 16 * g.net.attW).sum ≤ grpMu gs := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [sz_grpMu_cons, List.map_cons, List.sum_cons]
    have := sz_length_encGroup g
    omega

/-- The measure of groups pays `4 |enc| + 16 attW` for the network of every variable group. -/
theorem sz_grpMu_ge (gs : List Group) :
    ((gs.filter (·.var)).map fun g ↦ 4 * (encNet g.net).length + 16 * g.net.attW).sum ≤
      grpMu gs :=
  ((List.filter_sublist.map _).sum_le_sum fun _ _ ↦ Nat.zero_le _).trans (sz_grpMu_all gs)

theorem sz_length_encRat_ge (q : ℚ) : 4 ≤ (encRat q).length := by
  rw [length_encRat]
  have : 1 ≤ q.den.size := Nat.size_pos.2 q.den_pos
  omega

theorem sz_length_encNet_emptyNet_le (N : Net) :
    (encNet emptyNet).length ≤ (encNet N).length := by
  have h1 := sz_length_encRat_ge N.c0
  have h0 : (encRat 0).length = 4 := by simp
  rw [Net.length_encNet, Net.length_encNet, Net.length_encMGraph, Net.length_encMGraph]
  simp only [emptyNet, encUnaryList_eq, encList_nil, List.length_nil]
  omega

theorem sz_attW_emptyNet : emptyNet.attW = 0 := by
  simp [Net.attW, emptyNet, encUnaryList_eq]

/-- Dropping the networks of the fixed groups does not increase the measure. -/
theorem sz_grpMu_cleanG_le (gs : List Group) : grpMu (gs.map cleanG) ≤ grpMu gs := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, sz_grpMu_cons, sz_grpMu_cons, sz_length_encGroup, sz_length_encGroup]
    by_cases hv : g.var = true
    · rw [cleanG_of_var hv]
      omega
    · have e : cleanG g = { g with net := emptyNet } := by simp [cleanG, hv]
      have := sz_length_encNet_emptyNet_le g.net
      rw [e]
      simp only [sz_attW_emptyNet]
      omega

theorem sz_normM_le_two (m : ℕ) : normM m ≤ 2 := by
  unfold normM
  split_ifs <;> omega

theorem sz_length_encSol_normSol_le (l : List ℕ) :
    (encSol (normSol l)).length ≤ (encSol l).length := by
  simp only [length_encUnaryList, normSol, List.map_map]
  exact List.sum_le_sum fun a _ ↦ by
    have := normM_le a
    simp only [Function.comp_apply]
    omega

theorem sz_length_encSol_normSol (l : List ℕ) : (encSol (normSol l)).length ≤ 5 * l.length := by
  have := sz_length_encUnaryList_le (normSol l) 2 (fun a ha ↦ by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
    exact sz_normM_le_two m)
  simp only [normSol, List.length_map] at this ⊢
  change (encUnaryList (List.map normM l)).length ≤ 5 * l.length
  omega

/-- Normalizing the fixed groups does not increase the measure. -/
theorem sz_grpMu_normG_le (gs : List Group) : grpMu (gs.map normG) ≤ grpMu gs := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, sz_grpMu_cons, sz_grpMu_cons, sz_length_encGroup, sz_length_encGroup]
    by_cases hv : g.var = true
    · rw [normG_of_var hv]
      omega
    · have e : normG g = { g with fix := normSol g.fix } := by simp [normG, hv]
      have := sz_length_encSol_normSol_le g.fix
      rw [e]
      dsimp only
      omega

/-- Normalized fixed groups have multiplicities at most `2`. -/
theorem sz_fix_normG_le {gs : List Group} :
    ∀ g ∈ gs.map normG, g.var = false → ∀ m ∈ g.fix, m ≤ 2 := by
  intro g hg hv m hm
  obtain ⟨g₀, -, rfl⟩ := List.mem_map.1 hg
  rw [var_normG] at hv
  rw [fix_normG_of_fixed hv] at hm
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hm
  exact sz_normM_le_two a

theorem sz_resMu_normRes_le (r : Res) : resMu (normRes r) ≤ resMu r := by
  rw [sz_resMu_eq, sz_resMu_eq]
  have := sz_length_encSol_normSol_le r.closed
  simp only [normRes]
  omega

/-- A mixture costs the measure of its network part plus the normalized closed solution. -/
theorem sz_resMu_normRes_mixA_le (r₁ r₂ : Res) :
    resMu (normRes (mixA r₁ r₂)) ≤ resMu r₁ + 20 * r₂.closed.length := by
  rw [sz_resMu_eq, sz_resMu_eq]
  have := sz_length_encSol_normSol r₂.closed
  simp only [normRes, mixA]
  omega

/-! #### Graphs and incidences -/

theorem sz_mem_verts_le {H : MGraph} {v : ℕ} (hv : v ∈ H.verts) : v ≤ (encMGraph H).length := by
  have := sz_le_of_mem_unary hv
  rw [Net.length_encMGraph]
  omega

theorem sz_length_verts_le (H : MGraph) : H.verts.length ≤ (encMGraph H).length := by
  have := length_le_length_encUnaryList H.verts
  rw [Net.length_encMGraph]
  omega

theorem sz_length_edges_le (H : MGraph) : H.edges.length ≤ (encMGraph H).length := by
  have := sz_length_le_encList encDart H.edges
  rw [Net.length_encMGraph]
  omega

theorem sz_getD_edges_le (H : MGraph) (i : ℕ) :
    (H.edges.getD i (0, 0)).1 ≤ (encMGraph H).length ∧
      (H.edges.getD i (0, 0)).2 ≤ (encMGraph H).length := by
  rw [List.getD_eq_getElem?_getD]
  cases h : H.edges[i]? with
  | none => simp
  | some p =>
    have hp := List.mem_of_getElem? h
    have h1 : 2 * (encDart p).length + 1 ≤ (encList encDart H.edges).length := by
      rw [Net.length_encList_eq]
      exact List.le_sum_of_mem (List.mem_map_of_mem (f := fun a ↦ 2 * (encDart a).length + 1) hp)
    have h2 : (encDart p).length = 2 * p.1 + 1 + p.2 := by
      simp [encDart, encUnary_apply]
    rw [Net.length_encMGraph]
    simp only [Option.getD_some]
    omega

theorem sz_length_encInc (j : Inc) : (encInc j).length = 2 * j.port + 2 * j.far + j.edge + 2 := by
  simp only [encInc_apply, length_encPair, encUnary_apply, List.length_replicate]
  ring

/-- Valid incidences of a host graph are polynomial in the host graph. -/
theorem sz_encList_inc_le {Gx : MGraph} {W : List ℕ} {L : List Inc} (h : IncOK Gx W L) :
    (encList encInc L).length ≤ (encMGraph Gx).length * (10 * (encMGraph Gx).length + 5) := by
  have hE := sz_length_edges_le Gx
  have hlen : L.length ≤ (encMGraph Gx).length := by
    have := sz_length_le_of_nodup h.1 (n := Gx.edges.length) (by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact (h.2 j hj).1)
    rw [List.length_map] at this
    omega
  have hB : ∀ j ∈ L, (encInc j).length ≤ 5 * (encMGraph Gx).length + 2 := by
    intro j hj
    obtain ⟨he, -, -, hends⟩ := h.2 j hj
    have hg := sz_getD_edges_le Gx j.edge
    rw [sz_length_encInc]
    rcases hends with e | e <;> rw [e] at hg <;> simp only at hg <;> omega
  calc (encList encInc L).length ≤ L.length * (2 * (5 * (encMGraph Gx).length + 2) + 1) :=
        sz_length_encList_le _ _ _ hB
    _ ≤ (encMGraph Gx).length * (10 * (encMGraph Gx).length + 5) := by
        rw [show 2 * (5 * (encMGraph Gx).length + 2) + 1 = 10 * (encMGraph Gx).length + 5 by ring]
        exact Nat.mul_le_mul_right _ hlen

end Lengths

/-! ### The measure of a closed combination -/

section Comb

theorem sz_incData_add {N M : Net} (hN : N.Aligned) :
    (Net.add N M).incData = N.incData ++ M.incData := by
  obtain ⟨-, -, h3, h4, h5⟩ := hN
  have e1 : (N.ext ++ M.ext).zip (N.cExt ++ M.cExt) = N.ext.zip N.cExt ++ M.ext.zip M.cExt :=
    List.zip_append (by omega)
  have e2 : (N.att ++ M.att).zip (N.ext.zip N.cExt ++ M.ext.zip M.cExt) =
      N.att.zip (N.ext.zip N.cExt) ++ M.att.zip (M.ext.zip M.cExt) :=
    List.zip_append (by simp; omega)
  have e3 : (N.inc ++ M.inc).zip (N.att.zip (N.ext.zip N.cExt) ++ M.att.zip (M.ext.zip M.cExt)) =
      N.inc.zip (N.att.zip (N.ext.zip N.cExt)) ++ M.inc.zip (M.att.zip (M.ext.zip M.cExt)) :=
    List.zip_append (by simp; omega)
  simp only [Net.incData, Net.add]
  rw [e1, e2, e3]

theorem sz_keptData_add {N M : Net} (hN : N.Aligned) (gl : List (ℕ × ℚ)) :
    (Net.add N M).keptData gl = N.keptData gl ++ M.keptData gl := by
  simp only [Net.keptData, sz_incData_add hN, List.filter_append]

variable {Gx : MGraph} {V : List ℕ} {N : Net} {gs : List Group}

/-- `combine` keeps only unglued attachments of the unit network: every incidence of a variable
group is a link, hence glued. -/
theorem sz_att_combine_sublist (h : CombOK Gx V N gs) : (combine N gs).att.Sublist N.att := by
  have hvars : ∀ M ∈ (gs.filter (·.var)).map Group.net, M.WF := by
    intro M hM
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
    exact (h.var_valid hg).2.1
  have e1 : (combine N gs).att = ((Net.add N (Net.sum ((gs.filter (·.var)).map Group.net))).keptData
      (Net.onceGlue (linkEdges gs) (desLinks gs))).map (·.2.1) := rfl
  rw [e1, sz_keptData_add h.wf.aligned, List.map_append]
  have hnil : (Net.sum ((gs.filter (·.var)).map Group.net)).keptData
      (Net.onceGlue (linkEdges gs) (desLinks gs)) = [] := by
    have hA := Net.aligned_sum fun M hM ↦ (hvars M hM).aligned
    have hE := Net.sum_ext_eq fun M hM ↦ (hvars M hM).ext_eq
    unfold Net.keptData
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hname := Net.incData_ext hA hE t ht
    have hinc : t.1 ∈ (Net.sum ((gs.filter (·.var)).map Group.net)).inc := by
      rw [← Net.incData_map_inc hA]
      exact List.mem_map_of_mem ht
    rw [Net.sum_inc] at hinc
    obtain ⟨M, hM, hj⟩ := List.mem_flatMap.1 hinc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hM
    have hl := mem_linkEdges hg hj
    rw [glueNames_onceGlue, hname]
    simp [List.mem_map_of_mem (f := extName) hl]
  rw [hnil, List.map_nil, List.append_nil]
  exact Net.keptData_att_sublist _

theorem sz_attW_combine_le (h : CombOK Gx V N gs) : (combine N gs).attW ≤ N.attW := by
  unfold Net.attW
  rw [encUnaryList_eq]
  exact Net.length_encList_le_of_sublist encUnary (sz_att_combine_sublist h)

theorem sz_two_attW_le (M : Net) : 2 * M.attW ≤ (encNet M).length := by
  rw [Net.length_encNet]
  unfold Net.attW
  omega

/-- **The measure of a closed combination**: at most the measure of the groups plus a polynomial
in the unit network, the skeleton of the groups and the host graph. -/
theorem sz_resMu_comb_le (h : CombOK Gx V N gs) (hN : N.Thirds)
    (hg : ∀ g ∈ gs, g.var = true → g.net.Thirds) (J : JoinQuery → Option (List Bool)) :
    resMu (normRes (closedRes J Gx (combine N gs))) ≤
      grpMu gs + 12 * (encNet N).length + 800 * (combineSkel gs + 1) ^ 2 +
        20 * Gx.edges.length + 30 := by
  have h1 := h.netSize_combine_le hN hg
  have h2 := sz_attW_combine_le h
  have h3 := sz_grpMu_ge gs
  have h4 := sz_two_attW_le N
  have h5 := sz_length_encSol_normSol (closedOf (combine N gs) Gx (closedSel J (combine N gs)))
  have h6 : (closedOf (combine N gs) Gx (closedSel J (combine N gs))).length =
      Gx.edges.length := by
    simp [closedOf]
  have h7 : 4 * ((gs.filter (·.var)).map fun g ↦ netSize g.net).sum ≤
      ((gs.filter (·.var)).map fun g ↦ 4 * (encNet g.net).length + 16 * g.net.attW).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun g _ ↦ by unfold netSize; omega
  have h8 : (encPieceTy PieceTy.A).length = 1 := by decide
  have h9 : (encBoolList []).length = 0 := rfl
  have h10 : (encList (encPair encUnary encUnary) ([] : List (ℕ × ℕ))).length = 0 := rfl
  have e1 : netSize (combine N gs) = (encNet (combine N gs)).length + 2 * (combine N gs).attW :=
    rfl
  have e2 : netSize N = (encNet N).length + 2 * N.attW := rfl
  rw [sz_resMu_eq]
  simp only [normRes, closedRes, h8, h9, h10]
  omega

end Comb

/-! ### Unit inputs -/

/-- The unit inputs `((G, C, T), w, gs)` (the domain of `RPT.encUIn`). -/
abbrev UArg : Type := (MGraph × Cover × BTree) × ℕ × List Group

/-- The size of a unit input other than its groups. -/
def szSk (x : UArg) : ℕ := skelU x.1.1 x.1.2.1 x.1.2.2 x.2.1

/-- A valid unit input with normalized fixed groups. -/
def SzIn (x : UArg) : Prop :=
  x.1.1.WF ∧ CoverOK x.1.1 x.1.2.1 ∧ x.1.2.2.OK x.1.1 x.1.2.1 ∧ x.2.1 < x.1.2.1.units.length ∧
    UIn x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 ∧ ∀ g ∈ x.2.2, g.var = false → ∀ m ∈ g.fix, m ≤ 2

section Inputs

variable {P : UArg → Prop}

theorem sz_poly_G : PolyOn P szSk fun x ↦ (encMGraph x.1.1).length :=
  PolyOn.self.of_le fun x _ ↦ by unfold szSk skelU; omega

theorem sz_poly_w : PolyOn P szSk fun x ↦ x.2.1 :=
  PolyOn.self.of_le fun x _ ↦ by unfold szSk skelU; omega

theorem sz_poly_host : PolyOn P szSk fun x ↦ (encMGraph (hostOf x.1.1 x.1.2.1)).length :=
  PolyOn.of_polytime RPT.hostOf_polytime (fun x ↦ (x.1.1, x.1.2.1))
    (PolyOn.of_le_lin (a := 2) (b := 1) fun x _ ↦ by
      simp only [length_encPair]
      unfold szSk skelU
      omega)
    (fun _ _ ↦ le_rfl)

theorem sz_poly_unit : PolyOn P szSk fun x ↦ (encUnitW (unitAt x.1.2.1 x.2.1)).length :=
  PolyOn.of_polytime RPT.unitAt_polytime (fun x ↦ (x.1.2.1, x.2.1))
    (PolyOn.of_le_lin (a := 2) (b := 1) fun x _ ↦ by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      unfold szSk skelU
      omega)
    (fun _ _ ↦ le_rfl)

theorem sz_poly_E : PolyOn P szSk fun x ↦ (hostOf x.1.1 x.1.2.1).edges.length :=
  sz_poly_host.of_le fun _ _ ↦ sz_length_edges_le _

theorem sz_poly_inc : PolyOn SzIn szSk fun x ↦ (encList encInc
    (incOf (hostOf x.1.1 x.1.2.1) (pieceC x.1.1 x.1.2.1 x.1.2.2 x.2.1) ++ linkIncs x.2.2)).length :=
  (((PolyOn.const 10).mul (sz_poly_host.mul sz_poly_host)).add
    ((PolyOn.const 5).mul sz_poly_host)).of_le fun x hx ↦ by
    obtain ⟨hG, hC, hT, hw, hin, -⟩ := hx
    have := sz_encList_inc_le (incOK_tc hG hC hT hw hin)
    nlinarith

/-- The size of the tree-credit network of a valid input. -/
theorem sz_poly_tcNet : PolyOn SzIn szSk fun x ↦
    (encNet (tcNet x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)).length :=
  PolyOn.of_polytime RPT.unitNet_polytime
    (fun x ↦ ((hostOf x.1.1 x.1.2.1, unitAt x.1.2.1 x.2.1),
      incOf (hostOf x.1.1 x.1.2.1) (pieceC x.1.1 x.1.2.1 x.1.2.2 x.2.1) ++ linkIncs x.2.2,
      2 * x.2.1))
    ((((PolyOn.const 4).mul sz_poly_host).add (((PolyOn.const 2).mul sz_poly_unit).add
      (((PolyOn.const 2).mul sz_poly_inc).add (((PolyOn.const 2).mul sz_poly_w).add
        (PolyOn.const 4))))).of_le fun x _ ↦ by
      simp only [length_encPair, encUnary_apply, List.length_replicate]
      omega)
    (fun _ _ ↦ le_rfl)

/-- **The skeleton of the groups is polynomial** on valid inputs with normalized fixed groups:
distinct links of the host graph, and at most `|V(G)|` fixed multisets of length `|E(Gx)|` with
entries at most `2`. -/
theorem sz_combineSkel_le {G : MGraph} {C : Cover} {T : BTree} {w : ℕ} {gs : List Group}
    (hG : G.WF) (hC : CoverOK G C) (hT : T.OK G C) (hw : w < C.units.length)
    (hin : UIn G C T w gs) (hfix : ∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) :
    combineSkel gs ≤ 2 * ((encMGraph (hostOf G C)).length *
      (2 * (encMGraph (hostOf G C)).length + 1)) +
      (encMGraph G).length * (10 * (encMGraph (hostOf G C)).length + 1) := by
  set M := (encMGraph (hostOf G C)).length with hM
  have h := combOK_tc hG hC hT hw hin
  have hE := sz_length_edges_le (hostOf G C)
  have hL := incOK_linkIncs hin.valid (nodup_tc hG hin)
  have hlt : ∀ e ∈ linkEdges gs, e < (hostOf G C).edges.length := by
    intro e he
    rw [← linkIncs_edges] at he
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    exact (hL.2 j hj).1
  have h1 : (encUnaryList (linkEdges gs)).length ≤ M * (2 * M + 1) := by
    have hlen := sz_length_le_of_nodup h.nodup_links hlt
    have := sz_length_encUnaryList_le (linkEdges gs) M (fun e he ↦ by have := hlt e he; omega)
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  have h2 : (encUnaryList (desLinks gs)).length ≤ M * (2 * M + 1) := by
    have hlt' : ∀ e ∈ desLinks gs, e < (hostOf G C).edges.length :=
      fun e he ↦ hlt e (h.desLinks_sub e he)
    have hlen := sz_length_le_of_nodup h.nodup_desLinks hlt'
    have := sz_length_encUnaryList_le (desLinks gs) M (fun e he ↦ by have := hlt' e he; omega)
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  have h3 : (encList encSol ((gs.filter fun g ↦ !g.var).map Group.fix)).length ≤
      (encMGraph G).length * (10 * M + 1) := by
    have hB : ∀ m ∈ (gs.filter fun g ↦ !g.var).map Group.fix, (encSol m).length ≤ 5 * M := by
      intro m hm
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
      obtain ⟨hg, hv⟩ := List.mem_filter.1 hg
      have hv' : g.var = false := by simpa using hv
      have hval := hin.valid g hg
      simp only [Group.Valid, hv', Bool.false_eq_true, ↓reduceIte] at hval
      have := sz_length_encUnaryList_le g.fix 2 (hfix g hg hv')
      change (encUnaryList g.fix).length ≤ 5 * M
      rw [hval.2.2.2.2.1] at this
      omega
    have hcount : ((gs.filter fun g ↦ !g.var).map Group.fix).length ≤ (encMGraph G).length := by
      rw [List.length_map]
      have h1 := List.length_filter_le (fun g ↦ !g.var) gs
      have h2 := sz_length_le_flatMap (f := Group.U) (l := gs) (fun g hg ↦ (hin.valid g hg).1)
      have h3 := hin.perm.length_eq
      rw [List.length_append] at h3
      have h4 : (pieceC G C T w).length ≤ G.verts.length := by
        unfold pieceC
        exact List.length_filter_le _ _
      have h5 := sz_length_verts_le G
      omega
    calc _ ≤ _ := sz_length_encList_le encSol _ _ hB
      _ ≤ (encMGraph G).length * (10 * M + 1) := by
        rw [show 2 * (5 * M) + 1 = 10 * M + 1 by ring]
        exact Nat.mul_le_mul_right _ hcount
  unfold combineSkel
  omega

theorem sz_poly_skel : PolyOn SzIn szSk fun x ↦ combineSkel x.2.2 :=
  ((((PolyOn.const 4).mul (sz_poly_host.mul sz_poly_host)).add
    ((PolyOn.const 2).mul sz_poly_host)).add (((PolyOn.const 10).mul
      (sz_poly_G.mul sz_poly_host)).add sz_poly_G)).of_le fun x hx ↦ by
    obtain ⟨hG, hC, hT, hw, hin, hfix⟩ := hx
    have := sz_combineSkel_le hG hC hT hw hin hfix
    nlinarith

/-- The bound of `sz_resMu_comb_le` for a network polynomial on valid inputs. -/
theorem sz_poly_combB {Q : UArg → Prop} {f : UArg → ℕ} (hf : PolyOn Q szSk f)
    (hQ : ∀ x, Q x → SzIn x) :
    PolyOn Q szSk fun x ↦ 12 * f x + 800 * (combineSkel x.2.2 + 1) ^ 2 +
      20 * (hostOf x.1.1 x.1.2.1).edges.length + 30 := by
  have hs := sz_poly_skel.mono hQ
  refine ((((PolyOn.const 12).mul hf).add ((PolyOn.const 800).mul
    ((hs.add (PolyOn.const 1)).mul (hs.add (PolyOn.const 1))))).add
      (((PolyOn.const 20).mul sz_poly_E).add (PolyOn.const 30))).of_le fun x _ ↦ ?_
  rw [sq]
  omega

end Inputs

/-! ### The tree-credit result -/

/-- **The normalized tree-credit result fits the budget**: on valid inputs with normalized fixed
groups, it is at most the measure of the groups plus a polynomial in the rest of the input. -/
theorem resMu_tcN_le : ∃ c d : ℕ, ∀ (J : JoinQuery → Option (List Bool)) (G : MGraph)
    (C : Cover) (T : BTree) (w : ℕ) (gs : List Group), G.WF → CoverOK G C → T.OK G C →
    w < C.units.length → UIn G C T w gs → (∀ g ∈ gs, g.var = false → ∀ m ∈ g.fix, m ≤ 2) →
    resMu (normRes (tcRes J G C T w gs)) ≤ grpMu gs + c * (skelU G C T w + 2) ^ d := by
  obtain ⟨c, d, hcd⟩ := sz_poly_combB sz_poly_tcNet fun _ h ↦ h
  refine ⟨c, d, fun J G C T w gs hG hC hT hw hin hfix ↦ ?_⟩
  have hb := hcd ((G, C, T), w, gs) ⟨hG, hC, hT, hw, hin, hfix⟩
  have h := sz_resMu_comb_le (combOK_tc hG hC hT hw hin) ((thirds_ownNet).2 thirds_treeNet)
    (fun g hg hv ↦ (hin.thirds g hg hv).1) J
  unfold tcRes
  simp only [szSk] at hb
  omega

end GraphicTSP.Mass
