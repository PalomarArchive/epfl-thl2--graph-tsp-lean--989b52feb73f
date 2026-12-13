module

public import GraphicTSP.Reduce.Separator
public import GraphicTSP.Found.Sol.Box
public import GraphicTSP.Found.Tree.Eval

/-!
# The reduction as a tree (§3.6)

The reduction is evaluated by the generic tree evaluator `Tree.evalTree`: a node is a graph `H`;
`redExpand K H` gives its children and a recipe, and `redApply K S` turns the solutions of the
children into a solution of `H`.

* **Expansion** (`redExpand`): a graph with at most `N₀ K = 3K + 10` vertices is a leaf solved
  exactly (tag `0`); otherwise a cheap contraction `W` (`findContraction`) gives the single child
  `H.contract W w` with `w` the first vertex of `W` (tag `2`); otherwise a split `(S, A, B)`
  (`findSeparator`) gives the children `H[A ∪ S]` and `H[B ∪ S]` (tag `3`); otherwise `H` is a
  leaf solved by the box solver `S` (tag `1`).
* **Recipes** (`Recipe`) are tuples (tag, node, three vertex lists), so that they have a plain
  encoding.
* **Application** (`redApply`): exact leaves take the capped exact solver on `(H, V(H), ∅)` (a
  least tour, `exactConn_tour`); box leaves take `S H`, connected at its price
  (`MGraph.connectAtPrice`); contractions lift the solution of the child (`liftC`,
  `Reduce/Lift.lean`); splits glue the solutions of the sides (`unionLift`). Every result is
  normalized by `normL` (multiplicities at most two, aligned with the edges; `mult_normL`), which
  keeps the support and the parities and does not increase the size, and keeps the values of the
  tree small.
* **The algorithm** `reduceSolve K S G`: the evaluation from `sanitize G` (`G` itself when it is
  simple and connected, a single edge otherwise) with fuel `card + 1`.
-/

@[expose] public section

namespace GraphicTSP.Reduce

open MGraph

/-! ### Normalized solutions -/

/-- A multiplicity reduced to at most two, keeping zero and the parity. -/
def redN (k : ℕ) : ℕ := if k = 0 then 0 else if k % 2 = 1 then 1 else 2

/-- The list `l` read as a solution of `H`, aligned with the edges of `H`, with multiplicities
reduced to at most two (`mult_normL`). -/
def normL (H : MGraph) (l : List ℕ) : List ℕ :=
  (List.range H.edges.length).map fun i ↦ redN (l.getD i 0)

variable {H : MGraph}

@[simp] theorem length_normL (l : List ℕ) : (normL H l).length = H.edges.length := by
  simp [normL]

theorem redN_le_two (k : ℕ) : redN k ≤ 2 := by
  unfold redN
  split_ifs <;> omega

theorem le_two_of_mem_normL {l : List ℕ} {k : ℕ} (hk : k ∈ normL H l) : k ≤ 2 := by
  simp only [normL, List.mem_map] at hk
  obtain ⟨i, -, rfl⟩ := hk
  exact redN_le_two _

theorem mult_normL (l : List ℕ) : H.mult (normL H l) = MGraph.reduce (H.mult l) := by
  funext e
  simp [mult, normL, List.getD_eq_getElem?_getD, e.isLt, MGraph.reduce, redN]

theorem isPartial_reduce_iff {m : H.Edge → ℕ} : H.IsPartial (MGraph.reduce m) ↔ H.IsPartial m :=
  ⟨fun h u hu v hv ↦ (h u hu v hv).mono fun _ he ↦ reduce_pos_iff.1 he,
    fun h u hu v hv ↦ (h u hu v hv).mono fun _ he ↦ reduce_pos_iff.2 he⟩

theorem oddCount_reduce (m : H.Edge → ℕ) : H.oddCount (MGraph.reduce m) = H.oddCount m := by
  unfold oddCount
  rw [oddSet_congr fun v _ ↦ ?_]
  have := even_degOf_reduce_iff m v
  rw [Nat.even_iff, Nat.even_iff] at this
  omega

/-! ### Exact solving of small graphs -/

/-- A tour is a connected even multiset inside the vertices. -/
theorem isTour_iff_isConnOdd (hG : H.WF) (m : H.Edge → ℕ) :
    H.IsTour m ↔ H.IsConnOdd m H.verts [] := by
  unfold MGraph.IsTour MGraph.IsConnOdd MGraph.InsideOn MGraph.ConnOn MGraph.ConnectedBy
  constructor
  · rintro ⟨hev, hc⟩
    refine ⟨fun e _ ↦ ⟨hG.fst_mem e, hG.snd_mem e⟩, hc, fun v hv ↦ ?_⟩
    have := Nat.even_iff.1 (hev v hv)
    simp only [List.not_mem_nil, iff_false]
    omega
  · rintro ⟨-, hc, hodd⟩
    refine ⟨fun v hv ↦ Nat.even_iff.2 ?_, hc⟩
    have := hodd v hv
    simp only [List.not_mem_nil, iff_false] at this
    omega

/-- **The exact solver finds a least tour** of a connected graph with at most `cap` edges. -/
theorem exactConn_tour (hG : H.WF) (hc : H.IsConnected) {cap : ℕ}
    (hcap : (H.insideIdx H.verts).length ≤ cap) :
    H.IsTour (H.mult ((exactConn cap (H, H.verts, [])).getD [])) ∧
      H.size (H.mult ((exactConn cap (H, H.verts, [])).getD [])) = H.tsp := by
  match h : exactConn cap (H, H.verts, []) with
  | some l =>
    obtain ⟨-, -, hl, hmin⟩ := exactConn_some hG (List.Subset.refl _) h
    have ht : H.IsTour (H.mult l) := (isTour_iff_isConnOdd hG _).2 hl
    refine ⟨ht, le_antisymm ?_ (tsp_le ht)⟩
    obtain ⟨m, hm, hsize⟩ := exists_isTour_size_eq ⟨_, ht⟩
    exact hsize ▸ hmin m ((isTour_iff_isConnOdd hG _).1 hm)
  | none =>
    obtain ⟨m, hm⟩ := exists_isTour hc
    exact absurd ((isTour_iff_isConnOdd hG _).1 hm)
      (exactConn_none hG (List.Subset.refl _) hcap h m)

/-! ### The tree -/

/-- The number of vertices up to which the reduction solves exactly. -/
def N₀ (K : ℕ) : ℕ := 3 * K + 10

/-- The cap of the exact solver on the leaves solved exactly. -/
def capE (K : ℕ) : ℕ := N₀ K * N₀ K

/-- A simple graph with at most `N₀ K` vertices has at most `capE K` edges. -/
theorem length_insideIdx_verts_le (hG : H.IsSimple) {K : ℕ} (h : H.card ≤ N₀ K) :
    (H.insideIdx H.verts).length ≤ capE K := by
  refine (length_insideIdx_le hG hG.wf.1).trans ?_
  rw [Nat.choose_two_right]
  refine (Nat.div_le_self _ _).trans ?_
  have : H.verts.length ≤ N₀ K := h
  exact Nat.mul_le_mul this ((Nat.sub_le _ _).trans this)

/-- A recipe of the reduction: a tag (`0` exact leaf, `1` box leaf, `2` contraction, `3` split),
the node, and three vertex lists (`W` for a contraction, `S`, `A`, `B` for a split). -/
abbrev Recipe : Type := ℕ × MGraph × List ℕ × List ℕ × List ℕ

/-- **The expansion of a node**: its children and its recipe. -/
def redExpand (K : ℕ) (H : MGraph) : List MGraph × Recipe :=
  if H.card ≤ N₀ K then ([], (0, H, [], [], [])) else
    (findContraction K H).elim
      ((findSeparator K H).elim ([], (1, H, [], [], [])) fun SAB ↦
        ([H.induce (SAB.2.1 ++ SAB.1), H.induce (SAB.2.2 ++ SAB.1)],
          (3, H, SAB.1, SAB.2.1, SAB.2.2)))
      fun W ↦ ([H.contract W (W.headD 0)], (2, H, W, [], []))

/-- The value of a node before normalization. -/
def rawApply (K : ℕ) (S : MGraph → List ℕ) (r : Recipe) (Fs : List (List ℕ)) : List ℕ :=
  if r.1 = 0 then (exactConn (capE K) (r.2.1, r.2.1.verts, [])).getD []
  else if r.1 = 1 then MGraph.connectAtPrice (r.2.1, S r.2.1)
  else if r.1 = 2 then liftC (exactConn (capC K)) r.2.1 r.2.2.1 (r.2.2.1.headD 0) (Fs.headD [])
  else unionLift r.2.1 (r.2.2.2.1 ++ r.2.2.1) (r.2.2.2.2 ++ r.2.2.1) (Fs.headD []) (Fs.getD 1 [])

/-- **The value of a node** from its recipe and the values of its children, normalized. -/
def redApply (K : ℕ) (S : MGraph → List ℕ) (r : Recipe) (Fs : List (List ℕ)) : List ℕ :=
  normL r.2.1 (rawApply K S r Fs)

/-- A single edge. -/
def edgeGraph : MGraph := ⟨[0, 1], [(0, 1)]⟩

/-- The input itself if it is simple and connected, a single edge otherwise. -/
def sanitize (G : MGraph) : MGraph := if G.isSimpleConnB then G else edgeGraph

/-- **The reduction** (Lemma 3.5): the evaluation of the tree of `redExpand K` from the
sanitized input, with the box solver `S` at the reduced leaves. -/
def reduceSolve (K : ℕ) (S : MGraph → List ℕ) (G : MGraph) : List ℕ :=
  Tree.evalTree (redExpand K) (redApply K S) ((sanitize G).card + 1) (sanitize G)

/-! ### The four kinds of nodes -/

variable {K : ℕ}

theorem redExpand_exact (h : H.card ≤ N₀ K) : redExpand K H = ([], (0, H, [], [], [])) := by
  simp [redExpand, h]

theorem redExpand_contract (h : ¬ H.card ≤ N₀ K) {W : List ℕ}
    (hW : findContraction K H = some W) :
    redExpand K H = ([H.contract W (W.headD 0)], (2, H, W, [], [])) := by
  simp [redExpand, h, hW]

theorem redExpand_split (h : ¬ H.card ≤ N₀ K) (hW : findContraction K H = none)
    {S A B : List ℕ} (hS : findSeparator K H = some (S, A, B)) :
    redExpand K H = ([H.induce (A ++ S), H.induce (B ++ S)], (3, H, S, A, B)) := by
  simp [redExpand, h, hW, hS]

theorem redExpand_solve (h : ¬ H.card ≤ N₀ K) (hW : findContraction K H = none)
    (hS : findSeparator K H = none) : redExpand K H = ([], (1, H, [], [], [])) := by
  simp [redExpand, h, hW, hS]

theorem sanitize_of_isSimpleConn {G : MGraph} (hG : G.IsSimpleConn) : sanitize G = G := by
  simp [sanitize, isSimpleConnB_iff.2 hG]

theorem isSimpleConn_edgeGraph : edgeGraph.IsSimpleConn := by
  rw [← isSimpleConnB_iff]
  decide

theorem isSimpleConn_sanitize (G : MGraph) : (sanitize G).IsSimpleConn := by
  unfold sanitize
  split_ifs with h
  · exact isSimpleConnB_iff.1 h
  · exact isSimpleConn_edgeGraph

end GraphicTSP.Reduce
