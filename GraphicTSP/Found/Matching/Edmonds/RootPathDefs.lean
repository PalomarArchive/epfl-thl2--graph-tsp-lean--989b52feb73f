module

public import GraphicTSP.Found.Matching.Edmonds.Inv

/-!
# The root path of an even node (the specification)

`RootPathSpec I s X P` lists what the augmentation and the shrinking step use about the root path
`P = rootPath I s X` of an even surface node `X`: it starts at `X`, has no repetition, consists of
surface nodes alternately even and odd (odd length), ends at an exposed node (the root of the
tree), follows the successor function "mate of an even node, tree parent of an odd node", and its
edges (the mate edge of each even node, the tree edge of each odd node) are tight edges joining
consecutive nodes.

`Edmonds/RootPath.lean` proves `rootPath_spec`
(`Hyp I → Inv I s → s.isSurf I X → s.lab X = 1 → RootPathSpec I s X (rootPath I s X)`);
`Augment.lean` and `Shrink.lean` use it.
-/

@[expose] public section

namespace GraphicTSP.Matching.Edmonds

/-- The successor on root paths: the partner of an even node, the tree parent of an odd one. -/
def rootSucc (I : Inst) (s : State) (x : ℕ) : ℕ :=
  if s.lab x = 1 then partner I s x else treeParent I s x

/-- The properties of the root path `P` (nodes, edges) of the even surface node `X`. -/
structure RootPathSpec (I : Inst) (s : State) (X : ℕ) (P : List ℕ × List ℕ) : Prop where
  head : P.1.head? = some X
  nodup : P.1.Nodup
  surf : ∀ Y ∈ P.1, s.isSurf I Y
  lab_eq : ∀ k < P.1.length, s.lab (P.1.getD k 0) = if k % 2 = 0 then 1 else 2
  odd_length : P.1.length % 2 = 1
  root : s.mateE (P.1.getLast?.getD X) = none
  follows : Follows (rootSucc I s) P.1
  joins : PathJoins (Joins I s) P.1 P.2
  edges : ∀ k < P.2.length, P.2.getD k 0 < I.m ∧ slack I s (P.2.getD k 0) = 0 ∧
    (if k % 2 = 0 then s.mateE (P.1.getD k 0) = some (P.2.getD k 0)
      else s.tedgeE (P.1.getD k 0) = some (P.2.getD k 0))

end GraphicTSP.Matching.Edmonds
