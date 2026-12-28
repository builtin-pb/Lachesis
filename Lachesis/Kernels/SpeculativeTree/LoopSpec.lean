import Kernels.SpeculativeTree.Sites
import Kernels.SpeculativeTree.Initial
import Kernels.SpeculativeTree.Spec

/-! # Interface to the two loops of the walk -/

namespace Lachesis.SpeculativeTree
open Front Flow
variable {S : Launches}

/-- At PC 110, before the late count pointer load. Register 36 is
the flattened index, 25 the offset in tokens and 35 the accepted count. -/
def afterLoop (x : Batch) (b p j : Nat) : Regs :=
  [(11,x.ptr .metadata),(22,b),(25,x.row b p * x.vocab),(35,j),(36,x.row b p)]

/-- At PC 51 with parent p and j accepted children. Keep the bounds
for both guarded stores as well as the flattened root in two widths. -/
def beforeLoop (x : Batch) (b p j : Nat) : Regs :=
  [(13,x.depth),(15,x.vocab),(16,x.single),(17,x.acc),(18,x.ptr .path),
   (24,x.row b 0),(26,x.row b 0),(29,x.addr .coins (x.row b 0)),(30,x.coin b p),
   (31,b*x.depth),(37,x.rows),(39,x.rows*x.vocab),
   (40,x.ptr .child),(41,x.ptr .candidate),(42,x.ptr .target),(43,x.ptr .draft),
   (44,x.ptr .sibling),(45,x.ptr .predict),(46,0),(47,p),(48,j+1)] ++ afterLoop x b p j

def InputRead (x : Batch) (t : S.Thread) (r : Record) : Prop :=
  ∃ a ∈ [Tensor.coins,.index,.child,.sibling,.candidate,.target], ∃ i < x.length a,
    ∃ v < 256^a.width, S.launches[t.1].ℓ.Holds (x.addr a i) a.width v ∧
      r = wordRead (S:=S) x t a i (.num v)

/-- Exact store membership, allowing duplicate identical rejections. -/
def Effects (x : Batch) (t : S.Thread) (rs : List (Nat × Record))
    (writes : List (Tensor × Nat × Nat)) : Prop :=
  (∀ k r, (k,r) ∈ rs → InputRead (S:=S) x t r ∨
    ∃ a i v, (a,i,v) ∈ writes ∧ r = wordWrite (S:=S) x t a i v) ∧
  (∀ a i v, (a,i,v) ∈ writes → ∃ k, (k,wordWrite (S:=S) x t a i v) ∈ rs)

def loopWrites (x : Batch) (b p j : Nat) (w : Walk) : List (Tensor × Nat × Nat) :=
  let edges := (p :: w.accepted).zip w.accepted
  let preds := edges.map fun (q,i) => (Tensor.predict, x.row b q, (x.tree b).token i)
  let path := w.accepted.zipIdx.map fun (i,h) => (Tensor.path, b*x.depth+j+1+h, x.row b i)
  let marks := w.rejected.map fun (q,z) => (Tensor.draft, x.cell b q z, (x.tree b).prob q z)
  preds ++ path ++ marks

end Lachesis.SpeculativeTree
