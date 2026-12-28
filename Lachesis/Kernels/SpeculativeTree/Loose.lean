import Kernels.SpeculativeTree.Confined

/-! # Register invariants for the isolation argument

The current row, offset, link and coin can be unrelated. Only the
loop count and the launch parameters remain exact. -/
namespace Lachesis.SpeculativeTree.Loose
open Front Flow
variable {S : Launches}

abbrev Unchecked (t : S.Thread) :=
  Track (S.prog.env t) (Follows (S:=S) t.1 (fun _ => True))

def last (x : Batch) (b j r s : Nat) : Regs :=
  [(11,x.ptr .metadata),(22,b),(25,s),(35,j),(36,r)]

def common (x : Batch) (b j r s c : Nat) : Regs :=
  [(13,x.depth),(15,x.vocab),(16,x.single),(17,x.acc),(18,x.ptr .path),
   (24,x.row b 0),(26,x.row b 0),(29,x.addr .coins (x.row b 0)),(30,c),
   (31,b*x.depth),(37,x.rows),(39,x.rows*x.vocab),
   (40,x.ptr .child),(41,x.ptr .candidate),(42,x.ptr .target),(43,x.ptr .draft),
   (44,x.ptr .sibling),(45,x.ptr .predict),(48,j+1)] ++ last x b j r s

def parent (x : Batch) (b j r s c p : Nat) : Regs :=
  [(47,p),(46,0)] ++ common x b j r s c

def child (x : Batch) (b j r s c i a : Nat) : Regs :=
  [(52,i),(46,a),(54,0)] ++ common x b j r s c

def scores (x : Batch) (b j r s c i a o z d q : Nat) : Regs :=
  [(63,q),(58,z),(56,o),(60,d)] ++ child x b j r s c i a

def stopped (x : Batch) (b j r s : Nat) : Regs :=
  [(54,0),(48,j+1),(13,x.depth)] ++ last x b j r s

inductive Ready (x : Batch) (b : Nat) : Nat → Regs → Prop
| parent {j r s c p} (hd : j+1 < x.depth) (hr : r < 2^32) (hs : s < 2^32) :
    Ready x b 51 (Loose.parent x b j r s c p)
| child {j r s c i a} (hd : j+1 < x.depth) (hr : r < 2^32) (hs : s < 2^32) :
    Ready x b 59 (Loose.child x b j r s c i a)
| accept {j r s c i a o z d q} (hd : j+1 < x.depth) (hr : r < 2^32) :
    Ready x b 76 (scores x b j r s c i a o z d q)
| reject {j r s c i a o z d q} (hd : j+1 < x.depth) (hr : r < 2^32) (hs : s < 2^32) (hd' : d < 2^64) :
    Ready x b 97 (scores x b j r s c i a o z d q)
| stopped {j r s} (hd : j+1 < x.depth) (hr : r < 2^32) (hs : s < 2^32) :
    Ready x b 106 (Loose.stopped x b j r s)
| last {j r s} (hd : j < x.depth) (hr : r < 2^32) (hs : s < 2^32) :
    Ready x b 110 (Loose.last x b j r s)
| tail : Ready x b 132 []

variable {t : S.Thread}
def Advances (T : Unchecked (S:=S) t) (x : Batch) (b k : Nat) : Prop :=
  ∃ j pc regs rs, k < j ∧ T.Walk k j pc 0 regs rs ∧
    Confinement (S:=S) x t rs ∧ Ready x b pc regs
end Lachesis.SpeculativeTree.Loose
