import Kernels.SpeculativeTree.FineVector
import Kernels.SpeculativeTree.FineArithmetic
import Kernels.SpeculativeTree.FineResult

/-! # The four residuals and the second reduction of the selected chunk

The clamped words are already nonnegative. Each pair contributes to the
repeated chunk sum. The local scan will reuse the first pair, then add
the third and fourth words separately. -/

namespace Lachesis.SpeculativeTree.Fine
open Front Flow
open Chunk (base row path weights)
open FinalShared (dynName scalarName read)
open CoarseStage (best pref)

variable {S : Launches}

structure ScalarReads (x : Batch) (t : S.Thread) (c y : Nat) (allow : Record → Prop) : Prop where
  prefixWord : ∀ v, allow (read (S:=S) t (scalarName 1) 0 v) ↔ v = .num (pref x t.2.1.val c)
  previous : ∀ v, allow (read (S:=S) t dynName 2052 v) ↔ v = .num (best x t.2.1.val c)
  threshold : ∀ v, allow (read (S:=S) t (scalarName 0) 0 v) ↔ v = .num y

def scalarEvents (x : Batch) (t : S.Thread) (c y j : Nat) :=
  let b := t.2.1.val
  [(j+9,read (S:=S) t (scalarName 1) 0 (.num (pref x b c))),
   (j+10,read (S:=S) t dynName 2052 (.num (best x b c))),
   (j+12,read (S:=S) t (scalarName 0) 0 (.num y))]

def indices (x : Batch) (t : S.Thread) (c : Nat) : Regs :=
  let b := t.2.1.val
  let z := base c t.2.2.val
  let pos := fun i => ind (below 0 (weights x b i))
  [(229,z),(267,z+1),(272,z+2),(277,z+3),
   (264,pos z),(269,pos (z+1)),(274,pos (z+2)),(279,pos (z+3)),
   (221,c),(259,best x b c),(283,t.2.2.val%32)] ++ lastRegs x t

def forScan (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  let b := t.2.1.val
  let z := base c t.2.2.val
  let r := weights x b
  [(258,pref x b c),(260,7184),(261,y),
   (263,r z),(271,r (z+2)),(276,r (z+3)),(280,balanced r 1 z)] ++ indices x t c

def at363 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  [(282,balanced (weights x t.2.1.val) 2 (base c t.2.2.val)),
   (284,1),(285,31),(286,4294967295)] ++ forScan x t c y

def at439 (x : Batch) (t : S.Thread) (c y : Nat) : Regs :=
  [(374,pref x t.2.1.val (c+1)),(309,7184+4*(t.2.2.val/32))] ++ forScan x t c y

end Lachesis.SpeculativeTree.Fine
