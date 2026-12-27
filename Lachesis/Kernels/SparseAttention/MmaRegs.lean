import Kernels.SparseAttention.TCore
import Kernels.SparseAttention.CancelReaders
import Kernels.SparseAttention.Arithmetic

/-! # Live registers of the Tensor Core issuer

The descriptor words that do not depend on the stage survive a
cancellation. The phase of the row advances independently of the
phase of each of the three stages. -/

namespace Lachesis.SparseAttention.Mma
open Front Flow

def base (k : KLaunch) : Regs :=
  [(2703,Arr.len.addr k),(2704,field k 24 4),(2709,place 512),(2710,place 128),
   (2716,Layout.kWord 0 0),(2726,Layout.kWord 0 1),(2728,Layout.kWord 0 1),
   (2723,Layout.pWord 0),(2730,Layout.pWord 1),(2732,Layout.pWord 2),(2734,Layout.pWord 3)]

def row (k : KLaunch) (r p I : Nat) : Regs :=
  (2702,r)::(2735,I)::(2736,p%2)::base k

def turn (k : KLaunch) (p i j n : Nat) : Regs :=
  (2821,i)::(2756,j)::(2746,n)::(2779,p%2)::(2736,p%2)::base k

theorem stages {s : Nat} (h : s < 3) : s = 0 ∨ s = 1 ∨ s = 2 := by omega

end Lachesis.SparseAttention.Mma
