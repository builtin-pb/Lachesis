import Kernels.FA4SplitContext.CorrGather

/-! # The twenty-eight unconditional loads cover even padding rows -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Rows

def relayed (u : Nat) (z : Packed) : Regs :=
  ((List.range 28).flatMap fun i =>
    let x := 4487+652*u+2*i
    [(x,z (i%7+1) (i/7) 0%2^64),(x+1,z (i%7+1) (i/7) 1%2^64)]).reverse

def preloads (x tid u : Nat) (z : Packed) :=
  (List.range 28).map fun i => pickUp (4456+606*u+i) x tid u (i%7+1) (i/7) z

variable {S : Launches} {t : S.Thread} {p f a : Launched} {c : FA4SplitContext.Call}
  {m n : Nat} {tail : List (Entry (Option Nat × Loc))} {b : Regs}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
set_option maxRecDepth 24576 in
set_option maxHeartbeats 3000000 in
theorem relay (u : Nat) (st : u=0 ∨ u=1) (z : Packed)
    (bank : b.lookup (4486+652*u) = some (dest t.2.2.val u))
    (next : Walk (S.prog.env t) n (4484+606*u) m (relayed u z ++ b) tail) :
    Walk (S.prog.env t) (n+28) (4456+606*u) m b (preloads t.2.1.val t.2.2.val u z ++ tail) := by
  have hu : u<2 := by omega
  rcases st with rfl|rfl
  all_goals
    refine extract H ht hu z 1 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 2 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 3 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 4 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 5 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 6 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 7 0 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 1 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 2 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 3 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 4 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 5 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 6 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 7 1 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 1 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 2 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 3 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 4 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 5 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 6 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 7 2 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 1 3 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 2 3 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 3 3 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 4 3 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 5 3 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 6 3 (by decide) (by decide) rfl rfl bank ?_
    refine extract H ht hu z 7 3 (by decide) (by decide) rfl rfl bank ?_
    exact next

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.relay
