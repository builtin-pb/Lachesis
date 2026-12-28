import Kernels.FA4SplitContext.CorrBlock
import Kernels.FA4SplitContext.TileArith

/-! # Specializing the row guards to the decoded ticket -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Rows

structure Block (c : FA4SplitContext.Call) where
  b : Nat
  m : Nat
  h : Nat
  s : Nat
  hb : b < c.batch
  hm : 256*m < c.nq b
  hh : h < 16
  hs : s < c.count b
  slots : c.count b ≤ c.splits
  cap : c.splits ≤ 9

namespace Block
variable {c : FA4SplitContext.Call} (B : Block c) {p f a : Launched}

def rows : Rows c :=
  ⟨⟨B.m,B.h,B.b,2^16*c.count B.b+B.s,
    by have := B.hh; omega,
    by have := B.hs; have := B.slots; have := B.cap; omega⟩,0,c.q B.b,c.nq B.b⟩

theorem split_eq : B.rows.split = B.s := by
  change (2^16*c.count B.b+B.s)%65536 = B.s
  have := B.hs
  have := B.slots
  have := B.cap
  omega

theorem head_eq : B.rows.h = B.h := Nat.mod_eq_of_lt (B.hh.trans (by decide))

def actual (u : Nat) := min (c.nq B.b - 256*B.m - 128*u) 128

variable (H : Host c p f a)
include H

theorem room : c.q B.b + c.nq B.b ≤ c.queries := by
  have a := (H.prefix_mono B.hb le_rfl).1
  change c.q (B.b+1) ≤ c.queries at a
  have b := (H.lengths.2.2 B.b B.hb).1
  unfold Call.nq
  omega

theorem sign_ok : nonneg B.rows.prefixQ B.rows.job.m := by
  have := B.room H
  have := B.hm
  have := H.queries_le
  change 0 ≤ toInt 32 (or32 (c.q B.b) B.m)
  have ok : c.q B.b ||| B.m < 2^31 := Nat.or_lt_two_pow (by omega) (by omega)
  rw [or32,toInt_small (by omega)]
  omega

theorem sign_one : B.rows.sign = 1 := ind_one (B.sign_ok H)

theorem limit_eq : limit c.queries (c.q B.b) (c.nq B.b) = c.nq B.b := by
  have := B.room H
  have := H.queries_le
  rw [limit,show (c.queries : Int)-↑(c.q B.b) = ↑(c.queries-c.q B.b) by omega,
    ofInt_nat (by omega),min32 true (by omega) (by omega),min_eq_left (by omega)]

theorem count_eq : B.rows.count = c.nq B.b - 256*B.m := by
  have := B.hm
  have := (H.nq_bounds B.hb).2
  change remaining c.queries (c.q B.b) (c.nq B.b) B.m = _
  rw [remaining,B.limit_eq H,expand _ (by omega),Corr.product _ _ (by omega) (by decide)]
  rw [show ((↑(c.nq B.b%2^32 : Nat) : Int)-↑(B.m%2^32*256 : Nat)) =
    ↑(c.nq B.b-256*B.m : Nat) by omega]
  exact ofInt_nat (by omega)

theorem base_eq : B.rows.base = c.q B.b+256*B.m := by
  have := B.room H
  have := B.hm
  have := H.queries_le
  change c.q B.b%2^32 + 256*(B.m%2^32) = _
  omega

end Block

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.count_eq
