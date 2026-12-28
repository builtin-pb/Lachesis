import Kernels.FA4SplitContext.CorrDestination

/-! # The exact live-row store sequence, including the four deferred loads -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Rows

def resume (u : Nat) : Nat → Nat
  | 0 => 4528+591*u
  | 1 => 4547+594*u
  | 2 => 4566+597*u
  | 3 => 4584+600*u
  | 4 => 4603+603*u
  | 5 => 4621+606*u
  | 6 => 4628+606*u
  | _ => 4635+606*u

def deferred (x tid u : Nat) (z : Packed) :=
  let atPc := resume u 0 - 8
  [pickUp atPc x tid u 0 3 z,pickUp (atPc+1) x tid u 0 2 z,
   pickUp (atPc+2) x tid u 0 1 z,pickUp (atPc+3) x tid u 0 0 z]

variable {c : FA4SplitContext.Call} (B : Block c)
def emit (k : KLaunch) (tid u j : Nat) (z : Packed) :=
  let atPc := resume u j - 4
  [B.stripe k atPc tid u j 0 z,B.stripe k (atPc+1) tid u j 1 z,
   B.stripe k (atPc+2) tid u j 2 z,B.stripe k (atPc+3) tid u j 3 z]

def firstRow (k : KLaunch) (x tid u : Nat) (z : Packed) :=
  if B.has tid u 0 then deferred x tid u z ++ B.emit k tid u 0 z else []

def later (k : KLaunch) (tid u j : Nat) (z : Packed) :=
  if B.has tid u j then B.emit k tid u j z else []

def lowKey (u j v : Nat) :=
  if j=0 then 4584+637*u-2*v else 4487+652*u+14*v+2*(j-1)

def lineAt (d k : Nat) (u j v : Nat) : Flow.Line :=
  let r := lowKey u j v
  (none,.st .weak (.sp .global) 8 (.disp d 64 ↑k) [.reg r,.reg (r+1)])

def outKey (u j : Nat) :=
  match j with
  | 0 => 4556+640*u
  | 1 => 4599+640*u
  | 2 => 4613+643*u
  | 3 => 4626+646*u
  | 4 => 4640+649*u
  | 5 => 4653+652*u
  | 6 => 4655+652*u
  | _ => 4657+652*u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
theorem packet {u j v : Nat} (hu : u<2) (hj : j<8) (hv : v<4) :
    forward.line (resume u j-4+v) = lineAt (outKey u j) (128*v) u j v := by
  interval_cases u <;> interval_cases j <;> interval_cases v <;> rfl

theorem room_pc {u j : Nat} (hu : u<2) (hj : j<8) : 4 ≤ resume u j ∧ resume u j < 5309 := by
  interval_cases u <;> interval_cases j <;> decide

def valuesAt (r : Regs) (u j v : Nat) (z : Packed) :=
  let a := lowKey u j v
  vals 0 r [.reg a,.reg (a+1)] = some [z j v 0%2^64,z j v 1%2^64]

variable {S : Launches} {t : S.Thread} {p f a : Launched} {n m : Nat}
  {tail : List (Entry (Option Nat × Loc))}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht in
theorem push {u j : Nat} {r : Regs}
    (hu : u<2) (valid : B.has t.2.2.val u j) (z : Packed)
    (hj : j < 8)
    (base : r.lookup (outKey u j) = some (B.rows.group t.2.2.val (128*u) (16*j)))
    (a0 : valuesAt r u j 0 z) (a1 : valuesAt r u j 1 z)
    (a2 : valuesAt r u j 2 z) (a3 : valuesAt r u j 3 z)
    (next : Walk (S.prog.env t) n (resume u j) m r tail) :
    Walk (S.prog.env t) (n+4) (resume u j-4) m r (B.emit p.ℓ t.2.2.val u j z ++ tail) := by
  obtain ⟨start,stop⟩ := room_pc hu hj
  rw [show resume u j = resume u j-4+4 by omega] at next
  refine B.send H ht hu valid 0 (by decide) z (Nat.blt_eq.mpr (by omega)) (packet (v:=0) hu hj (by decide)) base a0 ?_
  refine B.send H ht hu valid 1 (by decide) z (Nat.blt_eq.mpr (by omega)) (packet (v:=1) hu hj (by decide)) base a1 ?_
  refine B.send H ht hu valid 2 (by decide) z (Nat.blt_eq.mpr (by omega)) (packet (v:=2) hu hj (by decide)) base a2 ?_
  exact B.send H ht hu valid 3 (by decide) z (Nat.blt_eq.mpr (by omega)) (packet (v:=3) hu hj (by decide)) base a3 next

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.push
