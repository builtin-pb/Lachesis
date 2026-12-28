import Kernels.FA4SplitContext.CorrGuard
import Kernels.FA4SplitContext.CorrRemaining

/-! # Addresses for a candidate row in a correction job

The lane contributes a row within a group of sixteen, and a four-float
column within a stripe of 32. The log index instead uses the full group
of 128 lanes. Values carried through the untrusted scan are retained as
words until a successful guard permits treating them as indices. -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow

structure Rows (c : FA4SplitContext.Call) where
  job : Job c
  par : Nat
  prefixQ : Nat
  extent : Nat

variable {c : FA4SplitContext.Call}
namespace Rows
variable (r : Rows c)

def h := r.job.h%2^32
def split := r.job.packed%65536
def tile := r.job.m%2^32
def base := r.prefixQ%2^32 + 256*r.tile
def count := remaining c.queries r.prefixQ r.extent r.job.m

def bank (tid : Nat) := tid%128/8
def col (tid : Nat) := tid%8*4

def plus (x y : Nat) := (x+y)%2^64
def scale (x y : Nat) := (x*y)%2^64
def addprod (x y z : Nat) := (x*y+z)%2^64

def logStart :=
  plus (c.base .logs)
    (scale (plus (addprod (16*c.queries) r.split (scale c.queries r.h)) (extend r.prefixQ)) 4)

def logBase (tid : Nat) :=
  plus (plus r.logStart (wide r.job.m 1024)) (4*(tid%128))

def headOffset :=
  addprod 128 r.h (scale (scale 2048 (extend r.job.m)) 256)

def partStart :=
  plus (c.base .part)
    (scale (addprod 2048 (extend r.prefixQ)
      (addprod (2048*c.queries) r.split r.headOffset)) 4)

def partBase (tid : Nat) :=
  plus r.partStart (scale (addprod 2048 (bank tid) (col tid)) 4)

def page (tid stage : Nat) :=
  if stage = 0 then r.partBase tid else plus (r.partBase tid) (2048*512)

def group (tid stage off : Nat) :=
  if off = 0 then r.page tid stage else plus (r.page tid stage) (2048*(4*off))

def offset (tid stage off : Nat) :=
  4*(2048*c.queries*r.split + 128*r.h + 2048*(r.base+stage+off+bank tid) + col tid)

theorem part_shape (tid stage off : Nat) (st : stage = 0 ∨ stage = 128)
    (pos : nonneg r.prefixQ r.job.m) :
    r.group tid stage off = (c.base .part + r.offset tid stage off)%2^64 := by
  obtain ⟨pp,pm⟩ := both pos
  unfold group page partBase partStart headOffset offset base tile
  rw [expand _ pp,expand _ pm]
  rcases st with rfl|rfl
  all_goals
    by_cases zero : off=0
    · subst off
      simp only [if_true,if_false,show ¬(128 : Nat) = 0 by decide,plus,scale,addprod,
        Nat.add_mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
      congr 1
      ring
    · simp only [if_true,if_false,zero,show ¬(128 : Nat) = 0 by decide,plus,scale,addprod,
        Nat.add_mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
      congr 1
      ring

theorem part_fits (tid stage off : Nat)
    (row : r.base + (stage+off+bank tid) < c.queries) :
    r.offset tid stage off + 400 ≤ c.bytes .part := by
  have col_bound : col tid ≤ 28 := by unfold col; omega
  have head : r.h < 16 := r.job.head
  have slot : r.split < c.splits := r.job.split
  have limit := Nat.mul_le_mul_left (2048*c.queries) (show r.split + 1 ≤ c.splits from slot)
  rw [Nat.mul_succ,show 2048*c.queries*c.splits = 2048*(c.queries*c.splits) by ring] at limit
  change _ ≤ 8192*c.queries*c.splits
  rw [Nat.mul_assoc]
  unfold offset
  omega

def logOffset (tid : Nat) :=
  4*(16*c.queries*r.split + c.queries*r.h + r.base + tid%128)

theorem log_shape (tid : Nat) (pos : nonneg r.prefixQ r.job.m) :
    r.logBase tid = (c.base .logs + r.logOffset tid)%2^64 := by
  obtain ⟨pp,pm⟩ := both pos
  unfold logBase logStart logOffset base tile
  rw [expand _ pp,product _ 1024 pm (by decide)]
  simp only [plus,scale,addprod,Nat.add_mod_mod,Nat.mod_add_mod,Nat.mod_mul_mod]
  congr 1
  ring

theorem log_fits (tid stage : Nat)
    (row : r.base + (stage+tid%128) < c.queries) :
    r.logOffset tid + 4*stage + 4 ≤ c.bytes .logs := by
  have head : r.h < 16 := r.job.head
  have slot : r.split < c.splits := r.job.split
  have hs := Nat.mul_le_mul_left (16*c.queries) (show r.split + 1 ≤ c.splits from slot)
  have hh := Nat.mul_le_mul_left c.queries (show r.h+1 ≤ 16 from head)
  rw [Nat.mul_succ,show 16*c.queries*c.splits = 16*(c.queries*c.splits) by ring] at hs
  rw [Nat.mul_succ] at hh
  change _ ≤ 64*c.queries*c.splits
  rw [Nat.mul_assoc]
  unfold logOffset
  omega

end Rows
end Lachesis.FA4SplitContext.Corr
