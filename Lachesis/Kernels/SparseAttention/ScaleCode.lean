import Kernels.SparseAttention.OutputCells
import Kernels.SparseAttention.OutputWords
import Kernels.SparseAttention.Remember
import Kernels.SparseAttention.Alloc

/-! # The eight rescale groups

Each iteration of the unrolled part reads one strip of 32 words
and writes 16 two-lane products back to the same columns. -/

namespace Lachesis.SparseAttention.Scale
open Front

def src (r j : Nat) := r+1+j
def tmp (r l : Nat) := r+33+4*l
def dst (r j : Nat) := tmp r (j/2)+2+j%2

def pack (r l : Nat) : Instr Nat :=
  .alu (.pack 32) (tmp r l) [.reg (src r (2*l)),.reg (src r (2*l+1))]
def mul (r l : Nat) : Instr Nat :=
  .alu Output.times (tmp r l+1) [.reg (tmp r l),.reg 700]
def unpack (r l : Nat) : Instr Nat :=
  .unpack 32 [dst r (2*l),dst r (2*l+1)] (.reg (tmp r l+1))

structure Group (u : Nat) : Prop where
  small : u < 8
  address : line (681+53*u) =
    (none,.alu (.add 32) (701+97*u) [.reg 82,.imm (32*u)])
  read : line (682+53*u) =
    (none,.tcLd .s32x32b false ((List.range 32).map (src (701+97*u))) (.reg (701+97*u)) 0 0)
  ready : line (683+53*u) = (none,.tcWait false)
  pairs : ∀ l < 16,
    line (684+53*u+3*l) = (none,pack (701+97*u) l) ∧
    line (684+53*u+3*l+1) = (none,mul (701+97*u) l) ∧
    line (684+53*u+3*l+2) = (none,unpack (701+97*u) l)
  write : line (732+53*u) =
    (none,.tcSt .s32x32b false (.reg (701+97*u)) 0 0
      ((List.range 32).map fun j => .reg (dst (701+97*u) j)))
  done : line (733+53*u) = (none,.tcWait true)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem group {u : Nat} (hu : u < 8) : Group u := by
  refine ⟨hu,?_,?_,?_,?_,?_,?_⟩
  · interval_cases u <;> rfl
  · interval_cases u <;> rfl
  · interval_cases u <;> rfl
  · intro l hl
    interval_cases u <;> interval_cases l <;> exact ⟨rfl,rfl,rfl⟩
  · interval_cases u <;> rfl
  · interval_cases u <;> rfl

def Multiplied (x : Nat → Nat) (a : Nat) (p : Nat → Nat) : Prop :=
  ∀ l < 16, Output.times.gives [cat 32 (x (2*l+1)) (x (2*l)),cat 32 a a] (p l)

def word (p : Nat → Nat) (j : Nat) := bits (p (j/2)) (32*(j%2)) 32

theorem Multiplied.scalar {x p : Nat → Nat} {a : Nat} (hm : Multiplied x a p)
    {j : Nat} (hj : j < 32) (hx : x j < 2^32) (ha : a < 2^32) :
    G .mul [x j,a] (word p j) := by
  have h := Float.packed_lane (hm (j/2) (by omega)) (Nat.mod_lt j (show 0 < 2 by decide))
  have left : bits (cat 32 (x (2*(j/2)+1)) (x (2*(j/2)))) (32*(j%2)) 32 = x j := by
    rcases Nat.mod_two_eq_zero_or_one j with hj|hj
    · rw [hj,show 2*(j/2) = j by omega]
      change (x j % 2^32 + 2^32*(x (j+1) % 2^32)) / 1 % 2^32 = x j
      omega
    · rw [hj,show 2*(j/2)+1 = j by omega]
      change (x (2*(j/2)) % 2^32 + 2^32*(x j % 2^32)) / 2^32 % 2^32 = x j
      omega
  rw [List.map_cons,List.map_cons,List.map_nil,left,bits_cat (Nat.mod_lt j (by decide)) ha ha] at h
  simp only [ite_self] at h
  exact h

end Lachesis.SparseAttention.Scale
