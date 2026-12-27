import Kernels.GatedDelta.Roles
import Kernels.GatedDelta.HostArith

/-! # The common task test and the two reads of cumulative lengths -/

namespace Lachesis.GatedDelta
open Front Flow
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {c s i : Nat}

namespace Setup
variable (h : Setup k d)
include h

theorem firstTask (hc : c < k.nctas) :
    AluOp.apply (.setp .le 32 true) [B k*32,c] = 0 := by
  have e : c < B k*32 := by have := h.nctas; omega
  have := h.batch_le
  have := h.total_le
  have h1 := signed_nat (show B k * 32 < 2^31 by omega)
  have h2 := signed_nat (show c < 2^31 by omega)
  simp [AluOp.apply, Cmp.on, Cmp.test,h1,h2]
  omega

theorem nextTask (hc : c < k.nctas) (hi : i < tasks k c) :
    AluOp.apply (.madLo 32) [AluOp.apply (.mulLo 32) [k.nctas,1],1,task k c i] =
      task k c (i+1) := by
  have bound := h.task_next_lt hc hi
  have := h.nctas
  rw [task_next] at bound ⊢
  rw [a_mad,a_mul,Nat.mul_one,Nat.mod_eq_of_lt (by omega)]
  omega

theorem hasNext (hc : c < k.nctas) (hi : i < tasks k c) :
    AluOp.apply (.setp .gt 32 true) [B k*32, task k c (i+1)] = ind (i+1 < tasks k c) := by
  have := h.batch_le
  have := h.total_le
  rw [a_gts, signed_nat (h.task_next_lt hc hi), signed_nat (by omega)]
  simp only [ind, Int.ofNat_lt, h.task_iff hc]

theorem cuBytes (t : Thread k) (hs : s ≤ B k) :
    (env k d t).elems (.sp .global) 4 1 (Arr.cu.addr k + 4*s) =
      some [gl k (Arr.cu.addr k + 4*s) 4] := by
  have ha : 4 ∣ Arr.cu.addr k := h.host.aligned .cu
  have hb := h.glBytes t (w := 4) (al := 4) (a := Arr.cu.addr k + 4*s) (h.buffer .cu)
    (by omega) (by rw [Arr.size]; omega) (by decide) (by decide) (by omega)
  rw [Env.elems_one,hb]
  rfl

theorem cuOffset (hs : s < B k) :
    AluOp.apply (.mulWide 32 true) [s,4] = 4*s := by
  have := h.batch_le
  have := h.total_le
  rw [mulWide32 true (by omega) (by decide),Nat.mul_comm]

theorem cuPlus (hs : s < B k) :
    AluOp.apply (.add 64) [Arr.cu.addr k,4*s] = Arr.cu.addr k + 4*s := by
  have ht := h.below .cu
  rw [Arr.size] at ht
  rw [a_add,Nat.mod_eq_of_lt (by omega)]

theorem cuDisps (hs : s < B k) :
    ofInt 64 ((↑(Arr.cu.addr k + 4*s) : Int) + 0) = Arr.cu.addr k + 4*s ∧
    ofInt 64 ((↑(Arr.cu.addr k + 4*s) : Int) + 4) = Arr.cu.addr k + 4*(s+1) := by
  have ht := h.below .cu
  rw [Arr.size] at ht
  rw [Int.add_zero, show ((↑(Arr.cu.addr k + 4*s) : Int) + 4) =
    ((Arr.cu.addr k + 4*(s+1) : Nat) : Int) by omega]
  exact ⟨ofInt_nat (by omega),ofInt_nat (by omega)⟩

end Setup

def Tree.cu (k : KLaunch) (s : Nat) :=
  Tree.fixed 4 [gl k (Arr.cu.addr k + 4*s) 4] (fun _ => start k s)

def Tree.bounds (k : KLaunch) (s : Nat) (q : Tree) := Tree.cu k s (Tree.cu k (s+1) q)

namespace Role
def boundPc : Role → Nat
  | .inverse => 539 | .state => 2225 | .first => 3921 | .second => 4642
  | .loader => 5393 | .output => 6480
def boundReg : Role → Nat
  | .inverse => 461 | .state => 2384 | .first => 4941 | .second => 5713
  | .loader => 6484 | .output => 7357
def seqReg : Role → Nat
  | .inverse => 314 | .state => 2373 | .first => 4936 | .second => 5699
  | .loader => 6479 | .output => 7351
def width (r : Role) := if r = .state then 64 else 128

def boundValues (r : Role) (k : KLaunch) (s : Nat) : Regs :=
  let j := r.boundReg
  [(j+14, (rows k s + (r.width-1))/r.width), (j+11,1), (j+5,0), (j+4,rows k s),
    (j+3,start k (s+1)), (j+2,start k s), (j,4*s)]

end Role

theorem Tree.Projects.bounds {q : Tree} {ops : List MbOp} (p : Projects q ops) :
    Projects (Tree.bounds k s q) ops := silent rfl (silent rfl p)

end Lachesis.GatedDelta
