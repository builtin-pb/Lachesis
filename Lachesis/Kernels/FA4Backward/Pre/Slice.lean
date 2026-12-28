import Kernels.FA4Backward.Pre.Log

/-! # From packed rows to vector pointers

Registers 64 and 67 are the same element offset. Register 61 names
the first token, and every subsequent pair adds four to that token.
A single proof covers all sixteen addresses. -/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
variable {S : Launches} {D : Setup S} {t : S.Thread} {j : Nat}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

def offset (D : Setup S) (t : S.Thread) :=
  let c := D.c
  let p := AluOp.apply (.madLo 64) [512,pack D t,column t]
  let b := AluOp.apply (.madLo 64) [1024*c.heads*c.queries,batch D t,p]
  AluOp.apply (.madLo 64) [128,tid t/16%4,b]

def row (D : Setup S) (t : S.Thread) := token D t (part t 0)
def available (D : Setup S) (t : S.Thread) := left D t - tid t/16

theorem col_mask (h : Active D t) :
    AluOp.apply (.and 32) [tid t*8,120] = column t := by
  have eq : ∀ i < 256, (i*8 &&& 120) % 2^32 = 8*(i%16) := by decide +kernel
  exact eq (tid t) h.bounds.1

theorem row_mask (h : Active D t) :
    AluOp.apply (.or 64) [tile D t*32,tid t/64] = row D t := by
  have ht := h.bounds.1
  have hm := h.bounds.2.1.trans (Layout.widths D.inv.sizes).2.2.2.1
  have lo : ((tile D t*32) ||| tid t/64) % 2^5 = tid t/64 := by
    rw [Nat.or_mod_two_pow,show tile D t*32%2^5 = 0 by omega,Nat.zero_or,
      Nat.mod_eq_of_lt (by omega)]
  have hi : ((tile D t*32) ||| tid t/64) / 2^5 = tile D t := by
    rw [Nat.or_div_two_pow,show tid t/64/2^5 = 0 by omega,Nat.or_zero]; omega
  change ((tile D t*32) ||| tid t/64) % 2^64 = _
  unfold row token part
  omega

theorem row_part (h : Active D t) (hj : j < 8) :
    AluOp.apply (.add 64) [row D t,4*j] = token D t (part t j) := by
  have ht := h.bounds.1
  have hm := h.bounds.2.1.trans (Layout.widths D.inv.sizes).2.2.2.1
  rw [a_add]
  unfold row token part
  omega

theorem reads_all (h : Active D t) (hj : j < 8) :
    AluOp.apply (.setp .lt 32 true) [available D t,16*j+1] = 0 := by
  have ht := h.bounds.1
  have rem := h.remaining
  unfold available
  rw [a_lts,toInt_small (by omega),toInt_small (by omega)]
  exact ind_zero (by omega)

theorem addr_slice (h : Active D t) {x : Buffer} (hx : x = .o ∨ x = .g) (hj : j < 8) :
    let p := AluOp.apply (.madLo 64) [token D t (part t j),1024*D.c.heads,offset D t]
    let d := AluOp.apply (.shl 64) [p,1]
    AluOp.apply (.add 64) [D.c.base x,d] = slice D t x j := by
  dsimp only [offset]
  rw [a_add,a_shl (P:=2) (by decide),a_mad,a_mad,a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.slice_access hx hj).lt]
  apply congrArg (· % 2^64)
  have sub : part t j % 4 = tid t / 16 % 4 := by unfold part; omega
  have addr : slice D t x j = D.c.base x + 2 * (((batch D t * D.c.queries +
      token D t (part t j)) * (8*D.c.heads) + head D t (part t j))*128 + column t) := by
    rcases hx with rfl|rfl <;> rfl
  rw [addr,head,sub]
  ring

def beforeSlices (D : Setup S) (t : S.Thread) (u v : Nat) : Regs :=
  [(67,offset D t),(64,offset D t),(61,row D t),(60,available D t)] ++ afterLog D t u v

theorem setup_slices {A : Type} {p : Script A} {f : List A} {log : List Record}
    {n u v : Nat} {K : State → Prop} (h : Active D t)
    (cont : p.Walk t K n 66 0 (beforeSlices D t u v) f log) :
    p.Walk t K (n+17) 49 0 (afterLog D t u v) f log := by
  have tx := D.preText t h.launch
  have ht := h.bounds.1
  have hm := h.bounds.2.1.trans (Layout.widths D.inv.sizes).2.2.2.1
  have rem := h.remaining
  refine Go.alu tx rfl rfl rfl rfl rfl (a_wide (by omega) (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t/16)
    (by rw [a_shr_div (P:=16) (by decide),Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t*8)
    (by rw [a_shl (P:=8) (by decide),Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (col_mask h) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t/64)
    (by rw [a_shr_div (P:=64) (by decide),Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=tid t/16%4) (a_low (k:=2) rfl (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by unfold column; omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=available D t) (a_sub_nat (by omega) (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (row_mask h) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=offset D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=offset D t) rfl ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Pre
#print axioms Lachesis.Backward.Pre.setup_slices
