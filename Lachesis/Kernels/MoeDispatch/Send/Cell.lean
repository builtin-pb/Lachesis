import Kernels.MoeDispatch.Send.Setup

/-! # One pointer computation, at its four sites

The compiler pre-adds the table and stride displacements for payloads
one through three. Payload zero uses the same fields with those
displacements on the loads instead. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow
noncomputable section

def cellPC (p : Nat) := if p = 0 then 204 else 206+12*p
def cellReg (p : Nat) := if p = 0 then 133 else 135+8*p

def cellStart (p m n r u z q y : Nat) : Regs :=
  (if p = 0 then [] else [(142,1024+8*u)]) ++ prepared m n r u z q y

def target (C : Calls) (j r q p : Nat) :=
  C.buffer r q + At.array C.capacity (C.slots j) p

variable {S : Launches} {C : Calls} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j r n m z u q y p : Nat}

def cellFields (κ : Fin S.launches.length) (C : Calls) (i j r q p : Nat) : Actions :=
  [(i+2,field (S := S) κ (32+32*q+8*p) 8 (target C j r q p)),
   (i+5,field (S := S) κ (8224+4*p) 4 (width p))]

private theorem widthSigned (hp : p < 4) : AluOp.apply (.cvt 64 32 true) [width p] = width p := by
  rcases width_cases hp with h|h|h <;> rw [h] <;> rfl

private theorem product (hr : r < 8) (hm : C.slots j ≤ 16384) (hy : y%2^32 < C.slots j)
    (bound : destCell C j r q y p + width p < 2^64) :
    AluOp.apply (.madLo 64) [rowIndex r (C.slots j) y,width p,target C j r q p] =
      destCell C j r q y p := by
  rw [a_mad,row_eq hr hm hy,Nat.add_comm]
  rw [destCell,ite_eq_left hy] at bound ⊢
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) bound)

set_option maxRecDepth 10000
set_option maxHeartbeats 3400000

theorem cell (H : History S C) (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (ha : Open (S := S) t.1 allow)
    (arg : Table C j r (S.launches[t.1].ℓ.arg 1))
    (hq : q < 8) (hp : p < 4) (hy : y%2^32 < C.slots j)
    (w : T.Walk i i (cellPC p) 4 (cellStart p (C.slots j) n r u z q y) []) :
    T.Walk i (i+8) (cellPC p+8) 4
      ((cellReg p,destCell C j r q y p)::cellStart p (C.slots j) n r u z q y)
      (cellFields (S := S) t.1 C i j r q p) := by
  have h := H.kernel_text t hk
  have hm := (H.contract.valid.step j (hj ▸ H.contract.bound t.1)).2.1.trans H.contract.valid.room
  have bound := (cellBounds H t.1 hj hr hq hp hy).2
  have choices : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  let d := cellReg p
  let a := if p = 0 then 124 else 125
  let b := if p = 0 then 11 else 126
  let base := if p = 0 then tableBase q else tableBase q + 32
  let step := if p = 0 then 524288 else 532512
  let off : Int := if p = 0 then 32 else (8*p : Nat)
  let stride : Int := if p = 0 then 8224 else (4*p : Nat)
  have hb := base_eq hq
  have w := w.alu (o := .mulWide 32 false) (x := d+1) (as := [.reg 79,.imm 8])
    (ns := [0,8]) (w := 0) h (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) rfl rfl rfl
  have w := w.alu (o := .add 64) (x := d+2) (as := [.reg a,.reg (d+1)])
    (ns := [base,0]) (w := base) h (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) rfl rfl
    (by rw [a_add,Nat.add_zero,Nat.mod_eq_of_lt (by unfold base; split <;> omega)])
  have addr : ofInt 64 (↑base + off) = 524288+(32+32*q+8*p) :=
    ofInt_add (by unfold base off; split <;> omega) (by omega)
  have w := fetch (x := d+3) (o := 32+32*q+8*p) (k := 8) (a := .disp (d+2) 64 off)
    H hk ha w (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rw [← addr]; rcases choices with rfl|rfl|rfl|rfl <;> rfl) (.inr rfl) (by omega) (by omega)
    (arg.base q hq p hp)
  have w := w.alu (o := .mulWide 32 false) (x := d+4) (as := [.reg 79,.imm 4])
    (ns := [0,4]) (w := 0) h (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) rfl rfl rfl
  have w := w.alu (o := .add 64) (x := d+5) (as := [.reg b,.reg (d+4)])
    (ns := [step,0]) (w := step) h (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) rfl rfl
    (by rw [a_add,Nat.add_zero,Nat.mod_eq_of_lt (by unfold step; split <;> omega)])
  have delta : ofInt 64 (↑step + stride) = 524288+(8224+4*p) :=
    ofInt_add (by unfold step stride; split <;> omega) (by omega)
  have w := fetch (x := d+6) (o := 8224+4*p) (k := 4) (a := .disp (d+5) 64 stride)
    H hk ha w (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rw [← delta]; rcases choices with rfl|rfl|rfl|rfl <;> rfl) (.inl rfl) (by omega) (by omega)
    (arg.stride p hp)
  have w := w.alu (o := .cvt 64 32 true) (x := d+6) (as := [.reg (d+6)])
    (ns := [width p]) (w := width p) h (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) rfl rfl (widthSigned hp)
  have w := w.alu (o := .madLo 64) (x := d) (as := [.reg 76,.reg (d+6),.reg (d+3)])
    (ns := [rowIndex r (C.slots j) y,width p,target C j r q p]) (w := destCell C j r q y p)
    h (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) (by rcases choices with rfl|rfl|rfl|rfl <;> rfl)
    (by rcases choices with rfl|rfl|rfl|rfl <;> rfl) rfl rfl (product (by omega) hm hy bound)
  exact w.keep _ (by rcases choices with rfl|rfl|rfl|rfl <;> repeat' first | refine ⟨rfl,?_⟩ | trivial)

end
end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.cell
