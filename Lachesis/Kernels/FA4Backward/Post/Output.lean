import Kernels.FA4Backward.Post.Actions

/-! # Live registers for the converter output loop

The row index advances by eight within a CTA. The corresponding token
advances by two on Q because consecutive physical rows enumerate the
four heads. Each register in this loop is set before the first guard. -/

namespace Lachesis.Backward.Post
open Front Setup Lachesis.Flow

variable {S : Launches} (D : Setup S) (x : Grad) (t : S.Thread)

def origin := if x = .q then 32*tile D x t + tid t/64 else 128*tile D x t + tid t/16

def spacing (j : Nat) := if x = .q then 2*j else 8*j

def width (c : Call) (g : Grad) := if g = .q then 1024*c.heads else 128*c.heads

def bias :=
  let m := if x = .q then 512 else 128
  let a := AluOp.apply (.madLo 64) [m,group D x t,column t]
  let b := AluOp.apply (.madLo 64) [D.c.rows x * D.c.channels x * 128,batch D x t,a]
  if x = .q then AluOp.apply (.madLo 64) [128,tid t/16%4,b] else b

def outputReg (x : Grad) (q kv : Nat) := if x = .q then q else kv

def outputRegs : Regs :=
  [(outputReg x 569 527,bias D x t),(outputReg x 566 525,origin D x t),
   (outputReg x 565 524,left D x t),(outputReg x 443 402,gather t 0),
   (outputReg x 437 396,column t),(outputReg x 426 387,tid t/16),
   (10,D.c.base (.result x)),(9,128),(7,width D.c x)]

def channel (x : Grad) := outputReg x 448 407

def pending (u : Nat → Told) (v : Nat → Pick) (j i : Nat) :=
  ((u j).own i).loaded 4 ((v j).num i)

structure Outputs (u : Nat → Told) (v : Nat → Pick) (b : Regs) : Prop where
  keep : Keeps b (outputRegs D x t)
  loaded : ∀ j, 0 < j → j < 16 → ∀ i < 4,
    b.lookup (channel x+8*(j-1)+i) = some (pending u v j i)

def stop (x : Grad) := outputReg x 570 528

variable {D x t} {j : Nat} {u : Nat → Told} {v : Nat → Pick} {b b' : Regs}

theorem Active.destination (h : Active D x t) (hj : j < 16) (live : row t j < left D x t) :
    let e := AluOp.apply (.madLo 64) [origin D x t + spacing x j,width D.c x,bias D x t]
    let f := AluOp.apply (.shl 64) [e,1]
    AluOp.apply (.add 64) [D.c.base (.result x),f] = dest D x t j := by
  cases x with
  | q => exact h.query_dest hj
  | k | v => exact h.kv_dest (by decide) live

theorem Active.first_dest (h : Active D x t) (live : row t 0 < left D x t) :
    let e := AluOp.apply (.madLo 64) [origin D x t,width D.c x,bias D x t]
    let f := AluOp.apply (.shl 64) [e,1]
    AluOp.apply (.add 64) [D.c.base (.result x),f] = dest D x t 0 := by
  have zero : spacing x 0 = 0 := by cases x <;> rfl
  simpa only [zero,Nat.add_zero] using h.destination (j:=0) (by decide) live

theorem Active.advance (h : Active D x t) (hj : j < 16) :
    AluOp.apply (.add 64) [origin D x t,spacing x j] = origin D x t + spacing x j :=
  h.row_step hj

theorem Outputs.of_lower (a : Outputs D x t u v b)
    (keep : ∀ i < stop x, b'.lookup i = b.lookup i) : Outputs D x t u v b' := by
  refine ⟨?_,?_⟩
  · have low : ∀ z ∈ outputRegs D x t, z.1 < stop x := by
      cases x <;> simp [outputRegs,stop,outputReg]
    have move {xs : Regs} (k : Keeps b xs) (h : ∀ z ∈ xs, z.1 < stop x) : Keeps b' xs := by
      induction xs with
      | nil => exact True.intro
      | cons z zs ih =>
        exact ⟨(keep _ (h _ (.head _))).trans k.1,ih k.2 (fun w hw => h w (.tail _ hw))⟩
    exact move a.keep low
  intro j hj hj' i hi
  rw [keep _ (by cases x <;> simp only [channel,outputReg,stop,reduceCtorEq,↓reduceIte] <;> omega)]
  exact a.loaded j hj hj' i hi

theorem Outputs.set (a : Outputs D x t u v b) {i w : Nat} (hi : stop x ≤ i) :
    Outputs D x t u v ((i,w)::b) := by
  apply a.of_lower
  intro j hj
  simp only [List.lookup_cons,show (j == i) = false by simpa using (hj.trans_le hi).ne]

theorem Outputs.lookups (a : Outputs D x t u v b) :
    b.lookup (outputReg x 569 527) = some (bias D x t) ∧
    b.lookup (outputReg x 566 525) = some (origin D x t) ∧
    b.lookup (outputReg x 565 524) = some (left D x t) ∧
    b.lookup (outputReg x 443 402) = some (gather t 0) ∧
    b.lookup (outputReg x 437 396) = some (column t) ∧
    b.lookup (outputReg x 426 387) = some (tid t/16) ∧
    b.lookup 10 = some (D.c.base (.result x)) ∧ b.lookup 9 = some 128 ∧
    b.lookup 7 = some (width D.c x) := by
  have k := a.keep
  exact ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,k.2.2.2.2.1,k.2.2.2.2.2.1,
    k.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2.2.1⟩

def destinationSrc (d : Nat) : List (Src Reg) := [.reg d,.reg (d+1),.reg (d+2),.reg (d+3)]

def vectorValues (u : Nat → Told) (v : Nat → Pick) (j : Nat) :=
  [pending u v j 0,pending u v j 1,pending u v j 2,pending u v j 3]

theorem Outputs.values (a : Outputs D x t u v b) (hj : 0 < j) (hi : j < 16) :
    vals 0 b (destinationSrc (channel x+8*(j-1))) = some (vectorValues u v j) := by
  have first := a.loaded j hj hi 0 (by decide)
  rw [Nat.add_zero] at first
  simp only [vals,destinationSrc,opd,first,a.loaded j hj hi 1 (by decide),
    a.loaded j hj hi 2 (by decide),a.loaded j hj hi 3 (by decide),vectorValues]

end Lachesis.Backward.Post
