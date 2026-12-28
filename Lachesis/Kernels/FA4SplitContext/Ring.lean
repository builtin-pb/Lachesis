import Kernels.FA4SplitContext.PArithmetic

/-! # Four alternating K,V buffers in the forward path

Number updates in issue order, two per 64-key block. At issue j
the empty word is tested for the opposite of the full phase. -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow

def emptyOff (j : Nat) := 64+8*(j%4)
def fullOff (j : Nat) := 32+8*(j%4)
def producer (j : Nat) := (j/4+1)%2
def consumer (j : Nat) := (j/4)%2

theorem empty_addr (j : Nat) :
    let a := AluOp.apply (.shl 32) [j%4,3]
    let b := AluOp.apply (.add 32) [1024,a]
    AluOp.apply (.add 32) [b,64] = 1024 + emptyOff j := by
  have h := Nat.mod_lt j (by decide : 0 < 4)
  dsimp only [emptyOff]
  generalize j%4 = k at *
  interval_cases k <;> rfl

theorem rotate (j : Nat) :
    let a := AluOp.apply (.add 32) [j%4,1]
    let t := AluOp.apply (.setp .eq 32 false) [a,4]
    let flip := AluOp.apply .selp [1,0,t]
    AluOp.apply .selp [0,a,t] = (j+1)%4 ∧
    AluOp.apply (.xor 32) [producer j,flip] = producer (j+1) ∧
    AluOp.apply (.xor 32) [consumer j,flip] = consumer (j+1) := by
  dsimp only [producer,consumer]
  have h (k : Nat) (hk : k < 8) (eq : j%8 = k) :=
    show j%4 = k%4 ∧ (j+1)%4 = (k+1)%4 ∧ (j/4+1)%2 = (k/4+1)%2 ∧
      ((j+1)/4+1)%2 = ((k+1)/4+1)%2 ∧ (j/4)%2 = (k/4)%2 ∧
      ((j+1)/4)%2 = ((k+1)/4)%2 by omega
  obtain ⟨a,b,c,d,e,f⟩ := h _ (Nat.mod_lt j (by decide)) rfl
  rw [a,b,c,d,e,f]
  generalize hx : j%8 = k
  have hk : k < 8 := by omega
  interval_cases k <;> decide +kernel

#print axioms rotate
end Lachesis.FA4SplitContext.Tile
