import Kernels.AllReduce.Ring.Prior
import Kernels.AllReduce.History

/-! # What block zero writes for the next call

At the end of the norm, the turn gets an unsigned division by three by way of multiplication high. The two new lengths use a signed remainder on a positive row count. -/

namespace Lachesis.AllReduce
open Front

namespace Launch
variable {C : Calls} {k j r n : Nat} {g : Launched}

private theorem split_fields (a o : Nat) :
    bits (a.field o 8) 0 32 = a.field o 4 ∧ bits (a.field o 8) 32 32 = a.field (o+4) 4 := by
  unfold bits Nat.field
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize a / 256^o = x
  omega

/-- The two fields loaded together into register 412, split by the unpack at PC 402. -/
theorem unpack_shape (h : Launch C k j r n g) :
    bits ((g.ℓ.arg 0).field 584 8) 0 32 = n ∧ bits ((g.ℓ.arg 0).field 584 8) 32 32 = 7168 := by
  have hs := split_fields (g.ℓ.arg 0) 584
  exact ⟨hs.1.trans h.shape.1, hs.2.trans h.shape.2⟩

end Launch

private theorem turn_next (x : Nat) (hx : x < 3) :
    let a := AluOp.apply (.add 32) [x,1]
    let p := AluOp.apply (.mulHi 32 false) [a,2863311531]
    let q := AluOp.apply (.shr 32 false) [p,1]
    AluOp.apply (.sub 32) [a,AluOp.apply (.mulLo 32) [q,3]] = (x+1)%3 := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl <;> decide

private theorem round_rows (n : Nat) (hn : n ≤ 2048) :
    let u := AluOp.apply (.add 32) [n,8]
    let v := AluOp.apply (.add 32) [u,4294967295]
    let w := AluOp.apply (.rem 32 true) [v,8]
    AluOp.apply (.sub 32) [v,w] = (n+7)/8*8 := by
  have eq : AluOp.apply (.add 32) [AluOp.apply (.add 32) [n,8],4294967295] = n+7 := by
    simp only [AluOp.apply]; omega
  have rem : AluOp.apply (.rem 32 true) [n+7,8] = (n+7)%8 := by
    change ofInt 32 ((toInt 32 (n+7)).tmod 8) = _
    rw [toInt,Nat.mod_eq_of_lt (by omega : n+7 < 2^32),ite_eq_left (by omega)]
    change ofInt 32 (↑((n+7)%8)) = _
    unfold ofInt
    omega
  dsimp only
  rw [eq,rem]
  simp only [AluOp.apply,ofInt]
  omega

theorem History.update {S : Launches} {C : Calls} (H : History S C) {j n : Nat}
    (row : C.rows[j]? = some n) (x1 x3 : Nat) :
    let turn := (C.prior j).turn
    let r35 := AluOp.apply (.pack 32) [C.size,x3]
    let r36 := AluOp.apply (.pack 32) [turn,x1]
    let r420 := AluOp.apply (.add 32) [n,8]
    let r421 := AluOp.apply (.add 32) [r420,4294967295]
    let r422 := AluOp.apply (.shl 32) [7168,1]
    let r423 := AluOp.apply (.add 32) [turn,1]
    let r424 := AluOp.apply (.mulHi 32 false) [r423,2863311531]
    let r425 := AluOp.apply (.shr 32 false) [r424,1]
    let r426 := AluOp.apply (.mulLo 32) [r425,3]
    let r427 := AluOp.apply (.sub 32) [r423,r426]
    let r428 := bits r36 0 32
    let r430 := bits r35 0 32
    let r432 := AluOp.apply (.rem 32 true) [r421,8]
    let r433 := AluOp.apply (.sub 32) [r421,r432]
    let r434 := AluOp.apply (.mulLo 32) [r422,r433]
    let r435 := AluOp.apply (.mulLo 32) [r422,n]
    [r427,r428,r430,2,r434,r435,0,0,0] = words (C.prior (j+1)) := by
  have bound := (H.contract.rows _ (List.mem_of_getElem? row)).2
  have turn := C.prior_turn H.contract.turns.1 (Nat.le_of_lt (List.getElem?_eq_some_iff.mp row).1)
  have small : (C.prior j).turn < 3 := by rw [turn]; omega
  have low (x y : Nat) (lt : x < 2^32) : bits (AluOp.apply (.pack 32) [x,y]) 0 32 = x := by
    simp only [bits,AluOp.apply,cat]; omega
  have size : C.size < 2^32 := H.contract.room.2.2
  dsimp only
  rw [turn_next _ small, low _ _ (by omega),low _ _ size,round_rows n bound,
    show AluOp.apply (.shl 32) [7168,1] = 14336 from rfl,turn,C.prior_words row]
  simp only [AluOp.apply, List.cons.injEq, and_true, true_and]
  repeat' first | constructor | omega

end Lachesis.AllReduce
