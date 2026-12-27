import Kernels.AllReduce.Push.Turn
import Kernels.AllReduce.Poll.Read

/-! # The address test in front of a send

Subtracting the buffer pointer recovers the wrapped offset. The comparison is with the last possible beginning of a vector in the three buffers. Even an arbitrary turn therefore gives a store inside those buffers or no store at all. -/

namespace Lachesis.AllReduce.Push
open Front Lachesis.Flow

theorem displaced {x y z : Nat} (eq : (x : Int) + y = z) (lt : z < 2^64) :
    some (ofInt 64 ((x : Int) + y)) = some z := congrArg some (ofInt_add eq lt)

theorem add64 (x y : Nat) : AluOp.apply (.add 64) [x,y] = (x+y)%2^64 := rfl

theorem more (x y z : Nat) :
    AluOp.apply (.add 64) [(x+y)%2^64,z] = (x+(y+z))%2^64 := by
  rw [add64,Nat.mod_add_mod,Nat.add_assoc]

theorem offset (x y : Nat) :
    AluOp.apply (.sub 64) [(x+y)%2^64,x] = y%2^64 := by
  rw [a_sub]
  unfold ofInt
  omega

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x y u i : Nat}
    {T : Track (S.prog.env t) (Follows (S := S) t.1)}

theorem lastStart (H : History S C) :
    AluOp.apply (.add 64) [3*C.size,18446744073709551600] = 3*C.size-16 := by
  have := H.contract.room
  rw [add64]
  omega

theorem outside (H : History S C) {o : Nat} (lt : o < 2^64) :
    AluOp.apply (.setp .gt 64 false) [o,3*C.size-16] = ind (¬o+16 ≤ 3*C.size) := by
  have := H.contract.room
  rw [a_gtu,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega)]
  have eq : 3*C.size-16 < o ↔ ¬o+16 ≤ 3*C.size := by omega
  simp only [ind,eq]

theorem guarded {a m b o : Nat} {as : List (Src Reg)} {xs : List Nat}
    {rs : Actions} {s : Regs} {pc z : Nat} {v : Src Reg}
    (H : History S C) (h : OfText (S.prog.env t) text.line Site.pushEnd 0)
    (g : Region S.launches[t.1] a m b (3*C.size)) (ho : o+16 ≤ 3*C.size)
    (p : T.Walk i z pc 0 s rs) (hp : Nat.blt pc Site.pushEnd = true)
    (hc : text.line pc = (none,.st (.strong .relaxed .sys) (.sp .global) 4 v as))
    (ha : opd 0 s v = some (b+o)) (hv : vals 0 s as = some xs) (hl : as.length = 4) :
    T.Walk i (z+1) (pc+1) 0 s (rs ++ [(z,if (b+o)%16 = 0 then
      writeVec (heapVec t.1.val a o 4 4) (.strong .relaxed .sys) 4 xs else .fail ⟨[],[]⟩)]) := by
  split
  next al =>
    exact p.put h hp hc ha hv (by rw [hl]; exact H.elems_heap t (.inl rfl) g (by decide) al ho)
  next al =>
    have mem : (S.prog.env t).elems (.sp .global) 4 as.length (b+o) = none := by
      rw [hl,Env.elems,H.misaligned t (k := 4*4) al]
      rfl
    obtain ⟨c,hr,hz⟩ := Poll.broken p h hp hc (by
      intro s kn u c
      rw [Instr.step,kn.opd h ha]
      simp only [Option.bind_eq_bind,Option.bind_some,mem,Option.bind_none])
    refine ⟨p.path.act (p.live h hp) hr,?_⟩
    rw [hz]
    exact p.here.next

end Lachesis.AllReduce.Push
