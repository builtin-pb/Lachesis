import Kernels.FA4SplitContext.CombineBranches
import Kernels.FA4SplitContext.CombineLayout
import Proofs.Kit.Separate

/-! # The asynchronous reads of partials

Both widths in combine issue one global source read and an exact copy to
shared memory. The vector-copy address is based on the request's packed
query index. Each candidate advances the base by a whole split stride.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow

variable {L Q T : Type} {e : Env Nat L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m W d : Nat} {b : Regs} {q : Q}

/-- The source stays a free read in the thread walk. Its value comes
from the execution graph. -/
def copiedBytes (src dst : List L) (v : Val) : StepOut L :=
  ⟨[[.issue .cpAsync]], [[⟨src,.read .weak (.feed .src) v⟩,⟨dst,.copy 0⟩]]⟩

theorem address {x y r w : Nat} {k : Int}
    (h : b.lookup r = some x) (eq : (x : Int)+k = y) (fits : y < 2^w) :
    opd W b (.disp r w k) = some y := by
  rw [opd,h]
  change some (ofInt w ((x : Int)+k)) = some y
  rw [ofInt_add eq fits]

variable (code : OfText e combine.line 567 W)
include code in
theorem copy_step {pc width x y : Nat} {a z : Src Nat} {src dst : List L}
    (hp : Nat.blt pc 567 = true)
    (line : combine.line pc = (none,.cpAsync z a width (.imm width)))
    (size : width = 4 ∨ width = 16)
    (ha : opd W b a = some x) (hz : opd W b z = some y)
    (read : e.bytes (.sp .global) width width x = some src)
    (write : e.bytes (.sp .shared) width width y = some dst)
    (next : ∀ v, ∃ tg q', P.does m q (copiedBytes src dst v) tg m q' ∧
      Go e Ok P K n (pc+1) m b q') :
    Go e Ok P K (n+1) pc m b q := by
  have step (s : State) (hs : At K s pc m b) (u : Told) (p : Pick) :
      Instr.step e s u p (.cpAsync z a width (.imm width)) =
        some (copiedBytes src dst (u.unit 0 0),s.adv) := by
    have ht : dst.take width = dst := List.take_of_length_le (Env.bytes_get write).1.le
    have hv := hs.kn.opd code ha
    have hw := hs.kn.opd code hz
    have imm : s.val e (.imm width) = some width := rfl
    have small : width < 4294967296 := by omega
    have nz : width ≠ 0 := by omega
    simp [Instr.step,imm,Nat.mod_eq_of_lt small,nz,guard,hv,hw,read,write,ht,copiedBytes]
  refine Go.step code hp line (fun s hs => ⟨.all,.all,_,_,step s hs _ _⟩) ?_
  rintro s r s' hs ⟨u,p,done⟩ _
  rw [step s hs] at done
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
  obtain ⟨tg,q',act,go⟩ := next (u.unit 0 0)
  refine .inl ⟨tg,q',pc+1,b,K,?_,?_,?_⟩
  · rw [hs.next.mt]; exact act
  · rw [hs.next.mt]; exact hs.next
  · rw [hs.next.mt]; exact go

/-- The address made at C257 plus the lane's column and split displacement.
The initial three candidates use the same expression with constant s. -/
theorem vector_address (c : FA4SplitContext.Call) (r h l s : Nat) :
    (c.base .part + (128*h + r*2048)*4) + (2048*c.queries*s + 4*l)*4 =
      c.base .part + 4*c.vector r h (4*l) s := by
  unfold FA4SplitContext.Call.vector
  ring

theorem log_address (c : FA4SplitContext.Call) (b i h s : Nat) :
    c.base .logs + ((c.queries*h + (16*c.queries*s + c.q b)) + i)*4 =
      c.base .logs + 4*c.logIndex (c.q b+i) h s := by
  unfold FA4SplitContext.Call.logIndex
  ring

end Lachesis.FA4SplitContext.Combine
