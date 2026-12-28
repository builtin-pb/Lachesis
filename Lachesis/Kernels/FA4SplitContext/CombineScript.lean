import Kernels.FA4SplitContext.CombineCopies
import Kernels.FA4SplitContext.PreparePlan

/-! # Observable steps of combine

The arithmetic is silent. Each copy has one record, with a read and a
dependent copy. It receives no immediate reply. The shared load after
its wait is the first consumer that needs a value in a register.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

variable {L : Type} {e : Env Reg L} {n m pc W : Nat} {b : Regs} {tail : List (Entry L)}

def transfer (pc : Nat) (src dst : List L) : Entry L where
  pc := pc
  shape _ r := ∃ v, r = copiedBytes src dst v

def commit (pc : Nat) : Entry L where
  pc := pc
  shape _ r := r = ⟨[[.commitGroup false]],[]⟩

def drain (pc k : Nat) : Entry L where
  pc := pc
  shape _ r := r = ⟨[[.asyncWait (.group false k)]],[]⟩

variable (text : OfText e combine.line 567 W)
include text

theorem close_group (hp : Nat.blt pc 567 = true) (hc : combine.line pc = (none,.groupCommit false))
    (next : Walk e n (pc+1) m b tail) : Walk e (n+1) pc m b (commit pc :: tail) := by
  refine act text hp hc (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨_,_,h⟩
  cases h
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

theorem wait_group {k : Nat} (hp : Nat.blt pc 567 = true)
    (hc : combine.line pc = (none,.asyncWait (.group false k)))
    (next : Walk e n (pc+1) m b tail) : Walk e (n+1) pc m b (drain pc k :: tail) := by
  refine act text hp hc (fun _ _ => ⟨.all,.all,_,_,rfl⟩) ?_
  rintro s r z hs ⟨_,_,h⟩
  cases h
  exact ⟨rfl,fun _ => ⟨_,_,hs.next,next⟩⟩

end Lachesis.FA4SplitContext.Combine
