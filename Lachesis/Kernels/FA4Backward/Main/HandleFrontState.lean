import Kernels.FA4Backward.Main.HandleFrontRegs
import Kernels.FA4Backward.Main.HandleFrontTape
import Kernels.FA4Backward.Main.HandleFrontSites

/-! # Control and shared addresses at the first disputed handle

No assumption is made on register 654, the completion of any later
meeting, or even the success of the remaining instructions. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script Warp Lachesis.Flow

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : Nat → Nat} {n i j : Nat}

theorem before_load (h : Active D t) (hw : warp t = 12)
    (prev : Earlier H t (front D t) pos (front D t).length) (mono : StrictMono pos)
    (x : Tape (S.prog.env t) ((H.runs t).take n))
    (endAt : pos (front D t).length = n) (len : n ≤ (H.runs t).length) :
    (x.st n).pc = 763 ∧ Addresses t (x.st n) := by
  let b := (granted D t).length
  have sub : b < (front D t).length := (barrier_index D t).1
  have room := (mono sub).trans_eq endAt
  obtain ⟨start,base32,role⟩ := prev.reached mono h hw x endAt len
  have link : pos 3 + 1 ≤ pos b :=
    mono (by simp [b,granted,prologue,headerActs] <;> omega)
  have advance (i : Nat) (lo : pos 3+1 ≤ i) (hi : i ≤ pos b) :
      Addresses t (x.st i) ∧ Route (x.st i) := by
    induction i,lo using Nat.le_induction with
    | base => exact ⟨Addresses.start start base32 role,.inl ⟨by omega,by omega⟩⟩
    | succ i lo ih =>
      have small : i < pos b := hi
      obtain ⟨r,hr,v,q⟩ := prev.line x endAt len (small.trans room)
      obtain ⟨a,path⟩ := ih small.le
      exact a.step h path (prev.before_bar mono h hw v hr small) v q
  have address := (advance _ link le_rfl).1
  have atB : (front D t)[b]? = some (.barrier t 762 5 416 true) :=
    (barrier_index D t).2
  obtain ⟨m,r,hr,hs,_,ok⟩ := prev.seen b sub _ atB
  have v := (prev.valid x endAt hr room).1
  obtain ⟨_,meet⟩ := Checks.head hs.2
  have next := Addresses.barrier h address (offered v meet) v ok
  have last : pos b + 1 = n := by
    by_contra ne
    have lt : pos b + 1 < n := by omega
    obtain ⟨q,hq,qstep,_⟩ := prev.line x endAt len lt
    rcases prev.cover _ (lt.trans_eq endAt.symm) _ hq with quiet | ⟨u,hu,line⟩
    · exact nonquiet h qstep next.1 next.2.window quiet
    have le : u ≤ b := by
      simp only [front,List.length_append,List.length_singleton] at hu
      exact Nat.le_of_lt_succ hu
    have back := mono.monotone le
    omega
  rw [last] at next
  exact next

theorem Cut.continuation (c : Cut D H t n) (h : Active D t) :
    ∃ s z : State, s.pc = 764 ∧ Knows s (sharedRegs t) ∧
      Issues (S.prog.env t) s ((H.runs t).drop (n+1)) z := by
  obtain ⟨x,y,z,v,step,tail⟩ := c.tape
  obtain ⟨pos,mono,endAt,prev⟩ := c.prior
  obtain ⟨_,hit⟩ := c.read
  obtain ⟨pc,address⟩ := before_load h c.issuer prev mono x endAt
    (List.getElem?_eq_some_iff.mp hit).1.le
  obtain ⟨after,regs⟩ := Addresses.handle h address pc step rfl
  exact ⟨y,z,after,regs,tail⟩

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.Cut.continuation
