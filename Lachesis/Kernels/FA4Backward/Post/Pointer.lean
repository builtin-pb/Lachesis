import Kernels.FA4Backward.Post.Packets
import Kernels.FA4Backward.Post.Permute

/-! # Resolve the address of one live output and place the column branch -/

namespace Lachesis.Backward.Post
open Front Setup Script Lachesis.Flow
variable {S : Launches} {D : Setup S} {x : Grad} {t : S.Thread}
  {u : Nat → Told} {v : Nat → Pick} {b : Regs} {f : List Act} {l : List Record}
  {endLog : List Record → Prop} {line : Nat → Flow.Line} {N pc n j d m : Nat}

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem AddressCode.run (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : AddressCode x line j pc d) (space : pc+4 ≤ N)
    (lt : stop x ≤ d) (hi : j < 16) (live : Post.row t j < left D x t)
    (a : Outputs D x t u v b) (zero : b.lookup (d+2) = some 0)
    (cont : ∀ b', Outputs D x t u v b' → b'.lookup (d+2) = some 0 →
      b'.lookup (d+6) = some (dest D x t j) →
      (script D x t endLog).Walk t (fun _ => True) n (pc+4) m b' f l) :
    (script D x t endLog).Walk t (fun _ => True) (n+4) pc m b f l := by
  obtain ⟨bias',o,_,_,_,_,out,_,size⟩ := a.lookups
  have low : outputReg x 569 527 < d ∧ 10 < d := by
    cases x <;> simp only [stop,outputReg,reduceCtorEq,↓reduceIte] at lt ⊢ <;> omega
  let e := AluOp.apply (.madLo 64) [origin D x t+spacing x j,width D.c x,bias D x t]
  let s := AluOp.apply (.shl 64) [e,1]
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.step
    (ns:=[origin D x t,spacing x j]) (by simp [vals,opd,o]) rfl rfl (h.advance hi) ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.mad
    (ns:=[origin D x t+spacing x j,width D.c x,bias D x t]) (w:=e) ?_ rfl rfl rfl ?_
  · simp only [vals,opd,lookup_low (show 7 < d+3 by omega),
      lookup_low (show outputReg x 569 527 < d+3 by omega),size,bias']
    simp
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.shl (ns:=[e,1])
    (w:=s) (by simp [vals,opd]) rfl rfl rfl ?_
  refine Go.alu tx (Nat.blt_eq.mpr (by omega)) code.addr
    (ns:=[D.c.base (.result x),s]) ?_ rfl rfl (h.destination hi live) ?_
  · simp only [vals,opd,lookup_low (show 10 < d+5 by omega),lookup_low (show 10 < d+4 by omega),
      lookup_low (show 10 < d+3 by omega),out]
    simp
  apply cont
  · exact (((a.set (by omega)).set (by omega)).set (by omega)).set (by omega)
  · rw [lookup_low (by omega),lookup_low (by omega),lookup_low (by omega),lookup_low (by omega),zero]
  simp

theorem Packet.pointer (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (code : Packet x line j pc d) (space : pc+10 ≤ N)
    (lt : stop x ≤ d) (hi : j < 16) (live : Post.row t j < left D x t)
    (a : Outputs D x t u v b) (zero : b.lookup (d+2) = some 0)
    (cont : ∀ b', Outputs D x t u v b' → b'.lookup (d+6) = some (dest D x t j) →
      (script D x t endLog).Walk t (fun _ => True) n (pc+9) m b' f l) :
    (script D x t endLog).Walk t (fun _ => True) (n+5) (pc+4) m b f l := by
  rcases code.whereGuard with ⟨guard,steps⟩|⟨steps,guard⟩
  · refine Go.past tx (Nat.blt_eq.mpr (by omega)) guard zero rfl ?_
    exact steps.run h tx (by omega) lt hi live a zero (fun z hz _ addr => cont z hz addr)
  refine steps.run h tx (by omega) lt hi live a zero ?_
  intro z hz eq addr
  exact Go.past tx (Nat.blt_eq.mpr (by omega)) guard eq rfl (cont z hz addr)

theorem place (h : Active D x t) (tx : OfText (S.prog.env t) line N 0)
    (step : line pc = (none,.st .weak (.sp .global) 4 (.disp d 64 0)
      (destinationSrc (channel x+8*(j-1)))))
    (room : pc < N) (pos : 0 < j) (hi : j < 16) (live : Post.row t j < left D x t)
    (a : Outputs D x t u v b) (addr : b.lookup d = some (dest D x t j))
    (cont : (script D x t endLog).Walk t (fun _ => True) n (pc+1) m b f
      (stored D x t j (vectorValues u v j) :: l)) :
    (script D x t endLog).Walk t (fun _ => True) (n+1) pc m b (.store j :: f) l := by
  refine Script.store tx (Nat.blt_eq.mpr room) step (addr:=dest D x t j) ?_
    (a.values pos hi) ((h.dest_access live).elems (w:=4) (n:=4) t (.inl rfl))
    rfl ⟨hi,live,_,rfl⟩ cont
  simp only [opd,addr]
  exact congrArg some (ofInt_add (by simp) (h.dest_access live).lt)

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.Packet.pointer
