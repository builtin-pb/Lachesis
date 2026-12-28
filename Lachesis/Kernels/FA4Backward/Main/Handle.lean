import Kernels.FA4Backward.Main.Meeting

/-! # Tensor Memory handle reload

The shared word at array offset 288 supplies only the base operand of
the free. Record a disputed return just like any other control input.
Consequently reaching the free through this walk requires a read of
zero, including for lanes which merely join the deallocation. -/

namespace Lachesis.Backward.Main
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t : S.Thread} {n m : Nat} {b : Regs}
    {f : List Act} {K : State → Prop} {log : List Record} {done : List Record → Prop}

theorem handle (h : Active D t) (ha : b.lookup 32 = some (base t))
    (cont : (script t done).Walk t K n 764 m ((654,0)::b) f (handleRead t (.num 0)::log)) :
    (script t done).Walk t K (n+1) 763 m b (.handle::f) log := by
  have addr : opd (block t%2*PTX.ctaSharedWindow) b (.disp 32 32 288) = some (base t+288) := by
    rw [opd,ha]
    exact congrArg some (ofInt_add (a:=base t) (j:=288) (by omega) (h.shared_lt (p:=288) (by decide)))
  refine Script.load h.text rfl rfl addr (h.shared_elems (k:=4) (n:=1)
    (by decide) (by decide) rfl rfl) rfl (fun u => ⟨u.own 0,rfl⟩) ?_
  intro u v yes
  change handleRead t (u.own 0) = handleRead t (.num 0) at yes
  change (script t done).Walk t K n 764 m ((654,(u.own 0).loaded 4 (v.num 0))::b) f
    (handleRead t (u.own 0)::log)
  have ok : u.own 0 = .num 0 := by simpa [handleRead] using yes
  rw [ok]
  exact cont

end Lachesis.Backward.Main
#print axioms Lachesis.Backward.Main.handle
