import Kernels.MegaMoe.HandFoot

/-! # Only the allocation and the free touch the word of a pair's allocators -/

namespace Lachesis.MegaMoe.Al
open Front Warp

variable {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}

/-- No allocator's word. -/
def NB (l : Loc) : Prop := ∀ c n, l ≠ .alloc c n

theorem named : ∀ l, Addressed l → NB l := fun l hl c n e => by subst e; cases hl
theorem footB (h : Setup k d C) (hl : line s.pc = (g, i)) (hb : takes i = false) (hv : Valid (env k d t) s r z) : Lies (env k d t) s (i.maskAt (env k d t) s) NB r :=
  (foot_of h hl named (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun) (by simp [hb]) (fun _ => nofun) hv).lies
end Lachesis.MegaMoe.Al
#print axioms Lachesis.MegaMoe.Al.footB
