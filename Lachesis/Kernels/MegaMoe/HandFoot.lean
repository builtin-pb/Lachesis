import Kernels.MegaMoe.BarFoot

/-! # Only the allocation's line touches the byte of the hand-over -/

namespace Lachesis.MegaMoe.Hd
open Front Warp

variable {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}

/-- No byte of a hand-over. -/
def NB (l : Loc) : Prop := ∀ c, l ≠ .hand c

theorem named : ∀ l, Addressed l → NB l := fun l hl c e => by subst e; cases hl
theorem footB (h : Setup k d C) (hl : line s.pc = (g, i)) (hb : grants i = false) (hv : Valid (env k d t) s r z) : Lies (env k d t) s (i.maskAt (env k d t) s) NB r :=
  (foot_of h hl named (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun) (by simp [hb]) hv).lies
end Lachesis.MegaMoe.Hd
#print axioms Lachesis.MegaMoe.Hd.footB
