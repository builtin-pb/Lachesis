import Kernels.MegaMoe.Full
import Kernels.MegaMoe.Foot

/-! # Only a barrier's line touches a barrier's word -/

namespace Lachesis.MegaMoe
open Front Warp

variable {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}

/-- No barrier's word. -/
def NB (l : Loc) : Prop := ∀ c b, l ≠ .bar c b

theorem footB (h : Setup k d C) (hl : line s.pc = (g, i)) (hb : barI i = false) (hv : Valid (env k d t) s r z) : Lies (env k d t) s (i.maskAt (env k d t) s) NB r :=
  (foot_of h hl (fun l hl c b e => by subst e; cases hl) (by simp [hb]) (fun _ _ => nofun) (fun _ => nofun) (fun _ => nofun) (fun _ => nofun) hv).lies
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.footB
