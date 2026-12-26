import Kernels.MegaMoe.Foot

/-! # Only the barriers' own lines touch the barriers' words -/

namespace Lachesis.MegaMoe.Odd
open Front Warp

variable {k : KLaunch} {d : KDecoded} {C : Call} {t : Thread k} {s z : TState Reg} {r : StepOut Loc} {g : Guard Reg} {i : Instr Reg}

/-- No meeting's word, and no barrier's. -/
def NM (l : Loc) : Prop := match l with | .meet .. | .bar .. | .cround .. => False | _ => True

/-- A barrier's line. -/
def own : Instr Reg → Bool | .bar .. | .cluArrive _ | .cluWait => true | _ => false

theorem foot (h : Setup k d C) (hl : line s.pc = (g, i)) (ho : own i = false) (hv : Valid (env k d t) s r z) : Lies (env k d t) s (i.maskAt (env k d t) s) NM r :=
  (foot_of h hl (fun l => by cases l <;> simp [Addressed, NM]) (fun e => by cases i <;> simp_all [own, barI, cluI]) (fun e => by cases i <;> simp_all [own, barI, cluI]) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial) hv).lies
end Lachesis.MegaMoe.Odd
#print axioms Lachesis.MegaMoe.Odd.foot
