import Kernels.FA4SplitContext.WidthCursor

/-! # The three visible broadcasts determine the actual dispatcher registers -/
namespace Lachesis.FA4SplitContext.Tile.Width
open Front Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {z : State} {j pc m : Nat} {rs : Regs}

theorem broadcast (C : Copy H t z) (F : Frame H)
    {x q val : Nat} {src : Src Reg}
    (prev : Cursor H t z j pc m rs)
    (hp : Nat.blt pc 744 = true)
    (hc : forward.line pc = (none,.shfl .idx x q src (.imm 0) (.imm 31) (.imm full)))
    (operand : opd 0 rs src = some val) (small : val < 2^32)
    (lim : m < 3) (site : (setupTable (t.2.2.val/32)).site m = pc)
    (value : (setupTable (t.2.2.val/32)).value m = fun _ => val) :
    Cursor H t z (j+1) (pc+1) (m+1) ((q,1)::(x,val)::rs) := by
  have lt := Nat.blt_eq.mp hp
  have text := Tile.text H C.ht
  let env := S.prog.env t
  let op : Instr Reg := .shfl .idx x q src (.imm 0) (.imm 31) (.imm full)
  obtain ⟨s,r,y,hs,⟨u,d,h⟩,hr,vis,tail⟩ := advance C prev (.inl lt) (op:=op)
    ((text.code (Nat.blt_eq.mpr (by omega : pc < 5309))).trans (congrArg some hc))
  let after := (u.ins 0).map fun o => (s.set x o.arg).set q 1
  have step : Instr.step env s u d op = meetStep env s op val false u d [] after := by
    change ((s.val env src).bind fun _ => _) = _
    have source : ∀ w : Fin 32, shflSrc .idx w 0 31 = (0,true) := by decide +kernel
    rw [show s.val env src = some val from hs.kn.opd text operand]
    simp only [TState.val,Option.bind_some,Option.bind_eq_bind,
      source,Nat.mod_eq_of_lt small]
    rfl
  rw [step] at h
  simp only [meetStep,show op.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv env s full val u.ins) := by
    rw [← h.1]
    cases MeetOk s u.ins <;> cases after <;> rfl
  have report : W15.Report env m pc (fun _ => val) r := by
    refine ⟨u.ins,?_,?_⟩
    · rw [head]
      simp only [meetEv,hs.pc,hs.mt]
    rw [← h.1]
    cases ok : MeetOk s u.ins
    · refine .inr ⟨?_,fun agree => Bool.false_ne_true (ok.symm.trans (agree.site hs.pc))⟩
      simp only [StepOut.fail,meetEv,hs.pc,hs.mt]
      rfl
    refine .inl ⟨.weak,u.own 1,?_⟩
    rw [← hs.mt]
    cases after <;> rfl
  have bound : m < setupCount (t.2.2.val/32) := by unfold setupCount; split <;> omega
  have sel := W15.selected F (setupPaths H) bound t C.ht rfl rfl
  rw [site,value] at sel
  have got := W15.reply F C.ht sel hr report vis _ _ u.ins head
  have compatible : Compatible pc (fun _ => val) u.ins :=
    fun n _ hn => Option.some.inj (hn.symm.trans (got n))
  have success : after = some ((s.set x val).set q 1) := by simp [after,got]
  rw [compatible.site hs.pc,if_pos rfl,success] at h
  refine ⟨y,?_,tail⟩
  rw [← h.2]
  exact ⟨hs.next.pc,congrArg (· + 1) hs.mt,((hs.set _ _).set _ _).kn,trivial⟩

end Lachesis.FA4SplitContext.Tile.Width
#print axioms Lachesis.FA4SplitContext.Tile.Width.broadcast
