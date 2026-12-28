import Kernels.FA4SplitContext.FSeed

/-! # Forward base and warp ID in the issued register state -/
namespace Lachesis.FA4SplitContext.Tile.Seed
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {n j pc k m : Nat} {y : Ev Location} {rs : Regs}

theorem broadcast (H : History c S p f a) (ht : t.1.val = 1) {d : H.E}
    (ev : H.X.ev d = .own t (t,n) k y) (use : ∀ r, (H.runs t)[n]? = some r → ¬ Quiet r)
    {x q val : Nat} {src : Src Reg} (F : Frame H)
    (prev : AtStep H t n j pc m rs)
    (hp : Nat.blt pc 5309 = true)
    (hc : forward.line pc = (none,.shfl .idx x q src (.imm 0) (.imm 31) (.imm full)))
    (operand : opd 0 rs src = some val) (small : val < 2^32)
    (lim : m < 3) (site : (setupTable (t.2.2.val/32)).site m = pc)
    (value : (setupTable (t.2.2.val/32)).value m = fun _ => val) :
    AtStep H t n (j+1) (pc+1) (m+1) ((q,1)::(x,val)::rs) := by
  let env := S.prog.env t
  let i : Instr Reg := .shfl .idx x q src (.imm 0) (.imm 31) (.imm full)
  let after := fun (s : State) (u : Told) => (u.ins 0).map fun o => (s.set x o.arg).set q 1
  have source : ∀ w : Fin 32, shflSrc .idx w 0 31 = (0,true) := by decide +kernel
  have step (s : State) (hs : At (fun _ => True) s pc m rs) (u : Told) (d : Pick) :
      Instr.step env s u d i = meetStep env s i val false u d [] (after s u) := by
    change ((s.val env src).bind fun _ => _) = _
    have arg : s.val env src = some val := hs.kn.opd (Tile.text H ht) operand
    rw [arg]
    simp only [TState.val,Option.bind_some,Option.bind_eq_bind,source,Nat.mod_eq_of_lt small]
    rfl
  refine before H ev use (op:=i) prev (((Tile.text H ht).code hp).trans (congrArg some hc))
    (fun s hs => ?_) ?_
  · refine ⟨.all,.all,?_⟩
    rw [step s hs]
    simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
      Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def]
    exact ⟨_,_,rfl⟩
  rintro s r z hs ⟨u,d,h⟩
  rw [step s hs] at h
  simp only [meetStep,show i.mask = some (.imm full) from rfl,show s.val env (.imm full) = some full from rfl,
    Option.bind_eq_bind,Option.bind_some,guard,allLanes,show full.testBit env.lane = true from allLanes _,↓reduceIte,Option.pure_def,
    show full % 2^32 = full from rfl,List.append_nil,Bool.and_true,Option.some.injEq,Prod.mk.injEq] at h
  have head : (r.own[0]?).bind (·[0]?) = some (meetEv env s full val u.ins) := by
    rw [← h.1]
    cases a : MeetOk s u.ins <;> cases b : after s u <;> rfl
  have shape : (exchange env pc (fun _ => val)).shape m r := by
    refine ⟨s,u,hs.pc,hs.mt,?_⟩
    rw [← h.1]
    cases a : MeetOk s u.ins
    · exact .inr (.inr ⟨rfl,rfl⟩)
    cases ha : after s u
    · refine .inr (.inl ⟨rfl,0,?_⟩)
      cases hx : u.ins 0
      · rfl
      simp [after,hx] at ha
    · exact .inl rfl
  constructor
  · obtain ⟨_,_,_,_,h⟩ := shape
    rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [Quiet,StepOut.fail,syncEvs,meetEv,env,History.meet,Ev.fp]
  intro hr vis
  have bound : m < setupCount (t.2.2.val/32) := by unfold setupCount; split <;> omega
  have sel := W15.selected F (setupPaths H) bound t ht rfl rfl
  rw [site,value] at sel
  have got := W15.reply F ht sel hr (.of_weak (reported shape)) vis _ _ u.ins head
  have compatible : Compatible pc (fun _ => val) u.ins :=
    fun j _ hj => Option.some.inj (hj.symm.trans (got j))
  have success : after s u = some ((s.set x val).set q 1) := by simp [after,got]
  rw [compatible.site hs.pc,if_pos rfl,success] at h
  rw [← h.2]
  exact ⟨hs.next.pc,congrArg (· + 1) hs.mt,((hs.set _ _).set _ _).kn,trivial⟩

end Lachesis.FA4SplitContext.Tile.Seed
