import Kernels.MoeDispatch.Finish.Data

/-! # A shuffle from lane zero and a warp barrier

Keep the result in a separate register from the predicate. Even a
reply with no source determines the next state of the walk. -/

namespace Lachesis.Dispatch.Finish
open Front Lachesis.Flow
open AllReduce (VectorRead)

private def op : Instr Reg := .shfl .idx 496 497 (.reg 495) (.imm 0) (.imm 31) (.imm full)

private theorem missing (e : Env Reg Location) (s : State) (c : Pick) :
    (s.past e op c).regs = ((s.set 496 (c.num 0)).set 497 (c.num 1)).regs := by
  funext d
  by_cases h : d = 496
  · subst d; rfl
  by_cases k : d = 497
  · subst d; rfl
  simp [TState.past,op,Instr.dsts,TState.set,k,h]

theorem vote_small (n u : Nat) (a : VectorRead) : vote n u a < 2^32 := by
  unfold vote word ind
  split_ifs <;> decide

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S:=S) t.1 allow)}
    {i j m n r u : Nat} {b : Regs} {rs : Actions}

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem broadcast (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (allowMeet : AllowsMeet allow) (a : VectorRead)
    (p : T.Walk i j Site.lastWarp m ((495,vote n u a)::Send.args n r u) rs) :
    ∃ f c, T.Walk i (j+1) (Site.lastWarp+1) (m+1)
      ((496,(Bid.mk a f c).value)::Send.args n r u)
      (rs ++ [(j,shuffle (S:=S) t m (vote n u a) f)]) := by
  let x := vote n u a
  let v := offer (T.state j) x
  have hm : op.mask = some (.imm full) := rfl
  have src : shflSrc .idx (S.prog.env t).lane 0 31 = (0,true) := by simp [shflSrc]
  have read := p.here.kn.opd h (a:=.reg 495) (v:=vote n u a) rfl
  change (T.state j).regs 495 = some (vote n u a) at read
  have step (y : Told) (c : Pick) : Instr.step (S.prog.env t) (T.state j) y c op =
      meetStep (S.prog.env t) (T.state j) op x false y c []
        ((y.ins 0).map (fun o => ((T.state j).set 496 o.arg).set 497 1)) := by
    simp only [op,Instr.step,read,TState.val,Option.bind_eq_bind,Option.bind_some,src,
      Nat.mod_eq_of_lt (vote_small n u a)]
    rfl
  have ready : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (ballot (S:=S) t m Site.lastWarp x v,
        {((T.state j).set 496 x).set 497 1 with meets := (T.state j).meets+1}.adv) := by
    rw [step,show v.ins 0 = some ⟨(T.state j).pc,x⟩ from rfl,Option.map_some,
      meetStep_some (by rw [hm]; rfl) (names_full hm) (by unfold v; rw [meet_offer]; rfl),
      maskAt_full hm,sync p.here.mt p.here.pc,List.append_nil]
    rfl
  have good := follows_meet (t:=t) allowMeet m Site.lastWarp x v [] false
  rw [List.append_nil] at good
  obtain ⟨y,c,hs,legal⟩ := picked T
    (p.here.fetch h rfl (show kernelText.line Site.lastWarp = (none,op) from rfl)) ready good
  rw [step] at hs
  obtain ⟨_,rec_,next⟩ := meetStep_read hs
  have ok : (MeetOk (T.state j) y.ins && true) = true := by
    by_contra bad
    rw [ite_eq_right bad,ite_eq_right bad] at rec_
    exact legal.2.1 _ _ _ rec_.symm
  rw [ite_eq_left ok,ite_eq_left ok,maskAt_full hm,sync p.here.mt p.here.pc,List.append_nil] at rec_
  rw [ite_eq_left ok] at next
  refine ⟨y,c.num 0,p.path.act (p.live h rfl) ?_,?_⟩
  · rw [← rec_,shuffle]
    cases y.ins 0 <;> rfl
  rw [← next,Bid.value]
  cases hy : y.ins 0 with
  | some o =>
    have kn := ((p.here.set 496 o.arg).set 497 1).kn
    refine ⟨p.here.next.pc,congrArg (·+1) p.here.mt,fun d z lookup => kn ?_,trivial⟩
    exact (show Keeps _ ((496,o.arg)::Send.args n r u) by
      repeat' first | refine ⟨rfl,?_⟩ | trivial).lookup lookup
  | none =>
    have kn := ((p.here.set 496 (c.num 0)).set 497 (c.num 1)).kn
    refine ⟨p.here.next.pc,congrArg (·+1) p.here.mt,?_,trivial⟩
    intro d z lookup
    change ((T.state j).past (S.prog.env t) op c).regs d = _
    rw [missing]
    exact kn ((show Keeps _ ((496,c.num 0)::Send.args n r u) by
      repeat' first | refine ⟨rfl,?_⟩ | trivial).lookup lookup)

theorem warp (h : OfText (S.prog.env t) kernelText.line Site.kernelEnd 0)
    (ha : AllowsMeet allow) (p : T.Walk i j Site.passCount m b rs) :
    ∃ v, T.Walk i (j+1) (Site.passCount+1) (m+1) b
      (rs ++ [(j,pass (S:=S) t m v)]) := by
  let op : Instr Reg := .barWarp (.imm full)
  have hm : op.mask = some (.imm full) := rfl
  let v := offer (T.state j) 0
  have step (u c) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op 0 true u c [] (some (T.state j)) := by
    simp only [op,Instr.step,TState.val,Option.bind_eq_bind,Option.bind_some,
      show (guard (full%2^32 = full) : Option Unit) = some () from rfl]
  have ready : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (pass (S:=S) t m v,{T.state j with meets := (T.state j).meets+1}.adv) := by
    rw [step,meetStep_some (by rw [hm]; rfl) (names_full hm) (by unfold v; rw [meet_offer]; rfl),
      maskAt_full hm,sync p.here.mt p.here.pc,List.append_nil]
    rfl
  have good := follows_meet (t:=t) ha m Site.passCount 0 v [] true
  rw [List.append_nil] at good
  obtain ⟨u,c,hs,legal⟩ := picked T
    (p.here.fetch h rfl (show kernelText.line Site.passCount = (none,op) from rfl)) ready good
  rw [step] at hs
  rcases meetStep_cases hs with ⟨_,eq,hz⟩ | ⟨_,eq,_⟩
  · rw [maskAt_full hm,sync p.here.mt p.here.pc,List.append_nil] at eq
    refine ⟨u,p.path.act (p.live h rfl) eq,?_⟩
    rw [hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,p.here.kn,trivial⟩
  exact (legal.2.1 _ _ _ eq).elim

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.broadcast
#print axioms Lachesis.Dispatch.Finish.warp
