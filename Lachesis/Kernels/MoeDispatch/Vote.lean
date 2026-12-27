import Kernels.MoeDispatch.Meeting

/-! # One ballot rule for routing and compaction

The instruction reads the predicate and full mask from registers.
The ballot on the path is precisely the one computed from the offers. -/

namespace Lachesis.AllReduce.Track.Walk
open Front Flow Dispatch

variable {S : Launches} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Dispatch.Follows (S := S) t.1 allow)}
    {i j pc m N mask x y : Nat} {line : Nat → Flow.Line} {a : Src Reg}
    {b : Regs} {rs : Dispatch.Actions}

theorem vote (p : T.Walk i j pc m b rs) (h : OfText (S.prog.env t) line N 0)
    (hp : Nat.blt pc N = true)
    (hc : line pc = (none,.vote .ballot y a false (.reg mask)))
    (ha : AllowsMeet allow) (hm : b.lookup mask = some full)
    (hv : opd 0 b a = some x) :
    ∃ u, T.Walk i (j+1) (pc+1) (m+1) ((y,voteOf .ballot u.ins)::b)
      (rs ++ [(j,ballot (S := S) t m pc (if x = 0 then 0 else 1) u)]) := by
  let op : Instr Reg := .vote .ballot y a false (.reg mask)
  let arg := if x = 0 then 0 else 1
  let v := offer (T.state j) arg
  have mb : (op.mask.bind ((T.state j).val (S.prog.env t))) = some full :=
    p.here.kn.opd h (show opd 0 b (.reg mask) = some full from hm)
  have mf : op.maskAt (S.prog.env t) (T.state j) = full := by rw [Instr.maskAt,mb]; rfl
  have step (u : Told) (c : Pick) : Instr.step (S.prog.env t) (T.state j) u c op =
      meetStep (S.prog.env t) (T.state j) op arg false u c []
        (some ((T.state j).set y (voteOf .ballot u.ins))) := by
    have eq : (if ((x != 0) != false) then 1 else 0) = arg := by
      by_cases h : x = 0 <;> simp [arg,h]
    simp only [op,Instr.step,p.here.kn.opd h hv,Option.bind_eq_bind,Option.bind_some,eq]
  have ready : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (ballot (S := S) t m pc arg v,
        {((T.state j).set y (voteOf .ballot v.ins)) with meets := (T.state j).meets + 1}.adv) := by
    rw [step,meetStep_some (by rw [mb]; rfl) (by rw [mf]; exact full_names _)
      (by unfold v; rw [meet_offer]; rfl),mf,sync p.here.mt p.here.pc,List.append_nil]
    rfl
  have good := follows_meet (t := t) ha m pc arg v [] false
  rw [List.append_nil] at good
  obtain ⟨u,c,hstep,legal⟩ := picked T (p.here.fetch h hp hc) ready good
  rw [step] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [mf,sync p.here.mt p.here.pc,List.append_nil] at eq
    refine ⟨u,p.path.act (p.live h hp) eq,?_⟩
    rw [hz]
    exact ⟨p.here.next.pc,congrArg (·+1) p.here.mt,(p.here.set _ _).kn,trivial⟩
  · exact (legal.2.1 _ _ _ eq).elim

end Lachesis.AllReduce.Track.Walk
