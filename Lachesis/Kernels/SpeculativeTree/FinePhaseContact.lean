import Kernels.SpeculativeTree.ChunkAttended

/-! # Rendezvous instructions never access public or shared data -/

namespace Lachesis.SpeculativeTree.Fine
open Front Warp
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {s z : TState Reg}
  {r : Record} {a : Access Location Empty .thread}
  {l : Location} {o : Offer} {ins : Offers}

private theorem warp {i : Instr Reg} {f ord u p post}
    (step : meetStep (S.prog.env t) s i f ord u p [] post = some (r,z))
    (mem : Ev.acc a ∈ r.own.flatten) :
    ∃ μ m, a.fp = [(S.prog.env t).meet μ m] := by
  obtain ⟨_,e,_⟩ := meetStep_read step
  rw [←e] at mem
  cases test : MeetOk s u.ins <;> cases post <;>
    simp [test,StepOut.fail,syncEvs,meetEv] at mem
  all_goals rcases mem with rfl|rfl <;> exact ⟨_,_,rfl⟩

theorem contact (H : History S programs n calls)
    (v : Valid (S.prog.env t) s r z) (hit : MeetR r l o ins)
    (mem : Ev.acc a ∈ r.own.flatten) :
    a.fp = [(S.prog.env t).bar 0] ∨ ∃ μ m, a.fp = [(S.prog.env t).meet μ m] := by
  obtain ⟨g,op,line,facts⟩ := stepFacts v
  obtain ⟨mask,on_,_,_,_,_⟩ := facts.meet _ _ _ hit
  rw [Valid,line] at v
  obtain ⟨u,c,step⟩ := v
  simp only [Lachesis.step,on_,Option.bind_eq_bind,Option.bind_some,↓reduceIte] at step
  rcases Meet.line H line with same|ordinary|extra
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    rw [Dispatch.Bar.step] at step
    split at step
    · cases step
      simp [Dispatch.Bar.arrival,barEvs,syncEvs,meetEv] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · exact .inr ⟨_,_,rfl⟩
      · exact .inr ⟨_,_,rfl⟩
      · exact .inl rfl
      exact .inl rfl
    cases step
    simp [Dispatch.Bar.failed] at mem
  · cases op <;> try contradiction
    case shfl =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,_,_,_,_,step⟩ := step
      exact .inr (warp step mem)
    case vote =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,step⟩ := step
      exact .inr (warp step mem)
    case barWarp =>
      simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
      obtain ⟨_,_,_,_,step⟩ := step
      exact .inr (warp step mem)
  cases op <;> cases extra
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
  obtain ⟨_,_,step⟩ := step
  exact .inr (warp step mem)

end Lachesis.SpeculativeTree.Fine
