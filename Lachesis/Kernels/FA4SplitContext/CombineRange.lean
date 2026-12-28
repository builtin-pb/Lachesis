import Kernels.FA4SplitContext.CombineSeed
import Kernels.FA4SplitContext.CombineUpdates
import Kernels.FA4SplitContext.CombinePath

/-! # Forward-only control across the two barriers

After a barrier's warp meeting, a later action cannot return to that
barrier or any earlier code. This applies even to a continuation not
covered by the detailed simulation.
-/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j d m k pc b : Nat} {ins : Offers}

private theorem meeting_site [DecidableEq L] {l : L} {o : Offer} {ins : Offers}
    (h : Next e s r z) (hm : Warp.MeetR r l o ins) : o.site = s.pc := by
  have val {s z : State} {r} (h : Valid e s r z) (hm : Warp.MeetR r l o ins) : o.site = s.pc := by
    obtain ⟨g,i,_,step⟩ := Warp.stepFacts h
    exact (step.meet _ _ _ hm).2.2.2.1
  rcases h with h | h
  · exact val h hm
  cases h with
  | error => obtain ⟨_,hs,he⟩ := hm.mem; simp [StepOut.fail] at hs; subst_vars; simp at he
  | @unset _ _ r _ _ _ _ _ _ v _ =>
    apply val v
    obtain ⟨k,i,h⟩ := hm
    by_cases lt : k < r.own.length
    · exact ⟨k,i,by simpa only [StepOut.fail,List.getElem?_append_left lt] using h⟩
    simp only [StepOut.fail,List.getElem?_append_right (Nat.le_of_not_lt lt)] at h
    cases e : k-r.own.length <;> cases i <;> simp [e] at h

def Started (H : History c S p f a) (t : S.Thread) :=
  ∃ s z, StateOk t.2.2.val s ∧ Issues (S.prog.env t) s ((H.runs t).drop 23) z

set_option maxHeartbeats 500000 in
set_option maxRecDepth 6000 in
theorem started {R : Replies}
    (P : Combine.Path H t (Combine.trace t c p a b R) z 790)
    (ht : t.1.val = 2) (length : 20 < P.done.length)
    {ev : H.E} {x} (event : H.X.ev ev = .own t (t,i) k x)
    (late : P.along.pos 20 < i) : Started H t := by
  have first : P.done[20]? = some (exchange (S.prog.env t) 20 (fun _ => 1024)) := by
    have hh : (Combine.trace t c p a b R)[20]? =
        some (exchange (S.prog.env t) 20 (fun _ => 1024)) := rfl
    rwa [P.script_eq,List.getElem?_append_left length] at hh
  obtain ⟨r,hr,lt,shape,reply⟩ := action P first
  have eq : meetings (P.done.take 20) = 0 := by
    rw [← List.take_append_of_le_length (l₂:=P.todo) length.le,← P.script_eq]
    have cut : (Combine.trace t c p a b R).take 20 = CScan.start :: CScan.args t a := rfl
    rw [cut]
    simp only [meetings,CScan.start,CScan.args,CScan.param,CScan.pair,Prepare.read,twins,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.zero_add]
  rw [eq] at shape
  exact (seed H ht hr shape reply (H.visible_before event late hr)).2

theorem after_barrier (H : History c S p f a) (ht : t.1.val = 2)
    (start : Started H t) (early : 23 ≤ j)
    (site : pc = 243 ∨ pc = 323)
    (meet : ownAt H.runs t j 0 0 =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,0⟩ ins))
    (late : j < i) {r} (at_ : (H.runs t)[i]? = some r) :
    ∃ s z, StateOk t.2.2.val s ∧ pc < s.pc ∧ Next (S.prog.env t) s r z := by
  obtain ⟨s₀,z₀,seed,run⟩ := start
  obtain ⟨q,hq,seen⟩ := Option.bind_eq_some_iff.mp meet
  have hq' : ((H.runs t).drop 23)[j-23]? = some q := by
    rw [List.getElem?_drop,Nat.add_sub_of_le early,hq]
  obtain ⟨s,y,pre,n,tail⟩ := issues_at run hq'
  have T := text H ht
  have lane := (H.combine_thread ht).1
  have hs := (through T lane seed pre).1
  have hy := (propagate T n lane hs).1
  have pc' : s.pc = pc := (meeting_site n ⟨0,0,seen⟩).symm
  have line : (S.prog.env t).code[s.pc]? = some (none,.bar (.imm 0) (.imm 0) .sync) := by
    rw [pc']
    rcases site with rfl|rfl <;> exact T.code.code rfl
  have jump := (Control.edge rfl line n).1
  rw [pc',T.size] at jump
  simp [Control.targets] at jump
  rw [List.drop_drop,show 23+(j-23+1)=j+1 by omega] at tail
  have later : ((H.runs t).drop (j+1))[i-(j+1)]? = some r := by
    rw [List.getElem?_drop,Nat.add_sub_of_le late,at_]
  obtain ⟨u,v,pre',st,_⟩ := issues_at tail later
  obtain ⟨ok,a,b⟩ := through T lane hy pre'
  exact ⟨u,v,ok,by omega,st⟩

end Lachesis.FA4SplitContext.Combine.Shared
