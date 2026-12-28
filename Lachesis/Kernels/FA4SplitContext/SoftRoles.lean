import Kernels.FA4SplitContext.SoftRule
import Kernels.FA4SplitContext.CorrBarrier
import Kernels.FA4SplitContext.CorrTensorWait

/-! # Warp meetings at counted barriers and Tensor Memory waits -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {K : W15.Table} {n m pc addr : Nat}

theorem Prepare.Compatible.constant {ins : Offers}
    (h : Compatible pc (fun _ => addr) ins) : ArgOk addr ins = true := by
  simp only [ArgOk,Offers.all,List.all_eq_true]
  intro j _
  cases hj : ins j with
  | none => rfl
  | some x => simp [h j x hj]

namespace W15.Role

theorem named {id : BarId} {wait : Bool} (site : K.site m = pc)
    (arg : K.value m = fun _ => id.val) :
    Role H t K m (Prepare.named (S.prog.env t) pc id n wait) := by
  subst pc
  refine .speaks rfl ?_ ?_
  · rw [arg]
    rintro _ ⟨s,u,hs,hm,h⟩
    refine ⟨⟨u.ins,?_,?_⟩,rfl⟩
    · rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv,hs,hm]
    rcases h with rfl|⟨rfl,conflict⟩
    · rw [← hm]; exact .inl ⟨.weak,u.own 1,rfl⟩
    refine .inr ⟨?_,fun agree => ?_⟩
    · simp [StepOut.fail,syncEvs,meetEv,hs,hm]
    rw [agree.site hs,agree.constant] at conflict
    contradiction
  rintro _ ⟨s,u,hs,hm,h⟩ q o ins hit
  rw [arg]
  cases wait <;> rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,barEvs,hs,hm,History.meet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

theorem tcWait {store : Bool} (site : K.site m = pc) (arg : K.value m = fun _ => 0) :
    Role H t K m (tensorWait (S.prog.env t) pc store) := by
  subst pc
  refine .speaks rfl ?_ ?_
  · rw [arg]
    rintro _ ⟨s,u,hs,hm,h⟩
    refine ⟨⟨u.ins,?_,?_⟩,rfl⟩
    · rcases h with rfl|⟨rfl,_⟩ <;> simp [StepOut.fail,syncEvs,meetEv,hs,hm]
    rcases h with rfl|⟨rfl,conflict⟩
    · rw [← hm]; exact .inl ⟨.weak,u.own 1,rfl⟩
    refine .inr ⟨?_,fun agree => ?_⟩
    · simp [StepOut.fail,syncEvs,meetEv,hs,hm]
    rw [agree.site hs] at conflict
    contradiction
  rintro _ ⟨s,u,hs,hm,h⟩ q o ins hit
  rw [arg]
  rcases h with rfl|⟨rfl,_⟩ <;>
    simp [StepOut.fail,syncEvs,meetEv,hs,hm,History.meet] at hit <;>
    exact ⟨hit.1,hit.2.1⟩

end W15.Role
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.W15.Role.named
