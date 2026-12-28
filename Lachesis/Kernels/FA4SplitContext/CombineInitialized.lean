import Kernels.FA4SplitContext.CombineSafeRead
import Kernels.FA4SplitContext.CombineCounts

/-! # Every non-object byte consumed by combine has been initialized -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {t : S.Thread} {p f a : Launched}
  {H : History c S p f a} {r w : H.E} {l : Location}

set_option maxHeartbeats 1000000 in
theorem initialized (F : Frame H) (G : Supply H) (U : H.Units) (ht : t.1.val = 2)
    (pres : H.Present t) (who : H.X.thOf r = some t)
    (rf : H.X.rf w l r) (plain : H.X.obj r = false) : H.X.wv w ≠ .leftover := by
  obtain ⟨wr,rd,hw,hr⟩ := H.ok.wf.rf_wf _ _ _ rf
  cases observe F G U ht pres who with
  | output _ _ ev => simp [Exec.Reads,acc?,ev,Op.reads] at rd
  | transfer _ live D which =>
    rcases which with rfl|rfl
    · exact D.known G ht live rf
    simp [Exec.Reads,acc?,D.write,Op.reads] at rd
  | own ev role =>
    cases role with
    | empty fp _ _ => simp [In,fp_own ev,fp] at hr
    | arg j o n v dec =>
      have decl := parameter H ht dec
      rw [In,fp_own ev] at hr
      obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hr
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hl
      have sp := H.param_space _ (List.mem_of_getElem? decl) (o+q)
      obtain ⟨z,y,hwv⟩ := H.param_only sp wr hw
      rw [In,Exec.fp,hwv,List.mem_singleton] at hw
      subst z
      rw [wv,hwv,H.graph.initial_value hwv]
      change S.prog.init (some t.1.val,.byte (argVar combine.program j).name none (o+q)) ≠ .leftover
      rw [H.param_init _ decl]
      simp
    | input _ _ _ live => exact input_known G ht live ev rf
    | localW => simp [Exec.Reads,acc?,ev,Op.reads] at rd
    | localR => exact (Shared.safe F G U ht pres ev hr).known rf
    | warp m fp =>
      have hw : H.X.In r (some (thirdIndex H).val,.meet t.2.1.val (t.2.2.val/32) full m) := by
        rw [In,fp_own ev,fp,History.meet,ht]
        exact .head _
      have obj := ((counted H (instances H) _ _ _ _).reads (.inl rd) (not_init_own ev) hw).2
      cases plain.symm.trans obj
    | bar fp =>
      have hb : H.X.In r ((S.prog.env t).bar 0) := by
        rw [In,fp_own ev,fp,History.bar]
        exact .head _
      obtain ⟨_,_,_,_,⟨_,he⟩|⟨_,_,he⟩⟩ :=
        H.bar_events t (barriers H) ht hb (not_init_own ev)
      all_goals
        rw [obj,acc?,he] at plain
        exact ((by decide : true ≠ false) plain).elim

end Lachesis.FA4SplitContext.Combine

#print axioms Lachesis.FA4SplitContext.Combine.initialized
