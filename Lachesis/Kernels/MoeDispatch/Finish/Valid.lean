import Kernels.MoeDispatch.Send.Plan

/-! # The last-block shuffle is a valid stopping point only after it issues

The validity test asks for a step, without regard to which offers its
wait will receive. This matters at a cut exactly at the shuffle. -/

namespace Lachesis.Dispatch.Send.Plan
open Front Lachesis.Flow Finish

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r n z u : Nat}
    (p : Plan P j r n z u)

set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

theorem broadcast_valid (hk : t.1.val/8%6 = 1) (hj : t.1.val/48 = j)
    (hr : t.1.val%8 = r) (hn : C.rows j r = n) (hu : u < 32) :
    ∃ rc y, Valid (S.prog.env t) (P.state (shuffleAt p.triggerAt n u)) rc y := by
  have h := H.kernel_text t hk
  have ha : Open (S:=S) t.1 (fun _ => True) :=
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ _ => trivial⟩
  have arg := table H t.1 hk
  rw [hj,hr] at arg
  have hold := H.contract.valid.step j (hj ▸ H.contract.bound t.1)
  have lim := (hold.2.2.1 r (by omega)).trans (hold.2.1.trans H.contract.valid.room)
  obtain ⟨_,w⟩ := p.send.resume.launchDependents h rfl rfl
  have w := w.alu (ns:=[u,31]) (w:=ind (31 < u)) h rfl rfl rfl rfl rfl
    (by rw [a_gtu,Nat.mod_eq_of_lt (by decide : 31 < 2^32),Nat.mod_eq_of_lt (by omega)])
  have w := w.branch (w:=ind (31 < u)) h rfl rfl rfl
  rw [ite_eq_left (ind_zero (by omega : ¬ 31 < u))] at w
  obtain ⟨a,q⟩ := arrive (i:=p.triggerAt) (n:=n) H hk hr ha arg hu (by omega)
    (w.resume.keep _ (by repeat' first | refine ⟨rfl,?_⟩ | trivial))
  let op : Instr Reg := .shfl .idx 396 397 (.reg 395) (.imm 0) (.imm 31) (.imm full)
  let s := P.state (shuffleAt p.triggerAt n u)
  have read : s.regs 395 = some (Finish.vote n u a) :=
    q.here.kn.opd h (a:=.reg 395) (v:=Finish.vote n u a) rfl
  have can : (Instr.step (S.prog.env t) s .all .all op).isSome := by
    simp only [op,Instr.step,TState.val,read,Option.bind_eq_bind,Option.bind_some,
      meetStep,Instr.mask,show full%2^32 = full from rfl,full_names,guard,↓reduceIte]
    rfl
  obtain ⟨⟨rc,y⟩,step⟩ := Option.isSome_iff_exists.mp can
  refine ⟨rc,y,?_⟩
  rw [Valid,q.here.fetch h rfl (show kernelText.line Site.lastWarp = (none,op) from rfl)]
  exact ⟨.all,.all,step⟩

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.broadcast_valid
