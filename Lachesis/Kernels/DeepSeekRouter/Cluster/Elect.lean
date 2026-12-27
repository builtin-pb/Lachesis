import Kernels.DeepSeekRouter.Cluster.Meet
import Proofs.Kit.Launch

/-! # The last warp in CTA zero elects one lane -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {allow : Record → Prop}
    {T : Track (S.prog.env t) (Follows (S := S) t.1 allow)}
    {i j pc m c : Nat} {b : Regs} {rs : Events}

def leader (t : S.Thread) : Fin 32 :=
  Fin.ofNat 32 (S.launches[t.1].ℓ.leader (rank t) (tid t/32) full)

theorem elected (H : History g S A B) (ht : t.1.val = 1) :
    (S.prog.env t).elected full = some (leader t) := by
  have h : tid t / 32 * 32 + 32 ≤ S.launches[t.1].ℓ.nthreads := by
    have := (limits H ht).2
    rw [KLaunch.nthreads,(shape H ht).2.2]
    change _ ≤ 256
    omega
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> exact KLaunch.env_elected S.launches[κ].ℓ S.launches[κ].d c h

abbrev chosen (t : S.Thread) := (leader t).val = tid t%32

theorem Segment.elect (q : Segment T i j pc m c b rs)
    (H : History g S A B) (ht : t.1.val = 1)
    (hp : Nat.blt pc 2228 = true)
    (hc : cluster.line pc = (none,.elect 1132 1133 (.reg 1129)))
    (hm : b.lookup 1129 = some full)
    (ha : allow (Dispatch.ballot (S := S) t m pc 0 (offers pc 0))) :
    ∃ u, Segment T i (j+1) (pc+1) (m+1) c ((1133,ind (chosen t))::(1132,(leader t).val)::b)
      (rs ++ [(j,Dispatch.ballot (S := S) t m pc 0 u)]) := by
  have h := text H ht
  let op : Instr Reg := .elect 1132 1133 (.reg 1129)
  let post := ((T.state j).set 1132 (leader t).val).set 1133 (ind (chosen t))
  have hr : (T.state j).val (S.prog.env t) (.reg 1129) = some full := q.here.kn hm
  have mask : op.mask.bind ((T.state j).val (S.prog.env t)) = some full := hr
  have mask' : op.maskAt (S.prog.env t) (T.state j) = full := by rw [Instr.maskAt,mask]; rfl
  have lane : (S.prog.env t).lane.val = tid t%32 := congrArg (·%32) (Dispatch.History.env_tid t)
  have step (u f) : Instr.step (S.prog.env t) (T.state j) u f op =
      meetStep (S.prog.env t) (T.state j) op 0 false u f [] (some post) true := by
    simp only [op,Instr.step,hr,Option.bind_eq_bind,Option.bind_some,
      show full % 2^32 = full from rfl,elected H ht,Fin.ext_iff,lane]
    rfl
  let v := Dispatch.offer (T.state j) 0
  have ready : Instr.step (S.prog.env t) (T.state j) v .all op =
      some (Dispatch.ballot (S := S) t m pc 0 v,{post with meets := (T.state j).meets+1}.adv) := by
    rw [step,meetStep_some (by rw [mask]; rfl) (by rw [mask']; exact full_names _)
      (by unfold v; rw [Dispatch.meet_offer]; rfl),mask',List.append_nil,
      Dispatch.sync q.here.mt q.here.pc]
    rfl
  have eq : v = offers pc 0 := by
    unfold v Dispatch.offer offers
    rw [q.here.pc]
  obtain ⟨u,f,hstep,good⟩ := Dispatch.picked T (q.here.fetch h hp hc) ready
    (readyMeet (rest := []) (u := v) (x := 0) (m := m) (pc := pc)
      (by rw [List.append_nil]; rfl) (by rw [eq]; exact ha))
  rw [step] at hstep
  rcases meetStep_cases hstep with ⟨_,eq,hz⟩|⟨_,eq,_⟩
  · rw [mask',List.append_nil,Dispatch.sync q.here.mt q.here.pc] at eq
    refine ⟨u,⟨q.path.act (q.toWalk.active h hp) eq,?_⟩,?_⟩
    · rw [hz]
      exact ⟨q.here.next.pc,congrArg (·+1) q.here.mt,((q.here.set _ _).set _ _).kn,trivial⟩
    · rw [hz]; exact q.phase
  · exact (good.2.1 _ _ _ eq).elim

end Lachesis.Router.Cluster
