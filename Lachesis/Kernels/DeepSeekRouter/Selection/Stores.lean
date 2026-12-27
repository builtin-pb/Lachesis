import Kernels.DeepSeekRouter.Sync.PrivateStep
import Kernels.DeepSeekRouter.Cluster.Code
import Kernels.DeepSeekRouter.Readback

/-! # Even a speculative cluster store accesses halfwords or words

A single element of a vector store gives one event. Its bytes come
from one interval at its own element offset. -/

namespace Lachesis.Router.Cluster.Store
open Front

variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {s z : TState Reg} {r : Record}

private def width : Instr Reg → Bool
  | .st _ _ w .. => w == 2 || w == 4
  | _ => true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1100000 in
private theorem body : cluster.program.body.all (fun p => width p.2) = true := by
  decide +kernel

private theorem size (H : History gate S A B) (ht : t.1.val = 1) {n : Nat} {g i}
    (hl : (S.prog.env t).code[n]? = some (g,i)) : width i = true := by
  have mem := List.mem_of_getElem? hl
  rw [(launch_code H ht).1] at mem
  rcases List.mem_append.mp mem with h|h
  · exact List.all_eq_true.mp body _ h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

def Element (t : S.Thread) (ls : List Location) : Prop :=
  ∃ sp w n p fps, (S.prog.env t).elems sp w n p = some fps ∧
    (w = 2 ∨ w = 4) ∧ ls ∈ fps

private def Stores (t : S.Thread) (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ ls sem w, Ev.acc ⟨ls,.write sem w⟩ ∈ st → Element (S:=S) t ls

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) :
    Stores (S:=S) t r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Stores,StepOut.fail,syncEvs,meetEv]

private theorem usual {i : Instr Reg} {y : Told} {p : Pick}
    (hi : Dispatch.Bar.ordinary i) (ok : PrivatePlace.check S.launches[t.1].d i)
    (sz : width i) (h : Instr.step (S.prog.env t) s y p i = some (r,z)) :
    Stores (S:=S) t r := by
  cases i <;> cases hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,rfl,_⟩ := h
    intro st hs ls sem w hit
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hit
    cases eq
  case st =>
    simp only [width,Bool.or_eq_true,beq_iff_eq] at sz
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,mem,_,_,rfl,_⟩ := h
    intro st hs ls sem w hit
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨⟨_,_⟩,hm,eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨_,_,_,_,_,mem,sz,(List.of_mem_zip hm).1⟩
  case spin => cases ok
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  case barWarp =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp h
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Stores]

private theorem extra {i : Instr Reg} {y : Told} {p : Pick}
    (hi : Meet.extra i) (h : Instr.step (S.prog.env t) s y p i = some (r,z)) :
    Stores (S:=S) t r := by
  cases i <;> cases hi
  case redux =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h
  case elect =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp h
  case cluArrive | cluWait =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    rcases meetStep_cases h with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;>
      simp [Stores,syncEvs,meetEv]
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Stores]

private theorem valid (H : History gate S A B) (ht : t.1.val = 1)
    (hv : Valid (S.prog.env t) s r z) : Stores (S:=S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases Meet.line H hl with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step] at h
        split at h <;> cases h <;>
          simp [Stores,Dispatch.Bar.arrival,Dispatch.Bar.failed,barEvs,syncEvs,meetEv]
      · exact usual other (PrivatePlace.line H hl) (size H ht hl) h
      · exact extra other h
    simp [Stores]
  next => contradiction

private theorem record (H : History gate S A B) (ht : t.1.val = 1) {i : Nat}
    (hr : (H.runs t)[i]? = some r) : Stores (S:=S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H ht v
  cases f with
  | error => simp [Stores,StepOut.fail]
  | unset _ _ _ v _ =>
    intro st hs ls sem w hit
    rcases List.mem_append.mp hs with hs|hs
    · exact valid H ht v st hs _ _ _ hit
    obtain rfl := List.mem_singleton.mp hs
    cases List.mem_singleton.mp hit

theorem element (H : History gate S A B) (ht : t.1.val = 1) {e : H.E} {i ls sem w}
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨ls,.write sem w⟩)) : Element (S:=S) t ls := by
  obtain ⟨j,h⟩ := H.own_at ev
  simp only [ownAt,Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,st,hst,hit⟩ := h
  exact record H ht hr st (List.mem_of_getElem? hst) _ _ _ (List.mem_of_getElem? hit)

end Lachesis.Router.Cluster.Store
