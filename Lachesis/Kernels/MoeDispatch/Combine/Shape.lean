import Kernels.MoeDispatch.Combine.Read
import Kernels.MoeDispatch.Sites
import Kernels.MoeDispatch.Prefix
import Proofs.Kit.StepFacts

/-! # A scalar read on the boundary

A preferred continuation can change the value read, and hence later
operands. At the first changed record it is still the very same load
from the same address. -/

namespace Lachesis.Dispatch.Combine
open Front Flow

private def ordinary : Instr Reg → Bool
  | .ld .. | .st .. | .alu .. | .unpack .. | .bra .. | .fence .. | .spin ..
  | .shfl .. | .vote .. | .bar .. | .exit | .asyncWait .. | .launchDependents => true
  | _ => false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2500000 in
private theorem body : combineText.program.body.all (fun p => ordinary p.2) = true := by
  decide +kernel

variable {env : Env Reg Location} {s z w : State} {r : Record} {l : List Location} {v : Val}
    {i : Instr Reg} {u u' : Told} {p p' : Pick}

private theorem not_meeting {x o rest post ok}
    (h : meetStep env s i x o u p rest post ok = some (oneRead l v,z)) : False := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;>
    simp [StepOut.fail,syncEvs,oneRead,meetEv] at h

private theorem scalar {g} (allow : ordinary i)
    (h : step env s u p g i = some (oneRead l v,z))
    (h' : step env s u' p' g i = some (r,w)) : ∃ x, r = oneRead l x := by
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h h'
  obtain ⟨b,guard,h⟩ := h
  obtain ⟨d,guard',h'⟩ := h'
  have e : d = b := Option.some.inj (guard'.symm.trans guard)
  subst d
  cases b
  case false => cases h
  change Instr.step env s u p i = some (oneRead l v,z) at h
  change Instr.step env s u' p' i = some (r,w) at h'
  cases i <;> try (cases allow; done)
  case ld sem sp k ds a =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨b,hb,ls,hls,h⟩ := h
    simp only [Instr.step,loadStep,hb,hls,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Option.some.injEq] at h'
    have eq := (Prod.mk.inj h).1
    cases ls with
    | nil => cases eq
    | cons x xs =>
      cases xs with
      | cons => cases eq
      | nil =>
        change (⟨[[.acc ⟨x,.read sem .ret (u.own 0)⟩]],[]⟩ : Record) = oneRead l v at eq
        simp [oneRead] at eq
        obtain ⟨rfl,rfl,_⟩ := eq
        exact ⟨u'.own 0,(Prod.mk.inj h').1.symm⟩
  case st =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,ls,_,vs,_,h⟩ := h
    have e := (Prod.mk.inj h).1
    cases hx : ls.zip vs with
    | nil => rw [hx] at e; cases e
    | cons => rw [hx] at e; cases e
  case bar b n f =>
    cases f <;> simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.bind_some] at h
    all_goals
      cases_type* Exists And
      rename_i h
      exact (not_meeting h).elim
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact (not_meeting h).elim
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact (not_meeting h).elim
  all_goals
    simp [Instr.step,Option.bind_eq_some_iff,oneRead] at h

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow}

theorem read_shape (hc : t.1.val/8%6 = 5)
    (hr : (H.runs t)[P.cut]? = some (oneRead l v)) :
    ∃ x, P.recd P.cut = oneRead l x := by
  rcases P.boundary _ hr with eq|⟨w,hv⟩
  · exact ⟨_,eq⟩
  have hv' := P.toTrack.valid (i:=P.cut) ⟨_,_,hv⟩
  cases line : (S.prog.env t).code[(P.state P.cut).pc]? with
  | none => rw [Valid,line] at hv; exact hv.elim
  | some gi =>
    obtain ⟨g,i⟩ := gi
    rw [Valid,line] at hv hv'
    obtain ⟨u,p,h⟩ := hv
    obtain ⟨u',p',h'⟩ := hv'
    have live : (S.prog.env t).code.all (fun p => ordinary p.2) = true := by
      rw [H.code,H.contract.call,hc,List.all_append]
      split <;> exact Bool.and_eq_true _ _ |>.mpr ⟨body,rfl⟩
    exact scalar (List.all_eq_true.mp live _ (List.mem_of_getElem? line)) h h'

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.read_shape
