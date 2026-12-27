import Kernels.MoeDispatch.Private.Check
import Kernels.MoeDispatch.Bar.Events

/-! # Every issued access comes from a lookup, a CTA barrier or a warp meeting

The partition includes instructions following an error and records
which append a failure event to an otherwise regular step. -/

namespace Lachesis.Dispatch.Private
open Front
variable {S : Launches} {C : Calls} {t : S.Thread} {r : Record} {s z : TState Reg}

def Lookup (t : S.Thread) (ls : List Location) : Prop :=
  ∀ l ∈ ls, ∃ w al n, w ≠ .sp .tmem ∧ (S.prog.env t).locate w al n = some l

def Shape (t : S.Thread) (a : Access Location Empty .thread) : Prop :=
  (Plain a.op ∧ Lookup (S := S) t a.fp) ∨ a.fp = [(S.prog.env t).bar 0] ∨
    ∃ μ m, a.fp = [(S.prog.env t).meet μ m]

private def Regular (t : S.Thread) (r : Record) : Prop :=
  ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → Shape (S := S) t a

private theorem bytes {w al n a fp} (h : (S.prog.env t).bytes w al n a = some fp)
    (hw : w ≠ .sp .tmem) : Lookup (S := S) t fp := by
  intro l he
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hi⟩ := h
  obtain ⟨_,_,hl⟩ := mapM_mem hi _ he
  exact ⟨_,_,_,hw,hl⟩

private theorem elems {w k n a fps fp} (h : (S.prog.env t).elems w k n a = some fps)
    (hw : w ≠ .sp .tmem) (hx : fp ∈ fps) : Lookup (S := S) t fp := by
  intro l hl
  simp only [Env.elems,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,hs⟩ := h
  obtain ⟨_,_,hi⟩ := mapM_mem hs _ hx
  obtain ⟨_,_,ha⟩ := mapM_mem hi _ hl
  exact ⟨_,_,_,hw,ha⟩

private theorem failed (h : Regular (S := S) t r) : Regular (S := S) t r.fail := by
  intro st hs a ha
  rcases List.mem_append.mp hs with hs|hs
  · exact h st hs a ha
  obtain rfl := List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) :
    Regular (S := S) t r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h <;>
    simp [Regular,StepOut.fail,syncEvs,meetEv]
  all_goals exact ⟨.inr (.inr ⟨_,_,rfl⟩),.inr (.inr ⟨_,_,rfl⟩)⟩

private theorem source {i : Instr Reg} {y : Told} {p : Pick} (hi : Bar.ordinary i)
    (hc : check i) (h : Instr.step (S.prog.env t) s y p i = some (r,z)) :
    Regular (S := S) t r := by
  cases i <;> cases hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp ha
    cases eq
    exact .inl ⟨trivial,elems he (by simpa [check] using hc) (List.fst_mem_of_mem_zipIdx hp)⟩
  case st =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    intro st hs a ha
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp ha
    cases eq
    exact .inl ⟨trivial,elems he (by simpa [check] using hc) (List.of_mem_zip hp).1⟩
  case atom =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,_,_,_,rfl,_⟩ := h
    simp only [Regular,List.mem_singleton,Ev.acc.injEq,forall_eq]
    exact .inl ⟨trivial,bytes he (by simpa [check] using hc)⟩
  case spin =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,he,_,loop,_,_,rfl,_⟩ := h
    simp only [check,Bool.and_eq_true,bne_iff_ne] at hc
    have ok := compare hc.2 loop
    simp [Regular]
    exact ⟨.inl ⟨ok,bytes he hc.1⟩,.inl ⟨ok,bytes he hc.1⟩⟩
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
    simp [Regular]

variable (H : History S C)
include H

private theorem valid (hv : Valid (S.prog.env t) s r z) : Regular (S := S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases Bar.line H hl with hbar|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Bar.step (S.prog.env t)] at h
        split at h <;> cases h <;>
          simp [Regular,Bar.arrival,Bar.failed,barEvs,syncEvs,meetEv]
        exact ⟨.inr (.inr ⟨_,_,rfl⟩),.inr (.inr ⟨_,_,rfl⟩),.inr (.inl rfl),.inr (.inl rfl)⟩
      · exact source other (line H hl) h
    · simp [Regular]
  next => contradiction

theorem access {i k j : Nat} {a : Access Location Empty .thread}
    (h : ownAt H.runs t i k j = some (.acc a)) : Shape (S := S) t a := by
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,ha⟩ := Option.bind_eq_some_iff.mp hit
  have all : Regular (S := S) t r := by
    obtain ⟨_,hz⟩ := H.issued.1 t
    obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
    rcases step with v|f
    · exact valid H v
    cases f with
    | error => simp [Regular,StepOut.fail]
    | unset _ _ _ v _ => exact failed (valid H v)
  exact all st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? ha)

end Lachesis.Dispatch.Private
#print axioms Lachesis.Dispatch.Private.access
