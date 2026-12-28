import Kernels.FA4SplitContext.PrepareVisible
import Kernels.MoeDispatch.Meet.Origin

/-! # The scheduler's synchronization words

A prepare instruction has no asynchronous unit. Even after a failed
instruction, only stage zero can arrive and only stage one can wait
at a meeting word. The instruction classification is Dispatch's. -/

namespace Lachesis.FA4SplitContext
open Front
namespace History
export Dispatch.History (env_tid meet bar initial)
end History

namespace Prepare
open Dispatch (Location Record)
open Dispatch.Meet (Origin)

variable {c : Call} {S : Launches} {A B C : Launched} {t : S.Thread} {s z : TState Reg} {r : Record}

private def ordinary : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync) => true
  | (_,i) => Dispatch.Bar.ordinary i

private theorem body : scheduler.program.body.all ordinary = true := by decide +kernel

theorem line_kind (H : History c S A B C) (ht : t.1.val = 0) {n : Nat} {g i}
    (hl : (S.prog.env t).code[n]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨ Dispatch.Bar.ordinary i = true := by
  rw [(launch_code H ht).1] at hl
  have hi := List.all_eq_true.mp body (g,i) (List.mem_of_getElem? hl)
  unfold ordinary at hi
  split at hi
  · left; assumption
  · right; grind only

theorem origin_sync {x μ : Nat} {v : Told} {ord : Bool} {tail : List (List (Ev Location))}
    (quiet : ∀ st ∈ tail, ∀ e ∈ st, ∀ o c w a m, (o,Loc.meet c w a m) ∉ e.fp) :
    Origin (S := S) t ⟨syncEvs (S.prog.env t) s μ x ord v ++ tail,[]⟩ := by
  intro k j a step o c w b m hit
  rcases k with _|_|k
  · rcases j with _|_|j <;> simp [syncEvs,meetEv] at step
    subst a
    simp only [List.mem_singleton,History.meet,Prod.mk.injEq,Loc.meet.injEq] at hit
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hit
    rw [← History.meet (S := S) t]
    exact ⟨rfl,.inl ⟨rfl,rfl,⟨_,_,rfl⟩,_,_,rfl⟩⟩
  · cases j <;> simp [syncEvs,meetEv] at step
    subst a
    simp only [List.mem_singleton,History.meet,Prod.mk.injEq,Loc.meet.injEq] at hit
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hit
    rw [← History.meet (S := S) t]
    exact ⟨rfl,.inr ⟨rfl,rfl,_,_,_,rfl⟩⟩
  · change (tail[k]?).bind (·[j]?) = _ at step
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp step
    exact (quiet st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ _ _ _ _ hit).elim

theorem unsupported {xs : List (List (Ev Location))}
    (no : ∀ st ∈ xs, ∀ a : Access Location Empty .thread, Ev.acc a ∉ st) :
    Origin (S := S) t ⟨xs,[]⟩ := by
  intro k j a h
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp h
  exact (no st (List.mem_of_getElem? hs) a (List.mem_of_getElem? hx)).elim

theorem warp {i v y p so ord tail}
    (quiet : ∀ st ∈ tail, ∀ e ∈ st, ∀ o c w a m, (o,Loc.meet c w a m) ∉ e.fp)
    (h : meetStep (S.prog.env t) s i v ord y p tail so = some (r,z)) :
    r.unit = [] ∧ Origin (S := S) t r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals refine ⟨rfl,?_⟩
  all_goals first
    | exact origin_sync quiet
    | exact Dispatch.Meet.Origin.failed (origin_sync quiet)
    | apply unsupported; simp [meetEv]

theorem placed (h : Dispatch.Bar.Located (S := S) t r) : Origin (S := S) t r := by
  intro k j a at_ o c w μ m hit
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨sp,b,n,loc⟩ := h.2 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ hit
  rw [History.locate] at loc
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp loc
  exact ((Warp.locate_np (ℓ := S.launches[t.1].ℓ) (d := S.launches[t.1].d) t.2 hl).1
    c w μ m (Prod.mk.inj he).2).elim


variable (H : History c S A B C) (ht : t.1.val = 0)
include H ht

private theorem valid (hv : Valid (S.prog.env t) s r z) :
    r.unit = [] ∧ Origin (S := S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases line_kind H ht hl with hbar|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          refine ⟨rfl,?_⟩
          unfold Dispatch.Bar.arrival
          apply origin_sync
          intro st hs e he
          simp [barEvs] at hs
          rcases hs with rfl|rfl <;> cases List.mem_singleton.mp he <;> simp [Ev.fp,History.bar]
        · cases h
          exact ⟨rfl,unsupported (by simp)⟩
      · rcases Dispatch.Bar.source other h with loc|⟨_,_,_,v⟩
        · exact ⟨loc.1,placed loc⟩
        · exact warp (by simp) v
    · exact ⟨rfl,unsupported (by simp)⟩
  next => contradiction

theorem record {i : Nat} (hr : (H.runs t)[i]? = some r) :
    r.unit = [] ∧ Origin (S := S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H ht v
  cases f with
  | error => exact ⟨rfl,Dispatch.Meet.Origin.failed (unsupported (by simp))⟩
  | unset _ _ _ v _ =>
    obtain ⟨hs,orig⟩ := valid H ht v
    exact ⟨hs,Dispatch.Meet.Origin.failed orig⟩

end Prepare
end Lachesis.FA4SplitContext
