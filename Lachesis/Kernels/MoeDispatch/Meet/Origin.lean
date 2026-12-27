import Kernels.MoeDispatch.Bar.Shape
import Kernels.MoeDispatch.Launch.Address
import Kernels.MoeDispatch.Prefix

/-! # The only accesses to a meeting word

Dispatch uses no allocator instructions. Arrivals are therefore always
the second event in stage zero, beside the lane's own offer. A returned
wait is in stage one. This remains true of issued steps after failure. -/

namespace Lachesis.Dispatch.Meet
open Front

variable {S : Launches} {C : Calls} {t : S.Thread} {s z : TState Reg}
    {r : Record} {o : Option Nat} {c w μ m : Nat}

def Origin (t : S.Thread) (r : Record) : Prop :=
  ∀ {k j : Nat} {a : Access Location Empty .thread},
    (r.own[k]?).bind (·[j]?) = some (.acc a) →
    ∀ o c w μ m, (o,Loc.meet c w μ m) ∈ a.fp →
    let l := (o,Loc.meet c w μ m)
    l = (S.prog.env t).meet μ m ∧
      ((k = 0 ∧ j = 1 ∧ (∃ sem v, a = ⟨[l],.rmw sem .rendezvousArrive none v⟩) ∧
        ∃ x ins, (r.own[0]?).bind (·[0]?) = some (.meet l x ins)) ∨
       (k = 1 ∧ j = 0 ∧ ∃ sem n v, a = ⟨[l],.read sem (.wait (.reached n)) v⟩))

theorem Origin.failed (h : Origin (S := S) t r) : Origin (S := S) t r.fail := by
  intro k j a at_ o c w μ m hit
  by_cases lt : k < r.own.length
  · simp only [StepOut.fail,List.getElem?_append_left lt] at at_
    simp only [StepOut.fail,List.getElem?_append_left (show 0 < r.own.length by omega)]
    exact h at_ _ _ _ _ _ hit
  simp only [StepOut.fail,List.getElem?_append_right (Nat.le_of_not_lt lt)] at at_
  cases eq : k-r.own.length <;> cases j <;> simp [eq] at at_

private theorem sync {x μ : Nat} {v : Told} {ord : Bool} {tail : List (List (Ev Location))}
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

private theorem unsupported {xs : List (List (Ev Location))}
    (no : ∀ st ∈ xs, ∀ a : Access Location Empty .thread, Ev.acc a ∉ st) :
    Origin (S := S) t ⟨xs,[]⟩ := by
  intro k j a h
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp h
  exact (no st (List.mem_of_getElem? hs) a (List.mem_of_getElem? hx)).elim

private theorem warp {i v y p so ord}
    (h : meetStep (S.prog.env t) s i v ord y p [] so = some (r,z)) :
    Origin (S := S) t r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals first
    | exact sync (by simp [Ev.fp])
    | apply unsupported; simp [meetEv]

private theorem placed (h : Bar.Located (S := S) t r) : Origin (S := S) t r := by
  intro k j a at_ o c w μ m hit
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨sp,b,n,loc⟩ := h.2 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ hit
  rw [History.locate] at loc
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp loc
  exact ((Warp.locate_np (ℓ := S.launches[t.1].ℓ) (d := S.launches[t.1].d) t.2 hl).1
    c w μ m (Prod.mk.inj he).2).elim

variable (H : History S C)
include H

private theorem valid (hv : Valid (S.prog.env t) s r z) : Origin (S := S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases Bar.line H hl with hbar|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          unfold Bar.arrival
          apply sync
          intro st hs e he
          simp [barEvs] at hs
          rcases hs with rfl|rfl <;> cases List.mem_singleton.mp he <;> simp [Ev.fp,History.bar]
        · cases h
          unfold Bar.failed
          apply unsupported
          simp
      · rcases Bar.source other h with loc|⟨_,_,_,v⟩
        · exact placed loc
        · exact warp v
    · apply unsupported; simp
  next => contradiction

theorem origin {i : Nat} (hr : (H.runs t)[i]? = some r) : Origin (S := S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H v
  cases f with
  | error => apply Origin.failed; apply unsupported; simp
  | unset _ _ _ v _ => exact Origin.failed (valid H v)

end Lachesis.Dispatch.Meet
#print axioms Lachesis.Dispatch.Meet.origin
