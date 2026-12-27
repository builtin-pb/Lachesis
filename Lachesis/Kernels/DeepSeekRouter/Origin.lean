import Kernels.DeepSeekRouter.Buffer
import Kernels.DeepSeekRouter.Prefix
import Kernels.MoeDispatch.Meet.Origin

/-! # Each meeting word has precisely two possible accesses in the issuing instruction

Use the ordinary lines of dispatch unchanged. The additional kinds here
are reductions, elections, the two cluster phases, mapa and the floating
point approximations. The argument applies after failure as well. -/

namespace Lachesis.Router
open Front

namespace History
export Dispatch.History (env_tid meet bar initial)
end History

namespace Meet
export Dispatch.Meet (Origin)

variable {gate : Gate} {S : Launches} {A B : Launched} {t : S.Thread} {s z : TState Reg}
    {r : Record}

def extra : Instr Reg → Bool
  | .redux .. | .elect .. | .cluArrive .. | .cluWait | .mapa .. | .approx .. => true
  | _ => false

private def check : Guard Reg × Instr Reg → Bool
  | (none,.bar (.imm 0) (.imm 0) .sync) => true
  | (_,i) => Dispatch.Bar.ordinary i || extra i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
private theorem body (g : Gate) : ∀ d ∈ programs g, d.body.all check = true := by
  cases g <;> decide +kernel

theorem line (H : History gate S A B) {n : Nat} {g i}
    (hl : (S.prog.env t).code[n]? = some (g,i)) :
    (g,i) = (none,.bar (.imm 0) (.imm 0) .sync) ∨
    Dispatch.Bar.ordinary i = true ∨ extra i = true := by
  have mem : (g,i) ∈ S.launches[t.1].d.body ∨ i = .asyncWait .start ∨ i = .bra 0 := by
    have h := List.mem_of_getElem? hl
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog] at h
    split at h
    · exact .inl h
    simp only [startAfter,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    tauto
  rcases mem with hm|rfl|rfl
  · have hi := List.all_eq_true.mp (body gate _ (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1) (g,i) hm
    unfold check at hi
    split at hi
    · left; assumption
    · right; simp only [Bool.or_eq_true] at hi; grind only
  · exact .inr (.inl rfl)
  · exact .inr (.inl rfl)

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

private theorem warp {i v y p so ord tail}
    (quiet : ∀ st ∈ tail, ∀ e ∈ st, ∀ o c w a m, (o,Loc.meet c w a m) ∉ e.fp)
    (h : meetStep (S.prog.env t) s i v ord y p tail so = some (r,z)) :
    r.unit = [] ∧ Origin (S := S) t r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals refine ⟨rfl,?_⟩
  all_goals first
    | exact sync quiet
    | exact Dispatch.Meet.Origin.failed (sync quiet)
    | apply unsupported; simp [meetEv]

private theorem placed (h : Dispatch.Bar.Located (S := S) t r) : Origin (S := S) t r := by
  intro k j a at_ o c w μ m hit
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp at_
  obtain ⟨sp,b,n,loc⟩ := h.2 st (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx) _ hit
  rw [History.locate] at loc
  obtain ⟨l,hl,he⟩ := Option.map_eq_some_iff.mp loc
  exact ((Warp.locate_np (ℓ := S.launches[t.1].ℓ) (d := S.launches[t.1].d) t.2 hl).1
    c w μ m (Prod.mk.inj he).2).elim


private theorem more {i : Instr Reg} {y : Told} {p : Pick} (hi : extra i)
    (h : Instr.step (S.prog.env t) s y p i = some (r,z)) :
    r.unit = [] ∧ Origin (S := S) t r := by
  have rd (n : Nat) : ∃ c, (S.prog.env t).round n = (some t.1.val, .cround c n) := by
    obtain ⟨κ,c,u⟩ := t
    simp only [Launches.prog]
    split <;> exact ⟨_,rfl⟩
  cases i <;> cases hi
  case redux =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp (by simp) h
  case elect =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp (by simp) h
  case cluArrive | cluWait =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    obtain ⟨c,hc⟩ := rd (s.clu/2)
    exact warp (by simp [Ev.fp,hc]) h
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    exact ⟨rfl,unsupported (by simp)⟩

variable (H : History gate S A B)
include H

private theorem valid (hv : Valid (S.prog.env t) s r z) :
    r.unit = [] ∧ Origin (S := S) t r := by
  unfold Valid at hv
  split at hv
  next g i hl =>
    rcases post_of_step hv with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
    · rcases line H hl with hbar|other|other
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hbar
        rw [Dispatch.Bar.step (S.prog.env t)] at h
        split at h
        · cases h
          refine ⟨rfl,?_⟩
          unfold Dispatch.Bar.arrival
          apply sync
          intro st hs e he
          simp [barEvs] at hs
          rcases hs with rfl|rfl <;> cases List.mem_singleton.mp he <;> simp [Ev.fp,History.bar]
        · cases h
          exact ⟨rfl,unsupported (by simp)⟩
      · rcases Dispatch.Bar.source other h with loc|⟨_,_,_,v⟩
        · exact ⟨loc.1,placed loc⟩
        · exact warp (by simp) v
      · exact more other h
    · exact ⟨rfl,unsupported (by simp)⟩
  next => contradiction

theorem record {i : Nat} (hr : (H.runs t)[i]? = some r) :
    r.unit = [] ∧ Origin (S := S) t r := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at hz hr
  rcases step with v|f
  · exact valid H v
  cases f with
  | error => exact ⟨rfl,Dispatch.Meet.Origin.failed (unsupported (by simp))⟩
  | unset _ _ _ v _ =>
    obtain ⟨hs,orig⟩ := valid H v
    exact ⟨hs,Dispatch.Meet.Origin.failed orig⟩

end Meet

namespace History
variable {g : Gate} {S : Launches} {A B : Launched} (H : History g S A B)

theorem noUnits (u : S.Thread) (i : Nat) (r : Record)
    (hr : (H.runs u)[i]? = some r) : r.unit = [] := (Meet.record H hr).1

end History
end Lachesis.Router
#print axioms Lachesis.Router.Meet.record
