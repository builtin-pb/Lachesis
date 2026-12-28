import Kernels.FA4SplitContext.W15Prefix

/-! # Instructions that cannot be a mailbox observation, store or arrival -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Dispatch (Location Record)
variable {e : Env Reg Location} {s z : State} {i : Instr Reg} {u : Told} {p : Pick}
  {r : Record} {g : Guard Reg}

def unrelated : Op Empty .thread → Bool
  | .read _ (.wait (.parity _)) _ | .read _ (.test _) _ | .write .weak _
  | .rmw _ (.mb ..) .. => false
  | _ => true

def Silent (r : Record) := ∀ a, Ev.acc a ∈ r.own.flatten → unrelated a.op = true

theorem Silent.tag (h : Silent r) : Check.tag r = 6 := by
  unfold Check.tag
  split
  · next b st rest eq =>
    have ok := h b (by simp [eq])
    unfold unrelated at ok
    split at ok
    all_goals try contradiction
    unfold index
    split <;> first | rfl | grind only
  rfl

theorem Silent.failed (h : Silent r) : Silent r.fail := by
  simpa [Silent,StepOut.fail] using h

private theorem warp {v o rest so ok}
    (h : meetStep e s i v o u p rest so ok = some (r,z))
    (hs : Silent ⟨rest,[]⟩) : Silent r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> split at h <;> cases h
  all_goals
    intro b mem
    simp [StepOut.fail,syncEvs,meetEv] at mem
  all_goals rcases mem with rfl|rfl|mem
  all_goals first | rfl | exact hs b (List.mem_flatten.mpr mem)

def neutral : Instr Reg → Bool
  | .ld .. | .alu .. | .bra .. | .exit | .shfl .. | .vote ..
  | .elect .. | .setmaxnreg | .atom .. | .fence .. | .bar _ _ .sync => true
  | _ => false

set_option maxHeartbeats 1600000 in
private theorem simple (hi : neutral i)
    (h : Instr.step e s u p i = some (r,z)) : Silent r := by
  cases i <;> simp only [neutral,Bool.false_eq_true] at hi
  case ld =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,rfl,_⟩ := h
    intro b mem
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at mem
    obtain ⟨_,_,hb⟩ := List.mem_map.mp mem
    cases hb
    rfl
  case shfl =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h (by simp [Silent])
  case vote =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h (by simp [Silent])
  case elect =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,h⟩ := h
    exact warp h (by simp [Silent])
  case setmaxnreg =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    exact warp h (by simp [Silent,unrelated])
  case bar f =>
    cases f <;> cases hi
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.bind_some] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    exact warp h (by simp [Silent,barEvs,unrelated])
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
    cases_type* Exists And
    subst_vars
    simp [Silent,unrelated]

theorem neutral_valid (hi : neutral i) (line : e.code[s.pc]? = some (g,i))
    (h : Valid e s r z) : Silent r := by
  unfold Valid at h
  rw [line] at h
  rcases post_of_step h with ⟨_,_,_,took⟩|⟨_,rfl,_⟩
  · exact simple hi took
  simp [Silent]

theorem clear (hi : neutral i) (line : e.code[s.pc]? = some (g,i))
    (h : Next e s r z) : Silent r := by
  rcases h with v|f
  · exact neutral_valid hi line v
  cases f with
  | error => simp [Silent,StepOut.fail]
  | @unset _ _ _ _ full _ _ _ _ v _ =>
    exact (neutral_valid (s:={s with regs:=full}) hi line v).failed

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.clear
