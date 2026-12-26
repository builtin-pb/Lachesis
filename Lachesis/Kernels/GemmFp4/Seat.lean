import Kernels.GemmFp4.Beats
import Kernels.GemmFp4.Scalar

/-! # The offer made at a given meeting number

Count meetings on the prefix before the line. The meeting itself need not succeed.
On all lanes of a warp the symbolic call gives the same offer at that count. -/
namespace Lachesis.GemmFp4
open Front Static Warp
open Flow (State Took)
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {t u : Thread ℓ} {env : Env Reg Loc} {s z : State} {r : StepOut Loc}
  {o : Offer} {ins : Offers} {l : Loc} {i : Instr Reg}

private def otherMeeting : Instr Reg → Bool
  | .cluArrive .. | .cluWait | .elect .. | .tcWait .. => true
  | _ => false

private theorem other_zero (kind : otherMeeting i) (v : Took env s i r z) (met : MeetR r l o ins) :
    o.arg = (argOf env s i).getD 0 := by
  obtain ⟨told,pick,step⟩ := v
  cases i <;> try contradiction
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    try cases_type* And Exists
    obtain ⟨st,hs,he⟩ := met.mem
    obtain ⟨_,eq,_⟩ := meetStep_read ‹_›
    rw [← eq] at hs
    cases h : MeetOk s told.ins <;>
      simp [h,syncEvs,StepOut.fail,meetEv] at hs <;>
      rcases hs with rfl|rfl|rfl <;> simp at he <;> obtain ⟨_,rfl,_⟩ := he <;> rfl

private theorem call_arg {rank tid tid' z i k p : Nat} {f f' : Nat → Nat}
    {s' : State} {env' : Env Reg Loc} (warp : tid / 32 = tid' / 32)
    (mask : (call ℓ rank tid z i k f p).mask.isSome) :
    (checkedI (call ℓ rank tid z i k f p) || otherMeeting (call ℓ rank tid z i k f p)) ∧
    argOf env s (call ℓ rank tid z i k f p) = argOf env' s' (call ℓ rank tid' z i k f' p) := by
  revert mask
  by_lines intro mask; first | contradiction | exact ⟨rfl,rfl⟩ | (rw [← warp]; exact ⟨rfl,rfl⟩)

private theorem offered {s' : State} {f : Nat → Nat} {c : Slot} {win : Bool}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (mem : c ∈ tape t win) (at_ : c.At ((ℓ.prog text.program).env t) s)
    (v : Valid ((ℓ.prog text.program).env t) s r z) (met : MeetR r l o ins) :
    c.meets = true ∧ o.site = c.spot.pc ∧
      ∀ u : Thread ℓ, t.1.val = u.1.val → t.2.val / 32 = u.2.val / 32 →
        o.arg = (argOf env s' (callAt u c.spot f)).getD 0 := by
  have what := at_.2
  cases op : c.op with
  | none =>
    simp only [op] at what
    rw [what.2 r z v] at met
    simp [MeetR] at met
  | some j =>
    simp only [op] at what
    obtain ⟨_,insn,_,made_i,iff⟩ := what
    have eq : c.call s = some insn := by rw [Slot.call,op]; exact made_i
    have table := (tape_call h a mem).resolve_left (by simp [op]) s
    have tame := (iff r z).mp v
    obtain ⟨told,pick,step⟩ := (iff r z).mp v
    obtain ⟨mask,_,_,site,arg,_⟩ := (instr_facts (g := none) rfl step).meet _ _ _ met
    refine ⟨(made_meets eq).trans mask,site.trans at_.1,?_⟩
    intro u cta warp
    obtain ⟨er,ek,ep⟩ := role_eq cta warp
    have line := Option.some.inj (table.symm.trans eq)
    rw [← line] at mask arg tame
    obtain ⟨kind,agree⟩ := call_arg (env := (ℓ.prog text.program).env t) (env' := env)
      (s := s) (s' := s') (f' := f) warp mask
    unfold callAt at arg ⊢
    rw [← er,← ep,show role u true = role t true by simp [role,er,ek],← agree]
    simp only [Bool.or_eq_true] at kind
    rcases kind with yes|other
    · rw [arg yes]; rfl
    · exact other_zero other tame met

/-- After a checked prefix, a meeting offers the lane-independent argument of its
numbered call. This covers a meeting whose own checks fail. -/
theorem seat {win : Bool} {rs : List (StepOut Loc)}
    {x : Flow.Tape ((ℓ.prog text.program).env t) rs}
    (h : Contract ℓ text.program) (a : ℓ.Admits text.program)
    (ans : Answers 0 t win x)
    (v : Valid ((ℓ.prog text.program).env t) (x.st rs.length) r z) (met : MeetR r l o ins) :
    ∃ p, (beats (tape t win))[(x.st rs.length).meets]? = some p ∧ o.site = p.pc ∧
      ∀ u : Thread ℓ, t.1.val = u.1.val → t.2.val / 32 = u.2.val / 32 →
        o.arg = (argOf ((ℓ.prog text.program).env u) ((ℓ.prog text.program).env u).start
          (callAt u p (fun _ => 0))).getD 0 := by
  have step := slot_steps h a t win x ans
  have path := follows h a t win x
  have prior : ∀ j < rs.length, ∀ c, (tape t win)[j]? = some c → c.Good x j :=
    fun j lt c hit => (step j lt.le c hit).2 lt
  have len := (thread_checked h a t win x ans).1
  have lt : rs.length < (tape t win).length := by
    refine len.lt_of_ne fun eq => ?_
    have end' := path.2 fun m b hit => by
      rw [Nat.zero_add]
      exact prior m (by rw [eq]; exact (List.getElem?_eq_some_iff.mp hit).choose) b hit
    rw [Nat.zero_add,← eq] at end'
    have last : Exited ((ℓ.prog text.program).env t) (x.st rs.length) := List.getElem?_eq_none end'.ge
    unfold Exited at last
    rw [Valid,last] at v
    exact v
  have hit := List.getElem?_eq_getElem lt
  have at_ := path.1 _ _ hit (by simpa only [Nat.zero_add] using prior)
  rw [Nat.zero_add] at at_
  obtain ⟨met',site,_⟩ := offered (env := (ℓ.prog text.program).env t)
    (s' := (ℓ.prog text.program).env t |>.start) (f := fun _ => 0) h a (List.mem_of_getElem? hit) at_ v met
  refine ⟨_,?_,site,fun u ct wp => ?_⟩
  · rw [beats_count path len prior]
    exact beat_at hit met'
  exact (offered (env := (ℓ.prog text.program).env u) (s' := ((ℓ.prog text.program).env u).start)
    (f := fun _ => 0) h a (List.mem_of_getElem? hit) at_ v met).2.2 u ct wp

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.seat
