import Kernels.AllReduce.History
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Ordinary

/-! # Following one thread past the end of a prefix

The track is indexed by the number of instructions, counting silent lines. It agrees with the issued prefix, including failures. Beyond the prefix choose any next step, preferring the right parameter value where possible. No events are added to the execution. The extension lets the same description of a thread serve when it runs through to exit, stops part way, or never starts. -/

namespace Lachesis.AllReduce
open Front Flow

variable {L : Type}

/-- The continuation at an instruction is unconstrained after exit. -/
structure Track (e : Env Reg L) (good : StepOut L → Prop) where
  state : Nat → State
  recd : Nat → StepOut L
  next (i : Nat) : ¬Exited e (state i) → Next e (state i) (recd i) (state (i+1))
  prefer (i : Nat) : (∃ r z, Valid e (state i) r z ∧ good r) → good (recd i)

namespace Track
variable {e : Env Reg L} {good : StepOut L → Prop}

private theorem choose_step (e : Env Reg L) (good : StepOut L → Prop) (s : State) :
    ∃ r z, (¬Exited e s → Next e s r z) ∧ ((∃ a b, Valid e s a b ∧ good a) → good r) := by
  classical
  by_cases h : ∃ a b, Valid e s a b ∧ good a
  · obtain ⟨a,b,hv,ha⟩ := h
    exact ⟨a,b,fun _ => .inl hv, fun _ => ha⟩
  by_cases v : ∃ a b, Valid e s a b
  · obtain ⟨a,b,hv⟩ := v
    exact ⟨a,b,fun _ => .inl hv, fun hz => (h hz).elim⟩
  push Not at v
  cases line : e.code[s.pc]? with
  | none => exact ⟨⟨[],[]⟩,s,fun hn => (hn line).elim, fun hz => (h hz).elim⟩
  | some gi =>
    obtain ⟨g,i⟩ := gi
    exact ⟨_,_,fun _ => .inr (.error (.all 0) line v),fun hz => (h hz).elim⟩

private theorem tail (e : Env Reg L) (good : StepOut L → Prop) (s : State) :
    ∃ T : Track e good, T.state 0 = s := by
  choose r z hn hg using choose_step e good
  let st : Nat → State := Nat.rec s (fun _ x => z x)
  exact ⟨⟨st,fun i => r (st i),fun i => hn (st i),fun i => hg (st i)⟩,rfl⟩

private def prepend (T : Track e good) (s : State) (r : StepOut L)
    (hn : Next e s r (T.state 0)) (hp : (∃ a b, Valid e s a b ∧ good a) → good r) :
    Track e good where
  state i := Nat.casesOn i s T.state
  recd i := Nat.casesOn i r T.recd
  next := by rintro (_|i); exact fun _ => hn; exact T.next i
  prefer := by rintro (_|i); exact hp; exact T.prefer i

/-- Where an issued step has no valid alternative, retain that very step. Thus any
disagreement at the boundary can be analyzed as a pair of valid steps of one instruction. -/
private theorem following (e : Env Reg L) (good : StepOut L → Prop) (z : State)
    (out : Option (StepOut L)) (next : ∀ r, out = some r → ∃ w, Next e z r w) :
    ∃ T : Track e good, T.state 0 = z ∧
      ∀ r, out = some r → T.recd 0 = r ∨ ∃ w, Valid e z r w := by
  obtain ⟨T,hT⟩ := tail e good z
  cases out with
  | none => exact ⟨T,hT,by simp⟩
  | some r =>
    obtain ⟨w,hw|hf⟩ := next r rfl
    · refine ⟨T,hT,?_⟩
      rintro _ h
      cases h
      exact .inr ⟨_,hw⟩
    · obtain ⟨V,hV⟩ := tail e good w
      subst w
      let U := V.prepend z r (.inr hf) (fun ⟨a,b,h,_⟩ => (hf.noStep.2 a b h).elim)
      exact ⟨U,rfl,fun _ h => .inl (Option.some.inj h)⟩

/-- Extend an arbitrary issued prefix while retaining its particular endpoint. -/
theorem extend {s z : State} {rs : List (StepOut L)}
    (hi : Issues e s rs z) (hg : ∀ r ∈ rs, good r)
    (out : Option (StepOut L)) (next : ∀ r, out = some r → ∃ w, Next e z r w) :
    ∃ T : Track e good, T.state 0 = s ∧ T.state rs.length = z ∧
      (∀ r, out = some r → T.recd rs.length = r ∨ ∃ w, Valid e z r w) ∧
      ∀ ⦃i r⦄, rs[i]? = some r → T.recd i = r ∧ Next e (T.state i) r (T.state (i+1)) := by
  induction rs generalizing s with
  | nil =>
    obtain ⟨T,ht,hn⟩ := following e good z out next
    obtain rfl : z = s := hi
    exact ⟨T,ht,ht,hn,by simp⟩
  | cons r rs ih =>
    obtain ⟨a,hn,hi⟩ := hi
    obtain ⟨T,ha,hz,he,hr⟩ := ih hi (fun b hb => hg b (List.mem_cons_of_mem _ hb))
    subst a
    let U := T.prepend s r hn (fun _ => hg r (by simp))
    refine ⟨U,rfl,hz,he,?_⟩
    rintro (_|i) b h
    · cases h; exact ⟨rfl, hn⟩
    · exact hr h

variable (T : Track e good) {i : Nat} {g : Guard Reg} {op : Instr Reg}

/-- A valid choice at this instruction excludes both kinds of failure by absence of a step. -/
theorem valid (can : ∃ r z, Valid e (T.state i) r z) :
    Valid e (T.state i) (T.recd i) (T.state (i+1)) := by
  obtain ⟨r,z,hv⟩ := can
  rcases T.next i (fun he => by unfold Valid at hv; rw [show e.code[_]? = none from he] at hv; exact hv) with h|h
  · exact h
  exact (h.noStep.2 r z hv).elim

theorem took (line : e.code[(T.state i).pc]? = some (none,op))
    (can : Can e (T.state i) op) : Took e (T.state i) op (T.recd i) (T.state (i+1)) :=
  Flow.took line rfl (T.valid (can.valid line rfl))

theorem live (line : e.code[(T.state i).pc]? = some (g,op)) :
    Next e (T.state i) (T.recd i) (T.state (i+1)) :=
  T.next i fun he => by cases line.symm.trans he

end Track
end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.Track.extend
