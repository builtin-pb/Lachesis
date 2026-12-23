import Proofs.Snapshot.Fp8Gemm.Shared.Replies
import Proofs.Snapshot.Fp8Gemm.Shared.Words
import Proofs.Snapshot.Fp8Gemm.Grant.Free
import Proofs.Snapshot.Fp8Gemm.Defined.Commits
import Proofs.Snapshot.Fp8Gemm.Defined.Table

/-! # The four kinds of access

An access reads, writes or copies data; or it is a step of a barrier's word, below byte 344 of a CTA's shared memory; or
it reaches one of the machine's own words, alone; or it touches a cell of Tensor Memory, where a grant or a free may be. -/
namespace Lachesis.Gemm.Valid
open Front Project Flow Warp Traffic

/-- An access that moves data. -/
def plain {R : Type} {p : Perf} : Op R p → Bool
  | .read _ .ret _ | .read _ (.feed .src) _ | .read _ (.feed .tmem) _ | .read _ (.feed .acc) _ | .write .. | .copy _ => true
  | _ => false

/-- An access that begins, steps or waits for an mbarrier. -/
def counts {R : Type} {p : Perf} : Op R p → Bool
  | .fresh _ | .rmw _ (.mb ..) .. | .read .. => true
  | _ => false

/-- The machine's words this kernel uses. -/
def used : Loc → Bool | .bar .. | .cround .. | .meet .. | .alloc _ | .hand _ => true | _ => false

inductive Shape {R : Type} {p : Perf} (a : Access Loc R p) : Prop
  | plain (h : plain a.op = true)
  | mbar {c off : Nat} (small : off ≤ 336) (step : counts a.op = true) (fp : a.fp = bytes c off 8)
  | word {l : Loc} (used : used l = true) (fp : a.fp = [l])
  | cell {u row col : Nat} (m : Loc.cell u row col ∈ a.fp)

/-- An access of a unit; a copy's source is one that moves data. -/
def Member (u : List (Access Loc Nat .unit)) (a : Access Loc Nat .unit) : Prop :=
  Shape a ∧ ∀ s, a.op = .copy s → ∃ b, u[s]? = some b ∧ plain b.op = true ∧ b.op.writes = false

/-- Every access of a record has a shape. -/
def Shaped (r : StepOut Loc) : Prop :=
  (∀ st ∈ r.own, ∀ a, .acc a ∈ st → Shape a) ∧ ∀ u ∈ r.unit, ∀ a ∈ u, Member u a

variable {ℓ : KLaunch} {t : Thread ℓ} {s z : State} {r : StepOut Loc} {i : Instr Nat}
local notation "Eₜ" => Prog.env (ℓ.prog program) t

theorem shaped_met {x : Nat} {o : Bool} {mt : Meet} {rest : List (List (Ev Loc))} {s' : Option State} {ok : Bool}
    (step : meetStep Eₜ s i x o mt rest s' ok = some (r,z)) (hr : ∀ st ∈ rest, ∀ a, .acc a ∈ st → Shape a) : Shaped r := by
  simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at step
  obtain ⟨_,_,_,_,_,_,step⟩ := step
  split at step <;> cases step <;> refine ⟨fun st hs a ha => ?_,fun _ h => by cases h⟩
  · rcases List.mem_append.mp hs with hs|hs
    · simp only [syncEvs,meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp at ha <;> subst ha <;> exact .word rfl rfl
    exact hr st hs a ha
  cases List.mem_singleton.mp hs
  simp [meetEv] at ha

theorem one {x : Access Loc Empty .thread} (h : Shape x) : ∀ st ∈ [[Ev.acc x]], ∀ a, .acc a ∈ st → Shape a := by
  intro st hs a ha
  cases List.mem_singleton.mp hs
  cases List.mem_singleton.mp ha
  exact h

set_option maxRecDepth 64000 in
set_option maxHeartbeats 20000000 in
/-- The program has only the instructions of `uses`, with constant windows. -/
theorem usual : program.body.all (fun l => (Project.Defined.uses l.2).isSome) = true := by by_reduction

/-- The instructions whose operands place their accesses. -/
def aimed : Instr Nat → Bool
  | .mbInit .. | .arrive .. | .waitLoop .. | .cpBulk .. | .tryCancel .. | .commit .. | .alloc .. | .dealloc .. | .relinquish => true
  | _ => false

theorem multiplied {kd : MmaKind} {dst a b' i en : Src Nat} {o : Nat} {aT : Option Nat} {ms : List (Src Nat)}
    {sc : Option ((Src Nat × Nat) × (Src Nat × Nat))} (run : Took Eₜ s (.mma kd dst o a aT b' i ms sc en) r z) : Shaped r := by
  obtain ⟨_,_,us,rfl,each⟩ := Project.Words.multiplies run
  refine ⟨fun st hs a ha => ?_,fun u hu a ha => ?_⟩
  · cases List.mem_singleton.mp hs
    simp at ha
  rcases each u hu a ha with ⟨_,v,eq⟩|⟨_,⟨o,v,rfl|rfl,eq⟩|⟨v,eq⟩⟩ <;> exact ⟨.plain (by rw [eq]; rfl),by rw [eq]; nofun⟩

/-- The instructions whose form gives their accesses. -/
theorem simple (known : (Project.Defined.uses i).isSome) (run : Took Eₜ s i r z) (no : aimed i = false) : Shaped r := by
  obtain ⟨c,step⟩ := run
  have run : Took Eₜ s i r z := ⟨c,step⟩
  have bare {own : List (List (Ev Loc))} (h : ∀ st ∈ own, ∀ x ∈ st, ∀ a, x ≠ .acc a) : Shaped ⟨own,[]⟩ :=
    ⟨fun st hs a ha => (h st hs _ ha a rfl).elim,fun _ h => by cases h⟩
  revert known
  fun_cases Project.Defined.uses i <;> intro known <;> (try cases known; done) <;> (try cases no; done)
  case case3 =>
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨fun st hs a ha => ?_,fun _ h => by cases h⟩
    cases List.mem_singleton.mp hs
    obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
    cases eq
    exact .plain rfl
  case case8 =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨fun st hs a ha => ?_,fun _ h => by cases h⟩
    cases List.mem_singleton.mp hs
    obtain ⟨_,_,eq⟩ := List.mem_map.mp ha
    cases eq
    exact .plain rfl
  case case6 fld =>
    have : r = ⟨[],[]⟩ := by
      rcases fld with _|⟨_,_⟩ <;>
        simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step <;>
        cases_type* And Exists <;> subst_vars <;> rfl
    subst this
    exact bare (by simp)
  case case33 =>
    exact shaped_met step fun st hs a ha => by cases List.mem_singleton.mp hs; simp at ha
  case case7 =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at step
    obtain ⟨_,_,_,_,_,_,step⟩ := step
    have part {own : List (List (Ev Loc))} {us : List (Access Loc Nat .unit)} (ho : ∀ st ∈ own, ∀ a, .acc a ∈ st → Shape a)
        (hu : ∀ a ∈ us, Member us a) : Shaped ⟨own,[us]⟩ := ⟨ho,fun u m => by cases List.mem_singleton.mp m; exact hu⟩
    rcases tcIssue_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩ <;> refine part (fun st hs a ha => ?_) fun a ha => ?_
    · rcases List.mem_cons.mp hs with rfl|hs
      · simp at ha
      simp only [syncEvs,meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp at ha <;> subst ha <;> exact .word rfl rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; exact ⟨.plain rfl,nofun⟩
    · simp only [meetEv,List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl <;> simp at ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha; exact ⟨.plain rfl,nofun⟩
  all_goals try exact multiplied run
  all_goals
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    try (cases_type* And Exists)
  all_goals first
    | (subst_vars; exact bare (by simp))
    | (refine shaped_met ‹_› fun st hs => ?_
       try unfold barEvs at hs
       first
         | cases hs; done
         | exact one (.word rfl rfl) st hs
         | (rcases List.mem_append.mp hs with hs|hs
            · exact one (.word rfl rfl) st hs
            exact one (.word rfl rfl) st hs))

end Lachesis.Gemm.Valid
