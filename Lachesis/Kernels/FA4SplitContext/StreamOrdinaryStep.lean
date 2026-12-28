import Kernels.FA4SplitContext.StreamOrdinaryLocal
import Kernels.FA4SplitContext.FStep

/-! # The forward instructions accessing the inputs
Check the decoded instructions, including guarded instructions regardless
of which lane reaches them. The atomic and map updates are numeric.
Failed records retain their original accesses. -/
namespace Lachesis.FA4SplitContext.Verification.Payload
open Front Flow Tile
open Tile.Input.Async (localOnly)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {i : Instr Reg} {u : Told} {v : Pick}
  {k : Nat} {e : Env Reg Location}

private def fixed : Instr Reg → Bool
  | .alu .. | .approx .. | .unpack .. | .bra .. | .elect ..
  | .fence .. | .shfl .. | .policy .. | .tcWait .. | .mapa ..
  | .setmaxnreg | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit
  | .relinquish | .bar .. | .trap
  | .mbInit .. | .arrive _ (.sp .shared) .. | .commit _ none
  | .waitLoop _ .cta _ _ .parity .. | .alloc .. | .tcSt .. | .dealloc .. | .tcLd .. => true
  | _ => false

private def direct : Instr Reg → Bool
  | .ld .weak .. | .st .. | .atom .. | .tmapReplace .. | .prefetchMap .. | .tmapAcquire .. => true
  | _ => false

private def accepts (i : Instr Reg) :=
  fixed i || direct i || match i with
  | .cpBulk (.sp .shared) .. | .mma .. => true
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 7000000 in
private theorem table : (List.range 5311).all (fun i => accepts (lineAt i).2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
private theorem unchanged (h : fixed i) :
    Instr.step (localOnly e) s u v i = Instr.step e s u v i := by
  unfold fixed at h
  split at h <;> first | contradiction | rfl

set_option maxHeartbeats 1100000 in
private theorem simple (h : direct i) (step : Instr.step e s u v i=some (r,z)) : Good S r := by
  unfold direct at h
  split at h <;> try contradiction
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    cases_type* Exists And
    subst_vars
    try solve | simp [Good]
  all_goals
    refine ⟨?_,by simp⟩
    intro st hs b hb l _ _
    obtain rfl := List.mem_singleton.mp hs
  · obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hb
    cases eq
    exact load
  · obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hb
    cases eq
    exact store
  all_goals
    cases List.mem_singleton.mp hb
    exact atom

variable (H : History c S p f a) (ht : t.1.val=1)
include H ht

private theorem run (hi : accepts i) (step : Instr.step (S.prog.env t) s u v i=some (r,z)) :
    Good S r := by
  unfold accepts at hi
  rw [Bool.or_eq_true,Bool.or_eq_true] at hi
  rcases hi with (fixed|dir)|other
  · exact restricted H ht step (unchanged fixed)
  · exact simple dir step
  split at other
  · exact bulk H ht step
  · exact restricted H ht step (Input.Async.mma_eq (plain H ht).1)
  contradiction

private theorem actual (h : Valid (S.prog.env t) s r z) : Good S r := by
  unfold Valid at h
  split at h
  next g op line =>
    obtain ⟨lt,eq⟩ := line_of H ht line
    have cls := List.all_eq_true.mp table _ (List.mem_range.mpr lt)
    rw [eq] at cls
    rcases post_of_step h with ⟨_,_,_,did⟩|⟨_,rfl,_⟩
    · exact run H ht cls did
    simp [Good]
  contradiction

theorem record (hr : (H.runs t)[k]?=some r) : Good S r := by
  obtain ⟨_,issue⟩ := H.issued.1 t
  obtain ⟨_,_,_,step,_⟩ := issues_at issue hr
  rcases step with good|bad
  · exact actual H ht good
  cases bad with
  | error => simp [Good,StepOut.fail]
  | unset _ _ _ good _ =>
    obtain ⟨th,un⟩ := actual H ht good
    refine ⟨?_,un⟩
    intro st hs x hx
    rcases List.mem_append.mp hs with early|last
    · exact th st early x hx
    cases List.mem_singleton.mp last
    simp at hx

end Lachesis.FA4SplitContext.Verification.Payload
#print axioms Lachesis.FA4SplitContext.Verification.Payload.record
