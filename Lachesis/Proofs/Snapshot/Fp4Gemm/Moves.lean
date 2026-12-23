import Proofs.Snapshot.Fp4Gemm.StallPay
import Proofs.Snapshot.Fp4Gemm.StallBars
import Proofs.Snapshot.Fp4Gemm.StallLeave
import Proofs.Snapshot.Fp4Gemm.StallPayers
import Proofs.Snapshot.Fp4Gemm.LedgerProjects
import Proofs.Snapshot.Fp4Gemm.HandleStray
import Proofs.Snapshot.Fp4Gemm.Handle
import Proofs.Snapshot.Fp4Gemm.Reckoned

/-! # No launch hangs

A launch that stopped for good has a tale (`Halt.tale`), and each of its stopped threads lacks one stopped at an earlier time
of the timetable (`lacking`): a lane of its warp, a thread of its cluster, a seat of its CTA's barrier, a payment of an
mbarrier, or the other CTA's step at the allocator. The timetable has no such descent (`Stall.timetable`). -/
namespace Lachesis.Fp4
open Front Static Project Warp Protocol
open Flow (Term Valuation State Took)

variable {ℓ : KLaunch} {C : Stall (ℓ.prog program)} {v : View ℓ C.runs C.H} {live : Thread ℓ → Nat} {wins : Thread ℓ → Bool}
  {t s : Thread ℓ} {a i j k m n : Nat} {r : StepOut Loc} {c : Slot} {p : Spot} {win : Bool}

/-- A copy of scale factors, or a policy's creation, waits for nothing. -/
theorem quiet_line {x : Nat → Nat} {σ z : State} (line : p.pc ∈ quietLines) (run : Took ((ℓ.prog program).env t) σ (callAt t p x) r z) : ¬Blocks r := by
  have form : (∃ d, callAt t p x = .createPolicy d (.imm 1065353216)) ∨ ∃ a l, callAt t p x = .tcCp .s32x128b (.imm a) 0 (.imm l) := by
    rw [callAt]
    simp only [quietLines,List.mem_cons,List.not_mem_nil,or_false] at line
    rcases line with e | e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e] <;> first
      | exact .inl ⟨_,rfl⟩
      | exact .inr ⟨_,_,rfl⟩
  rcases form with ⟨d,e⟩ | ⟨a,l,e⟩ <;> rw [e] at run
  · obtain ⟨_,_,rfl,_⟩ := Shape.createPolicy run; simp [Blocks]
  · obtain ⟨_,step⟩ := run
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
    simp [Blocks]

/-- The first line's part of a head's place. -/
theorem time_head (low : p = ⟨0,0,0,0,p.pc⟩) (early : p.pc < 378) (k : Nat) : time t p k = toLex (0,toLex (p.pc,toLex (0,tick t p.pc k))) := by
  rw [low,time,ite_eq_left rfl,ite_eq_right (by dsimp only; omega)]

theorem time_gate (sits : Sits false t) (k : Nat) : time t (visit false t n) k = toLex (0,toLex (644,toLex (0,k))) := by
  have five : kind t ≠ 5 := sits
  simp only [visit,Bool.false_eq_true,ite_false]
  by_cases four : kind t = 4
  · simp [time,four,tick]
  · simp [time,four,tick]

theorem tick_visit {one : Bool} (k : Nat) : tick t (visit one t n).pc k = k := by
  have := visit_line one t n
  simp only [barLines,List.mem_cons,List.not_mem_nil,or_false] at this
  unfold tick
  rcases this with e | e | e | e | e <;> rw [e] <;> simp

/-- **A seat's arrival for an earlier use, or the same, is due before the wait.** -/
theorem bar_sooner {one : Bool} (cta : s.1.val = t.1.val) (ss : Sits one s) (st : Sits one t) (le : k ≤ n) (hn : n < uses one t) :
    time s (visit one s k) 2 < time t (visit one t n) 3 := by
  have pairs : pair s = pair t := by unfold pair; rw [cta]
  cases one with
  | false => rw [time_gate ss,time_gate st,time_lt]; omega
  | true =>
    have same := visit_same (one := true) pairs (.inl rfl)
    have w : Alike' s t := .inr ⟨ss,st⟩
    obtain ⟨a,ha,_,ea⟩ := (visit_iff (t := s) (win := false) (visit_line true s k)).mpr ⟨true,ss,k,by rw [(same 0).2]; omega,rfl⟩
    obtain ⟨b,hb,_,eb⟩ := (visit_iff (t := t) (win := false) (visit_line true t n)).mpr ⟨true,st,n,hn,rfl⟩
    rcases le.lt_or_eq with lt | rfl
    · rw [← ea,← eb]
      exact time_later w ha hb pairs (by rw [ea,eb,(same k).1]; exact visit_lt lt hn) 2 3
    · rw [(same k).1]
      exact time_same w _ (by rw [← (same k).1,tick_visit,(same k).1,tick_visit]; decide)

namespace Halt
variable (H : Halt C v live wins) (T : Tale v live wins)
include H T

/-- A thread held by its warp stands at a meeting, and lacks a lane. -/
theorem lacks_warp (join : C.Joining t (live t)) (hc : (tape t (wins t))[live t]? = some c) (a : Nat) : Lacks C wins t c.spot a := by
  have meets := H.joins join hc (T.prior le_rfl)
  obtain ⟨s,cta,warp,late⟩ := join.lacks H.whole
  exact H.lacks_lane T hc meets (congrArg Fin.val cta) warp late a

/-- **Every stopped thread lacks a thread stopped at an earlier time.** -/
theorem lacking (P : (ledger T).Projects C.H) (payers : Payers ℓ) (seeds : Seeds T) (wait : C.At t (live t) a)
    (hc : (tape t (wins t))[live t]? = some c) : Lacks C wins t c.spot a := by
  obtain ⟨c',r,hc',op,row,blocks,pc,run⟩ := H.here T wait.waiting
  obtain rfl := Option.some.inj (hc.symm.trans hc')
  have mem := List.mem_of_getElem? hc
  have made : Made t (wins t) c.spot := ⟨c,mem,op,rfl⟩
  rcases H.sorts wait.waiting with join | line
  · exact H.lacks_warp T join hc a
  rw [pc] at line
  rcases List.mem_append.mp line with line | line
  swap
  · exact absurd blocks (quiet_line line run)
  rcases List.mem_append.mp line with line | line
  swap
  · exact H.word_behind T P payers seeds wait hc line
  have kinds : c.spot.pc ∈ [98,116,156] ∨ c.spot.pc ∈ barLines ∨ c.spot.pc ∈ tensorLines := by
    revert line; generalize c.spot.pc = q; revert q; decide
  rcases kinds with line | line | line
  · -- the cluster barrier
    obtain join | ⟨zero,s,_,⟨b₀,k,j,h⟩,b,hb,lt⟩ := H.round_behind wait.waiting hc line fun s _ m hm a ha _ => T.good s m a hm ha
    · exact H.lacks_warp T join hc a
    refine ⟨s,b,List.mem_of_getElem? hb,k,⟨_,k,b,⟨b₀,j,h⟩,hb,.inr ⟨rfl,le_rfl⟩⟩,?_⟩
    have flat {t : Thread ℓ} {c : Slot} (hc : c ∈ tape t (wins t)) (part : c.spot.part = 0) : c.spot = ⟨0,0,0,0,c.spot.pc⟩ := by
      obtain ⟨_,_,e,_⟩ := head_slot hc part; rw [e]
    have part : b.spot.part = 0 := by rw [Spot.lt_def] at lt; omega
    have low : c.spot.pc ≤ 156 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at line; omega
    have fb := flat (List.mem_of_getElem? hb) part
    have fc := flat mem zero
    rw [fb,fc,Spot.lt_def] at lt
    dsimp only at lt
    rw [time_head fb (by omega),time_head fc (by omega),time_lt]; omega
  · -- a barrier of the CTA
    obtain ⟨one,sits,n,hn,at_⟩ := (visit_iff line).mp made
    obtain join | ⟨rfl,s,cta,ss,k,le,lt,behind⟩ := H.bar_behind T wait hc sits hn at_
    · exact H.lacks_warp T join hc a
    obtain ⟨d,md,_,sd⟩ := (visit_iff (t := s) (win := wins s) (visit_line one s k)).mpr ⟨one,ss,k,lt,rfl⟩
    exact ⟨s,d,md,2,sd ▸ behind,by rw [sd,at_]; exact bar_sooner cta ss sits le hn⟩
  · -- the allocator
    obtain ⟨_,spot | spot | spot⟩ := (steps_iff line).mp made
    · exact (H.take_behind T wait hc spot).elim (H.lacks_warp T · hc a) id
    · exact (H.quit_behind T wait hc spot).elim (H.lacks_warp T · hc a) id
    · exact (H.free_behind T wait hc spot).elim (H.lacks_warp T · hc a) id

/-- **A stopped launch is impossible.** -/
theorem absurd (P : (ledger T).Projects C.H) (payers : Payers ℓ) (seeds : Seeds T) : False := by
  refine C.timetable (tapes wins) time (fun t a ha b hb k k' le => time_up t ha hb le) (fun t i k wait => ?_) (fun t i k c wait hc => ?_)
  · obtain rfl := H.stop wait.waiting
    obtain ⟨c,_,hc,_⟩ := H.here T wait.waiting
    exact ⟨c,hc⟩
  · obtain rfl := H.stop wait.waiting
    obtain ⟨s,b,hb,k',behind,lt⟩ := H.lacking T P payers seeds wait hc
    exact ⟨s,b,hb,k',behind,lt⟩

end Halt

/-- **No launch hangs.** -/
theorem moves (h : Host ℓ) : ¬(ℓ.prog program).Hangs := fun hang => by
  obtain ⟨C,v,live,wins,H⟩ := Halt.of_hangs h reckoned hang
  have T := H.tale (strays h) fun R => handle_zero R H.kept reckoned h H.won (steps_all reckoned h) (fetches_all v reckoned h)
  exact H.absurd T (projects T) (payers h) fun _ real p => seeds T real p

end Lachesis.Fp4
