import Proofs.Snapshot.Fp8Gemm.Iterations.LoadState
import Proofs.Snapshot.Fp8Gemm.Iterations.Scans
import Proofs.Snapshot.Fp8Gemm.Iterations.Visits
import Proofs.Snapshot.Shared.Project.Window

/-! # Recover both passes for every loader assignment -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {n i j k : Nat}
namespace Load

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "A" => v.head t

set_option maxRecDepth 3000
set_option maxHeartbeats 600000

open Relay

/-- The first pass cannot be skipped. Its counter can start very near
wraparound. The second pass has its own starting word. -/
theorem first (init : (X).reach j 410 (state ℓ n)) :
    ∃ k l p, (X).Passage j k 410 439 ∧
      (X).Series k l 439 489 (limit ℓ) (front ℓ n) p := by
  obtain ⟨r,pre,gate⟩ := Calculation.move (X) (v.start t) start_ok init (result_start h n)
  have enter : (X).reach (r+1) 435 (mid ℓ n 0) := (X).jump_over (v.start t) bypass gate
  obtain ⟨k,pre',run⟩ := Calculation.move (X) (v.start t) arm_ok enter (result_arm ℓ n)
  obtain ⟨l,p,s⟩ := Calculation.loop (X) (v.start t) warm_ok again (bounds h).1
    (inv:=front ℓ n) run (result_warm h n)
  exact ⟨k,l,p,(pre.join (gate.cross enter (by decide))).join pre',s⟩

theorem passes (init : (X).reach j 410 (state ℓ n)) :
    ∃ k p q, (X).Passage j k 410 543 ∧ (X).reach k 543 (state ℓ (n + count ℓ)) ∧
    (X).Window j k 439 489 (limit ℓ) (front ℓ n) p ∧
    (X).Window j k 495 542 (extra ℓ) (tail ℓ (n+limit ℓ)) q ∧
    (∀ l < limit ℓ, ∀ r < extra ℓ, p (l+1) ≤ q r) ∧ (X).Score j k (calls ℓ) := by
  obtain ⟨k,l,p,pre,s⟩ := first v init
  have initial := (Trace.Score.of_passage pre (fun le => (init le).1) prep).join
    (s.score warmup early)
  rw [List.nil_append] at initial
  have warmup := pre.join (s.passage (by decide))
  have choose' := result_choose ℓ n
  rw [ite_eq_right (Nat.ne_of_gt (bounds h).1)] at choose'
  obtain ⟨m,bridge,gate⟩ := Calculation.move (X) (v.start t) choose_ok s.out choose'
  have step := (X).jump_over (v.start t) skip gate
  have test : short ℓ = 0 ↔ 0 < extra ℓ := h.trip_branches.2.2.2.1
  rw [← (bounds h).2.2.1, ← Nat.add_assoc]
  by_cases pos : 0 < extra ℓ
  · rw [ite_eq_left (test.mpr pos)] at step
    obtain ⟨r,restart,inv⟩ :=
      Calculation.move (X) (v.start t) reload_ok step (result_reload h (n+limit ℓ))
    obtain ⟨z,q,next⟩ := Calculation.loop (X) (v.start t) more_ok back pos
      (inv := tail ℓ (n+limit ℓ)) inv (result_more h (n+limit ℓ))
    have span := (bridge.join (gate.cross step (by decide))).join restart
    have post := next.passage (by decide)
    have done : (X).Passage z z 543 543 :=
      ⟨le_rfl,le_rfl,by intros; omega,fun le => (next.out le).1⟩
    have route := (Trace.Score.of_passage span (fun le => (s.out le).1) gap).join
      (next.score remainder late)
    rw [List.nil_append] at route
    refine ⟨z,p,q,(warmup.join span).join post,?_,s.enclose pre (span.join post),
      next.enclose (warmup.join span) done,fun _ l _ r =>
        (s.within l).2.2.trans (span.le.trans (next.within r).1),initial.join route⟩
    exact next.out.left.left
  rw [ite_eq_right (mt test.mp pos)] at step
  have span := bridge.join (gate.cross step (by decide))
  have out := warmup.join span
  have zero : extra ℓ = 0 := by omega
  rw [zero,Nat.add_zero]
  have route := (Trace.Score.of_passage bridge (fun le => (s.out le).1) done).join
    (Trace.Score.last bridge choice)
  refine ⟨m+1,p,id,out,step.left,s.enclose pre span,Trace.Window.empty ?_ rfl,by intros; omega,?_⟩
  case refine_2 =>
    unfold calls
    rw [zero]
    exact initial.join route
  intro r lo hi live
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
  · exact .inl (lt_trans (((warmup.join bridge).inside lo lt live).2) (by decide))
  rw [eq,(gate (eq ▸ live)).1]
  exact .inl (by decide)

theorem current (role : View.assigned t .loader) (seen : Present v t)
    (hi : i ≤ (v.book t).last) :
    (X).reach (A i) 410 (state ℓ (i * count ℓ)) := by
  refine cyclic v (p:=543) (vs:=fun n => state ℓ (n * count ℓ)) role ?_ ?_ (fun _ => last) hi
  · apply prepare v (vs:=fun n => state ℓ (n * count ℓ)) role (init:=[(13,some (K ℓ))])
    · intro ent
      rw [Nat.zero_mul]
      exact Calculation.move (X) (v.start t) init_ok ent (result_init h)
    · intro k _ le pc
      exact ⟨dimension v seen le (pc.symm ▸ (by decide : 2 < 373))
        (pc.symm ▸ (by decide : 373 ≤ 1853)),trivial⟩
  · intro m _ ent
    obtain ⟨k,_,_,line,z,_⟩ := passes v ent
    rw [Nat.succ_mul]
    exact ⟨k,line,z⟩

end Load

end Lachesis.Gemm.Iterations
