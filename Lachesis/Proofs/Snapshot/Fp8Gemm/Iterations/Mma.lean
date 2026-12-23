import Proofs.Snapshot.Fp8Gemm.Iterations.MmaState
import Proofs.Snapshot.Fp8Gemm.Iterations.Visits
import Proofs.Snapshot.Shared.Project.Window
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaScans

/-! # The unsplit multiply loop and the pair leader -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {i j k : Nat}
namespace Mma

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

open Relay

section
set_option maxHeartbeats 3000000
set_option maxRecDepth 65000

theorem paired : Interval.check ⟨879,1013,[]⟩ program.body := by by_reduction
theorem guard_site : program.body[853]? =
    some (none,.alu (.setp .ne 32 false) 720 [.reg 24,.imm 0]) := by by_reduction
theorem guard_saved : Interval.check ⟨854,878,[720]⟩ program.body := by by_reduction
end

theorem side (live : k ≤ L) (lo : 13 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1081) :
    ((X).st k).regs 24 = some (R%2) := by
  have eq : AluOp.apply (.and 32) [R,1] = R%2 := by
    change (R &&& (2^1-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [← eq]
  refine (X).calculate (v.start t) rfl live saved low lo hi ?_
  intro j lt pc
  have hr : ((X).st j).regs 23 = some R := by
    refine (X).calculate (xs:=[R]) (v.start t) rfl (by omega) rank_saved save_rank
      (by omega) (by omega) ?_
    intro r hlt hp
    have arg := Interval.initial (X) rank_live (v.start t) rfl (by omega : r ≤ L) hp.le
    change ((X).st r).regs 1 = some R at arg
    simp [TState.val,arg]
  simp [TState.val,hr]

theorem pair_leader (live : k ≤ L)
    (lo : 878 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1013) : R%2 = 0 := by
  obtain ⟨j,lt,pc,next,_⟩ := Interval.source (X) paired (by rw [v.start]; rfl) live lo hi
  have guard := (X).calculate (xs:=[R%2,0]) (v.start t) rfl (j:=j) (by omega) guard_saved
    guard_site (by omega) (by omega) (fun r hl he => by
      have reg := side v (t:=t) (k:=r) (by omega) (by omega) (by omega)
      simp [TState.val,reg])
  by_contra odd
  rw [show R%2 = 1 by omega] at guard
  have q : ((X).st (j+1)).pc = 1014 :=
    ((X).jump (v.start t) bypass pc guard (lt.trans_le live)).1
  have := next.2
  omega

theorem visits (init : (X).reach j 853 (header ℓ i)) :
    ∃ k p, (X).Passage j k 853 1024 ∧ (X).reach k 1024 (header ℓ (i+1)) ∧
      (X).Window j k 895 1002 (count ℓ) (iter ℓ i) p ∧
      (X).Score j k (ballotsAt ℓ) := by
  obtain ⟨q,pre,gate⟩ := Calculation.move (X) (v.start t) pair_ok init (result_pair ℓ i)
  have active : (X).reach (q+1) 879 (header ℓ i) := (X).jump_over (v.start t) bypass gate
  obtain ⟨r,chk,test⟩ := Calculation.move (X) (v.start t) test_ok active (result_test h i)
  have run : (X).reach (r+1) 890 (header ℓ i) := (X).jump_over (v.start t) skip test
  obtain ⟨w,enter,loop⟩ := Calculation.move (X) (v.start t) arm_ok run (result_arm h i)
  obtain ⟨l,p,walk⟩ := Calculation.loop (X) (v.start t) tick_ok back (positive h)
    (inv:=iter ℓ i) loop (result_tick h i)
  obtain ⟨k,exit,finish⟩ := Calculation.move (X) (v.start t) commit_ok walk.out (result_commit ℓ i)
  have first := (pre.join (gate.cross active (by decide))).join chk
  have setup := (first.join (test.cross run (by decide))).join enter
  have all := ((Trace.Score.of_passage setup (fun le => (init le).1) before).join
    (walk.score multiply again)).join (Trace.Score.of_passage exit (fun le => (walk.out le).1) after)
  rw [List.nil_append] at all
  exact ⟨k,p,(setup.join (walk.passage (by decide))).join exit,finish,walk.enclose setup exit,all⟩

theorem current (role : View.assigned t .mma) (seen : Present v t) (lead : R%2 = 0)
    (hi : i ≤ (v.book t).last) :
    (X).reach (A i) 853 (header ℓ i) := by
  refine cyclic v (p:=1024) (vs:=header ℓ) role ?_ ?_ (fun _ => final) hi
  · apply prepare v (vs:=header ℓ) role (init:=[(13,some (K ℓ)),(24,some 0)])
    · exact fun e => Calculation.move (X) (v.start t) init_ok e (result_init h)
    · intro k _ le pc
      change ((X).st k).pc = 810 at pc
      have hr := side v (k:=k) le (by omega) (by omega)
      rw [lead] at hr
      exact ⟨dimension v seen le (by omega) (by omega),hr,trivial⟩
  · intro m _ ent
    obtain ⟨k,_,line,z,_⟩ := visits v ent
    exact ⟨k,line,z⟩

end Mma

end Lachesis.Gemm.Iterations
