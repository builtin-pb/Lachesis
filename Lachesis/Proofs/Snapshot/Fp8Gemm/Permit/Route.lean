import Proofs.Snapshot.Fp8Gemm.Permit.Block
import Proofs.Snapshot.Fp8Gemm.Reader.Coordinates
import Proofs.Snapshot.Shared.Project.Preserve

/-! # Rank zero is the only requester -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n i j k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 3000000 in
theorem pred_saved : Interval.check ⟨411,411,[347]⟩ program.body := by by_reduction

theorem rank (live : k ≤ L) (site : ((X).st k).pc = 410) :
    ((X).st k).regs 23 = some R := by
  refine (X).calculate (xs := [R]) (v.start t) rfl live rank_saved save_rank (by omega) (by omega) ?_
  intro j hj pc
  have arg := Interval.initial (X) rank_live (v.start t) rfl (by omega : j ≤ L) pc.le
  change ((X).st j).regs 1 = some R at arg
  simp [TState.val,arg]

theorem whereRank (live : k ≤ L) (lo : 411 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 424) :
    R = 0 := by
  obtain ⟨j,lt,site,next,_⟩ := Interval.source (X) stable
    (by rw [v.start]; rfl) live lo hi
  have pred := (X).calculate (xs := [R,0]) (v.start t) rfl (j := j) (by omega) pred_saved rankTest
    (by omega) (by omega) (fun i ilt pc => by simp [TState.val,rank v (by omega) pc])
  have dest := ((X).jump (v.start t) jump site pred (lt.trans_le live)).1
  have yes := next.2
  by_contra ne
  have high := h.rank_lt t.1
  have val : AluOp.apply (.setp .ne 32 false) [R,0] = 1 := by
    have choices : R = 1 ∨ R = 2 ∨ R = 3 := by omega
    rcases choices with eq|eq|eq <;> rw [eq] <;> rfl
  rw [val] at dest
  change ((X).st (j+1)).pc = 425 at dest
  omega

include h in
theorem defined (zero : R = 0) (n : Nat) :
    (requests n).All (Request.Legal Eₜ) := by
  have here (off : Nat) (small : off ≤ 320) (al : off%8 = 0) :
      (Eₜ).mbar (.sp .shared) (localAt off n) =
        some (bytes t.1 (Scheduler.word off n) 8) := by
    unfold localAt
    simp only [← zero]
    exact h.barrier layout .here (by unfold Scheduler.word slot; omega)
      (by unfold Scheduler.word; omega)
  exact ⟨⟨_,here 320 (by decide) rfl⟩,
    ⟨⟨_,here 304 (by decide) rfl⟩,⟨⟨1,by decide⟩,rfl⟩⟩,trivial⟩

theorem step (zero : R = 0) (live : j ≤ L → Entry 410 (fields i) ((X).st j)) :
    (X).Replay j (laws Eₜ (requests i)) ∧
    (j+15 ≤ L → Entry 425 (fields (i+1)) ((X).st (j+15))) := by
  by_cases le : j ≤ L
  swap
  · exact ⟨.vacuous _ (by omega),by intro; omega⟩
  obtain ⟨pc,nf,fs⟩ := live le
  have entry : Entry block.pc (values (args i) block.inputs) ((X).st j) :=
    ⟨pc,nf,(rank v le pc).trans (congrArg some zero),fs⟩
  have hw : block.args.window = (Eₜ).window := by
    change 0 = R * PTX.ctaSharedWindow
    rw [zero,Nat.zero_mul]
  have path := Block.run hw (fun _ => rfl) verified (emitted i) (pc := 425) rfl
    (advance i) (defined (h := h) zero _) entry
  exact (X).read path (by simp [Trace.Chosen,Trace.pick,requests,send])

end Lachesis.Gemm.Permit
