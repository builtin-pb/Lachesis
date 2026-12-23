import Proofs.Snapshot.Fp8Gemm.Iterations.MmaPlays
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaRecital
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaNumbered
import Proofs.Snapshot.Fp8Gemm.Iterations.Coverage
import Proofs.Snapshot.Shared.Project.Agreed

/-! # Alignment up to the deallocation path of the accumulator warp -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {y : Actor} {i k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "L" => List.length (runs t)
local notation "A" => v.head t

open Trace
variable {win : Nat → Nat → Fin 32} {m p : Nat}
local notation "S" => Trace.st X k

variable (geo : Exist.Cluster.Frame ℓ program)
  (sch : (ℓ.prog program).Scheduled runs)
  (total : Total (ℓ.prog program) runs v.name)
  (elec : Warp.Elections ℓ program runs (won win))
  (role : View.assigned t .mma) (lead : ℓ.clusters.rank t.1 % 2 = 0)
include geo sch total elec role lead

theorem agreement (live : k ≤ L) (low : 853 ≤ (S).pc) (high : (S).pc ≤ 1024) :
    (S).fault = false ∧ (k < L → ((X).st (k+1)).fault = false) := by
  obtain ⟨_,_,m,base⟩ := Prologue.round v elec t
  obtain ⟨d,D⟩ := CLC.responses v t.1 sch
  have inWords : k < A (d.extra+1) := by
    rcases le_or_gt (v.entry t) k with le|lt
    · exact (Iterations.common v sch total D (t:=t) rfl role).endAt role le live low high
    exact lt.trans_le (v.lower t _)
  have checked := Trace.agreeThrough («X» := v.run) (t := t) (n := v.head t (d.extra+1)) (p := 372) (c := 2) (m := m+2)
    v.met (fun y hy wy => by
      obtain ⟨q,f⟩ := base.allLeave y hy wy
      have job := role.mate hy wy
      have rank : ℓ.clusters.rank y.1 % 2 = 0 := by rw [hy]; exact lead
      have turn := Iterations.common v sch total D (t:=y) (show InCluster ℓ t.1 y by unfold InCluster; rw [hy]) job
      obtain ⟨b,le,seq⟩ := perform v job (covered v total y) rank turn f
      exact ⟨q,b,f,fun e => e ▸ le,seq,Trace.Timed.of_expected (arg := fun _ => arguments R)
        fun _ _ _ lt clean _ _ site => by simpa only [hy] using expected v (t := y) geo elec lt clean (List.mem_of_getElem? site)⟩)
    live (lt_of_lt_of_le (by decide : 372 < 853) low) inWords.le
  exact ⟨checked.1,checked.2 inWords⟩

theorem worker : Worker v win t := by
  refine ⟨elec,role,covered v total t,lead,?_⟩
  intro i lt mem
  have : ∀ p ∈ ballots.map Ballot.pc, 853 ≤ p ∧ p ≤ 1024 := by decide
  obtain ⟨lo,hi⟩ := this _ mem
  exact (agreement v geo sch total elec role lead lt.le lo hi).1

end Mma

end Lachesis.Gemm.Iterations
