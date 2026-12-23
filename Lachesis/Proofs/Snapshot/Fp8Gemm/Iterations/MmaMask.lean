import Proofs.Snapshot.Fp8Gemm.Iterations.Recipients
import Proofs.Snapshot.Fp8Gemm.Iterations.Mma
import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Shared.Project.Computed

/-! # The commit names its own CTA and both followers on every K iteration -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4} {l : Fin 32}
  {i j k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

open Trace
local notation "S" => Trace.st X k

open Relay

section
set_option maxRecDepth 64000
set_option maxHeartbeats 7000000

trace_registers mask from text in program.body at 276 => 296 with [1,212,213] => [215]

private theorem guardAt : program.body[249]? =
    some (none,.alu (.setp .ne 32 false) 192 [.reg 16,.imm 0]) := by by_reduction
private theorem gate : program.body[275]? = some (some (192,true),.bra 295) := by by_reduction
private theorem copyX : program.body[271]? = some (none,.alu .mov 212 [.reg 3]) := by by_reduction
private theorem copyY : program.body[272]? = some (none,.alu .mov 213 [.reg 4]) := by by_reduction
private theorem k190 : Interval.check ⟨250,275,[192]⟩ program.body := by by_reduction
private theorem k194 : Interval.check ⟨272,276,[212]⟩ program.body := by by_reduction
private theorem k195 : Interval.check ⟨273,276,[213]⟩ program.body := by by_reduction
private theorem origX : Interval.check ⟨0,271,[3]⟩ program.body := by by_reduction
private theorem origY : Interval.check ⟨0,272,[4]⟩ program.body := by by_reduction
private theorem origR : Interval.check ⟨0,276,[1]⟩ program.body := by by_reduction
private theorem source : Interval.check ⟨276,295,[]⟩ program.body := by by_reduction
private theorem once : Interval.check ⟨0,295,[]⟩ program.body := by by_reduction
private theorem kept : Interval.check ⟨296,1081,[215]⟩ program.body := by by_reduction
end

local notation "P" => ℓ.clusters.place (Fin.val (Prod.fst t))

private theorem coords (live : k ≤ L) (pc : (S).pc = 276) :
    Has S [(1,some R),(212,some (P).1),(213,some (P).2.1)] := by
  refine ⟨(Interval.initial (X) origR (v.start t) rfl live pc.le),?_,?_,trivial⟩
  · refine (X).calculate (xs:=[(P).1]) (v.start t) rfl live k194 copyX (by omega) pc.le ?_
    intro i lt eq
    have read := Interval.initial (X) origX (v.start t) rfl (lt.le.trans live) eq.le
    change ((X).st i).regs 3 = some (P).1 at read
    simp [TState.val,read]
  refine (X).calculate (xs:=[(P).2.1]) (v.start t) rfl live k195 copyY (by omega) pc.le ?_
  intro i lt eq
  have read := Interval.initial (X) origY (v.start t) rfl (lt.le.trans live) eq.le
  change ((X).st i).regs 4 = some (P).2.1 at read
  simp [TState.val,read]

theorem multicast (role : View.assigned t .mma) (live : k ≤ L)
    (lo : 295 < (S).pc) (hi : (S).pc ≤ 1081) :
    (S).regs 215 = some (Iterations.mask R) := by
  have warp := role.mma_warp
  refine Calculation.retained (v.start t) rfl once kept mask_ok live lo hi
    (vs := [(1,some R),(212,some (P).1),(213,some (P).2.1)]) ?_ ?_
  · intro z lt pc
    obtain ⟨i,before,head,_,_⟩ := Interval.source (X) source
      (by rw [v.start]; rfl) (lt.le.trans live) (by omega) pc.le
    have cond : ((X).st i).regs 192 = some 0 := by
      refine (X).calculate (xs:=[0,0]) (v.start t) rfl (by omega) k190 guardAt (by omega) head.le ?_
      intro j l hj
      have zero := firstWarp v t (i:=j) (by omega) (by omega) (by omega)
      rw [warp] at zero
      simp [TState.val,zero]
    have next : ((X).st (i+1)).pc = 276 :=
      ((X).jump (v.start t) gate head cond (by omega)).1
    exact ⟨i+1,before,next,coords v (by omega) next⟩
  rw [mask_formula]
  have shape : ℓ.clusters.shape = (2,2,1) := h.cluster
  have lim : (P).1 < 2 ∧ (P).2.1 < 2 := by
    simp only [Clusters.place,h.cluster]
    omega
  have rank : R = (P).1 + 2*(P).2.1 := by
    have flat : (P).2.2 = 0 := by simp only [Clusters.place,h.cluster]; omega
    unfold Clusters.rank linearIndex
    rw [shape,flat]
    rfl
  rw [rank]
  generalize (P).1 = u at lim ⊢
  generalize (P).2.1 = w at lim ⊢
  obtain ⟨l,r⟩ := lim
  interval_cases u <;> interval_cases w <;> rfl

end Mma

end Lachesis.Gemm.Iterations
