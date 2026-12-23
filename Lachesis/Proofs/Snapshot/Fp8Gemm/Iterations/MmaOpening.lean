import Proofs.Snapshot.Fp8Gemm.Iterations.MmaScans
import Proofs.Snapshot.Fp8Gemm.Traffic.Placement
import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Shared.Project.Expected
import Proofs.Snapshot.Shared.Project.Grant

/-! # Allocation and named-barrier calls of the multiply warp -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {t : Thread ℓ}
  {n k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

open Trace
local notation "S" => Trace.st X k

section
set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

theorem grant : program.body[813]? = some (none,.alloc (.disp 679 32 0) (.reg 680)) := by by_reduction
theorem syncWarp : program.body[814]? = some (none,.barWarp (.imm full)) := by by_reduction
theorem startBar : program.body[817]? = some (none,.bar (.reg 681) (.reg 682) .arrive) := by by_reduction
theorem barId : program.body[815]? = some (none,.alu .mov 681 [.imm 6]) := by by_reduction
theorem barSize : program.body[816]? = some (none,.alu .mov 682 [.imm 160]) := by by_reduction
theorem idSaved : Interval.check ⟨816,817,[681]⟩ program.body := by by_reduction
theorem sizeSaved : Interval.check ⟨817,817,[682]⟩ program.body := by by_reduction

end

theorem grantArgs (live : k ≤ L) (pc : (S).pc = 813) :
    (S).val Eₜ (.disp 679 32 0) = some (base R 384) ∧ (S).val Eₜ (.reg 680) = some 512 := by
  have site : program.body[(S).pc]? = some (none,.alloc (.disp 679 32 0) (.reg 680)) := by
    rw [pc]; exact grant
  obtain ⟨ns,vals,ok⟩ := Traffic.placed h (X) (v.start t) live site (by simp [Traffic.inspect])
  simp only [Traffic.inspect] at vals
  obtain ⟨u,z,ha,hw,rfl⟩ := Warp.mapM_two vals
  change ((S).pc == 813 && u == base R 384 && z == 512) = true at ok
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  rw [ok.1.2] at ha
  rw [ok.2] at hw
  exact ⟨ha,hw⟩

theorem barrierArgs (live : k ≤ L) (pc : (S).pc = 817) :
    (S).val Eₜ (.reg 681) = some 6 ∧ (S).val Eₜ (.reg 682) = some 160 := by
  refine ⟨?_,?_⟩
  · exact (X).calculate (xs:=[6]) (v.start t) rfl live idSaved barId (by omega) pc.le
      (fun _ _ _ => rfl)
  exact (X).calculate (xs:=[160]) (v.start t) rfl live sizeSaved barSize (by omega) pc.le
    (fun _ _ _ => rfl)

theorem allocation (geo : Exist.Cluster.Frame ℓ program)
    (live : k ≤ L) (clean : (S).fault = false) (pc : (S).pc = 813) :
    Expected Eₜ S (some (Nat.pair 512 (base R 384))) := by
  obtain ⟨addr,cols⟩ := grantArgs v live pc
  have line : (Eₜ).code[(S).pc]? = some (none,.alloc (.disp 679 32 0) (.reg 680)) := by
    rw [pc]; exact grant
  obtain ⟨ss,hs,whereAt⟩ := Project.sides (t:=t) geo (by rw [h.cluster]; decide)
  have space : (Eₜ).bytes (.sp .shared) 4 4 (base R 384) = some (bytes t.1 384 4) :=
    h.region layout .here (by decide) (by decide) (by decide)
  have can := Can.allocate hs whereAt addr cols (k:=16) rfl (by rw [space]; rfl)
  exact ⟨_,line,rfl,Can.valid line rfl clean can,by simp [Warp.argOf,addr,cols],rfl⟩

theorem named (live : k ≤ L) (clean : (S).fault = false) (pc : (S).pc = 817) :
    Expected Eₜ S (some 6) := by
  obtain ⟨idVal,n⟩ := barrierArgs v live pc
  have line : (Eₜ).code[(S).pc]? = some (none,.bar (.reg 681) (.reg 682) .arrive) := by
    rw [pc]; exact startBar
  have which : (S).barId Eₜ (.reg 681) = some ⟨6,by decide⟩ := by
    simp [TState.barId,idVal]
  refine ⟨_,line,rfl,Can.valid line rfl clean ?_,?_⟩
  · refine ⟨((fun _ => none,.num 0,.num 0),.num 0,.num 0),?_⟩
    simp only [Instr.step,which,n,Option.bind_eq_bind,Option.bind_some]
    exact ⟨_,_,rfl⟩
  change (Option.map Fin.val ((S).barId Eₜ (.reg 681)) = some 6 ∧ (some 6).isSome)
  rw [which]
  exact ⟨rfl,rfl⟩

end Mma

end Lachesis.Gemm.Iterations
