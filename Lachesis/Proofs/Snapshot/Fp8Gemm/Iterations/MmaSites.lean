import Proofs.Snapshot.Fp8Gemm.Iterations.MmaNumbered
import Proofs.Snapshot.Shared.Project.Occurrence
import Proofs.Snapshot.Shared.Project.Report
import Proofs.Snapshot.Shared.Project.Query

/-! # A multiply and its commit must pass through the same acquisition -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n j k : Nat}

open Prologue
namespace Mma

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32}
local notation "W" => won win t
local notation "S" => Trace.st X k

variable {s : Project.Segment} (im : pass v win t n s)

set_option maxRecDepth 64000
set_option maxHeartbeats 3000000

private theorem poll : program.body[900]? = some
    (none,.waitLoop .acquire .cta 758 (.disp 756 32 0) .parity (.reg 718)
      [] 758 false (some (.reg 757))) := by by_reduction

private theorem pollOnce : Slice.Fragment.once program.body 900 := by by_reduction
private theorem commitOnce : Slice.Fragment.once program.body 997 := by by_reduction

namespace pass
include im

theorem acquisition : (X).Site s 900 true :=
  Slice.Fragment.Image.site im (v.start t) (a:=0) (z:=0) (keep:=fun _ => true) (waiting R t.2 n W)
    pollOnce (by rw [hi]; decide)

theorem release : (X).Site s 997 W :=
  Slice.Fragment.Image.site im (v.start t) (issues R t.2 n W).2.2.2.2 commitOnce (by rw [hi]; decide)

theorem query (atK : (X).Occurs s 900 k) :
    Ready Eₜ S ∧ (X).Says k (.wait .acquire .cta (base R (8*(n%8))) (ready n)) := by
  have site := poll
  rw [← atK.pc] at site
  exact Trace.atWait (v.start t) atK.live site
    (Slice.Fragment.Image.read im (fixed h n W) (config h)
      (waitAt R t.2 n W (h.rank_lt _)) atK.lo atK.hi atK.live atK.pc)
    ⟨_,h.barrier Gemm.layout .here (by omega) (by omega)⟩

theorem full (atK : (X).Occurs s 900 k) :
    Query (runs t) k (bytes t.1 (8*(n%8)) 8) ((n/8+1)%2 == 0) := by
  apply (im.query atK).2.query (h.barrier Gemm.layout .here (by omega) (by omega))
  apply Bool.eq_iff_iff.mpr
  simp only [Phase.odd,ready,Rotation.lap,Rotation.bit,Bool.false_eq_true,ite_false,beq_iff_eq]
  omega

theorem releaseAt (atK : (X).Occurs s 997 k) :
    W ∧ (S).val Eₜ (.disp 841 32 0) = some (base R (64+8*(n%8))) := by
  have addr := Slice.Fragment.Image.read im (fixed h n W) (config h)
    (commitAt R t.2 n W (h.rank_lt _)) atK.lo atK.hi atK.live atK.pc
  refine ⟨im.release.ran atK,?_⟩
  simpa [Option.bind_eq_some_iff] using addr

theorem acquired (inside : s.contains k) (live : k ≤ L) (past : 900 < (S).pc) :
    ∃ j < k, (X).Occurs s 900 j ∧ Query (runs t) j (bytes t.1 (8*(n%8)) 8) ((n/8+1)%2 == 0) := by
  obtain ⟨j,lt,hit⟩ := im.acquisition.earlier rfl inside live past
  exact ⟨j,lt,hit,im.full hit⟩

end pass

end Mma

end Lachesis.Gemm.Iterations
