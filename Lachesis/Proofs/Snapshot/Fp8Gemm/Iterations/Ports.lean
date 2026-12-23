import Proofs.Snapshot.Fp8Gemm.Iterations.Image
import Proofs.Snapshot.Fp8Gemm.Iterations.PassWords
import Proofs.Snapshot.Shared.Project.Report

/-! # Actual local wait and credit records on an interrupted pass -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {n i j k : Nat}

open Prologue
namespace Load

namespace Part
set_option maxRecDepth 64000
set_option maxHeartbeats 1300000

theorem query (p : Part) : program.body[p.waitAt]? = some
    (none,.waitLoop .acquire .cluster (p.barrier+3) (.disp (p.barrier+1) 32 0) .parity
      (.reg 340) [] (p.barrier+3) false (some (.reg (p.barrier+2)))) := by
  cases p <;> by_reduction

theorem credit (p : Part) : program.body[p.armAt]? = some
    (none,.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) (p.barrier+5)
      (.disp p.barrier 32 0) (.imm 1) (.reg (p.barrier+4))) := by
  cases p <;> by_reduction

end Part

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32} {p : Part}
local notation "W" => won win t
local notation "D" => charge R W
local notation "ρ" => Part.args R (Fin.val (Prod.snd t)) n D W

local notation "S" => Trace.st X k
namespace Image
variable (im : Image v win t p n i j)
include im

theorem read {a : Nat} {ops : List (Src Nat)} {out : List Nat}
    (ok : p.slice.operands ρ a ops = some out)
    (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ L) (pc : (S).pc = a) :
    ops.mapM ((S).val Eₜ) = some out :=
  Slice.Fragment.Image.read im (fixed h n D W) (config h) ok lo hi live pc

theorem query (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ L) (pc : (S).pc = p.waitAt) :
    Ready Eₜ S ∧ (X).Says k (.wait .acquire .cluster (base R (64+8*(n%8))) (sent n)) := by
  have site := p.query
  rw [← pc] at site
  exact Trace.atWait (v.start t) live site
    (im.read (p.pollAt R t.2 n D W (h.rank_lt _)) lo hi live pc)
    ⟨_,h.barrier Gemm.layout .here (by omega) (by omega)⟩

theorem credit (lo : i ≤ k) (hi : k ≤ j) (live : k ≤ L) (pc : (S).pc = p.armAt) :
    Ready Eₜ S ∧ (X).Says k (.arrive (.strong (.relaxed,.release) .cta)
      (.sp .shared) (base R (8*(n%8))) 1 49152) ∧ D := by
  have site := p.credit
  rw [← pc] at site
  have yes := Slice.Fragment.Image.ran im (v.start t) (p.arm R t.2 n D W) lo hi live pc
  have r := Trace.atArrival (v.start t) live site
    (im.read (p.arriveAt R t.2 n D W (h.rank_lt _)) lo hi live pc)
    ⟨⟨_,h.barrier Gemm.layout .here (by omega) (by omega)⟩,⟨⟨1,by decide⟩,rfl⟩⟩
  exact ⟨r.1,r.2,yes⟩

end Image

end Load

end Lachesis.Gemm.Iterations
