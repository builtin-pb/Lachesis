import Proofs.Snapshot.Fp8Gemm.Iterations.Ports
import Proofs.Snapshot.Fp8Gemm.Iterations.Numbered
import Proofs.Snapshot.Shared.Project.Occurrence
import Proofs.Snapshot.Shared.Project.Query

/-! # Every copy and the credit must pass the empty-slot wait -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {n i j k : Nat}

open Prologue
namespace Load

variable {h : Host ℓ program a b c} {v : View h runs G}
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "A" => v.head t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

variable {win : Nat → Nat → Fin 32} {p : Part}
local notation "W" => won win t
local notation "D" => charge R W

local notation "S" => Trace.st X k

open Traffic
variable {s : Project.Segment} {d : Input}

namespace Part
set_option maxRecDepth 64000
set_option maxHeartbeats 2000000
theorem uniqueWait (p : Part) : Slice.Fragment.once program.body p.waitAt := by
  cases p <;> by_reduction
theorem uniqueArm (p : Part) : Slice.Fragment.once program.body p.armAt := by
  cases p <;> by_reduction
theorem uniqueCopy (p : Part) (r : Nat) (d : Input) : Slice.Fragment.once program.body (p.copy r d) := by
  unfold copy
  rcases Nat.mod_two_eq_zero_or_one r with e|e <;> rw [e] <;> clear e <;>
    rcases d with k|_ <;> (try fin_cases k) <;> cases p <;> by_reduction

theorem copy_inj {p q : Part} {r : Nat} {d d' : Input} (one : d.sent r) (two : d'.sent r)
    (eq : p.copy r d = q.copy r d') : d = d' := by
  have bit := Nat.mod_two_eq_zero_or_one r
  rcases d with ⟨i,hi⟩|_ <;> rcases d' with ⟨j,hj⟩|_ <;>
    simp only [Input.A.injEq,Fin.mk.injEq,Input.sent,copy] at * <;>
    rcases bit with e|e <;> simp only [e] at * <;> cases p <;> cases q <;> simp [left,right] at * <;> omega

theorem copy_range (p : Part) (r : Nat) (d : Input) : p.left ≤ p.copy r d ∧ p.copy r d ≤ p.right := by
  have : r%2 < 2 := Nat.mod_lt _ (by decide)
  rcases d with k|_
  · have := k.isLt
    have : k.val*(1-r%2) ≤ 1 := by interval_cases k.val <;> omega
    cases p <;> simp only [copy,left,right] <;> omega
  cases p <;> simp only [copy,left,right] <;> omega

theorem copy_within (p : Part) (r : Nat) (d : Input) : p.armAt < p.copy r d ∧ p.copy r d < p.closeAt := by
  have := p.copy_range r d
  cases p <;> simp only [armAt,openAt,left,right,closeAt] at this ⊢ <;> omega
end Part

namespace Image
variable (im : Image v win t p n s.first s.last)
include im

theorem acquisition : (X).Site s p.waitAt true :=
  Slice.Fragment.Image.site im (v.start t) (a:=0) (z:=0) (p.wait R t.2 n D W)
    p.uniqueWait (by rw [p.hi]; cases p <;> decide)

theorem arm : (X).Site s p.armAt D :=
  Slice.Fragment.Image.site im (v.start t) (p.arm R t.2 n D W)
    p.uniqueArm (by rw [p.hi]; cases p <;> decide)

theorem send (d : Input) : (X).Site s (p.copy R d) W :=
  Slice.Fragment.Image.site im (v.start t) (p.send R t.2 n D W d)
    (p.uniqueCopy R d) (by rw [p.hi]; exact (p.copy_within R d).2)

theorem signal (atK : (X).Occurs s (p.copy R d) k) :
    W ∧ (S).val Eₜ (.disp p.syncReg 32 0) = some (base (R/2*2) (8*(n%8))) := by
  have addr := p.on R t.2 n D W (h.rank_lt _) d
  refine ⟨(im.send d).ran atK,?_⟩
  simpa [Part.signal,Option.bind_eq_some_iff] using im.read addr atK.lo atK.hi atK.live atK.pc

theorem empty (atK : (X).Occurs s p.waitAt k) :
    Query (runs t) k (bytes t.1 (64+8*(n%8)) 8) ((n/8)%2 == 0) := by
  apply (im.query atK.lo atK.hi atK.live atK.pc).2.query
    (h.barrier Gemm.layout .here (by omega) (by omega))
  apply Bool.eq_iff_iff.mpr
  simp only [Phase.odd,sent,Rotation.lap,Rotation.bit,ite_true,beq_iff_eq]
  omega

theorem acquired (inside : s.contains k) (live : k ≤ L) (past : p.waitAt < (S).pc) :
    ∃ j < k, (X).Occurs s p.waitAt j ∧ Query (runs t) j (bytes t.1 (64+8*(n%8)) 8) ((n/8)%2 == 0) := by
  obtain ⟨j,lt,hit⟩ := im.acquisition.earlier rfl inside live past
  exact ⟨j,lt,hit,im.empty hit⟩

end Image

end Load

end Lachesis.Gemm.Iterations
