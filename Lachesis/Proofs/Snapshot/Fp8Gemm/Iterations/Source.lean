import Proofs.Snapshot.Fp8Gemm.View
import Proofs.Snapshot.Fp8Gemm.Trips

/-! # The common inner dimension on every covered issued path -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ}
  {n j k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "L" => List.length (runs t)
local notation "Eₜ" => Prog.env (ℓ.prog program) t

open Warp

set_option maxRecDepth 64000
section
set_option maxHeartbeats 3000000
theorem unique : (program.V.vars.map (·.name)).Nodup := by decide +kernel
theorem immutable : program.body.all (fun gi => !writesParam gi.2) = true := by by_reduction
theorem field : slotAt 262144 program 4 2 262152 = true := by by_reduction
theorem load : program.body[2]? = some (none,.ld .weak (.sp .param) 4 [12,13] (.imm 262152)) := by
  by_reduction

theorem once : Interval.check ⟨0,2,[]⟩ program.body := by by_reduction
theorem saved : Interval.check ⟨3,1853,[13]⟩ program.body := by by_reduction
end

def Present (t : Thread ℓ) : Prop :=
  ∀ j ev, ownAt runs t 2 0 j = some ev → ∃ e, v.name e = .own t 2 0 j

theorem initial (seen : Present v t) (live : 2 < L) :
    ((X).st 3).regs 13 = some (K ℓ) := by
  obtain ⟨pc,_,clean⟩ := (X).head (v.start t) rfl before_shuffle live (by decide)
  have site := load
  rw [← pc] at site
  have can : Project.Ready Eₜ ((X).st 2) :=
    progress_ld site clean (n := 262152) rfl (slotAt.footprint field)
  have row := List.getElem?_eq_getElem live
  have valid := can.valid ((X).step row)
  have ok := param_step h.admits unique immutable v.issued v.index.part.events v.admitted row valid
    (fun _ _ _ _ _ _ j _ _ _ occ => by
      obtain ⟨a,z⟩ := seen j _ occ
      exact ⟨a,Prog.ev_own v.index.atName z occ⟩)
  obtain ⟨cs,step⟩ := valid_line site valid
  obtain ⟨len,values⟩ := slotAt.load field h.admits unique ok site rfl step
  rcases cs with _|⟨c₀,_|⟨c₁,_|cs⟩⟩ <;> simp at len
  have val := values 1 c₁ rfl
  have reg : ((X).st 3).regs 13 = some c₁.2 := by
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,_,state⟩ := step
    rw [← state]
    simp [TState.adv,TState.set]
  exact reg.trans (congrArg some val)

theorem dimension (seen : Present v t) (live : k ≤ L)
    (lo : 2 < ((X).st k).pc) (hi : ((X).st k).pc ≤ 1853) :
    ((X).st k).regs 13 = some (K ℓ) := by
  obtain ⟨j,lt,site,_,keep⟩ := Interval.source (X) saved (by rw [v.start]; rfl) live lo hi
  have before : j ≤ 3 := by
    by_contra! later
    have now := ((X).head (v.start t) rfl before_shuffle (show 3 < L by omega) (by decide)).1
    have := (X).past_head once (by omega : 2 < ((X).st 3).pc) later.le (lt.le.trans live)
    omega
  have head := ((X).head (v.start t) rfl before_shuffle (lt.trans_le live) (by omega)).1
  obtain rfl : j = 2 := by omega
  exact (keep _ List.mem_cons_self).trans (initial v seen (lt.trans_le live))

end Lachesis.Gemm.Iterations
