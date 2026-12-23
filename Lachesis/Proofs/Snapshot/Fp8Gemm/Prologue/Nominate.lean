import Proofs.Snapshot.Fp8Gemm.View
import Proofs.Snapshot.Shared.Project.Election
import Proofs.Snapshot.Shared.Project.Guard

/-! # The prologue's common election sequence -/
namespace Lachesis.Gemm.Prologue
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {r : Fin 4}
  {y : Actor} {i j : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {m p q r₀ w addr : Nat}
  {win : Nat → Nat → Fin 32}

def won (win : Nat → Nat → Fin 32) (t : Thread ℓ) : Bool :=
  t.2.val%32 == (win t.1 (t.2.val/32)).val

structure Nominate (p d : Nat) : Prop where
  mask : program.body[p]? = some (none,.alu .mov d [.imm full])
  zero : program.body[p+1]? = some (none,.alu .mov (d+1) [.imm 0])
  copy : program.body[p+2]? = some (none,.alu .mov (d+2) [.reg (d+1)])
  pick : program.body[p+3]? = some (none,.elect (d+3) (d+4) (.reg d))

namespace Nominate
variable {d : Nat} (code : Nominate p d)
include code

private theorem setup (b : Frontier (v.run t) i p m 0) :
    Frontier (v.run t) (i+3) (p+3) m 0 ∧
      (i+3 < (runs t).length →
        ((v.run t).st (i+3)).regs d = some full ∧
        ((v.run t).st (i+3)).regs (d+1) = some 0 ∧
        ((v.run t).st (i+3)).regs (d+2) = some 0) := by
  obtain ⟨f,r⟩ := b.alu (vs := [full]) (on := true) code.mask (fun _ => rfl) (fun _ => rfl)
  obtain ⟨g,s⟩ := f.alu (vs := [0]) (on := true) code.zero (fun _ => rfl) (fun _ => rfl)
  have zero (lt : i+2 < (runs t).length) :
      ((v.run t).st (i+2)).regs (d+1) = some 0 := by
    rw [s (by omega)]
    simp only [ite_true,Warp.set_regs]
    rfl
  obtain ⟨f',r'⟩ := g.alu (vs := [0]) (on := true) code.copy (fun _ => rfl)
    (fun lt => by simp [TState.val,zero lt])
  refine ⟨f',fun lt => ?_⟩
  simp only [r' (by omega),s (by omega),r (by omega),ite_true,Warp.set_regs]
  simp [AluOp.apply]

theorem offers (f : Together v.run r₀ w p m 0)
    (elections : Warp.Elections ℓ program runs (won win))
    (ht : t.1.val = r₀) (hw : t.2.val/32 = w) (b : Frontier (v.run t) i p m 0) :
    Frontier (v.run t) (i+4) (p+4) (m+1) 0 ∧
      (i+4 < (runs t).length →
        ((v.run t).st (i+4)).regs (d+4) = some (if won win t then 1 else 0) ∧
        ((v.run t).st (i+4)).regs (d+1) = some 0 ∧
        ((v.run t).st (i+4)).regs (d+2) = some 0 ∧
        ∃ z, ((v.run t).st (i+4)).regs (d+3) = some z) := by
  have mid : Together v.run r₀ w (p+3) m 0 := by
    intro y hy yw
    obtain ⟨j,g⟩ := f y hy yw
    exact ⟨j+3,(code.setup g).1⟩
  have maskValue (y : Thread ℓ) (hy : y.1.val = r₀) (yw : y.2.val/32 = w)
      (j) (g : Frontier (v.run y) j (p+3) m 0) (lt : j < (runs y).length) :
      ((v.run y).st j).val ((ℓ.prog program).env y) (.reg d) = some full := by
    obtain ⟨z,prep⟩ := f y hy yw
    obtain ⟨base,read⟩ := code.setup prep
    obtain rfl := (g.unique base lt).symm
    exact (read lt).1
  have whole : ℓ.nthreads % 32 = 0 := by rw [threads h]
  obtain ⟨atPick,zero⟩ := code.setup b
  obtain ⟨after,lead⟩ := mid.elect whole v.met elections code.pick maskValue ht hw atPick
  refine ⟨after,fun lt => ⟨(lead (by omega)).1,?_,?_,(lead (by omega)).2⟩⟩
  have keep (e) (ne : e ≠ d+3 ∧ e ≠ d+4) := atPick.frame (d := e) code.pick
    (by simp [Instr.dsts,ne]) (by omega)
  rw [keep (d+1) (by omega)]
  exact (zero (by omega)).2.1
  rw [atPick.frame (d := d+2) code.pick (by simp [Instr.dsts]) (by omega)]
  exact (zero (by omega)).2.2

theorem pass (f : Together v.run r₀ w p m 0)
    (elections : Warp.Elections ℓ program runs (won win)) :
    Together v.run r₀ w (p+4) (m+1) 0 := by
  intro t ht hw
  obtain ⟨i,b⟩ := f t ht hw
  exact ⟨i+4,(code.offers f elections ht hw b).1⟩

end Nominate

end Lachesis.Gemm.Prologue
