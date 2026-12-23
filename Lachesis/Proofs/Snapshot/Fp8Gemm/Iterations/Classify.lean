import Proofs.Snapshot.Fp8Gemm.Iterations.Identify
import Proofs.Snapshot.Fp8Gemm.Traffic.Deposit

/-! # The operand that identifies a copy in either physical loop -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {a b : Nat}
  {r : Fin 4}
  {i k : Nat}

open Prologue
namespace Load

variable {p : Part}

open Traffic
variable {s : Project.Segment} {d : Input}

namespace Part

private def signature : Flow.Line → Option (Src Nat)
  | (_,.cpBulk .cluster (.sp .global) _ _ (.tile [_]) (some mb) _ true) => some mb
  | _ => none

set_option maxRecDepth 64000
set_option maxHeartbeats 2400000

private theorem known (p : Part) (r : Nat) (d : Input) :
    program.body[p.copy r d]?.bind signature = some (.disp p.syncReg 32 0) := by
  unfold copy
  rcases Nat.mod_two_eq_zero_or_one r with e|e <;> rw [e] <;> clear e <;>
    rcases d with k|_ <;> (try fin_cases k) <;> cases p <;> by_reduction

theorem source (p : Part) (r : Nat) (d : Input) :
    ∃ g dst src cs mb cm, program.body[p.copy r d]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true) := by
  obtain ⟨line,site,sig⟩ := Option.bind_eq_some_iff.mp (known p r d)
  unfold signature at sig
  split at sig
  · exact ⟨_,_,_,_,_,_,site⟩
  contradiction

theorem kind {pc r : Nat} {g dst src cs mb cm}
    (at_ : d.At pc r) (a : p.openAt ≤ pc) (b : pc ≤ p.closeAt)
    (line : program.body[pc]? = some (g,
      .cpBulk .cluster (.sp .global) dst src (.tile [cs]) (some mb) cm true)) :
    pc = p.copy r d ∧ mb = .disp p.syncReg 32 0 := by
  have eq : pc = p.copy r d := by
    rcases d with i|_
    swap
    · have : pc = 483 ∨ pc = 538 := by simpa [Input.At,rightPC] using at_
      cases p <;> simp only [openAt,closeAt,copy,right] at a b ⊢ <;> omega
    obtain ⟨whole,here,lead⟩ := at_
    have : pc = 470 ∨ pc = 475 ∨ pc = 527 ∨ pc = 532 := by simpa [leftPC] using whole
    have two := i.isLt
    by_cases s : second pc
    · have even := lead s
      simp only [half,ite_eq_left s] at here
      simp only [second,Bool.or_eq_true,beq_iff_eq] at s
      cases p <;> simp only [openAt,closeAt,copy,left,here,even] at a b ⊢ <;> omega
    simp only [half,ite_eq_right s] at here
    simp only [second,Bool.or_eq_true,beq_iff_eq] at s
    rcases Nat.mod_two_eq_zero_or_one r with e|e <;>
      cases p <;> simp only [openAt,closeAt,copy,left,here,e] at a b ⊢ <;> simp <;> omega
  refine ⟨eq,?_⟩
  have tag := known p r d
  rw [← eq,line] at tag
  exact Option.some.inj tag

end Part

end Load

end Lachesis.Gemm.Iterations
