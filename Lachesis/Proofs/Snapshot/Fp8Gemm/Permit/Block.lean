import Proofs.Snapshot.Fp8Gemm.View

/-! # The loader checks the credit and signals a request -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {a : Nat}
  {x y : Actor} {n : Nat}

def send (a : Nat) : Request Nat :=
  .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) a 1 0

def requests (n : Nat) : Script :=
  .call 7 (.wait .acquire .cta (localAt 320 n) (credit n)) <|
  .call 1 (send (localAt 304 n)) (.done 5)

def block : Block where
  pc := 410
  inputs := [(23,some (.lit 0)),(345,some (.var 1)),(346,some (.var 2))]
  outputs := [345,346]
  bound := 16
  stop _ p := p == 425
  args := {window := 0}

def args (n : Nat) : Valuation
  | 1 => slot n
  | 2 => credit n
  | _ => 0

def fields (n : Nat) : Values := [(345,some (slot n)),(346,some (credit n))]

set_option maxRecDepth 65000
set_option maxHeartbeats 10000000

noncomputable def result : Residual := by_elab Project.propose text block

theorem verified : block.check program.body.toArray = some result := by by_reduction

theorem emitted (n : Nat) : script (args n) result = requests n := by
  have h : slot n = 0 ∨ slot n = 1 := by unfold slot; omega
  unfold requests send localAt Scheduler.word args
  rcases h with h|h <;> simp only [h] <;> rfl

theorem advance (n : Nat) : values (args n) result.fields = fields (n+1) := by
  have x : slot n = slot (n%4) := by unfold slot; omega
  have y : credit n = credit (n%4) := by unfold credit phase; omega
  have z : slot (n+1) = slot (n%4+1) := by unfold slot; omega
  have w : credit (n+1) = credit (n%4+1) := by unfold credit phase; omega
  unfold args fields
  rw [z,w,x,y]
  have : n%4 < 4 := Nat.mod_lt _ (by decide)
  generalize n%4 = m at *
  interval_cases m <;> rfl

theorem setup : Relay.check program.body 410 [345,346] [403,404,408,409] 373 [] =
    some [(345,some (.lit 0)),(346,some (.lit 1))] := by by_reduction

theorem untouched : intact 425 643 [345,346] program.body := by by_reduction
theorem stable : Interval.check ⟨412,424,[23]⟩ program.body := by by_reduction
theorem jump : program.body[411]? = some (some (347,true),.bra 425) := by by_reduction
theorem rankTest : program.body[410]? =
    some (none,.alu (.setp .ne 32 false) 347 [.reg 23,.imm 0]) := by by_reduction
theorem plain : unmasked program.body 410 := by by_reduction

end Lachesis.Gemm.Permit
