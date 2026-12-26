import Kernels.SparseScores.KeepStep

/-! # The table checked: the lines that keep it by themselves -/

namespace Lachesis.SparseScores.Pf
open Front Flow

def reads (p : Nat) : Src Nat → Bool | .reg r | .disp r _ _ => (need p).contains r | .imm _ | .shared _ => true
/-- A line that leaves some number in the one register that it writes, if the table's hold theirs. -/
noncomputable def gives (p : Nat) : Bool := match line p with
  | (none, .alu o _ as) => o.standard && as.length == o.arity && as.all (reads p)
  | (none, .ld .weak _ _ [_] a) => reads p a
  | (none, .shfl .idx _ _ (.reg r) (.imm _) (.imm _) (.imm 4294967295)) => (need p).contains r
  | _ => false
noncomputable def nexts (p : Nat) : List Nat := match line p with
  | (none, .bra t) => [t]
  | (some _, .bra t) => [p + 1, t]
  | _ => [p + 1]
noncomputable def plain (p q : Nat) : Bool := chk p q 99 (Instr.dsts (line p).2) [] && (need q).all fun r => !(Instr.dsts (line p).2).contains r || gives p && !valued r

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem plains : ∀ p < 1848, special.contains p = true ∨ ∀ q ∈ nexts p, plain p q = true := by
  have : (List.range 1848).all (fun p => special.contains p || (nexts p).all (plain p)) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [Bool.or_eq_true, List.all_eq_true] at this
  exact this
theorem no_brx : ∀ p < 1848, ∀ x ts, (line p).2 ≠ .brx x ts := by
  have : (List.range 1848).all (fun p => match (line p).2 with | .brx .. => false | _ => true) = true := by decide +kernel
  intro p hp x ts e
  have := List.all_eq_true.1 this p (List.mem_range.2 hp)
  rw [e] at this; cases this

end Lachesis.SparseScores.Pf
