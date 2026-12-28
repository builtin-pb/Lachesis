import Kernels.FA4SplitContext.PartialSegment
import Kernels.FA4SplitContext.PartialIndices
import Kernels.FA4Causal.Num

/-! # Looking up each of the repeated operations in the two unrolled copies -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow

inductive Op
  | alu (o : AluOp) (d : Nat) (xs : List (Src Nat))
  | part (x y r : Nat)
  | ex (d r : Nat)
  | other
  deriving DecidableEq

def op : Instr Nat → Op
  | .alu o d xs => .alu o d xs
  | .unpack 32 [x,y] (.reg r) => .part x y r
  | .approx .ex2 true d [.reg r] => .ex d r
  | _ => .other

def Op.holds (f : Nat → Nat) : Op → Prop
  | .alu o d xs => o.gives (xs.map (atSrc f)) (f d) = true
  | .part x y r => f x = bits (f r) 0 32 ∧ f y = bits (f r) 32 32
  | .ex d r => Float.Holds .ex2 true [f r] (f d)
  | .other => True

noncomputable def atPC (p : Nat) (o : Op) := decide (op (forward.line p).2 = o)

theorem extracted {f : Nat → Nat} {i : Instr Nat} (h : fact f i) : (op i).holds f := by
  unfold op
  split <;> first | exact h | trivial

variable {pc len j n : Nat} {f : Nat → Nat}

theorem Facts.atPC (h : Facts f pc len) (j : Nat) {o : Op} (lo : pc ≤ j) (hi : j < pc+len)
    (ok : Read.atPC j o = true) : o.holds f := by
  have step := extracted (h j (by simp [Nat.ble_eq,Nat.blt_eq,lo,hi]))
  rw [of_decide_eq_true ok] at step
  exact step

theorem Facts.part (h : Facts f pc len) (a b : Nat) (ok : pc ≤ a) (edge : b ≤ pc+len) :
    Facts f a (b-a) := by
  intro p hp
  exact h p (by simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at hp ⊢; omega)

end Lachesis.FA4SplitContext.Partial.Read
