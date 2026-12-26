import Kernels.FA4Causal.KeepLate

/-! # The kinds of the text's lines -/

namespace Lachesis.FA4Causal
open Front Flow

/-- The text's instructions, and its guards. -/
def mine : Instr Reg → Bool
  | .alu .. | .approx .. | .unpack .. | .bra .. | .mma .. | .elect .. | .waitLoop .. | .st .. | .ld .. | .fence .. | .tcLd .. | .arrive .. | .mbInit .. | .tcSt .. | .clcQuery .. | .shfl .. | .bar .. | .policy .. | .cpBulk .. | .tcWait .. | .commit ..
  | .mapa .. | .prefetchMap .. | .setmaxnreg | .barWarp .. | .groupCommit .. | .asyncWait .. | .vote .. | .exit | .tryCancel .. | .alloc .. | .relinquish | .dealloc .. => true
  | _ => false
def lineMine (p : Nat) (l : Flow.Line) : Bool := mine l.2 && match l with
  | (some (_, b), .bra _) => b
  | (some (_, b), .exit) => false
  | (some (_, b), _) => b && Nat.beq (zone p).a (zone (p + 1)).a
  | _ => true
noncomputable def thousandMine (a : Nat) : Bool := (List.range 1000).all fun i => match line (a + i) with | (g, i') => !Nat.blt (a + i) 5840 || lineMine (a + i) (g, i')
theorem my0 : thousandMine 0 = true := by decide +kernel
theorem my1 : thousandMine 1000 = true := by decide +kernel
theorem my2 : thousandMine 2000 = true := by decide +kernel
theorem my3 : thousandMine 3000 = true := by decide +kernel
theorem my4 : thousandMine 4000 = true := by decide +kernel
theorem my5 : thousandMine 5000 = true := by decide +kernel
theorem lines_mine {p : Nat} (hp : p < 5840) : lineMine p (line p) = true := by
  have key : ∀ a, thousandMine a = true → a ≤ p → p < a + 1000 → lineMine p (line p) = true := fun a h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega] at this
    have h3 : Nat.blt p 5840 = true := Nat.ble_eq_true_of_le hp
    simpa only [h3, Bool.not_true, Bool.false_or] using this
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨ (3000 ≤ p ∧ p < 4000) ∨ (4000 ≤ p ∧ p < 5000) ∨ 5000 ≤ p by omega with h | h | h | h | h | h
  exacts [key 0 my0 (by omega) (by omega), key _ my1 h.1 (by omega), key _ my2 h.1 (by omega), key _ my3 h.1 (by omega), key _ my4 h.1 (by omega), key _ my5 h (by omega)]

end Lachesis.FA4Causal
