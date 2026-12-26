import Kernels.FA4Causal.KeepOff

/-! # Where a thread can go from the first lines and to them -/

namespace Lachesis.FA4Causal
open Front Flow

/-- A jump among the first 175 lines goes forward, not past a meeting of barrier 0, and no later one goes back there. -/
def fwd (p : Nat) (i : Instr Reg) : Bool := match i with
  | .bra j => if Nat.blt p 175 then Nat.blt p j && Nat.blt j 175 && (Nat.ble 154 p || Nat.ble j 154) else Nat.ble 175 j
  | _ => true
noncomputable def thousandFwd (a : Nat) : Bool := (List.range 1000).all fun i => match line (a + i) with | (_, i') => !Nat.blt (a + i) 5840 || fwd (a + i) i'
theorem fw0 : thousandFwd 0 = true := by decide +kernel
theorem fw1 : thousandFwd 1000 = true := by decide +kernel
theorem fw2 : thousandFwd 2000 = true := by decide +kernel
theorem fw3 : thousandFwd 3000 = true := by decide +kernel
theorem fw4 : thousandFwd 4000 = true := by decide +kernel
theorem fw5 : thousandFwd 5000 = true := by decide +kernel
theorem lines_fwd {p : Nat} (hp : p < 5840) : fwd p (line p).2 = true := by
  have key : ∀ a, thousandFwd a = true → a ≤ p → p < a + 1000 → fwd p (line p).2 = true := fun a h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega] at this
    have h3 : Nat.blt p 5840 = true := Nat.ble_eq_true_of_le hp
    simpa only [h3, Bool.not_true, Bool.false_or] using this
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨ (3000 ≤ p ∧ p < 4000) ∨ (4000 ≤ p ∧ p < 5000) ∨ 5000 ≤ p by omega with h | h | h | h | h | h
  exacts [key 0 fw0 (by omega) (by omega), key _ fw1 h.1 (by omega), key _ fw2 h.1 (by omega), key _ fw3 h.1 (by omega), key _ fw4 h.1 (by omega), key _ fw5 h (by omega)]

theorem goes_fwd {regs : Nat → Option Nat} {p p' : Nat} (hp : p < 5840) (h : Goes regs p p') : p' = 5840 ∨ (p < 175 ∧ p < p' ∧ (p' < 175 ∨ p = 174 ∧ p' = 175) ∧ (p < 154 → p' ≤ 154)) ∨ (175 ≤ p ∧ 175 ≤ p') := by
  rcases h with h | ⟨h, -⟩ | ⟨j, g, h, rfl, -⟩
  · exact .inl h
  · omega
  · have := lines_fwd hp
    rw [h] at this
    simp only [fwd] at this
    split at this
    · rename_i h1
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at this h1; omega
    · rename_i h1
      simp only [Nat.blt_eq, Nat.ble_eq] at this h1; omega
end Lachesis.FA4Causal
