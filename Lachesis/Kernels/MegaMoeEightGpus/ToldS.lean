import Kernels.MegaMoeEightGpus.ToldN

/-! # The store of a row and place: its line, looked up -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The expert's rank, in 16 bits; and eight times its number there. -/
def rk16 : Term := .binary (.shr 16 false) (.binary (.mulHi 16 false) (.unary (.cvt 16 64 false) (.var 3724)) (.lit 43691)) (.lit 5)
def no16 : Term := .binary (.mulWide 16 false) (.binary (.sub 16) (.unary (.cvt 16 64 false) (.var 3724)) (.binary (.mulLo 16) rk16 (.lit 48))) (.lit 8)
/-- Where the way to the rank stands among the parameters. -/
def wayT : Term := .disp (.binary (.add 64) (.lit 1048576) (.binary (.mulWide 32 false) (.unary (.cvt 32 16 false) rk16) (.lit 8))) 64 8
/-- Where a row and place goes. -/
def listT (m : Nat) : Term := .binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 3652) no16) (.lit m) (.var 3780)) (.lit 4))) (.var 3908)
def slotT : Term := .disp (.binary (.add 64) (listT 17280) (.lit 21140224)) 64 0
theorem slot_lines : line 480 = (none, .st (.strong .relaxed .sys) (.sp .global) 4 (.disp 347 64 0) [.reg 348]) ∧ line 476 = (none, .ld .weak (.sp .param) 8 [345] (.disp 344 64 8)) ∧ rd (bankAt 480) (.disp 347 64 0) = some slotT ∧ rd (bankAt 476) (.disp 344 64 8) = some wayT ∧
    rd (bankAt 480) (.reg 348) = some (.binary (.add 32) (.ternary (.madLo 32) (.var 104608) (.lit 6) (.unary .mov (.var 2))) (.lit 1)) ∧ headOf 480 = 445 ∧ headOf 476 = 445 ∧ headOf 462 = 445 ∧ (line 462 = (some (331, true), .bra 481) ∧ look (bankAt 462) 331 = some (.binary (.setp .gt 32 false) (.var 3780) (.lit 17279))) := by decide +kernel
theorem no16_ok : ((List.range 384).all fun e => Nat.beq (no16.eval fun _ => e) (8 * (e % 48)) && Nat.beq (wayT.eval fun _ => e) (2 ^ 18 * (3 + 1) + 8 * (e / 48 + 1))) = true := by decide +kernel
theorem no16_eval {ρ : Valuation} {e : Nat} (h : ρ 3724 = e) (he : e < 384) : no16.eval ρ = 8 * (e % 48) ∧ wayT.eval ρ = 2 ^ 18 * (3 + 1) + 8 * (e / 48 + 1) := by
  have h1 := List.all_eq_true.1 no16_ok e (List.mem_range.2 he)
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h1
  have a : no16.eval ρ = no16.eval fun _ => e := by simp only [no16, rk16, Term.eval, h]
  have b : wayT.eval ρ = wayT.eval fun _ => e := by simp only [wayT, rk16, Term.eval, h]
  exact ⟨a.trans h1.1, b.trans h1.2⟩
theorem past_eval {ρ : Valuation} (X : Term) (c : Nat) : Term.eval ρ (.disp (.binary (.add 64) X (.lit c)) 64 0) = ((X.eval ρ + c) % 2 ^ 64) % 2 ^ 64 := by
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, Nat.add_zero]
theorem tell_list_eval {ρ : Valuation} {B r s z y m : Nat} (h1 : ρ 1036 = B) (h2 : ρ 3652 = r) (h3 : ρ 3780 = s) (h4 : ρ 3908 = z) (h5 : no16.eval ρ = y) : (listT m).eval ρ = ((B + (((r + y) % 2 ^ 32 * m + s) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + z) % 2 ^ 64 := by
  simp only [listT, Term.eval, op_add, op_mad, op_wide32, h1, h2, h3, h4, h5]
theorem slot_eval {ρ : Valuation} {B r s z y : Nat} (h1 : ρ 1036 = B) (h2 : ρ 3652 = r) (h3 : ρ 3780 = s) (h4 : ρ 3908 = z) (h5 : no16.eval ρ = y) : slotT.eval ρ = (((B + (((r + y) % 2 ^ 32 * 17280 + s) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + z) % 2 ^ 64 + 21140224) % 2 ^ 64 % 2 ^ 64 := by
  rw [slotT, past_eval, tell_list_eval h1 h2 h3 h4 h5]
theorem tell_slot_num {B B' e r s : Nat} (hB : B + At.size ≤ 2 ^ 64) (hB' : B' + At.size ≤ 2 ^ 64) (he : e < 48) (hr : r < 8) (hs : s < 17280) : (((B + (((r + 8 * e) % 2 ^ 32 * 17280 + s) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + (B' + 2 ^ 64 - B) % 2 ^ 64) % 2 ^ 64 + 21140224) % 2 ^ 64 % 2 ^ 64 = B' + At.slot e r s := by
  have h : (((r + 8 * e) % 2 ^ 32 * 17280 + s) % 2 ^ 32) % 2 ^ 32 * (4 % 2 ^ 32) = 4 * (138240 * e + 17280 * r + s) := by omega
  rw [h]
  have h2 : 4 * (138240 * e + 17280 * r + s) < 27000000 := by omega
  unfold At.slot
  generalize 4 * (138240 * e + 17280 * r + s) = y at *
  unfold At.size at *; omega
theorem dom485 : domOk 485 [(486, 1088), (6487, 6492)] = true := by decide +kernel
theorem dom444 : domOk 444 [(445, 485)] = true := by decide +kernel
end Lachesis.MegaMoeEightGpus
