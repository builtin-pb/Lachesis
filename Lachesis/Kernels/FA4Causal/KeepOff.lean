import Kernels.FA4Causal.KeepAcc

/-! # All lines but a few miss the scheduler's words: the check -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {s : State}

/-- What `f` asks holds of an operand's number, by the table. -/
def addrs (p : Nat) (a : Src Nat) (f : Nat → Bool) : Bool := (rowS Row.fixed p 0 0 a).any f || ((List.range 3).all fun v => (rowS Row.byStage p 0 v a).any f) || (List.range 512).all fun x => !(zone p).has x || (rowS Row.byTid p x 0 a).any f
theorem addrs_at (h : Setup k d q) {p v : Nat} (hv : v < 3) (hk : Known p t.2.val v s.regs) (hx : (zone p).has t.2.val = true) {a : Src Nat} {f : Nat → Bool} (ha : addrs p a f = true) : ∃ y, s.val (env k d t) a = some y ∧ f y = true := by
  simp only [addrs, Bool.or_eq_true] at ha
  rcases ha with (ha | ha) | ha
  · obtain ⟨y, h1, h2⟩ := opt_any ha; exact ⟨y, rowS_known h hk (ok_fixed _ v) h1, h2⟩
  · obtain ⟨y, h1, h2⟩ := opt_any (List.all_eq_true.1 ha v (List.mem_range.2 hv)); exact ⟨y, rowS_known h hk (ok_stage _ v) h1, h2⟩
  · have := List.all_eq_true.1 ha _ (List.mem_range.2 (h.tid t))
    rw [hx, Bool.not_true, Bool.false_or] at this
    obtain ⟨y, h1, h2⟩ := opt_any this; exact ⟨y, rowS_known h hk (ok_tid _ v) h1, h2⟩

def clearAt (p : Nat) (i : Instr Reg) : Bool := match i with
  | .cpBulk (.sp .global) (.sp .shared) dst _ (.tile [_]) none none false => (rowS Row.fixed p 0 0 dst).any (Nat.beq (mapAt 3))
  | .cpBulk (.sp .shared) (.sp .global) dst src (.tile [_]) (some mb) none false => ((rowS Row.fixed p 0 0 src).any fun y => Nat.beq y (mapAt 0) || Nat.beq y (mapAt 1) || Nat.beq y (mapAt 2)) && addrs p dst (fun A => Nat.beq (A % 128) 0 && off true 16384 A) && addrs p mb (off true 8)
  | .mbInit a _ | .arrive _ (.sp .shared) _ a _ _ | .arrive _ .cluster _ a _ _ | .commit a none | .waitLoop _ _ _ a _ _ _ _ _ _ => addrs p a (off true 8)
  | .ld .weak (.sp .shared) n ds a => addrs p a (off false (n * ds.length))
  | .st .weak (.sp .shared) n a xs => addrs p a (off true (n * xs.length))
  | .bar b _ .sync | .bar b _ .arrive => addrs p b fun y => Nat.blt y 16 && !Nat.beq y 0 && !Nat.beq y 2
  | .mma .. | .prefetchMap _ => true
  | i => easy i
/-- The lines that do touch them, a few loads beside. -/
def special : List Nat := [154, 163, 171, 174, 265, 266, 314, 324, 325, 331, 647, 651, 655, 657, 658, 708, 711, 746, 747, 1329, 1330, 1369, 1375, 1384, 4377, 4378, 4417, 4426, 4435, 5782, 5783, 5833, 5837]
noncomputable def thousandClear (a : Nat) : Bool := (List.range 1000).all fun i => match line (a + i) with | (_, i') => !Nat.blt (a + i) 5840 || special.any (Nat.beq (a + i)) || clearAt (a + i) i'
theorem cl0 : thousandClear 0 = true := by decide +kernel
theorem cl1 : thousandClear 1000 = true := by decide +kernel
theorem cl2 : thousandClear 2000 = true := by decide +kernel
theorem cl3 : thousandClear 3000 = true := by decide +kernel
theorem cl4 : thousandClear 4000 = true := by decide +kernel
theorem cl5 : thousandClear 5000 = true := by decide +kernel
theorem lines_clear {p : Nat} (hp : p < 5840) (hs : p ∉ special) : clearAt p (line p).2 = true := by
  have key : ∀ a, thousandClear a = true → a ≤ p → p < a + 1000 → clearAt p (line p).2 = true := fun a h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega] at this
    have h3 : Nat.blt p 5840 = true := Nat.ble_eq_true_of_le hp
    simpa only [h3, Bool.not_true, Bool.false_or, Bool.or_eq_true, any_nbeq, hs, false_or] using this
  rcases show p < 1000 ∨ (1000 ≤ p ∧ p < 2000) ∨ (2000 ≤ p ∧ p < 3000) ∨ (3000 ≤ p ∧ p < 4000) ∨ (4000 ≤ p ∧ p < 5000) ∨ 5000 ≤ p by omega with h | h | h | h | h | h
  exacts [key 0 cl0 (by omega) (by omega), key _ cl1 h.1 (by omega), key _ cl2 h.1 (by omega), key _ cl3 h.1 (by omega), key _ cl4 h.1 (by omega), key _ cl5 h (by omega)]

end Lachesis.FA4Causal
