import Kernels.SparseScores.RulesSeg

/-! # The numbers of a launch, as the text reckons with them -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded}

/-! ## The tasks -/

theorem rowOf_lt (h : Setup k d) (B x : Nat) : rowOf k B x < rows k := by have := h.host.rows.1; unfold rowOf; omega
theorem span_ok (h : Setup k d) (B x : Nat) : first k (rowOf k B x) ≤ last k (rowOf k B x) ∧ last k (rowOf k B x) ≤ keys k ∧ last k (rowOf k B x) - first k (rowOf k B x) ≤ SparseScores.line k := h.host.spans _ (rowOf_lt h B x)
theorem lo_eq (B : Nat) : lo k B = min (first k (rowOf k B 0)) (first k (rowOf k B 1)) / 4 * 4 := rfl
theorem hi_eq (B : Nat) : hi k B = max (last k (rowOf k B 0)) (last k (rowOf k B 1)) := rfl
theorem sp_eq (c i : Nat) : sp k c i = (hi k (c + 148 * i) - lo k (c + 148 * i) + 383) / 384 := rfl
theorem pre_succ (c i : Nat) : pre k c (i + 1) = pre k c i + sp k c i := rfl
theorem its_lt {c i : Nat} (hc : c < 148) : i < its k c ↔ c + 148 * i < pairs k := by unfold its; omega
theorem pairs_eq : pairs k = (rows k + 1) / 2 := rfl
/-- The bounds that the walks reckon with. -/
theorem small (h : Setup k d) : 0 < rows k ∧ 64 * rows k < 2 ^ 31 ∧ 0 < keys k ∧ keys k + 384 ≤ 2 ^ 31 ∧ 0 < SparseScores.line k ∧ SparseScores.line k < 2 ^ 31 := ⟨h.host.rows.1, h.host.rows.2, h.host.keys.1, h.host.keys.2, h.host.line.1, h.host.line.2⟩
theorem addr_lt (h : Setup k d) (X : Arr) : X.addr k + X.size k ≤ 2 ^ 64 := by
  obtain ⟨A, hA, h1, h2⟩ := h.host.buffers X
  have := h.admits.below A hA
  omega

/-- A split's last key is an `int`. -/
theorem key_lt (h : Setup k d) {c i q : Nat} (hq : q < sp k c i) : lo k (c + 148 * i) + 384 * q + 384 ≤ keys k + 384 ∧ lo k (c + 148 * i) + 384 * q < hi k (c + 148 * i) := by
  have a := span_ok h (c + 148 * i) 0; have b := span_ok h (c + 148 * i) 1
  rw [sp_eq] at hq
  have := hi_eq (k := k) (c + 148 * i)
  omega

theorem sp_small (h : Setup k d) (c i : Nat) : sp k c i < 8388608 := by
  have a := span_ok h (c + 148 * i) 0; have b := span_ok h (c + 148 * i) 1; have z := small h
  have := hi_eq (k := k) (c + 148 * i)
  rw [sp_eq]; omega

/-- A score's place, as the text reckons it, and that it lies in the output. -/
theorem cell_ok (h : Setup k d) {c w l i j x : Nat} (hb : c + 148 * i < pairs k) (hx : x < 2) (hk : first k (rowOf k (c + 148 * i) x) ≤ keyOf k c w l i j ∧ keyOf k c w l i j < last k (rowOf k (c + 148 * i) x)) :
    Arr.out.addr k ≤ cellOf k c w l i j x ∧ cellOf k c w l i j x + 2 ≤ Arr.out.addr k + Arr.out.size k ∧ cellOf k c w l i j x % 2 = 0 := by
  have a := span_ok h (c + 148 * i) x
  have e : Arr.out.size k = 2 * (SparseScores.line k * (2 * ((rows k + 1) / 2))) := rfl
  have h2 := h.host.aligned.2.2.2
  have e1 : cellOf k c w l i j x = Arr.out.addr k + 2 * ((2 * (c + 148 * i) + x) * SparseScores.line k + (keyOf k c w l i j - first k (rowOf k (c + 148 * i) x))) := rfl
  rw [pairs_eq] at hb
  have h3 : (2 * (c + 148 * i) + x + 1) * SparseScores.line k ≤ (2 * ((rows k + 1) / 2)) * SparseScores.line k := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_comm (2 * ((rows k + 1) / 2)), Nat.add_mul (2 * (c + 148 * i) + x), Nat.one_mul] at h3
  rw [e, e1]
  generalize (2 * (c + 148 * i) + x) * SparseScores.line k = Y at *
  generalize SparseScores.line k * (2 * ((rows k + 1) / 2)) = Z at *
  omega
end

/-! ## Arithmetic -/

section
variable {x y z v i j o o' : Nat}

theorem a_384 (hx : x < 2 ^ 32) : AluOp.apply (.mulHi 32 false) [x, 2863311531] / 256 = x / 384 := by
  have e : AluOp.apply (.mulHi 32 false) [x, 2863311531] = x * 2863311531 / 4294967296 := by
    change ofInt 32 (((x % 2 ^ 32 * (2863311531 % 2 ^ 32) : Nat) : Int) / 2 ^ 32) = _
    rw [Nat.mod_eq_of_lt hx, show (2863311531 : Nat) % 2 ^ 32 = 2863311531 from rfl, show ((x * 2863311531 : Nat) : Int) / 2 ^ 32 = ((x * 2863311531 / 4294967296 : Nat) : Int) by norm_cast]
    exact ofInt_nat (by omega)
  rw [e]; omega
theorem a_hi (hx : x < 2 ^ 32) : AluOp.apply (.mulHi 32 false) [x, 2863311531] = x * 2863311531 / 4294967296 := by
  change ofInt 32 (((x % 2 ^ 32 * (2863311531 % 2 ^ 32) : Nat) : Int) / 2 ^ 32) = _
  rw [Nat.mod_eq_of_lt hx, show (2863311531 : Nat) % 2 ^ 32 = 2863311531 from rfl, show ((x * 2863311531 : Nat) : Int) / 2 ^ 32 = ((x * 2863311531 / 4294967296 : Nat) : Int) by norm_cast]
  exact ofInt_nat (by omega)
theorem a_384s (hx : x < 2 ^ 32) : AluOp.apply (.shr 32 false) [x * 2863311531 / 4294967296, 8] = x / 384 := by
  refine (a_shr_div (P := 256) (by decide)).trans ?_
  rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem cvt_small (hx : x < 2 ^ 32) : AluOp.apply (.cvt 64 32 false) [x] = x := (a_cvt ..).trans (by rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)])
theorem a_max {w : Nat} (hx : x < 2 ^ w) (hy : y < 2 ^ w) : AluOp.apply (.max w false) [x, y] = max x y := by
  change (if decide (((x % 2 ^ w : Nat) : Int) < ((y % 2 ^ w : Nat) : Int)) = true then y % 2 ^ w else x % 2 ^ w) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp only [decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega
/-- Down to a multiple of 4. -/
theorem a_four (hx : x < 2 ^ 32) : AluOp.apply (.and 32) [x, 4294967292] = x / 4 * 4 := by
  have e : x &&& 4294967292 = x / 4 * 4 := by
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.testBit_and, show 4294967292 = 2 ^ 2 * (2 ^ 30 - 1) from rfl, show x / 4 * 4 = 2 ^ 2 * (x / 2 ^ 2) by omega, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases h2 : 2 ≤ n
    · rw [show n - 2 + 2 = n by omega]
      by_cases h3 : n - 2 < 30
      · simp [h2, h3]
      · have : x.testBit n = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [this]
    · simp [h2]
  rw [a_and (by rw [e]; omega), e]
/-- An odd number's last bit. -/
theorem a_or1 (hx : 2 * x + 1 < 2 ^ 32) : AluOp.apply (.or 32) [2 * x, 1] = 2 * x + 1 := by
  have e : 2 * x ||| 1 = 2 * x + 1 := by
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.testBit_or]
    rcases n with _ | n
    · simp
    · simp [Nat.testBit_succ, show 2 * x / 2 = x by omega, show (2 * x + 1) / 2 = x by omega]
  change (2 * x ||| 1) % 4294967296 = _
  rw [e]; exact Nat.mod_eq_of_lt hx
/-- Bits set where a number has none. -/
theorem a_orLow {n : Nat} (hx : x = 2 ^ n * z) (hy : y < 2 ^ n) (hs : x + y < 2 ^ 32) : AluOp.apply (.or 32) [x, y] = x + y := by
  subst hx
  change (2 ^ n * z ||| y) % 2 ^ 32 = _
  rw [← Nat.two_pow_add_eq_or_of_lt hy]; exact Nat.mod_eq_of_lt hs
theorem a_or64 {n : Nat} (hx : x < 2 ^ n) (hy : y = 2 ^ n * z) (hs : x + y < 2 ^ 64) : AluOp.apply (.or 64) [x, y] = x + y := by
  subst hy
  change (x ||| 2 ^ n * z) % 2 ^ 64 = _
  rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]; exact Nat.mod_eq_of_lt hs

theorem odd_not {v m : Nat} (h : v % 2 ≠ m % 2) : Phase.odd .parity v = odd m := by
  unfold odd Phase.odd; rcases Nat.mod_two_eq_zero_or_one v with a | a <;> rcases Nat.mod_two_eq_zero_or_one m with b | b <;> simp [a, b] at h ⊢

/-! A ring's next stage and parity. -/
theorem st_gt : AluOp.apply (.setp .gt 32 false) [i % 3 + 1, 2] = ind (i % 3 = 2) := (a_gtu ..).trans (by unfold ind; split <;> split <;> omega)
theorem st_sel : AluOp.apply .selp [(i % 3 + 4294967294) % 4294967296, i % 3 + 1, ind (i % 3 = 2)] = (i + 1) % 3 := (a_sel_ind ..).trans (by split <;> omega)
theorem pa_sel {p : Prop} [Decidable p] : AluOp.apply .selp [1, 0, ind p] = ind p := a_sel_ind ..
theorem pa_xor : AluOp.apply (.xor 32) [i / 3 % 2, ind (i % 3 = 2)] = (i + 1) / 3 % 2 := by
  unfold ind; split
  · exact (a_flip (by omega) (by decide)).trans (by omega)
  · exact (a_xor_zero (by omega)).trans (by omega)
theorem pa_flip : AluOp.apply (.xor 32) [i % 2, 1] = (i + 1) % 2 := (a_flip (by omega) (by decide)).trans (by omega)

/-! Addresses in shared memory -/
theorem adr_lt (ho : o < 203776) : adr o < 2 ^ 18 := by rw [adr_eq]; omega
theorem sMov : AluOp.apply .mov [0 + 1024] = adr 0 := by rw [adr_eq]; rfl
theorem sAdd (h : o + x = o') (ho : o' < 203776) : AluOp.apply (.add 32) [adr o, x] = adr o' := by
  subst h; have := adr_lt ho; rw [← adr_add] at this ⊢; exact ((a_add ..).trans (by omega))
theorem sMad (h : o + x * y = o') (ho : o' < 203776) : AluOp.apply (.madLo 32) [x, y, adr o] = adr o' := by
  subst h; have := adr_lt ho; rw [← adr_add] at this ⊢; exact ((a_mad ..).trans (by omega))
theorem sCvt (ho : o < 203776) : AluOp.apply (.cvt 64 32 false) [adr o] = adr o := (a_cvt ..).trans (by have := adr_lt ho; omega)
theorem sShr (h : (1024 + o) / 16 = v) (ho : o < 203776) : AluOp.apply (.shr 32 false) [adr o, 4] = v := by
  refine ((a_shr_div (P := 16) (by decide)).trans ?_)
  rw [adr_eq]; omega
/-- The low bits of an address of a descriptor. -/
theorem aLow14 (hx : x < 16384) : AluOp.apply (.and 32) [x, 16383] = x := (a_low (k := 14) rfl (by decide)).trans (Nat.mod_eq_of_lt hx)
theorem aLow5 (h : x = 32 * z) (hx : z < 512) : AluOp.apply (.and 32) [x, 16352] = x := by
  subst h
  have : ∀ z < 512, AluOp.apply (.and 32) [32 * z, 16352] = 32 * z := by decide +kernel
  exact this z hx
end

/-! ## Rules as the walks use them -/

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {n pc m : Nat} {b b' : Regs} {F F' : List Entry}

theorem dA {r o o' w : Nat} (h : b.lookup r = some (adr o)) (ho : o < 203776) (hw : 32 ≤ w) (e : o = o') : opd 0 b (.disp r w 0) = some (adr o') := by
  subst e
  have h1 := adr_lt ho
  have h2 : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  simp only [opd, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_nat (by omega))
theorem dV {r x x' : Nat} (h : b.lookup r = some x) (hx : x < 2 ^ 64) (e : x = x') : opd 0 b (.disp r 64 0) = some x' := by
  subst e
  simp only [opd, h, Option.map_some, Int.add_zero]
  exact congrArg some (ofInt_nat hx)
theorem vEq {a : Src Reg} {o o' : Nat} (h : opd 0 b a = some o) (e : o = o') : opd 0 b a = some o' := e ▸ h

/-- The first key of a row, and the last. -/
theorem Go.first_ (h : Setup k d) {x v B z : Nat} {a : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak (.sp .global) 4 [x] a)) (ha : opd 0 b a = some v) (hv : v = k.arg 3 + 4 * rowOf k B z)
    (cont : Go k d t n (pc + 1) m ((x, first k (rowOf k B z)) :: b) F) : Go k d t (n + 1) pc m b F :=
  .span_ h .first (.inl rfl) hp hc ha hv (rowOf_lt h B z) (by have := span_ok h B z; have := small h; change first k _ < _; omega) cont
theorem Go.last_ (h : Setup k d) {x v B z : Nat} {a : Src Reg} (hp : Nat.blt pc 1848 = true) (hc : line pc = (none, .ld .weak (.sp .global) 4 [x] a)) (ha : opd 0 b a = some v) (hv : v = k.arg 4 + 4 * rowOf k B z)
    (cont : Go k d t n (pc + 1) m ((x, last k (rowOf k B z)) :: b) F) : Go k d t (n + 1) pc m b F :=
  .span_ h .last (.inr rfl) hp hc ha hv (rowOf_lt h B z) (by have := span_ok h B z; have := small h; change last k _ < _; omega) cont

/-- From there the thread makes the records of `F`. -/
def Gone (k : KLaunch) (d : KDecoded) (t : Thread k) (pc m : Nat) (b : Regs) (F : List Entry) : Prop := ∃ n, Go k d t n pc m b F
/-- The registers in another order, or fewer, their numbers written another way. -/
theorem Gone.sel (hb : Keeps b b') (h : Gone k d t pc m b' F) : Gone k d t pc m b F := let ⟨n, h⟩ := h; ⟨n, .sel hb h⟩
theorem Gone.cast {m' : Nat} (h : Gone k d t pc m b F) (e : m' = m) (e' : F' = F) : Gone k d t pc m' b F' := by subst e e'; exact h
end
end Lachesis.SparseScores.Pf.Trip
