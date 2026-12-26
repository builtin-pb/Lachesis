import Kernels.MegaMoe.Plain

/-!
# Numbers of many values

A row, an offset or an address: between two bounds, with a remainder, counted from the device buffer or a window. `ivT` computes such a range of a term from its numbers' and from conditions passed. -/

namespace Lachesis.MegaMoe
open Front Flow Warp

/-- The numbers from `lo` to `hi` that leave `r` by `m`, counted from the start of `b`: 0 nothing, 1 the buffer, 2 the block's window. -/
structure Iv where
  b : Nat
  lo : Nat
  hi : Nat
  m : Nat
  r : Nat

def InIv (β : Nat → Nat) (v : Nat) (i : Iv) : Prop := ∃ x, v = β i.b + x ∧ i.lo ≤ x ∧ x ≤ i.hi ∧ x ≡ i.r [MOD i.m]

/-- How far from a start a `w`-bit number still counts. -/
def cap (b w : Nat) : Nat := bif Nat.beq b 0 then 2 ^ w else bif Nat.beq b 1 && Nat.beq w 64 then 371311872 else bif Nat.beq b 2 && Nat.ble 32 w then 2 ^ 31 else 0

structure Starts (β : Nat → Nat) : Prop where
  zero : β 0 = 0
  room : ∀ {b w x}, x < cap b w → β b + x < 2 ^ w

namespace Iv
def lit (n : Nat) : Iv := ⟨0, n, n, 0, n⟩
def upto (n : Nat) : Iv := ⟨0, 0, n, 1, 0⟩
/-- The low `w` bits. -/
def low (w : Nat) (i : Iv) : Option Iv :=
  bif Nat.blt i.hi (cap i.b w) then some i
  else bif Nat.beq i.b 0 then
    bif Nat.beq (i.lo / 2 ^ w) (i.hi / 2 ^ w) then some ⟨0, i.lo % 2 ^ w, i.hi % 2 ^ w, Nat.gcd i.m (2 ^ w), i.r⟩
    else some ⟨0, 0, 2 ^ w - 1, Nat.gcd i.m (2 ^ w), i.r⟩
  else none
def add (i j : Iv) : Option Iv := bif Nat.beq i.b 0 || Nat.beq j.b 0 then some ⟨i.b + j.b, i.lo + j.lo, i.hi + j.hi, Nat.gcd i.m j.m, i.r + j.r⟩ else none
def sub (i j : Iv) : Option Iv := bif Nat.beq i.b 0 && Nat.beq j.b 0 && Nat.ble j.hi i.lo then some ⟨0, i.lo - j.hi, i.hi - j.lo, 1, 0⟩ else none
def mul (i j : Iv) : Option Iv := bif Nat.beq i.b 0 && Nat.beq j.b 0 then
    bif Nat.beq i.lo i.hi then some ⟨0, i.lo * j.lo, i.hi * j.hi, i.lo * j.m, i.lo * j.r⟩
    else bif Nat.beq j.lo j.hi then some ⟨0, i.lo * j.lo, i.hi * j.hi, j.lo * i.m, j.lo * i.r⟩
    else some ⟨0, i.lo * j.lo, i.hi * j.hi, 1, 0⟩
  else none
def div (i : Iv) (n : Nat) : Option Iv := bif Nat.beq i.b 0 then some ⟨0, i.lo / n, i.hi / n, 1, 0⟩ else none
def const (i : Iv) : Option Nat := bif Nat.beq i.b 0 && Nat.beq i.lo i.hi then some i.lo else none
/-- A power of two that divides all. -/
def two (i : Iv) : Nat := Nat.gcd (Nat.gcd i.m i.r) (2 ^ 64)
def join (i j : Iv) : Option Iv := bif Nat.beq i.b j.b then some ⟨i.b, Nat.min i.lo j.lo, Nat.max i.hi j.hi, Nat.gcd (Nat.gcd i.m j.m) (Nat.max i.r j.r - Nat.min i.r j.r), i.r⟩ else none
def meet (i : Iv) (lo hi : Nat) : Iv := bif Nat.beq i.b 0 then ⟨0, Nat.max i.lo lo, Nat.min i.hi hi, i.m, i.r⟩ else i
def le (i j : Iv) : Bool := Nat.beq i.b j.b && Nat.ble j.lo i.lo && Nat.ble i.hi j.hi && Nat.beq (i.m % j.m) 0 && Nat.beq (i.r % j.m) (j.r % j.m)
end Iv

variable {β : Nat → Nat}
open Iv

theorem inIv_zero (hb : Starts β) {v : Nat} {i : Iv} (h : InIv β v i) (h0 : i.b = 0) : i.lo ≤ v ∧ v ≤ i.hi ∧ v ≡ i.r [MOD i.m] := by
  obtain ⟨x, h1, h2, h3, h4⟩ := h
  rw [h0, hb.zero, Nat.zero_add] at h1; subst h1; exact ⟨h2, h3, h4⟩
theorem inIv_of (hb : Starts β) {v lo hi m r : Nat} (h1 : lo ≤ v) (h2 : v ≤ hi) (h3 : v ≡ r [MOD m]) : InIv β v ⟨0, lo, hi, m, r⟩ := ⟨v, by rw [hb.zero, Nat.zero_add], h1, h2, h3⟩

theorem lit_ok (hb : Starts β) (n : Nat) : InIv β n (Iv.lit n) := inIv_of hb le_rfl le_rfl rfl
theorem upto_ok (hb : Starts β) {v n : Nat} (h : v ≤ n) : InIv β v (Iv.upto n) := inIv_of hb (Nat.zero_le _) h (Nat.modEq_one)

theorem low_ok (hb : Starts β) {v w : Nat} {i j : Iv} (h : InIv β v i) (hj : i.low w = some j) : InIv β (v % 2 ^ w) j := by
  unfold Iv.low at hj
  simp only [Bool.cond_eq_ite, blt_dec, beq_dec, decide_eq_true_eq] at hj
  split at hj
  · rename_i hc; cases hj
    obtain ⟨x, h1, h2, h3, h4⟩ := h
    rw [Nat.mod_eq_of_lt (by rw [h1]; exact hb.room (lt_of_le_of_lt h3 hc))]; exact ⟨x, h1, h2, h3, h4⟩
  · split at hj
    · rename_i h0
      obtain ⟨h1, h2, h3⟩ := inIv_zero hb h h0
      have hm : v % 2 ^ w ≡ i.r [MOD Nat.gcd i.m (2 ^ w)] := ((Nat.mod_modEq v (2 ^ w)).of_dvd (Nat.gcd_dvd_right ..)).trans (h3.of_dvd (Nat.gcd_dvd_left ..))
      have hp : 0 < 2 ^ w := Nat.two_pow_pos w
      split at hj
      · rename_i hq; cases hj
        generalize 2 ^ w = N at *
        have e1 : i.lo / N ≤ v / N := Nat.div_le_div_right h1
        have e2 : v / N ≤ i.hi / N := Nat.div_le_div_right h2
        have e3 := Nat.div_add_mod i.lo N
        have e4 := Nat.div_add_mod i.hi N
        have e5 := Nat.div_add_mod v N
        have e6 : v / N = i.lo / N := by omega
        rw [e6] at e5; rw [← hq] at e4
        exact inIv_of hb (by omega) (by omega) hm
      · cases hj
        have := Nat.mod_lt v hp
        exact inIv_of hb (Nat.zero_le _) (by omega) hm
    · cases hj

theorem add_ok (hb : Starts β) {u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : i.add j = some l) : InIv β (u + v) l := by
  unfold Iv.add at hl
  simp only [Bool.cond_eq_ite, beq_dec, Bool.or_eq_true, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨x, h1, h2, h3, h4⟩ := h
    obtain ⟨y, g1, g2, g3, g4⟩ := h'
    refine ⟨x + y, ?_, Nat.add_le_add h2 g2, Nat.add_le_add h3 g3, (h4.of_dvd (Nat.gcd_dvd_left ..)).add (g4.of_dvd (Nat.gcd_dvd_right ..))⟩
    rcases hc with hc | hc
    · simp only [hc, hb.zero, Nat.zero_add] at *; omega
    · simp only [hc, hb.zero, Nat.zero_add, Nat.add_zero] at *; omega
  · cases hl

theorem sub_ok (hb : Starts β) {u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : i.sub j = some l) : v ≤ u ∧ InIv β (u - v) l := by
  unfold Iv.sub at hl
  simp only [Bool.cond_eq_ite, beq_dec, ble_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc.1.1
    obtain ⟨g1, g2, g3⟩ := inIv_zero hb h' hc.1.2
    exact ⟨by omega, inIv_of hb (by omega) (by omega) Nat.modEq_one⟩
  · cases hl

theorem mul_ok (hb : Starts β) {u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : i.mul j = some l) : InIv β (u * v) l := by
  unfold Iv.mul at hl
  simp only [Bool.cond_eq_ite, beq_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc.1
    obtain ⟨g1, g2, g3⟩ := inIv_zero hb h' hc.2
    have lo := Nat.mul_le_mul h1 g1
    have hi := Nat.mul_le_mul h2 g2
    split at hl
    · rename_i he; cases hl
      obtain rfl : u = i.lo := by omega
      exact inIv_of hb lo hi (g3.mul_left' _)
    · split at hl
      · rename_i he; cases hl
        obtain rfl : v = j.lo := by omega
        exact inIv_of hb lo hi (by rw [Nat.mul_comm u]; exact h3.mul_left' _)
      · cases hl; exact inIv_of hb lo hi Nat.modEq_one
  · cases hl

theorem div_ok (hb : Starts β) {u n : Nat} {i l : Iv} (h : InIv β u i) (hl : i.div n = some l) : InIv β (u / n) l := by
  unfold Iv.div at hl
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc
    exact inIv_of hb (Nat.div_le_div_right h1) (Nat.div_le_div_right h2) Nat.modEq_one
  · cases hl

theorem const_ok (hb : Starts β) {u n : Nat} {i : Iv} (h : InIv β u i) (hl : i.const = some n) : u = n := by
  unfold Iv.const at hl
  simp only [Bool.cond_eq_ite, beq_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc.1; omega
  · cases hl

theorem two_ok (hb : Starts β) {u : Nat} {i : Iv} (h : InIv β u i) (h0 : i.b = 0) : i.two ∣ u := by
  obtain ⟨-, -, h3⟩ := inIv_zero hb h h0
  have h1 : i.two ∣ i.m := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have h2 : i.two ∣ i.r := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  exact (h3.dvd_iff h1).2 h2

theorem join_left {u : Nat} {i j l : Iv} (h : InIv β u i) (hl : i.join j = some l) : InIv β u l := by
  unfold Iv.join at hl
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨x, h1, h2, h3, h4⟩ := h
    exact ⟨x, h1, (Nat.min_le_left ..).trans h2, h3.trans (Nat.le_max_left ..), h4.of_dvd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))⟩
  · cases hl
theorem join_right {u : Nat} {i j l : Iv} (h : InIv β u j) (hl : i.join j = some l) : InIv β u l := by
  unfold Iv.join at hl
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨x, h1, h2, h3, h4⟩ := h
    refine ⟨x, by rw [h1, hc], (Nat.min_le_right ..).trans h2, h3.trans (Nat.le_max_right ..), (h4.of_dvd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))).trans ?_⟩
    have hd := Nat.gcd_dvd_right (Nat.gcd i.m j.m) (Nat.max i.r j.r - Nat.min i.r j.r)
    change _ ∣ max i.r j.r - min i.r j.r at hd
    rcases Nat.le_total i.r j.r with h5 | h5
    · rw [max_eq_right h5, min_eq_left h5] at hd; exact ((Nat.modEq_iff_dvd' h5).2 hd).symm
    · rw [max_eq_left h5, min_eq_right h5] at hd; exact (Nat.modEq_iff_dvd' h5).2 hd
  · cases hl

theorem meet_ok (hb : Starts β) {u lo hi : Nat} {i : Iv} (h : InIv β u i) (h1 : lo ≤ u) (h2 : u ≤ hi) : InIv β u (i.meet lo hi) := by
  unfold Iv.meet
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq]
  split
  · rename_i h0
    obtain ⟨g1, g2, g3⟩ := inIv_zero hb h h0
    exact inIv_of hb (Nat.max_le.2 ⟨g1, h1⟩) (Nat.le_min.2 ⟨g2, h2⟩) g3
  · exact h

theorem le_ok {u : Nat} {i j : Iv} (h : InIv β u i) (hl : i.le j = true) : InIv β u j := by
  unfold Iv.le at hl
  simp only [beq_dec, ble_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hl
  obtain ⟨x, g1, g2, g3, g4⟩ := h
  exact ⟨x, by rw [g1, h1], h2.trans g2, g3.trans h3, (g4.of_dvd (Nat.dvd_of_mod_eq_zero h4)).trans h5⟩

end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.join_right
