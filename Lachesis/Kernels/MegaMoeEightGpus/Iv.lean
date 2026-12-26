import Kernels.MegaMoeEightGpus.Ops

/-!
# Numbers of many values

A row, an offset or an address: between two bounds, with a remainder, counted from a rank's buffer or a window. `ivT` computes such a range of a term from its numbers' and from conditions passed. The address of a place in another rank's buffer is the text's sum of the same place in its own and what the table says to add, modulo 2 ^ 64. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp

/-- The numbers from `lo` to `hi` that leave `r` by `m`, counted from a start of kind `b`: 0 nothing, 1 the rank's own buffer, 2 the block's window, 3 what the table adds for some rank, 4 some rank's buffer, 5 the same modulo 2 ^ 64. -/
structure Iv where
  b : Nat
  lo : Nat
  hi : Nat
  m : Nat
  r : Nat

/-- What a number that counts from there is taken modulo: 0 for nothing. -/
def wrap (b : Nat) : Nat := bif Nat.beq b 3 || Nat.beq b 5 then 2 ^ 64 else 0
theorem wrap3 : wrap 3 = 2 ^ 64 := rfl
theorem wrap5 : wrap 5 = 2 ^ 64 := rfl
theorem wrap_off {b : Nat} (h3 : b ≠ 3) (h5 : b ≠ 5) : wrap b = 0 := by unfold wrap; simp [beq_dec, h3, h5]
attribute [irreducible] wrap
def InIv (β : Nat → Nat → Prop) (v : Nat) (i : Iv) : Prop := ∃ s x, β i.b s ∧ v ≡ s + x [MOD wrap i.b] ∧ i.lo ≤ x ∧ x ≤ i.hi ∧ x ≡ i.r [MOD i.m]

/-- How far from a start a `w`-bit number still counts. -/
def cap (b w : Nat) : Nat := bif Nat.beq b 0 then 2 ^ w else bif (Nat.beq b 1 || Nat.beq b 4 || Nat.beq b 5) && Nat.beq w 64 then At.size else bif Nat.beq b 2 && Nat.ble 32 w then 2 ^ 31 else 0

/-- What is asked of the starts of each kind. -/
structure Origins (β : Nat → Nat → Prop) : Prop where
  zero : ∀ {s}, β 0 s ↔ s = 0
  room : ∀ {b w s x}, β b s → x < cap b w → s + x < 2 ^ w
  peer : ∀ {s d}, β 1 s → β 3 d → ∃ q, β 5 q ∧ s + d ≡ q [MOD 2 ^ 64]
  same : ∀ {s}, β 5 s → β 4 s

namespace Iv
def lit (n : Nat) : Iv := ⟨0, n, n, 0, n⟩
def upto (n : Nat) : Iv := ⟨0, 0, n, 1, 0⟩
/-- The low `w` bits. -/
def low (w : Nat) (i : Iv) : Option Iv :=
  bif Nat.beq i.b 3 then (bif Nat.beq w 64 then some i else none)
  else bif Nat.beq i.b 5 then (bif Nat.blt i.hi (cap 5 w) then some ⟨4, i.lo, i.hi, i.m, i.r⟩ else none)
  else bif Nat.blt i.hi (cap i.b w) then some i
  else bif Nat.beq i.b 0 then
    bif Nat.beq (i.lo / 2 ^ w) (i.hi / 2 ^ w) then some ⟨0, i.lo % 2 ^ w, i.hi % 2 ^ w, Nat.gcd i.m (2 ^ w), i.r⟩
    else some ⟨0, 0, 2 ^ w - 1, Nat.gcd i.m (2 ^ w), i.r⟩
  else none
def add (i j : Iv) : Option Iv := bif Nat.beq i.b 0 || Nat.beq j.b 0 then some ⟨i.b + j.b, i.lo + j.lo, i.hi + j.hi, Nat.gcd i.m j.m, i.r + j.r⟩
  else bif Nat.beq i.b 1 && Nat.beq j.b 3 || Nat.beq i.b 3 && Nat.beq j.b 1 then some ⟨5, i.lo + j.lo, i.hi + j.hi, Nat.gcd i.m j.m, i.r + j.r⟩ else none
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

variable {β : Nat → Nat → Prop}
open Iv

theorem inIv_zero (hb : Origins β) {v : Nat} {i : Iv} (h : InIv β v i) (h0 : i.b = 0) : i.lo ≤ v ∧ v ≤ i.hi ∧ v ≡ i.r [MOD i.m] := by
  obtain ⟨s, x, h5, h1, h2, h3, h4⟩ := h
  rw [h0] at h1 h5; obtain rfl := hb.zero.1 h5
  obtain rfl : v = x := by simpa [wrap_off, Nat.modEq_zero_iff] using h1
  exact ⟨h2, h3, h4⟩
theorem inIv_of (hb : Origins β) {v lo hi m r : Nat} (h1 : lo ≤ v) (h2 : v ≤ hi) (h3 : v ≡ r [MOD m]) : InIv β v ⟨0, lo, hi, m, r⟩ := ⟨0, v, hb.zero.2 rfl, by rw [Nat.zero_add], h1, h2, h3⟩

theorem lit_ok (hb : Origins β) (n : Nat) : InIv β n (Iv.lit n) := inIv_of hb le_rfl le_rfl rfl
theorem upto_ok (hb : Origins β) {v n : Nat} (h : v ≤ n) : InIv β v (Iv.upto n) := inIv_of hb (Nat.zero_le _) h (Nat.modEq_one)

theorem low_ok (hb : Origins β) {v w : Nat} {i j : Iv} (h : InIv β v i) (hj : i.low w = some j) : InIv β (v % 2 ^ w) j := by
  unfold Iv.low at hj
  simp only [Bool.cond_eq_ite, blt_dec, beq_dec, decide_eq_true_eq] at hj
  split at hj
  · rename_i h0
    split at hj <;> cases hj
    rename_i hw; subst hw
    obtain ⟨s, x, h5, h1, h2⟩ := h
    refine ⟨s, x, h5, ?_, h2⟩
    rw [h0, wrap3] at h1 ⊢
    exact (Nat.mod_modEq v (2 ^ 64)).trans h1
  split at hj
  · rename_i h0
    split at hj <;> cases hj
    rename_i hc
    obtain ⟨s, x, h5, h1, h2, h3, h4⟩ := h
    have hw : w = 64 := by
      unfold cap at hc
      simp only [Bool.cond_eq_ite, beq_dec, Bool.and_eq_true, decide_eq_true_eq] at hc
      by_contra hw; simp [hw] at hc
    subst hw
    rw [h0] at h1 h5
    refine ⟨s, x, hb.same h5, ?_, h2, h3, h4⟩
    have h6 := hb.room h5 (lt_of_le_of_lt h3 hc)
    rw [wrap5] at h1
    rw [show v % 2 ^ 64 = s + x from Eq.trans h1 (Nat.mod_eq_of_lt h6)]
  split at hj
  · rename_i h30 h50 hc; cases hj
    obtain ⟨s, x, h5, h1, h2, h3, h4⟩ := h
    have h0 : wrap i.b = 0 := wrap_off h30 h50
    have h6 : v = s + x := by rwa [h0, Nat.modEq_zero_iff] at h1
    rw [Nat.mod_eq_of_lt (by rw [h6]; exact hb.room h5 (lt_of_le_of_lt h3 hc))]; exact ⟨s, x, h5, h1, h2, h3, h4⟩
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

theorem add_ok (hb : Origins β) {u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : i.add j = some l) : InIv β (u + v) l := by
  unfold Iv.add at hl
  simp only [Bool.cond_eq_ite, beq_dec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨s, x, h5, h1, h2, h3, h4⟩ := h
  obtain ⟨s', y, g5, g1, g2, g3, g4⟩ := h'
  have hm := (h4.of_dvd (Nat.gcd_dvd_left i.m j.m)).add (g4.of_dvd (Nat.gcd_dvd_right i.m j.m))
  split at hl
  · rename_i hc; cases hl
    refine ⟨s + s', x + y, ?_, ?_, Nat.add_le_add h2 g2, Nat.add_le_add h3 g3, hm⟩
    · rcases hc with hc | hc
      · rw [hc] at h5; rw [hc, hb.zero.1 h5, Nat.zero_add, Nat.zero_add]; exact g5
      · rw [hc] at g5; rw [hc, hb.zero.1 g5]; exact h5
    · rw [show s + s' + (x + y) = s + x + (s' + y) by omega]
      rcases hc with hc | hc
      · rw [hc] at h1 ⊢; rw [show u = s + x by simpa [wrap_off, Nat.modEq_zero_iff] using h1]; simp only [Nat.zero_add]; exact Nat.ModEq.rfl.add g1
      · rw [hc] at g1 ⊢; rw [show v = s' + y by simpa [wrap_off, Nat.modEq_zero_iff] using g1]; exact h1.add Nat.ModEq.rfl
  split at hl
  · rename_i hc; cases hl
    rcases hc with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [hc] at h1 h5; rw [hd] at g1 g5
      obtain ⟨q, k1, k2⟩ := hb.peer h5 g5
      refine ⟨q, x + y, k1, ?_, Nat.add_le_add h2 g2, Nat.add_le_add h3 g3, hm⟩
      rw [wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at h1
      rw [wrap3] at g1
      show u + v ≡ q + (x + y) [MOD wrap 5]
      rw [wrap5]
      rw [h1]
      refine (Nat.ModEq.rfl.add g1).trans ?_
      rw [show s + x + (s' + y) = s + s' + (x + y) by omega]
      exact k2.add Nat.ModEq.rfl
    · rw [hc] at h1 h5; rw [hd] at g1 g5
      obtain ⟨q, k1, k2⟩ := hb.peer g5 h5
      refine ⟨q, x + y, k1, ?_, Nat.add_le_add h2 g2, Nat.add_le_add h3 g3, hm⟩
      rw [wrap_off (by decide) (by decide), Nat.modEq_zero_iff] at g1
      rw [wrap3] at h1
      show u + v ≡ q + (x + y) [MOD wrap 5]
      rw [wrap5]
      rw [g1]
      refine (h1.add Nat.ModEq.rfl).trans ?_
      rw [show s + x + (s' + y) = s' + s + (x + y) by omega]
      exact k2.add Nat.ModEq.rfl
  · cases hl

theorem sub_ok (hb : Origins β) {u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : i.sub j = some l) : v ≤ u ∧ InIv β (u - v) l := by
  unfold Iv.sub at hl
  simp only [Bool.cond_eq_ite, beq_dec, ble_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc.1.1
    obtain ⟨g1, g2, g3⟩ := inIv_zero hb h' hc.1.2
    exact ⟨by omega, inIv_of hb (by omega) (by omega) Nat.modEq_one⟩
  · cases hl

theorem mul_ok (hb : Origins β) {u v : Nat} {i j l : Iv} (h : InIv β u i) (h' : InIv β v j) (hl : i.mul j = some l) : InIv β (u * v) l := by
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

theorem div_ok (hb : Origins β) {u n : Nat} {i l : Iv} (h : InIv β u i) (hl : i.div n = some l) : InIv β (u / n) l := by
  unfold Iv.div at hl
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc
    exact inIv_of hb (Nat.div_le_div_right h1) (Nat.div_le_div_right h2) Nat.modEq_one
  · cases hl

theorem const_ok (hb : Origins β) {u n : Nat} {i : Iv} (h : InIv β u i) (hl : i.const = some n) : u = n := by
  unfold Iv.const at hl
  simp only [Bool.cond_eq_ite, beq_dec, Bool.and_eq_true, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨h1, h2, h3⟩ := inIv_zero hb h hc.1; omega
  · cases hl

theorem two_ok (hb : Origins β) {u : Nat} {i : Iv} (h : InIv β u i) (h0 : i.b = 0) : i.two ∣ u := by
  obtain ⟨-, -, h3⟩ := inIv_zero hb h h0
  have h1 : i.two ∣ i.m := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..)
  have h2 : i.two ∣ i.r := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  exact (h3.dvd_iff h1).2 h2

theorem join_left {u : Nat} {i j l : Iv} (h : InIv β u i) (hl : i.join j = some l) : InIv β u l := by
  unfold Iv.join at hl
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨s, x, h5, h1, h2, h3, h4⟩ := h
    exact ⟨s, x, h5, h1, (Nat.min_le_left ..).trans h2, h3.trans (Nat.le_max_left ..), h4.of_dvd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_left ..))⟩
  · cases hl
theorem join_right {u : Nat} {i j l : Iv} (h : InIv β u j) (hl : i.join j = some l) : InIv β u l := by
  unfold Iv.join at hl
  simp only [Bool.cond_eq_ite, beq_dec, decide_eq_true_eq] at hl
  split at hl
  · rename_i hc; cases hl
    obtain ⟨s, x, h0, h1, h2, h3, h4⟩ := h
    refine ⟨s, x, by rw [hc]; exact h0, by rw [hc]; exact h1, (Nat.min_le_right ..).trans h2, h3.trans (Nat.le_max_right ..), (h4.of_dvd ((Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..))).trans ?_⟩
    have hd := Nat.gcd_dvd_right (Nat.gcd i.m j.m) (Nat.max i.r j.r - Nat.min i.r j.r)
    change _ ∣ max i.r j.r - min i.r j.r at hd
    rcases Nat.le_total i.r j.r with h5 | h5
    · rw [max_eq_right h5, min_eq_left h5] at hd; exact ((Nat.modEq_iff_dvd' h5).2 hd).symm
    · rw [max_eq_left h5, min_eq_right h5] at hd; exact (Nat.modEq_iff_dvd' h5).2 hd
  · cases hl

theorem meet_ok (hb : Origins β) {u lo hi : Nat} {i : Iv} (h : InIv β u i) (h1 : lo ≤ u) (h2 : u ≤ hi) : InIv β u (i.meet lo hi) := by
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
  obtain ⟨s, x, g0, g1, g2, g3, g4⟩ := h
  exact ⟨s, x, by rw [← h1]; exact g0, by rw [← h1]; exact g1, h2.trans g2, g3.trans h3, (g4.of_dvd (Nat.dvd_of_mod_eq_zero h4)).trans h5⟩

end Lachesis.MegaMoeEightGpus
