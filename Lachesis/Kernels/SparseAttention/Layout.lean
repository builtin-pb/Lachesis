import Kernels.SparseAttention.Spec
import Kernels.SparseAttention.Code

/-!
# Shared bytes for the two products

Q and K have the same layout. The main area consists of three stages of eight
64 × 64 strips. Rotary has two 64 × 32 strips shared by all stages. V uses
only the main area. P has its own unswizzled area.
-/

namespace Lachesis.SparseAttention.Layout

variable {s i j e y h b u r z : Nat}

/-- Swizzling an offset from the 1024-aligned buffer, in a span of w bytes. -/
def sw (w x : Nat) := x ^^^ (16 * (x/128 % (w/16)))

def kv (s j e y : Nat) :=
  if e < 512 then sw 128 (65536*s + 8192*(e/64) + 128*j + 2*(e%64) + y)
  else sw 64 (196608 + 4096*((e-512)/32) + 64*j + 2*(e%32) + y)

def p (h j y : Nat) := 221184 + 16*h + 1024*(j/8) + 2*(j%8) + y

/-- Swizzling preserves the line and the byte within a 16-byte atom. -/
theorem sw_line {w : Nat} (hw : w = 128 ∨ w = 64) (x : Nat) : sw w x / 128 = x / 128 := by
  have h : 16 * (x/128 % (w/16)) < 2^7 := by rcases hw with rfl | rfl <;> omega
  change (_ ^^^ _) / 2^7 = _
  rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt h, Nat.xor_zero]

theorem sw_low (w x : Nat) : sw w x % 16 = x % 16 := by
  change (_ ^^^ _) % 2^4 = _
  rw [Nat.xor_mod_two_pow, show 16 * (x/128 % (w/16)) % 2^4 = 0 by omega, Nat.xor_zero]

theorem sw_sw {w : Nat} (hw : w = 128 ∨ w = 64) (x : Nat) : sw w (sw w x) = x := by
  rw [sw, sw_line hw, sw, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem sw_add {x y : Nat} (w : Nat) (h : x%16 + y < 16) : sw w (x+y) = sw w x + y := by
  have l := sw_low w (x+y)
  have r := sw_low w x
  have e : sw w (x+y) / 16 = sw w x / 16 := by
    change (_ ^^^ _) / 2^4 = (_ ^^^ _) / 2^4
    rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow,
      show (x+y)/2^4 = x/2^4 by omega, show (x+y)/128 = x/128 by omega]
  omega

/-- Swizzling the absolute address as in Desc.address gives the same offset.
Base bits are zero. The extra eight in Desc.address leaves the mask unchanged. -/
theorem sw_adr {w : Nat} (hw : w = 128 ∨ w = 64) (x : Nat) :
    (adr x ^^^ (16 * ((adr x / 128 + 8 - 0) % (w/16)))) = adr (sw w x) := by
  have h : 16 * (x/128 % (w/16)) < 2^10 := by rcases hw with rfl | rfl <;> omega
  have m : (adr x / 128 + 8 - 0) % (w/16) = x/128 % (w/16) := by
    unfold adr; rcases hw with rfl | rfl <;> omega
  rw [m]
  let a := 16 * (x/128 % (w/16))
  have e₁ : ((1024+x) ^^^ a) / 2^10 = 1 + (x ^^^ a) / 2^10 := by
    rw [Nat.xor_div_two_pow, Nat.xor_div_two_pow, Nat.div_eq_of_lt h,
      Nat.xor_zero, Nat.xor_zero]; omega
  have e₂ : ((1024+x) ^^^ a) % 2^10 = (x ^^^ a) % 2^10 := by
    rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow, show (1024+x)%2^10 = x%2^10 by omega]
  change ((1024+x) ^^^ a) = 1024 + (x ^^^ a)
  omega

theorem main_range (hj : j < 64) (he : e < 512) (hy : y < 2) :
    65536*s ≤ kv s j e y ∧ kv s j e y < 65536*(s+1) := by
  rw [kv, ite_eq_left he]
  have := sw_line (.inl rfl) (65536*s + 8192*(e/64) + 128*j + 2*(e%64) + y)
  omega

theorem rotary_range (hj : j < 64) (he : 512 ≤ e) (he' : e < 576) (hy : y < 2) :
    196608 ≤ kv s j e y ∧ kv s j e y < 204800 := by
  rw [kv, ite_eq_right (by omega)]
  have := sw_line (.inr rfl) (196608 + 4096*((e-512)/32) + 64*j + 2*(e%32) + y)
  omega

theorem kv_lt (hs : s < 3) (hj : j < 64) (he : e < 576) (hy : y < 2) :
    kv s j e y < smBytes := by
  unfold smBytes
  by_cases hm : e < 512
  · have := main_range (s := s) hj hm hy; omega
  · have := rotary_range (s := s) hj (by omega) he hy; omega

theorem kv_align (he : e%2 = 0) : kv s j e 0 % 4 = 0 := by
  unfold kv
  split
  · have := sw_low 128 (65536*s + 8192*(e/64) + 128*j + 2*(e%64) + 0); omega
  · have := sw_low 64 (196608 + 4096*((e-512)/32) + 64*j + 2*(e%32) + 0); omega

theorem kv_byte (hy : y < 2) : kv s j e y = kv s j e 0 + y := by
  unfold kv
  split <;> rw [Nat.add_zero, sw_add _ (by omega)]

theorem kv_pair (he : e%2 = 0) : kv s j (e+1) 0 = kv s j e 0 + 2 := by
  by_cases h : e < 512
  · rw [kv, ite_eq_left (by omega), kv, ite_eq_left h, show (e+1)/64 = e/64 by omega,
      show (e+1)%64 = e%64+1 by omega, Nat.mul_add, Nat.mul_one,
      ← Nat.add_assoc]
    simp only [Nat.add_zero]
    exact sw_add _ (by omega)
  · rw [kv, ite_eq_right (by omega), kv, ite_eq_right h, show (e+1-512)/32 = (e-512)/32 by omega,
      show (e+1)%32 = e%32+1 by omega, Nat.mul_add, Nat.mul_one,
      ← Nat.add_assoc]
    simp only [Nat.add_zero]
    exact sw_add _ (by omega)

theorem p_range (hh : h < 64) (hj : j < 64) (hy : y < 2) :
    221184 ≤ p h j y ∧ p h j y < 229376 := by unfold p; omega

theorem p_inj {h' j' y' : Nat} (hh : h < 64) (hy : y < 2) (hh' : h' < 64) (hy' : y' < 2)
    (eq : p h j y = p h' j' y') : h = h' ∧ j = j' ∧ y = y' := by
  unfold p at eq; omega

theorem kv_inj {s' j' e' y' : Nat} (hs : s < 3) (hj : j < 64) (he : e < 576) (hy : y < 2)
    (hs' : s' < 3) (hj' : j' < 64) (he' : e' < 576) (hy' : y' < 2)
    (eq : kv s j e y = kv s' j' e' y') :
    j = j' ∧ e = e' ∧ y = y' ∧ (e < 512 → s = s') := by
  by_cases hm : e < 512 <;> by_cases hm' : e' < 512
  · rw [kv, ite_eq_left hm, kv, ite_eq_left hm'] at eq
    have H := congrArg (sw 128) eq
    rw [sw_sw (.inl rfl), sw_sw (.inl rfl)] at H
    omega
  · have := main_range (s := s) hj hm hy
    have := rotary_range (s := s') hj' (by omega) he' hy'
    omega
  · have := main_range (s := s') hj' hm' hy'
    have := rotary_range (s := s) hj (by omega) he hy
    omega
  · rw [kv, ite_eq_right hm, kv, ite_eq_right hm'] at eq
    have H := congrArg (sw 64) eq
    rw [sw_sw (.inr rfl), sw_sw (.inr rfl)] at H
    omega

theorem feature_lt (hb : b < 2) (hi : i < 18) (hz : z < 16) :
    feature b (16*i+z) < 576 := by unfold feature; split <;> omega

/-- Tensor Memory columns at K4672–4781, K4833–5099. -/
def qCol (i : Nat) := if i < 2 then 384 + 8*i else 256 + 8*(i-2)

theorem q_range (hi : i < 18) :
    256 ≤ qCol i ∧ qCol i + 8 ≤ 400 ∧ qCol i % 8 = 0 := by
  unfold qCol; split <;> omega

theorem q_inj {i' z' : Nat} (hi : i < 18) (hz : z < 8) (hi' : i' < 18) (hz' : z' < 8)
    (eq : qCol i + z = qCol i' + z') : i = i' ∧ z = z' := by
  unfold qCol at eq; split at eq <;> split at eq <;> omega

end Lachesis.SparseAttention.Layout
