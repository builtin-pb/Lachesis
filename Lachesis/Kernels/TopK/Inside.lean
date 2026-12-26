import Kernels.TopK.Statics
import Kernels.TopK.Arith

/-! # The addresses that a thread converts out of the generic window lie in it

`cvta.to.shared` of an address outside the window gives any number (S:19565–19568), so the front end divides by whether it lies inside, and each division whose divisor the thread's place alone tells is shown here to be by 1 (`in<n>` for the value `v<n>`, which `#walk` asks for). The others, of the places that `mapa` tells, stand in the trees.
-/

namespace Lachesis.TopK
open Front

/-- The generic address of the word `y` of a table of one's own, by way of the window's, and back. -/
def rA (c y off : Nat) : Nat := AluOp.apply (.div 64 false) [AluOp.apply (.add 64) [(AluOp.sub 64).apply [AluOp.apply (.add 64) [AluOp.apply (.add 64) [c, (AluOp.mulWide 32 false).apply [y, 4]], off], 1099511627776], 0], (AluOp.setp Cmp.lt 64 false).apply [(AluOp.sub 64).apply [AluOp.apply (.add 64) [AluOp.apply (.add 64) [c, (AluOp.mulWide 32 false).apply [y, 4]], off], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]
theorem rA_eq' {z c y u off : Nat} (hc : c = z + 1280 + 1099511627776 + 4 * u) (hz : z ≤ 7 * 2 ^ 24) (hy : u + y < 2048) (ho : off ≤ 148096) : rA c y off = z + (1280 + (off + 4 * (u + y))) := by
  unfold rA
  have e : AluOp.apply (.add 64) [AluOp.apply (.add 64) [c, (AluOp.mulWide 32 false).apply [y, 4]], off] = z + (1280 + (off + 4 * (u + y))) + 1099511627776 := by
    rw [show (AluOp.mulWide 32 false).apply [y, 4] = 4 * y by rw [a_mulWide]; omega, a_add64, a_add64, hc]; omega
  rw [e, a_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel, mul27, a_lt64, a_div_ind (by omega), a_add64]; omega
theorem rA_eq {z c y off : Nat} (hc : c = z + 1280 + 1099511627776) (hz : z ≤ 7 * 2 ^ 24) (hy : y < 2048) (ho : off ≤ 148096) : rA c y off = z + (1280 + (off + 4 * y)) := by
  rw [rA_eq' (u := 0) (by omega) hz (by omega) ho, Nat.zero_add]
/-- The window's generic address. -/
theorem win_gen {z : Nat} (hz : z ≤ 7 * 2 ^ 24) : AluOp.selp.apply [AluOp.apply (.add 64) [(AluOp.sub 64).apply [(AluOp.cvt 64 32 false).apply [z + 1280], z + 0], z + 1099511627776], 18446744073709551615, (AluOp.setp Cmp.lt 64 false).apply [(AluOp.sub 64).apply [(AluOp.cvt 64 32 false).apply [z + 1280], z + 0], 16777216]] = z + 1280 + 1099511627776 := by
  have e3 : (AluOp.sub 64).apply [(AluOp.cvt 64 32 false).apply [z + 1280], z + 0] = 1280 := by
    rw [a_cvt64, Nat.add_zero, Nat.mod_eq_of_lt (by omega), a_sub64 _ _ (by omega) (by omega)]; omega
  rw [e3, a_lt64, a_sel_ind, ite_eq_left (by decide), a_add64]; omega
/-- The words that thread `q` of block `r` adds up. -/
theorem half_ix {r q : Nat} (hr : r < 8) (hq : q < 1024) : AluOp.apply (.or 32) [AluOp.apply (.shl 32) [r, 7], AluOp.apply (.shr 32 false) [q, 3]] = 128 * r + q / 8 ∧ AluOp.apply (.or 32) [AluOp.apply (.shl 32) [r, 8], AluOp.apply (.shr 32 false) [AluOp.apply (.or 32) [q, 1024], 3]] = 256 * r + 128 + q / 8 := by
  have e0 : AluOp.apply (.or 32) [q, 1024] = 1024 + q := by rw [a_or, Nat.or_comm, show 1024 = 1 * 2 ^ 10 from rfl, or_add (by omega)]; omega
  constructor
  · rw [a_or, a_shl, a_shr, show Nat.min (7 % 2 ^ 32) 32 = 7 from rfl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show r * 2 ^ 7 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show q < 2 ^ 32 by omega), or_add (by omega)]; omega
  · rw [e0, a_or, a_shl, a_shr, show Nat.min (8 % 2 ^ 32) 32 = 8 from rfl, show Nat.min (3 % 2 ^ 32) 32 = 3 from rfl, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show r * 2 ^ 8 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 1024 + q < 2 ^ 32 by omega), or_add (by omega)]; omega

/-- The first of them as the compiler has it: half of the block's offset is added before, half after. -/
theorem rA_half {z c r q off : Nat} (hc : c = z + 1280 + 1099511627776) (hz : z ≤ 7 * 2 ^ 24) (hr : r < 8) (hq : q < 1024) (ho : off ≤ 148096) :
    rA (AluOp.apply (.add 64) [c, (AluOp.mulWide 32 false).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [r, 7], AluOp.apply (.shr 32 false) [q, 3]], 4]]) (AluOp.apply (.shl 32) [r, 7]) off = z + (1280 + (off + 4 * (256 * r + q / 8))) := by
  have x0 : AluOp.apply (.shl 32) [r, 7] = 128 * r := by rw [a_shl, show Nat.min (7 % 2 ^ 32) 32 = 7 from rfl]; omega
  have h8 : q / 8 < 128 := by omega
  rw [(half_ix hr hq).1, x0, rA_eq' (z := z) (u := 128 * r + q / 8) (by rw [hc, a_mulWide, a_add64]; omega) hz (by omega) ho]; omega

section
variable {k : KLaunch} {d : KDecoded} (h : Setup k d) (t : Thread k)
include h
theorem win_le : win k t ≤ 7 * 2 ^ 24 := by have := h.rk_lt t; change rk k t.1 * 2 ^ 24 ≤ _; omega
theorem gen_win : v1610 k t = win k t + 1280 + 1099511627776 := win_gen (win_le h t)
omit h in
theorem in_of {x c a : Nat} (hc : c = a + 1099511627776) (ha : a < 2 ^ 27) :
    ((AluOp.div 64 false).unspec [x, AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [c, 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]).isNone = true := by
  rw [hc, a_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel, mul27, a_lt64, show ind (a % 2 ^ 64 < 134217728 % 2 ^ 64) = 1 from ite_eq_left (by omega)]; rfl
/-- The three places that are asked for: a word of a table by the thread's number, the block's offset added before or in halves; and a word of its own. -/
theorem in_a {x off : Nat} (ho : off ≤ 148096) : ((AluOp.div 64 false).unspec [x, AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [v1610 k t,
    (AluOp.mulWide 32 false).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k t, 7], AluOp.apply (.shr 32 false) [v2 k t, 3]], 4]], off], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]).isNone = true := by
  have h1 := win_le h t; have hr : v0 k t < 8 := h.rk_lt t; have hq : v2 k t < 1024 := h.tid t
  exact in_of (a := win k t + (1280 + (off + 4 * (128 * v0 k t + v2 k t / 8)))) (by rw [(half_ix hr hq).1, gen_win h t, a_mulWide, a_add64, a_add64]; omega) (by omega)
theorem in_b {x off : Nat} (ho : off ≤ 148096) : ((AluOp.div 64 false).unspec [x, AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [v1610 k t,
    (AluOp.mulWide 32 false).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k t, 7], AluOp.apply (.shr 32 false) [v2 k t, 3]], 4]], (AluOp.mulWide 32 false).apply [AluOp.apply (.shl 32) [v0 k t, 7], 4]], off], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]).isNone = true := by
  have h1 := win_le h t; have hr : v0 k t < 8 := h.rk_lt t; have hq : v2 k t < 1024 := h.tid t
  have x0 : AluOp.apply (.shl 32) [v0 k t, 7] = 128 * v0 k t := by rw [a_shl, show Nat.min (7 % 2 ^ 32) 32 = 7 from rfl]; omega
  exact in_of (a := win k t + (1280 + (off + 4 * (256 * v0 k t + v2 k t / 8)))) (by rw [(half_ix hr hq).1, x0, gen_win h t, a_mulWide, a_mulWide, a_add64, a_add64, a_add64]; omega) (by omega)
theorem in_c {x off : Nat} (ho : off ≤ 148096) : ((AluOp.div 64 false).unspec [x, AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [v1610 k t,
    (AluOp.mulWide 32 false).apply [AluOp.apply (.or 32) [AluOp.apply (.shl 32) [v0 k t, 8], AluOp.apply (.shr 32 false) [AluOp.apply (.or 32) [v2 k t, 1024], 3]], 4]], off], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]).isNone = true := by
  have h1 := win_le h t; have hr : v0 k t < 8 := h.rk_lt t; have hq : v2 k t < 1024 := h.tid t
  exact in_of (a := win k t + (1280 + (off + 4 * (256 * v0 k t + 128 + v2 k t / 8)))) (by rw [(half_ix hr hq).2, gen_win h t, a_mulWide, a_add64, a_add64]; omega) (by omega)
theorem in_o {x off : Nat} (ho : off ≤ 148384) : ((AluOp.div 64 false).unspec [x, AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [AluOp.apply (.add 64) [v1610 k t, off], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]]).isNone = true := by
  have h1 := win_le h t
  exact in_of (a := win k t + (1280 + off)) (by rw [gen_win h t, a_add64]; omega) (by omega)

/-- The two words that SINGLE1 stores to in every block. -/
theorem s10165 : v10165 k t = win k t + (1280 + 148352) ∧ v10186 k t = win k t + (1280 + 148384) := by
  have h1 := win_le h t
  have one (off : Nat) (ho : off < 150000) : AluOp.apply (.div 64 false) [AluOp.apply (.add 64) [AluOp.apply (.sub 64) [AluOp.apply (.add 64) [v1610 k t, off], 1099511627776], 0], AluOp.apply (.setp .lt 64 false) [AluOp.apply (.sub 64) [AluOp.apply (.add 64) [v1610 k t, off], 1099511627776], AluOp.apply (.mulLo 64) [8, 16777216]]] = win k t + (1280 + off) := by
    have e : AluOp.apply (.add 64) [v1610 k t, off] = win k t + (1280 + off) + 1099511627776 := by rw [gen_win h t, a_add64]; omega
    rw [e, a_sub64 _ _ (by omega) (by omega), Nat.add_sub_cancel, mul27, a_lt64, a_div_ind (by omega), a_add64]; omega
  exact ⟨one 148352 (by omega), one 148384 (by omega)⟩

theorem in1615 : ((AluOp.div 64 false).unspec [v1620 k t, v1619 k t]).isNone = true := in_a h t (off := 528) (by decide)
theorem in3453 : ((AluOp.div 64 false).unspec [v3458 k t, v3457 k t]).isNone = true := in_b h t (off := 82560) (by decide)
theorem in3486 : ((AluOp.div 64 false).unspec [v3491 k t, v3490 k t]).isNone = true := in_c h t (off := 82560) (by decide)
theorem in4153 : ((AluOp.div 64 false).unspec [v4158 k t, v4157 k t]).isNone = true := in_o h t (off := 82816) (by decide)
theorem in4174 : ((AluOp.div 64 false).unspec [v4179 k t, v4178 k t]).isNone = true := in_o h t (off := 82848) (by decide)
theorem in4783 : ((AluOp.div 64 false).unspec [v4788 k t, v4787 k t]).isNone = true := in_b h t (off := 528) (by decide)
theorem in4806 : ((AluOp.div 64 false).unspec [v4811 k t, v4810 k t]).isNone = true := in_c h t (off := 528) (by decide)
theorem in9458 : ((AluOp.div 64 false).unspec [v9463 k t, v9462 k t]).isNone = true := in_b h t (off := 148096) (by decide)
theorem in9491 : ((AluOp.div 64 false).unspec [v9496 k t, v9495 k t]).isNone = true := in_c h t (off := 148096) (by decide)
theorem in10165 : ((AluOp.div 64 false).unspec [v10170 k t, v10169 k t]).isNone = true := in_o h t (off := 148352) (by decide)
theorem in10186 : ((AluOp.div 64 false).unspec [v10191 k t, v10190 k t]).isNone = true := in_o h t (off := 148384) (by decide)
end
end Lachesis.TopK
