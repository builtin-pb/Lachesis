import Kernels.MegaMoeEightGpus.Put

/-! # Where the scales between a tile's two products are stored

At 4055, 4589 and 5141: behind the experts' numbers, or the shared expert's, by the slice and the tile. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The tile's place in its scales: its number in the ring, or among the shared expert's. -/
def tileM : Term := .ternary .selp (.binary (.sub 32) (.var 27612) (.binary (.mulLo 32) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 27612) (.lit 3435973837)) (.lit 9)) (.lit 640))) (.var 27612) (.binary (.setp .lt 32 false) (.var 27604) (.lit 3))
def rankM : Term := .ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.unary .mov (.var 0)) (.lit 0))
/-- The address, where line `u` has reckoned the word in the column. -/
def adrM (u : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.unary .mov (.var 1036)) (.var 144800)) (.binary (.or 64) (.binary (.shl 64) (.binary (.add 64) (.binary (.mulLo 64) (.var 144801) (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.binary (.or 32) (.binary (.shl 32) (.var 27676) (.lit 1)) rankM) (.lit 1)))) (.unary (.cvt 64 32 false) (.var (ans u 0)))) (.lit 2)) (.binary (.shl 64) rankM (.lit 1)))) 64 0
def midL : List (Nat × Nat) := [(4055, 4047), (4589, 4581), (5141, 5133)]
def midOk (x : Nat × Nat) : Bool := (gtaps (line x.1).2).all (fun y => Nat.beq y.2 2 && (rd (bankAt x.1) y.1).any (sameT · (adrM x.2))) && !(gtaps (line x.1).2).isEmpty &&
  (match raw x.2 with | some (.binary (.add 32) (.binary (.shl 32) t (.lit 8)) lo) => sameT t tileM && (rngAt [] x.1 [] lo).any (·.le ⟨0, 0, 1023, 1, 0⟩) && lo.avoids (ans x.2 0) (ans x.1 8) | _ => false) && Nat.ble (headOf x.1) x.2 && Nat.blt x.2 x.1 && Nat.ble 3489 x.1 && Nat.blt x.1 5189
theorem scalesM_ok : (midL.all midOk) = true := by decide +kernel
/-- Which tensors the first product and its scales go to: the shared expert's, or the experts'. -/
theorem base_at {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 3489 ≤ W.pc t i ∧ W.pc t i < 5189) : (W.ρ t i 144800 = 378477312 ∨ W.ρ t i 144800 = 1870732032) ∧ W.ρ t i 144801 ≤ 983040 ∧ (W.ρ t i 144802 = 4718592 ∨ W.ρ t i 144802 = 2359296) := by
  have := tile_base hi hp h
  rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3]
  · exact ⟨.inl rfl, by decide, .inl rfl⟩
  · exact ⟨.inr rfl, by decide, .inr rfl⟩

theorem op_sub_mod (x y : Nat) (h : y ≤ x % 2 ^ 32) : AluOp.apply (.sub 32) [x, y] = x % 2 ^ 32 - y := by
  change ofInt 32 ((x : Int) - y) = _
  simp only [ofInt]
  omega
theorem tileM_low {ρ : Valuation} (h : 3 ≤ ρ 27604 → ρ 27612 ≤ 10) : tileM.eval ρ ≤ 639 := by
  simp only [tileM, Term.eval, op_sel, op_lt]
  by_cases hk : ρ 27604 % 2 ^ 32 < 3 % 2 ^ 32
  · rw [ite_eq_left hk, ite_eq_right (by decide)]
    simp only [op_hi, op_shr _ _ _ (show 9 ≤ 32 by decide) (show 9 < 2 ^ 32 by decide), op_mul]
    have h2 : ρ 27612 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h1 : ρ 27612 % 2 ^ 32 * (3435973837 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 9 = ρ 27612 % 2 ^ 32 / 640 := by
      generalize ρ 27612 % 2 ^ 32 = x at *
      rw [show (3435973837 : Nat) % 2 ^ 32 = 3435973837 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1]
    generalize ρ 27612 = x at *
    have h3 := Nat.div_mul_le_self (x % 2 ^ 32) 640
    rw [Nat.mod_eq_of_lt (show x % 2 ^ 32 / 640 * 640 < 2 ^ 32 by omega), op_sub_mod _ _ h3]
    have h4 := Nat.div_add_mod (x % 2 ^ 32) 640
    have h5 := Nat.mod_lt (x % 2 ^ 32) (show 640 > 0 by decide)
    omega
  · rw [ite_eq_right hk, ite_eq_left rfl]
    exact (h (by omega)).trans (by decide)
theorem rankM_le (ρ : Valuation) : rankM.eval ρ ≤ 1 := by simp only [rankM, Term.eval, op_sel, op_ne]; split <;> decide
theorem half_slice : ∀ s ≤ 27, ∀ r ≤ 1, AluOp.apply (.shr 32 false) [(AluOp.apply (.shl 32) [s, 1] ||| r) % 2 ^ 32, 1] = s := by decide +kernel
/-- The address in numbers. -/
theorem adrM_num {ρ : Valuation} {B c z : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hB : ρ 1036 = B) (hz : ρ 144800 = z) (hz' : z = 378477312 ∨ z = 1870732032) (hc : ρ 144801 ≤ 983040) (hs : ρ 27676 ≤ 27) (hu : ρ (ans c 0) ≤ 164607) :
    ∃ y, (adrM c).eval ρ = B + y ∧ 378477312 ≤ y ∧ y + 2 ≤ 1977560000 := by
  have hr := rankM_le ρ
  have h1 := half_slice _ hs _ hr
  rw [adrM, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_mov, op_add, op_or, h1, op_cvt, op_shl _ _ _ (show 2 ≤ 64 by decide) (show 2 < 2 ^ 32 by decide), op_shl _ _ _ (show 1 ≤ 64 by decide) (show 1 < 2 ^ 32 by decide), op_mul, hB, hz]
  generalize rankM.eval ρ = r at *
  generalize ρ (ans c 0) = u' at *
  have h2 : ρ 144801 * ρ 27676 ≤ 983040 * 27 := Nat.mul_le_mul hc hs
  have h3 : ρ 27676 % 2 ^ 32 % 2 ^ 64 = ρ 27676 := by omega
  rw [h3]
  generalize ρ 144801 * ρ 27676 = m at *
  have h4 : ((m % 2 ^ 64 + u' % 2 ^ 32 % 2 ^ 64) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 = 4 * (m + u') := by omega
  have h5 : r * 2 ^ 1 % 2 ^ 64 = 2 * r := by omega
  rw [h4, h5]
  have h6 : 4 * (m + u') ||| 2 * r ≤ 4 * (m + u') + 2 * r := Nat.or_le_add
  generalize 4 * (m + u') ||| 2 * r = o at *
  refine ⟨z + o, by omega, by omega, by omega⟩

theorem site_mid {t : Thread k} {i u : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hm : (W.pc t i, u) ∈ midL) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) {v : Nat} (hv : (W.st t i).val (env k t) y.1 = some v) : Site_ k C 1 378477312 1977560000 v y.2 := by
  have ok := List.all_eq_true.1 scalesM_ok _ hm
  unfold midOk at ok
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a1, -⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩ := ok
  obtain ⟨a7, a8⟩ := a1 y hy
  obtain ⟨tm, b1, b2⟩ := (Option.any_eq_true _ _).1 a8
  obtain rfl := sameT_eq b2
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv' := rd_ok N.win N.lt32 N.on.2 b1
  rw [hv] at hv'
  split at a2
  swap
  · cases a2
  rename_i tl lo htm
  simp only [Bool.and_eq_true] at a2
  obtain ⟨⟨c1, c2⟩, c3⟩ := a2
  obtain rfl := sameT_eq c1
  obtain ⟨g1, g2⟩ := last_unit i hi.le hp
  have hu := (W.way t).gave_raw (q := u) hi.le rfl (by change W.pc t i < len; unfold len; omega) a3 a4 htm (by
    simp only [Term.avoids, c3, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, tileM]
    unfold ans
    simp only [midL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    omega)
  obtain ⟨r, d1, d2⟩ := (Option.any_eq_true _ _).1 c2
  have hlo := (inIv_zero (starts_ok W t) (le_ok ((known (T := []) hi hp (by omega) (fun _ _ => rfl) (fit hi.le hp (by omega)).1.small (by simp)).at_ (starts_ok W t) (by simp) d1) d2) rfl).2.1
  have ht := tileM_low (ρ := W.ρ t i) (g2 (by omega))
  simp only [Term.eval, op_add, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)] at hu
  change lo.eval (W.ρ t i) ≤ 1023 at hlo
  obtain ⟨hz, hc, -⟩ := base_at hi.le hp ⟨a5, a6⟩
  have hb : (W.ρ t i 1036) = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  obtain ⟨-, h64, -⟩ := buf_room W W.set.gpu
  obtain ⟨o, e1, e2, e3⟩ := adrM_num (c := u) (ρ := W.ρ t i) h64 hb rfl hz hc g1 (by
    change W.ρ t i (ans u 0) ≤ _
    rw [show W.ρ t i (ans u 0) = _ from hu]; omega)
  exact ⟨k.r, W.set.gpu, fun _ => rfl, o, by rw [Option.some.inj hv', e1], e2, by rw [a7]; exact e3⟩
end Lachesis.MegaMoeEightGpus
