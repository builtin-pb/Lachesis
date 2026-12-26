import Kernels.MegaMoe.Loops

/-! # The second layer's results in the device's memory -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

def low7 : Nat × Iv := (23532, ⟨0, 0, 7, 1, 0⟩)
def gOk7 (p : Nat) : Bool := (gtaps (line p).2).all fun x => (rd (bankAt p) x.1).any fun t => (rngAt (low7 :: allAt facts (ranges ++ owed) p) p [] t).any (·.le ⟨1, 0, 371311872 - x.2, x.2, 0⟩)
theorem g7_ok : (second.all fun p => Nat.ble 118 p && gOk7 p) = true := by decide +kernel

theorem num335 {B e n j o : Nat} (h64 : B + 371311872 ≤ 2 ^ 64) (he : e ≤ 15) (hn : n % 2 ^ 32 ≤ 17279) (hj : j < 4)
    (h : (((B + (((0 + e) % 2 ^ 32 * 17280 + n) % 2 ^ 32 % 2 ^ 32) * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64 + j = B + o) : 21140224 ≤ o ∧ o < 22246144 := by
  have h1 : ((0 + e) % 2 ^ 32 * 17280 + n) % 2 ^ 32 % 2 ^ 32 = e * 17280 + n % 2 ^ 32 := by omega
  rw [h1, show 4 % 2 ^ 32 = 4 by rfl] at h
  generalize n % 2 ^ 32 = m at *
  have h2 : (e * 17280 + m) * 4 ≤ 1105916 := by omega
  generalize (e * 17280 + m) * 4 = z at *
  omega
theorem num335' {k : KLaunch} {e n : Nat} (h64 : bufA k + 371311872 ≤ 2 ^ 64) (h16 : 16 ∣ bufA k) (he : e ≤ 15) (hn : n % 2 ^ 32 ≤ 17279) :
    InBuf k ((((bufA k + (((0 + e) % 2 ^ 32 * 17280 + n) % 2 ^ 32 % 2 ^ 32) * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64) 4 := by
  have h1 : ((0 + e) % 2 ^ 32 * 17280 + n) % 2 ^ 32 % 2 ^ 32 = e * 17280 + n % 2 ^ 32 := by omega
  unfold InBuf
  rw [h1, show 4 % 2 ^ 32 = 4 by rfl]
  generalize n % 2 ^ 32 = m at *
  have h2 : (e * 17280 + m) * 4 ≤ 1105916 := by omega
  have h3 : (e * 17280 + m) * 4 % 4 = 0 := Nat.mul_mod_left _ _
  generalize (e * 17280 + m) * 4 = z at *
  generalize bufA k = B at *
  refine ⟨?_, ?_, ?_, by decide⟩ <;> omega
theorem line335 : gtaps (line 335).2 = [(.disp 240 64 0, 4)] ∧ rd (bankAt 335) (.disp 240 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 2596) (.var 2660)) (.lit 17280) (.var 2708)) (.lit 4))) (.lit 21140224)) 64 0) ∧
    line 322 = (some (230, true), .bra 336) ∧ look (bankAt 322) 230 = some (.binary (.setp .gt 32 false) (.var 2660) (.lit 15)) ∧ line 328 = (some (235, true), .bra 336) ∧ look (bankAt 328) 235 = some (.binary (.setp .gt 32 false) (.var 2708) (.lit 17279)) ∧ headOf 335 ≤ 322 := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- **The second layer's results lie in the buffer**, if the slice is below 8. -/
theorem gaddr7 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (hb : W.pc t i ∈ second) (h7 : W.ρ t i 23532 ≤ 7) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h := List.all_eq_true.1 g7_ok _ hb
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h
  obtain ⟨h118, h⟩ := h
  have hs := starts_ok W t
  obtain ⟨h1, h2⟩ := wide facts_ok ranges_ok owed_ok hi.le hp hg
  have hK : Known (starts k t) (low7 :: allAt facts (ranges ++ owed) (W.pc t i)) (W.pc t i) (W.ρ t i) :=
    known hi hp h118 (fun _ _ => rfl) (fit hi.le hp (le_trans (by decide) h118)).1.small fun x hx => (List.mem_cons.1 hx).elim (fun h => by rw [h]; exact upto_ok hs h7) fun hx => (List.mem_append.1 hx).elim (h2 N.lt x) (h1 x)
  have h3 := List.all_eq_true.1 h x hx
  obtain ⟨tm, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
  obtain ⟨r, h6, h7⟩ := (Option.any_eq_true _ _).1 h5
  obtain ⟨y, e1, e2, e3, e4⟩ := le_ok (hK.at_ hs (by simp) h6) h7
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 h4, ?_⟩
  have h8 := List.all_eq_true.1 g_forms _ (List.mem_range.2 N.lt)
  rw [Bool.or_eq_true, Bool.and_eq_true] at h8
  have h9 := List.all_eq_true.1 (h8.resolve_left (by intro h; rw [List.isEmpty_iff] at h; change gtaps (line (W.pc t i)).2 = [] at h; rw [h] at hx; cases hx)).2 x hx
  have h10 : x.2 ∣ 16 ∧ 0 < x.2 ∧ x.2 ≤ 16 := by
    simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at h9
    rcases h9 with h | h | h | h | h <;> rw [h] <;> decide
  have h11 := h10.1.trans (buf_room W).2.2
  rw [starts_one] at e1
  have e3 : y ≤ 371311872 - x.2 := e3
  have e4 : y % x.2 = 0 := by have : y % x.2 = 0 % x.2 := e4; rw [this, Nat.zero_mod]
  rw [e1]
  refine ⟨Nat.le_add_right .., by omega, ?_, h10.2.1⟩
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h11, e4, Nat.zero_mod]

/-- **The table of rows' word that a lane fills lies in the table.** -/
theorem gaddr335 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hg : Owed W t i) (hc : W.pc t i = 335) {x : Src Nat × Nat} (hx : x ∈ gtaps (line (W.pc t i)).2) : ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2 := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have T := W.way t
  obtain ⟨-, h64, h16⟩ := buf_room W
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := line335
  rw [hc, a1, List.mem_singleton] at hx; subst hx
  have c1 := T.passed1 (i := i) (p := 335) (q := 322) (r := 230) (u := 336) hi.le hc (by decide) a7 (by decide) a3 a4 (by decide)
  have c2 := T.passed1 (i := i) (p := 335) (q := 328) (r := 235) (u := 336) hi.le hc (by decide) (a7.trans (by decide)) (by decide) a5 a6 (by decide)
  simp only [Term.eval, op_gt] at c1 c2
  have hW := wide facts_ok ranges_ok owed_ok hi.le hp hg
  have h0 : W.ρ t i 2596 = 0 := by
    obtain ⟨z, e, -, g, -⟩ := hW.1 (2596, ⟨0, 0, 0, 4294967296, 0⟩) (List.mem_append_right _ (by simp [owed]))
    have e : W.ρ t i 2596 = 0 + z := e
    have g : z ≤ 0 := g
    omega
  have h32 : W.ρ t i 2660 ≤ 4294967295 := by
    obtain ⟨z, e, -, g, -⟩ := hW.1 (2660, ⟨0, 0, 4294967295, 1, 0⟩) (List.mem_append_right _ (by simp [owed]))
    have e : W.ρ t i 2660 = 0 + z := e
    have g : z ≤ 4294967295 := g
    omega
  refine ⟨_, rd_ok N.win N.lt32 N.on.2 (a := .disp 240 64 0) (by rw [show (W.st t i).pc = 335 from hc]; exact a2), ?_⟩
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_mad, op_wide32, buf hi.le hp (by rw [hc]; decide) N.lt, h0]
  exact num335' h64 h16 (by by_contra hx; rw [ite_eq_left (by omega)] at c1; cases c1) (by by_contra hx; rw [ite_eq_left (by omega)] at c2; cases c2)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.gaddr335
