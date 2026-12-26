import Kernels.MegaMoeEightGpus.OutTok

/-! # The last loop's copies: which results they bring -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The copy that is asked for when `v` is left of the ballot. -/
def selT (v : Nat) : Term := .ternary .selp (.unary (.bfind 32 false true) (.unary (.brev 32) (.var v))) (.lit 6) (.binary (.setp .lt 32 false) (.var v) (.lit 64))
/-- Where a half row of a copy stands: the lane's half row, of copy `T`. -/
def halfAt (T : Term) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.add 64) (.binary (.add 64) (.binary (.mulWide 32 false) (.binary (.shr 32 false) (.var 164000) (.lit 1)) (.lit 14336)) (.binary (.mulWide 32 false) (.binary (.and 32) (.var 3) (.lit 1)) (.lit 7168)))
  (.binary (.mulWide 32 false) T (.lit 247726080)))) (.lit 1965103872)) 64 0
/-- The lines that bring a copy, and the number of the ballot that they choose by. -/
def tailCp : List (Nat × Nat) := [(5892, 46868), (6047, 165394)]
theorem tail_lines : (tailCp.all fun (p, v) => match line p with
  | (none, .cpBulk .cluster (.sp .global) _ src (.bytes n) (some _) none false) => ((rd (bankAt p) src).any fun t => sameT (strip t) (halfAt (selT v))) && (rd (bankAt p) n).any fun t => sameT t (.lit 7168)
  | _ => false) = true := by decide +kernel
theorem half_num {B h c p : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hh : h < 4096) (hc : h % 2 = c % 2) (hp : p ≤ 6) :
    ((((B + (((h % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 * (14336 % 2 ^ 32)) + ((c &&& 1) % 2 ^ 32 % 2 ^ 32 * (7168 % 2 ^ 32))) % 2 ^ 64 + p % 2 ^ 32 * (247726080 % 2 ^ 32)) % 2 ^ 64) % 2 ^ 64 + 1965103872) % 2 ^ 64) + 0) % 2 ^ 64 = B + resultAt p (h / 2) (7168 * (h % 2)) := by
  rw [Nat.and_one_is_mod, ← hc]
  rw [show h % 2 ^ 32 / 2 ^ 1 % 2 ^ 32 = h / 2 by omega, show h % 2 % 2 ^ 32 % 2 ^ 32 = h % 2 by omega, show p % 2 ^ 32 = p by omega, show 14336 % 2 ^ 32 = 14336 by decide, show 7168 % 2 ^ 32 = 7168 by decide, show 247726080 % 2 ^ 32 = 247726080 by decide]
  unfold resultAt
  have : h % 2 < 2 := Nat.mod_lt _ (by decide)
  generalize h % 2 = b at *
  have : h / 2 < 2048 := by omega
  generalize h / 2 = a at *
  omega
theorem halfAt_eval {ρ : Valuation} {T : Term} {B h c p : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hh : h < 4096) (hc : h % 2 = c % 2) (hp : p ≤ 6) (h1 : ρ 1036 = B) (h2 : ρ 164000 = h) (h3 : ρ 3 = c) (h4 : T.eval ρ = p) : (halfAt T).eval ρ = B + resultAt p (h / 2) (7168 * (h % 2)) := by
  rw [halfAt, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_and, op_wide32, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), h1, h2, h3, h4]
  exact half_num h64 hh hc hp

theorem no_num : AluOp.apply (.and 1) [1, 0] = 0 ∧ AluOp.apply (.and 1) [0, 1] = 0 ∧ AluOp.apply (.not 1) [0] ≠ 0 := by decide +kernel
theorem and_none (x : Nat) : AluOp.apply (.and 1) [0, x] = 0 := by rw [op_and, Nat.zero_and]; rfl
namespace World
/-- Which copy of its half row's result a lane brings, at 5892 or 6047. -/
def copyAt (W : World k C) (t : Thread k) (i : Nat) : Nat := sel (W.ρ t i (if W.pc t i < 6016 then 46868 else 165394))
/-- **It is the shared expert's, 6, at 5892; and at 6047 one of those that the ballot has**. -/
theorem copyAt_is {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5892 ∨ W.pc t i = 6047) :
    W.pc t i = 5892 ∧ copyAt W t i = 6 ∨ W.pc t i = 6047 ∧ copyAt W t i < 6 ∧ (W.ρ t i 46868 - 64).testBit (copyAt W t i) = true := by
  have L := late_is hi hp
  rcases hpc with h | h
  · refine .inl ⟨h, ?_⟩
    have v : 64 ≤ W.ρ t i 46868 ∧ W.ρ t i 46868 < 128 := by
      rcases L with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, h2, h3, v⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact v | (exfalso; omega)
    unfold copyAt; rw [h, ite_eq_left (by decide)]
    have := (sel_all (W.ρ t i 46868 - 64) (by omega)).1
    rwa [show 64 + (W.ρ t i 46868 - 64) = W.ρ t i 46868 by omega] at this
  · refine .inr ⟨h, ?_⟩
    unfold copyAt; rw [h, ite_eq_right (by decide)]
    have key : W.ρ t i 165394 ≠ 0 ∧ ∃ b y s f, W.ρ t i 46868 - 64 < 64 ∧ Turn (W.ρ t i 46868 - 64) b y s f (W.ρ t i 165394) := by
      rcases L with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, v, T, h0⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact ⟨h0, _, _, _, _, by omega, T⟩ | (exfalso; omega)
    obtain ⟨h0, b, y, s, f, hm, -, -, h1, h2, h3⟩ := key
    rw [h3] at h0 ⊢
    have h4 := (not_congr (rest_zero hm h2)).1 h0
    exact mem_places.1 (List.mem_of_getElem? (rest_sel hm (by omega)))

/-- **What a copy of the last loop brings**: 7,168 bytes, the lane's half of its row in the results of the copy asked for. -/
theorem tail_from {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hpc : W.pc t i = 5892 ∨ W.pc t i = 6047) (hl : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false)) :
    (∃ n, sz = .bytes n ∧ (W.st t i).val (env k t) n = some 7168) ∧ (W.st t i).val (env k t) src = some (C.buffer k.r k.r + resultAt (copyAt W t i) (W.ρ t i 164000 / 2) (7168 * (W.ρ t i 164000 % 2))) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have h6 : copyAt W t i ≤ 6 := by rcases copyAt_is hi.le hp hpc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  obtain ⟨v, hv, hx⟩ : ∃ v, (W.pc t i, v) ∈ tailCp ∧ (selT v).eval (W.ρ t i) = copyAt W t i := by
    rcases hpc with h | h
    · exact ⟨46868, by rw [h]; decide, by unfold copyAt; rw [h, ite_eq_left (by decide)]; rfl⟩
    · exact ⟨165394, by rw [h]; decide, by unfold copyAt; rw [h, ite_eq_right (by decide)]; rfl⟩
  have h := List.all_eq_true.1 tail_lines _ hv
  dsimp only at h
  rw [hl] at h
  split at h
  swap; · cases h
  rename_i heq
  cases heq
  rw [Bool.and_eq_true] at h
  obtain ⟨t1, h1, h2⟩ := (Option.any_eq_true _ _).1 h.1
  obtain ⟨t2, h3, h4⟩ := (Option.any_eq_true _ _).1 h.2
  have e2 := rd_ok N.win N.lt32 N.on.2 h3
  rw [sameT_eq h4] at e2
  have e1 := rd_ok N.win N.lt32 N.on.2 h1
  rw [← strip_eval, sameT_eq h2] at e1
  obtain ⟨-, -, hh, hc⟩ := half_is hi.le hp (by omega)
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  obtain ⟨h64, -⟩ := W.set.buf_low W.set.gpu
  exact ⟨⟨_, rfl, e2⟩, e1.trans (congrArg some (halfAt_eval h64 (by omega) hc h6 (buf_at hi.le hp (by omega) (by unfold tlen; omega)) rfl (tid_num hi.le).2 hx))⟩

/-- The copies of the last part take a half row of one of the seven copies. -/
theorem tail_src {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {dst src : Src Nat} {sz : Span Nat} {mb : Option (Src Nat)} (hpc : W.pc t i = 5892 ∨ W.pc t i = 6047) (hl : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src sz mb none false)) :
    (∃ n, sz = .bytes n ∧ (W.st t i).val (env k t) n = some 7168) ∧ ∃ p ≤ 6, ∃ h < 2 * k.rows, (W.st t i).val (env k t) src = some (C.buffer k.r k.r + 1965103872 + 247726080 * p + 7168 * h) := by
  obtain ⟨h1, h2⟩ := tail_from hi hp hpc hl
  obtain ⟨-, -, hh, -⟩ := half_is hi.le hp (by omega)
  refine ⟨h1, copyAt W t i, by rcases copyAt_is hi.le hp hpc with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega, _, hh, h2.trans (congrArg some ?_)⟩
  unfold resultAt; omega

/-- A lane of the last part waits for the word of the rank of one of its row's experts. -/
theorem fetch_at (K : Experts W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5857) : ∃ r < 8, (W.st t i).val (env k t) (.disp 5204 64 0) = some (C.buffer k.r k.r + 128 + 8 * r) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := back_line
  have h1 := passed_br hi.le hpc (by decide) (by rw [b3]; decide) (by decide) b6 b7 (by decide) (by decide)
  have h64 := (W.set.buf_low W.set.gpu).1
  have key : W.ρ t i 164256 < 384 ∧ hasT.eval (W.ρ t i) = 1 := by
    have h2 : W.ρ t i 2 = ln t := ln_num hi.le
    by_cases hl : ln t < 6
    · have h3 := held_expert K hi hp (by omega) hl
      obtain ⟨_, hc, -⟩ := W.set.all
      obtain ⟨-, -, hh, -⟩ := half_is hi.le hp (by omega)
      have hx := (hc.experts _ _ W.set.rows _ W.set.gpu (W.ρ t i 164000 / 2) (by omega) (ln t) hl).1
      by_cases h4 : C.expert k.j k.r (W.ρ t i 164000 / 2) (ln t) < 384
      · rw [Nat.mod_eq_of_lt (by omega)] at h3
        exact ⟨by omega, has_eval (by omega) h3 h4⟩
      · exfalso
        have h5 : hasT.eval (W.ρ t i) = 0 := by
          simp only [hasT, saysT, Term.eval, op_mov, op_lt, h2, h3, says_expert hx, ite_eq_right h4]
          rw [ite_eq_left (by omega)]; exact no_num.1
        rw [Term.eval, h5] at h1; exact no_num.2.2 h1
    · exfalso
      have h5 : hasT.eval (W.ρ t i) = 0 := by
        have := ln_lt t
        simp only [hasT, Term.eval, op_mov, op_lt, h2]
        rw [ite_eq_right (by omega)]
        exact and_none _
      rw [Term.eval, h5] at h1; exact no_num.2.2 h1
  have N := W.nx (List.getElem?_eq_getElem hi)
  refine ⟨W.ρ t i 164256 / 48, by omega, ?_⟩
  rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 5857 from hpc]; exact b2), Nat.add_assoc]
  exact congrArg some (backAt_eval h64 key.1 (buf_at hi.le hp (by omega) (by unfold tlen; omega)) rfl key.2)
end World
end Lachesis.MegaMoeEightGpus
