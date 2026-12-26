import Kernels.MegaMoe.Reach

/-! # Where the epilogue frees a tile's cells -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem op_and8 (x : Nat) : AluOp.apply (.and 32) [x, 8] = 8 * (x / 8 % 2) := by
  rw [op_and, show x &&& 8 = x &&& 2 ^ 3 by rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ 3) with h | h <;> rw [h] <;> simp <;> omega

/-- The word that is free again: of the two, by the parity of the tiles so far. -/
def freeT : Term := .binary (.add 32) (.binary (.add 32) (.unary .mov (.disp (.var 4) 64 1024)) (.binary (.and 32) (.binary (.shl 32) (.unary .mov (.var 140449)) (.lit 3)) (.lit 8))) (.lit 205760)

def freeL : List (Nat × Nat × Nat × Nat) := [(2983, 2331, 2338, 2339), (4623, 2331, 4149, 4150), (4950, 4438, 4443, 4444), (5340, 4438, 4863, 4864)]
theorem free_lines : (freeL.all fun (p, a, b, x) => decide (line (p - 1) = (none, .mapa x (.reg a) (.reg b))) && decide ((rd (bankAt (p - 1)) (.reg a)) = some freeT) && decide (rd (bankAt (p - 1)) (.reg b) = some (.lit 0)) &&
    decide (rd (bankAt p) (.disp x 32 0) = some (.disp (.var (ans (p - 1) 0)) 32 0)) && Nat.ble (headOf p) (p - 1) && Nat.ble 24 p && Nat.blt p len && freeT.avoids (ans (p - 1) 0) (ans p 8)) = true := by decide +kernel

namespace World
theorem free_at {t : Thread k} {i p a b x : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hL : (p, a, b, x) ∈ freeL) : (W.st t i).val (env k d t) (.disp x 32 0) = some (1024 + 205760 + 8 * (W.ρ t i 140449 % 2)) := by
  have h := List.all_eq_true.1 free_lines _ hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, ble_dec, blt_dec] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hb : W.ρ t i 4 = rk t * 2 ^ 24 := (fit hi.le hp (by omega)).1.base 4 rfl
  have hr := rk_lt t
  have ev : freeT.eval (W.ρ t i) = rk t * 2 ^ 24 + 1024 + 8 * (W.ρ t i 140449 % 2) + 205760 := by
    unfold freeT
    rw [show (1024 : Int) = ((1024 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, op_mov, op_and8, op_shl _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), hb]
    omega
  have hg := T.gave_mapa (W.set.hmap t) hi.le hpc h7 h5 (by omega) h1 h2 h3 h8 rfl (by rw [ev]; omega) (by simp only [Term.eval]; decide)
  rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = p from hpc]; exact h4), show (0 : Int) = ((0 : Nat) : Int) from rfl]
  simp only [Term.eval, ofInt_add]
  have e0 : ∀ ρ : Valuation, Term.eval ρ (.lit 0) = 0 := fun _ => rfl
  rw [hg, ev, e0]
  refine congrArg some ?_
  omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.free_at
