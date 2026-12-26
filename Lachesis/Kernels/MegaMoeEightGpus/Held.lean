import Kernels.MegaMoeEightGpus.Site
import Kernels.MegaMoeEightGpus.Loop

/-! # What a line computed from a thread's place stays until it is there again -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A term of one number alone. -/
def only (v : Nat) : Term → Bool
  | .lit _ => true
  | .var u => Nat.beq u v
  | .unary _ x | .part x _ _ | .disp x _ _ => only v x
  | .binary _ x y => only v x && only v y
  | .ternary _ x y z => only v x && only v y && only v z
theorem only_eval {v : Nat} {ρ : Valuation} : ∀ {t : Term}, only v t = true → t.eval ρ = t.eval fun _ => ρ v
  | .lit _, _ => rfl
  | .var u, h => by obtain rfl := Nat.beq_eq.symm ▸ h; rfl
  | .unary _ x, h | .part x _ _, h | .disp x _ _, h => by simp only [Term.eval]; rw [only_eval (t := x) h]
  | .binary _ x y, h => by
    simp only [only, Bool.and_eq_true] at h
    simp only [Term.eval]; rw [only_eval h.1, only_eval h.2]
  | .ternary _ x y z, h => by
    simp only [only, Bool.and_eq_true] at h
    simp only [Term.eval]; rw [only_eval h.1.1, only_eval h.1.2, only_eval h.2]

/-- Line `K`, not the last before a head, computes `f` of a thread's warp, rank and lane, and the lines `D` come after it. -/
def heldOk (K : Nat) (D : List (Nat × Nat)) (f : Nat → Nat → Nat → Nat) : Bool := domOk K D && Nat.ble 24 K && Nat.ble (headOf (K + 1)) K && Nat.blt (K + 1) tlen && match raw K with
  | some t => t.avoids (ans K 0) (ans (K + 1) 8) && tryAt K t fun w r l _ v => Nat.beq v (f w r l)
  | none => false

namespace World
theorem held {K : Nat} {D : List (Nat × Nat)} {f : Nat → Nat → Nat → Nat} (ok : heldOk K D f = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hd : within D (W.pc t i) = true) (hl : W.pc t i < 6503 := by omega) : W.ρ t i (ans K 0) = f (wp t) (rk t) (ln t) := by
  unfold heldOk at ok
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := ok
  have h4s : K + 1 < 6503 := h4
  have h4 : K + 1 < len := by unfold len; omega
  have T := W.way t
  have h6 := T.dom h1 hi.le hd hl
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h6.ne'
  obtain ⟨j, hj, hK, -, hs⟩ := T.last_visit hn
  rw [T.hold_ans (by decide) (by omega) (i := j + 1) (by omega) hi.le (fun m h7 h8 => hs m (by omega) h8)]
  split at h5
  · rename_i tm hraw
    rw [Bool.and_eq_true] at h5
    have hK' : W.pc t j = K := hK
    obtain ⟨σ, h7, -⟩ := tried (hj.trans hi) (hp.mono hj.le) (by omega) (hK'.symm ▸ h5.2)
    rw [Nat.beq_eq] at h7
    have hpc : (W.st t (j + 1)).pc = K + 1 := by
      have h8 := T.pc_in (i := j + 1) (by omega)
      rcases T.goes (i := j) (by omega) with h9 | ⟨h9, -⟩
      · omega
      · rw [hK] at h9
        unfold raw at hraw
        split at hraw
        · rename_i o x xs hq; rw [hq] at h9; simpa [Warp.succs] using h9
        · cases hraw
    rw [T.gave_raw (i := j + 1) (by omega) hpc h4 h3 (Nat.lt_succ_self K) hraw h5.1, ← h7]
    exact T.still' (i := j + 1) (by omega) hpc h4 h3 (Nat.le_succ K) h5.1 |>.trans (by rw [show j + 1 - (K + 1 - K) = j by omega])
  · cases h5
end World
end Lachesis.MegaMoeEightGpus
