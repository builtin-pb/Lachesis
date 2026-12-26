import Kernels.MegaMoe.NumB0

/-! # The bytes that a lane makes of its numbers, and the scales that it stores -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u u' : Thread k} {i i' j : Nat} {c w l T : Nat}

/-! ## What is stored of them -/

/-- The `m`th byte of a transposed store's register. -/
theorem stm_word {g : Piece} (hg : g ∈ pieces) (hi : i < (W.runs t).length) (hpc : W.pc t i = g.stm) {ys : List Nat} (h : (putOf (line g.stm).2).mapM ((W.st t i).val (env k d t)) = some ys) {m : Nat} (hm : m < 4) :
    putWord (line g.stm).2 ys m = bits (W.ρ t i (ans (g.cvt (m / 2)) 0)) (8 * (m % 2)) 8 := by
  have h0 := List.all_eq_true.1 lasts_ok g hg
  unfold Piece.ok at h0
  rw [Bool.and_eq_true, Bool.and_eq_true] at h0
  have h1 := h0.1.2
  split at h1
  · rename_i a x hl
    split at h1
    · rename_i ta hta
      rw [hl] at h ⊢
      have N0 := W.nx (List.getElem?_eq_getElem hi)
      have r0 := rd_ok N0.win N0.lt32 N0.on.2 (a := x) (by rw [show (W.st t i).pc = g.stm from hpc]; exact hta)
      rw [← strip_eval, sameT_eq h1] at r0
      simp only [putOf, List.mapM_cons, List.mapM_nil, r0, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      have e1 : (Flow.Term.binary (.pack 16) (a0 g.cvt0) (a0 g.cvt1)).eval (W.ρ t i) = W.ρ t i (ans g.cvt0 0) % 2 ^ 16 + 2 ^ 16 * (W.ρ t i (ans g.cvt1 0) % 2 ^ 16) := rfl
      simp only [putWord]
      rw [show m / (4 / 1) = 0 by omega, show m % (4 / 1) = m by omega, List.getD_cons_zero, e1]
      unfold Piece.cvt bits
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> norm_num <;> omega
    · cases h1
  · cases h1
/-- A scale's store. -/
theorem sca_word {g : Piece} (hg : g ∈ pieces) {e p : Nat} (he : e < 2) (hpe : p = if e = 0 then g.s0 else g.s1) (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (hle : W.ρ t i (ans (g.top e) 0) ≤ top) {ys : List Nat} (h : (putOf (line p).2).mapM ((W.st t i).val (env k d t)) = some ys) :
    putWord (line p).2 ys 0 = scaleOf (W.ρ t i (ans (g.top e) 0)) := by
  have h0 := List.all_eq_true.1 lasts_ok g hg
  unfold Piece.ok at h0
  rw [Bool.and_eq_true] at h0
  have hm : (p, g.top e) ∈ [(g.s0, g.p0), (g.s1, g.p1)] := by
    subst hpe
    unfold Piece.top
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp
  have h1 := List.all_eq_true.1 h0.2 _ hm
  dsimp only at h1
  split at h1
  · rename_i a x hl
    split at h1
    · rename_i ta hta
      rw [hl] at h ⊢
      have N0 := W.nx (List.getElem?_eq_getElem hi)
      have r0 := rd_ok N0.win N0.lt32 N0.on.2 (a := x) (by rw [show (W.st t i).pc = p from hpc]; exact hta)
      rw [← strip_eval, sameT_eq h1, scalT_eval] at r0
      simp only [putOf, List.mapM_cons, List.mapM_nil, r0, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨g1, g2⟩ := scal_is hle
      simp only [putWord, List.getD_cons_zero]
      rw [show (a0 (g.top e)).eval (W.ρ t i) = W.ρ t i (ans (g.top e) 0) from rfl, g1]
      exact Nat.mod_eq_of_lt (by norm_num; omega)
    · cases h1
  · cases h1
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.stm_word
#print axioms Lachesis.MegaMoe.Num.sca_word
