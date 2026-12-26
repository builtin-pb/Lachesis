import Kernels.MegaMoe.Late
import Kernels.MegaMoe.Out

/-! # Every copied row lies in the buffer -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def lateT (a b : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.add 64) (.binary (.mulWide 32 false) (.var a) (.lit 70778880)) (.binary (.mulWide 32 false) (.var b) (.lit 4096)))) (.lit 300532992)) 64 0
theorem line5507 : (match line 5507 with | (_, .cpBulk .cluster _ _ src (.bytes n) _ _ _) => (rd (bankAt 5507) src).any (fun t => sameT t (lateT 161184 160416)) && (rd (bankAt 5507) n).any fun t => sameT t (.lit 4096) | _ => false) = true := by decide +kernel


namespace World
/-- **Every copied row lies in the buffer.** -/
theorem rows_ok (GO : ∀ (u : Thread k) (j : Nat), j ≤ (W.runs u).length → W.Past u j → Owed W u j) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Rows W t i := by
  intro dw sw dst src n mb cm gg hl
  have T := W.way t
  have hc := List.all_eq_true.1 copies_ok _ (List.mem_range.2 (T.pc_lt hi))
  rw [show (line (W.st t i).pc).2 = _ from hl] at hc
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hB1, hB2, hB3⟩ := buf_room W
  have h16 : bufA k % 16 = 0 := Nat.mod_eq_zero_of_dvd hB3
  by_cases h : ∃ s q X, (W.pc t i, s, q, X) ∈ rowL
  · obtain ⟨s, q, X, hx⟩ := h
    obtain ⟨y, y1, y2, y3, y4⟩ := row_addr GO hx hi hp rfl
    have h := List.all_eq_true.1 rowL_ok _ hx
    simp only [rowOk, Bool.and_eq_true] at h
    have h := h.1.2
    obtain ⟨g, hg⟩ : ∃ g, line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) mb cm gg) := ⟨(line (W.pc t i)).1, by rw [← hl]⟩
    unfold copyLine at h
    rw [hg] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h.1
    obtain ⟨tn, g3, g4⟩ := (Option.any_eq_true _ _).1 h.2
    obtain rfl := sameT_eq g2
    obtain rfl := sameT_eq g4
    refine ⟨_, _, rd_ok N.win N.lt32 N.on.2 g1, rd_ok N.win N.lt32 N.on.2 g3, ?_⟩
    have e : (Term.disp (.binary (.pack 32) (.var (ans s 0)) (.var (ans (s + 1) 0))) 64 0).eval (W.ρ t i) = bufA k + y := by
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_pack, y1, y2]
      rw [halves _ (by omega), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    rw [e]
    refine ⟨by omega, ?_, ?_⟩
    · change bufA k + y + 2048 ≤ _; omega
    · rw [Nat.add_mod, h16, Nat.mod_eq_zero_of_dvd y4]
  · simp only [copies, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at hc
    have hc : W.pc t i = 5507 ∨ W.pc t i = 5613 := by
      by_contra h1
      apply h
      simp only [rowL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rcases hc with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
      · exact ⟨_, _, _, .inl ⟨h2, rfl, rfl, rfl⟩⟩
      · exact ⟨_, _, _, .inr (.inl ⟨h2, rfl, rfl, rfl⟩)⟩
      · exact ⟨_, _, _, .inr (.inr (.inl ⟨h2, rfl, rfl, rfl⟩))⟩
      · exact ⟨_, _, _, .inr (.inr (.inr (.inl ⟨h2, rfl, rfl, rfl⟩)))⟩
      · exact ⟨_, _, _, .inr (.inr (.inr (.inr (.inl ⟨h2, rfl, rfl, rfl⟩))))⟩
      · exact ⟨_, _, _, .inr (.inr (.inr (.inr (.inr ⟨h2, rfl, rfl, rfl⟩))))⟩
      · exact absurd (.inl h2) h1
      · exact absurd (.inr h2) h1
    rcases hc with hc | hc
    · have h := line5507
      rw [← hc] at h
      obtain ⟨g, hg⟩ : ∃ g, line (W.pc t i) = (g, .cpBulk dw sw dst src (.bytes n) mb cm gg) := ⟨(line (W.pc t i)).1, by rw [← hl]⟩
      rw [hg] at h
      split at h
      swap
      · cases h
      rename_i heq
      cases heq
      simp only [Bool.and_eq_true] at h
      obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h.1
      obtain ⟨tn, g3, g4⟩ := (Option.any_eq_true _ _).1 h.2
      obtain rfl := sameT_eq g2
      obtain rfl := sameT_eq g4
      refine ⟨_, _, rd_ok N.win N.lt32 N.on.2 g1, rd_ok N.win N.lt32 N.on.2 g3, ?_⟩
      have hr := row_out hi.le hp (by rw [hc]; decide)
      have hr' := (out_room W).2.2.2
      have h0 := late_place i hi.le hp
      have hb := buf hi.le hp (by rw [hc]; decide) (by rw [hc]; decide)
      have e : (lateT 161184 160416).eval (W.ρ t i) = bufA k + 4096 * W.ρ t i 160416 + 300532992 := by
        rw [lateT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
        simp only [Term.eval, op_add, op_wide32, h0, hb]
        generalize W.ρ t i 160416 = r at *
        generalize bufA k = B at *
        omega
      rw [e]
      change _ ∧ _ + 4096 ≤ _ ∧ _
      refine ⟨by omega, by omega, by omega⟩
    · exact ((late_done i hi.le hp).2.2 (by rw [hc]; decide)).elim
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.rows_ok
