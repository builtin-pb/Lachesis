import Kernels.MegaMoe.NumQ

/-! # The bytes that a lane makes of its numbers, and the scales that it stores -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u u' : Thread k} {i i' j : Nat} {c w l T : Nat}

theorem scalT_eval (x : Flow.Term) (ρ : Valuation) : (scalT x).eval ρ = scal (x.eval ρ) := by
  unfold scalT scal
  simp only [Flow.Term.eval, op_sel, op_lt, op_add, op_shr 32 _ 23 (by decide) (by decide)]
  generalize x.eval ρ = m
  rw [Nat.mod_mod, show 947912704 % 2 ^ 32 = 947912704 from rfl]
  generalize (m + 2097151) % 2 ^ 32 = q
  by_cases h : q < 947912704
  · rw [ite_eq_left h, ite_eq_left h, ite_eq_right Nat.one_ne_zero]
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]
theorem fact_num {s : Nat} (h2 : s ≤ 254) : AluOp.apply (.sub 32) [2130706432, s * 2 ^ 23 % 2 ^ 32] = 2 ^ 23 * (254 - s) := by
  rw [op_sub _ _ _ (by omega)]; omega
theorem factT_eval {x : Flow.Term} {ρ : Valuation} (h : x.eval ρ ≤ top) : (factT x).eval ρ = fact (scaleOf (x.eval ρ)) := by
  obtain ⟨h1, h2⟩ := scal_is h
  unfold factT fact
  rw [show ∀ a b : Flow.Term, (Flow.Term.binary (.sub 32) a b).eval ρ = AluOp.apply (.sub 32) [a.eval ρ, b.eval ρ] from fun _ _ => rfl, show ∀ a b : Flow.Term, (Flow.Term.binary (.shl 32) a b).eval ρ = AluOp.apply (.shl 32) [a.eval ρ, b.eval ρ] from fun _ _ => rfl, scalT_eval, h1]
  simp only [Flow.Term.eval, op_shl 32 _ 23 (by decide) (by decide)]
  exact fact_num h2

theorem sel_zero (a b : Nat) : sel 0 a b = a := rfl
theorem sel_one (a b : Nat) : sel 1 a b = b := rfl
/-- The conversion of a piece's half. -/
def Piece.cvt (g : Piece) (z : Nat) : Nat := if z = 0 then g.cvt0 else g.cvt1

/-- **What a lane has made of its numbers when it stores them**: each times the factor of its row's scale, in FP8. -/
theorem made_bytes (TN : Totals W N) (late : OldFirst W) {g : Piece} {x : Nat} (hgx : (g, x) ∈ pieces.zipIdx) {b v : Nat} (hw : w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14) (hb : b < 2) (H : Here W c (w + b) l T t i) (hv : l % 4 = v) (hpc : g.stm ≤ W.pc t i) (h2 : W.pc t i < g.hi) :
    ∀ e < 2, ∃ M, Tops (num W g c w v T e) (· < 32) M ∧ M = W.ρ t i (ans (g.top e) 0) ∧ ∀ z < 2, ∃ q, Times (num W g c w v T e (16 * b + 8 * z + l / 4)) (fact (scaleOf M)) q ∧ ToFp8 q (bits (W.ρ t i (ans (g.cvt z) 0)) (8 * e) 8) := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  have L := last_at hg
  have hp0 := (L.alu _ (.head _)).2.2
  have hp1 := (L.alu _ (.tail _ (.head _))).2.2
  have m0 := biggest TN late hgx (e := 0) hw hb (by decide) H hv (show g.p0 < _ from Nat.lt_of_lt_of_le hp0 hpc) h2
  have m1 := biggest TN late hgx (e := 1) hw hb (by decide) H hv (show g.p1 < _ from Nat.lt_of_lt_of_le hp1 hpc) h2
  have hst : g.st < g.stm := L.ord.1.trans (L.ord.2.1.trans hp0)
  have hh0 : g.h0.byWeight < W.pc t i := (L.ord.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hst).trans_le hpc
  have hh1 : g.h1.byWeight < W.pc t i := (L.ord.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hst).trans_le hpc
  have a2 := L.alu _ (.tail _ (.tail _ (.head _)))
  have a3 := L.alu _ (.tail _ (.tail _ (.tail _ (.head _))))
  have a4 := L.alu _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have a5 := L.alu _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have b2 := said_at hg ⟨a2.1, a2.2.1⟩ H (Nat.lt_of_lt_of_le a2.2.2 hpc) h2
  have b3 := said_at hg ⟨a3.1, a3.2.1⟩ H (Nat.lt_of_lt_of_le a3.2.2 hpc) h2
  have b4 := said_at hg ⟨a4.1, a4.2.1⟩ H (Nat.lt_of_lt_of_le a4.2.2 hpc) h2
  have b5 := said_at hg ⟨a5.1, a5.2.1⟩ H (Nat.lt_of_lt_of_le a5.2.2 hpc) h2
  have f0 : (factT (a0 g.p0)).eval (W.ρ t i) = fact (scaleOf (W.ρ t i (ans g.p0 0))) := factT_eval m0.le
  have f1 : (factT (a0 g.p1)).eval (W.ρ t i) = fact (scaleOf (W.ρ t i (ans g.p1 0))) := factT_eval m1.le
  simp only [List.map_cons, List.map_nil, pack_eval, f0, f1, Flow.Term.eval] at b2 b3 b4 b5
  have fin : ∀ e < 2, ∀ z < 2, ∃ q, Times (num W g c w v T e (16 * b + 8 * z + l / 4)) (sel e (fact (scaleOf (W.ρ t i (ans g.p0 0)))) (fact (scaleOf (W.ρ t i (ans g.p1 0))))) q ∧ ToFp8 q (bits (W.ρ t i (ans (g.cvt z) 0)) (8 * e) 8) := fun e he z hz => by
    have hhz : (g.half z).byWeight < W.pc t i := by unfold Piece.half; split <;> assumption
    rw [num_own (W := W) hg (z := z) (e := e) H hb hv hz hhz h2 rfl]
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · exact bytes_two (T := W.ρ t i (ans g.h0.byWeight 0)) (fact_lt _) (fact_lt _) b2 b4 he
    · exact bytes_two (T := W.ρ t i (ans g.h1.byWeight 0)) (fact_lt _) (fact_lt _) b3 b5 he
  intro e he
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨_, m0, rfl, fun z hz => ?_⟩
    have := fin 0 (by decide) z hz
    rw [sel_zero] at this; exact this
  · refine ⟨_, m1, rfl, fun z hz => ?_⟩
    have := fin 1 (by decide) z hz
    rw [sel_one] at this; exact this

end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.made_bytes
