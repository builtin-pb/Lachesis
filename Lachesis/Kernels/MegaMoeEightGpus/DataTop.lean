import Kernels.MegaMoeEightGpus.DataPeak

/-! # The largest of 32 numbers, then the scale and the bytes

A warp's lanes have found the largest magnitude of their sixteen numbers of a row (`peak_warp`); the neighbour warp's comes through shared memory (`Told`, shown in `DataAmp`), so each lane has the largest of the row's 32, and makes the scale and its bytes with it. -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u u' : Thread k} {i i' j : Nat} {c w l T : Nat}

/-- **A lane gets the largest numbers of its neighbour warp**, as that warp's lane of its row has stored them in this task. -/
def Tells (W : World k C) : Prop := ∀ ⦃g : Piece⦄ ⦃t : Thread k⦄ ⦃j c w l T e : Nat⦄, g ∈ pieces → Here W c w l T t j → W.Past t (j + 1) → W.pc t j = g.ld → e < 2 →
  ∃ u i', Here W c (8 + ((w - 8) ^^^ 1)) (l % 4) T u i' ∧ W.pc u i' = g.st ∧ W.ρ t (j + 1) (ans g.ld e) = W.ρ u i' (ans (g.peak e).top16 0) % 2 ^ 32

/-- Back to an earlier line of the piece's stretch. -/
theorem Here.back {g : Piece} (hg : g ∈ pieces) (H : Here W c w l T u i) {p : Nat} (hp : inside g p = true) (h1 : p < W.pc u i) (h2 : W.pc u i < g.hi) : ∃ j, j < i ∧ Here W c w l T u j ∧ W.pc u j = p ∧ ∀ n < 8, W.ρ u i (ans p n) = W.ρ u (j + 1) (ans p n) := by
  obtain ⟨a, b, c'⟩ := inside_iff hp
  obtain ⟨j, g1, g2, g3⟩ := climb (ramps g hg) a c' H.lt.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hgh : g.hi ≤ 5124 := (by decide : ∀ g ∈ pieces, g.hi ≤ 5124) g hg
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := (region hj g2 g3 (by omega) m m1 m2).2
    have := (by decide : ∀ q ∈ barLs 2, 5124 < q) _ m3; change 5124 < W.pc u m at this; omega
  exact ⟨j, hj, ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩, g2, fun n hn => (W.way u).hold_ans hn (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ p; omega⟩

/-- The lines of a piece's second half. -/
def Piece.top (g : Piece) (e : Nat) : Nat := if e = 0 then g.p0 else g.p1
structure LastAt (g : Piece) : Prop where
  alu : ∀ x ∈ g.last, inside g x.1 = true ∧ isAlu g.hi x.1 x.2.1 x.2.2 = true ∧ x.1 < g.stm
  ld : inside g g.ld = true ∧ inside g g.stm = true
  ord : g.st < g.ld ∧ g.ld < g.p0 ∧ g.p0 < g.mul0 ∧ g.p1 < g.mul0 ∧ g.p0 < g.mul1 ∧ g.p1 < g.mul1 ∧ g.ld < g.p1 ∧ g.mul0 < g.cvt0 ∧ g.mul1 < g.cvt1 ∧ g.stm < g.s0 ∧ g.s0 < g.s1 ∧ g.s1 < g.hi ∧ g.m0.top16 < g.st ∧ g.m1.top16 < g.st ∧ g.h0.byWeight < g.st ∧ g.h1.byWeight < g.st
theorem last_at {g : Piece} (hg : g ∈ pieces) : LastAt g := by
  have h := List.all_eq_true.1 lasts_ok g hg
  have h2 : (pieces.all fun g => inside g g.ld && inside g g.stm && decide (g.st < g.ld ∧ g.ld < g.p0 ∧ g.p0 < g.mul0 ∧ g.p1 < g.mul0 ∧ g.p0 < g.mul1 ∧ g.p1 < g.mul1 ∧ g.ld < g.p1 ∧ g.mul0 < g.cvt0 ∧ g.mul1 < g.cvt1 ∧ g.stm < g.s0 ∧ g.s0 < g.s1 ∧ g.s1 < g.hi ∧ g.m0.top16 < g.st ∧ g.m1.top16 < g.st ∧ g.h0.byWeight < g.st ∧ g.h1.byWeight < g.st)) = true := by decide +kernel
  have h2 := List.all_eq_true.1 h2 g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  refine ⟨fun x hx => ?_, h2.1, h2.2⟩
  unfold Piece.ok at h
  simp only [Bool.and_eq_true] at h
  have := List.all_eq_true.1 h.1.1.1.1.1.1.1 x hx
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

/-- **The largest of the 32 numbers**, the same for every lane of the two warps and of the row. -/
theorem biggest (Q : Tells W) {g : Piece} (hg : g ∈ pieces) {b v e : Nat} (hw : w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14) (hb : b < 2) (he : e < 2) (H : Here W c (w + b) l T t i) (hv : l % 4 = v) (h1 : g.top e < W.pc t i) (h2 : W.pc t i < g.hi) :
    Tops (num W g c w v T e) (· < 32) (W.ρ t i (ans (g.top e) 0)) := by
  have L := last_at hg
  obtain ⟨o1, o2, -, -, -, -, o3, -, -, -, -, -, o4, o5, -⟩ := L.ord
  have hpk : (g.peak e).top16 < g.st := by unfold Piece.peak; split <;> assumption
  have htop : g.ld < g.top e := by unfold Piece.top; split <;> assumption
  have G : Larger (W.ρ t i (ans (g.peak e).top16 0)) (W.ρ t i (ans g.ld e)) (W.ρ t i (ans (g.top e) 0)) := by
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · have := L.alu _ (.head _)
      exact said_at hg ⟨this.1, this.2.1⟩ H h1 h2
    · have := L.alu _ (.tail _ (.head _))
      exact said_at hg ⟨this.1, this.2.1⟩ H h1 h2
  have mine := peak_warp (W := W) hg hb he H hv (by omega) h2
  obtain ⟨j, j1, Hj, j2, j3⟩ := H.back hg L.ld.1 (by omega) h2
  obtain ⟨u, i', Hu, u1, u2⟩ := Q hg Hj (H.past.mono j1) j2 he
  have hxor : 8 + ((w + b - 8) ^^^ 1) = w + (1 - b) := by
    rcases hw with rfl | rfl | rfl | rfl <;> rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> decide
  rw [hxor] at Hu
  have his := peak_warp (W := W) (e := e) hg (by omega : 1 - b < 2) he Hu (by rw [Nat.mod_mod, hv]) (by omega) (by omega)
  rw [j3 e (by omega), u2, Nat.mod_eq_of_lt (his.le.trans_lt (by decide))] at G
  exact (mine.both his G).same fun x => by omega
/-! ## The scale -/

def scal (m : Nat) : Nat := AluOp.selp.apply [105, (AluOp.add 32).apply [(AluOp.shr 32 false).apply [(AluOp.add 32).apply [m, 2097151], 23], 4294967288], (AluOp.setp .lt 32 false).apply [(AluOp.add 32).apply [m, 2097151], 947912704]]
theorem scal_is {m : Nat} (h : m ≤ top) : scal m = scaleOf m ∧ (AluOp.sub 32).apply [2130706432, (AluOp.shl 32).apply [scal m, 23]] = 2 ^ 23 * (254 - scaleOf m) ∧ scaleOf m < 256 := by
  have g2 : (AluOp.setp .lt 32 false).gives [(AluOp.add 32).apply [m, 2097151], 947912704] ((AluOp.setp .lt 32 false).apply [(AluOp.add 32).apply [m, 2097151], 947912704]) = true := gives_it _
  have g3 : (AluOp.shr 32 false).gives [(AluOp.add 32).apply [m, 2097151], 23] ((AluOp.shr 32 false).apply [(AluOp.add 32).apply [m, 2097151], 23]) = true := gives_it _
  have g4 : (AluOp.add 32).gives [(AluOp.shr 32 false).apply [(AluOp.add 32).apply [m, 2097151], 23], 4294967288] ((AluOp.add 32).apply [(AluOp.shr 32 false).apply [(AluOp.add 32).apply [m, 2097151], 23], 4294967288]) = true := gives_it _
  have g5 : AluOp.selp.gives [105, (AluOp.add 32).apply [(AluOp.shr 32 false).apply [(AluOp.add 32).apply [m, 2097151], 23], 4294967288], (AluOp.setp .lt 32 false).apply [(AluOp.add 32).apply [m, 2097151], 947912704]] (scal m) = true := gives_it _
  have g6 : (AluOp.shl 32).gives [scal m, 23] ((AluOp.shl 32).apply [scal m, 23]) = true := gives_it _
  have g7 : (AluOp.sub 32).gives [2130706432, (AluOp.shl 32).apply [scal m, 23]] ((AluOp.sub 32).apply [2130706432, (AluOp.shl 32).apply [scal m, 23]]) = true := gives_it _
  exact scale_is h (gives_it _) g2 g3 g4 g5 g6 g7
theorem scal_eval {x : Flow.Term} {ρ : Valuation} (h : x.eval ρ ≤ top) : (scalT x).eval ρ = scaleOf (x.eval ρ) ∧ (factT x).eval ρ = 2 ^ 23 * (254 - scaleOf (x.eval ρ)) ∧ scaleOf (x.eval ρ) < 256 := scal_is h
theorem fact_lt (s : Nat) : 2 ^ 23 * (254 - s) < 2 ^ 32 := by generalize e : 254 - s = r; omega
theorem sel_zero (a b : Nat) : sel 0 a b = a := rfl
theorem sel_one (a b : Nat) : sel 1 a b = b := rfl
/-- The conversion of a piece's half. -/
def Piece.cvt (g : Piece) (z : Nat) : Nat := if z = 0 then g.cvt0 else g.cvt1

/-- **What a lane has made of its numbers when it stores them**: each times the factor of its row's scale, in FP8. -/
theorem made_bytes (Q : Tells W) {g : Piece} (hg : g ∈ pieces) {b v : Nat} (hw : w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14) (hb : b < 2) (H : Here W c (w + b) l T t i) (hv : l % 4 = v) (hpc : g.stm ≤ W.pc t i) (h2 : W.pc t i < g.hi) :
    ∀ e < 2, ∃ M, Tops (num W g c w v T e) (· < 32) M ∧ M = W.ρ t i (ans (g.top e) 0) ∧ ∀ z < 2, ∃ q, Times (num W g c w v T e (16 * b + 8 * z + l / 4)) (2 ^ 23 * (254 - scaleOf M)) q ∧ ToFp8 q (bits (W.ρ t i (ans (g.cvt z) 0)) (8 * e) 8) := by
  have L := last_at hg
  have hp0 := (L.alu _ (.head _)).2.2
  have hp1 := (L.alu _ (.tail _ (.head _))).2.2
  have m0 := biggest Q hg (e := 0) hw hb (by decide) H hv (show g.p0 < _ from Nat.lt_of_lt_of_le hp0 hpc) h2
  have m1 := biggest Q hg (e := 1) hw hb (by decide) H hv (show g.p1 < _ from Nat.lt_of_lt_of_le hp1 hpc) h2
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
  have f0 : (factT (a0 g.p0)).eval (W.ρ t i) = 2 ^ 23 * (254 - scaleOf (W.ρ t i (ans g.p0 0))) := (scal_eval (x := a0 g.p0) m0.le).2.1
  have f1 : (factT (a0 g.p1)).eval (W.ρ t i) = 2 ^ 23 * (254 - scaleOf (W.ρ t i (ans g.p1 0))) := (scal_eval (x := a0 g.p1) m1.le).2.1
  obtain ⟨F, hF⟩ : ∃ F, F = (packT (factT (a0 g.p0)) (factT (a0 g.p1))).eval (W.ρ t i) := ⟨_, rfl⟩
  have hP : (AluOp.pack 32).gives [2 ^ 23 * (254 - scaleOf (W.ρ t i (ans g.p0 0))), 2 ^ 23 * (254 - scaleOf (W.ρ t i (ans g.p1 0)))] F = true := by rw [hF, ← f0, ← f1]; exact gives_it _
  have b2 : (fl .mul 2).gives [W.ρ t i (ans g.h0.byWeight 0), F] (W.ρ t i (ans g.mul0 0)) = true := by rw [hF]; exact b2
  have b3 : (fl .mul 2).gives [W.ρ t i (ans g.h1.byWeight 0), F] (W.ρ t i (ans g.mul1 0)) = true := by rw [hF]; exact b3
  have b4 : toFp8.gives [bits (W.ρ t i (ans g.mul0 0)) 32 32, bits (W.ρ t i (ans g.mul0 0)) 0 32] (W.ρ t i (ans g.cvt0 0)) = true := b4
  have b5 : toFp8.gives [bits (W.ρ t i (ans g.mul1 0)) 32 32, bits (W.ρ t i (ans g.mul1 0)) 0 32] (W.ρ t i (ans g.cvt1 0)) = true := b5
  have fin : ∀ e < 2, ∀ z < 2, ∃ q, Times (num W g c w v T e (16 * b + 8 * z + l / 4)) (sel e (2 ^ 23 * (254 - scaleOf (W.ρ t i (ans g.p0 0)))) (2 ^ 23 * (254 - scaleOf (W.ρ t i (ans g.p1 0))))) q ∧ ToFp8 q (bits (W.ρ t i (ans (g.cvt z) 0)) (8 * e) 8) := fun e he z hz => by
    have hhz : (g.half z).byWeight < W.pc t i := by unfold Piece.half; split <;> assumption
    rw [num_own (W := W) hg (z := z) (e := e) H hb hv hz hhz h2 rfl]
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · exact bytes_two (T := W.ρ t i (ans g.h0.byWeight 0)) (fact_lt _) (fact_lt _) hP b2 b4 he
    · exact bytes_two (T := W.ρ t i (ans g.h1.byWeight 0)) (fact_lt _) (fact_lt _) hP b3 b5 he
  intro e he
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨_, m0, rfl, fun z hz => ?_⟩
    have := fin 0 (by decide) z hz
    rw [sel_zero] at this; exact this
  · refine ⟨_, m1, rfl, fun z hz => ?_⟩
    have := fin 1 (by decide) z hz
    rw [sel_one] at this; exact this

end Lachesis.MegaMoeEightGpus.Num
