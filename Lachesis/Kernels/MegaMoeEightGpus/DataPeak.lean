import Kernels.MegaMoeEightGpus.DataLane

/-! # The largest magnitude of a warp's sixteen numbers, by three shuffles -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Lachesis.Float
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' : Nat} {c w l T : Nat}

/-- The two halves of a piece, and its two rows' searches. -/
def Piece.half (g : Piece) (z : Nat) : Half := if z = 0 then g.h0 else g.h1
def Piece.peak (g : Piece) (e : Nat) : Peak := if e = 0 then g.m0 else g.m1
/-- **The `j`th of 32 numbers** that share a scale: those of row `e` of the two that lanes `v`, `v + 4`, … of the warps `w` and `w + 1` have between them. -/
noncomputable def num (W : World k C) (g : Piece) (c w v T e j : Nat) : Nat := bits (word W c (w + j / 16) (4 * (j % 8) + v) T (g.half (j / 8 % 2)).byWeight 0) (32 * e) 32
theorem num_lt (g : Piece) (v e j : Nat) : num W g c w v T e j < 2 ^ 32 := Nat.mod_lt _ (by decide)

/-- Of the 32 numbers those that a lane has met after `s` shuffles: `q` says the lane, `b` its warp. -/
def Met (b q s : Nat) (x : Nat) : Prop := x < 32 ∧ x / 16 = b ∧ x % 8 / 2 ^ s = q / 2 ^ s

theorem half_in {g : Piece} (hg : g ∈ pieces) (z : Nat) : inside g (g.half z).byWeight = true := by
  have h : ∀ g ∈ pieces, inside g g.h0.byWeight = true ∧ inside g g.h1.byWeight = true := by decide +kernel
  unfold Piece.half; split <;> [exact (h g hg).1; exact (h g hg).2]

/-- A lane's own number among the 32. -/
theorem num_own {g : Piece} (hg : g ∈ pieces) {b v z e j : Nat} (H : Here W c (w + b) l T u i) (hb : b < 2) (hv : l % 4 = v) (hz : z < 2) (h1 : (g.half z).byWeight < W.pc u i) (h2 : W.pc u i < g.hi) (hj : j = 16 * b + 8 * z + l / 4) :
    num W g c w v T e j = bits (W.ρ u i (ans (g.half z).byWeight 0)) (32 * e) 32 := by
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt u
  have e1 : j / 16 = b := by omega
  have e2 : j / 8 % 2 = z := by omega
  have e3 : 4 * (j % 8) + v = l := by omega
  unfold num
  rw [e1, e2, e3, word_of hg (half_in hg z) (H.got hg (half_in hg z) h1 h2 0 (by decide))]

structure PeakAt (g : Piece) (m : Peak) (o : Nat) : Prop where
  alu : ∀ x ∈ m.alus g o, inside g x.1 = true ∧ isAlu g.hi x.1 x.2.1 x.2.2 = true
  fly : ∀ x ∈ [(m.sh4, 4, m.top1), (m.sh8, 8, m.top4), (m.sh16, 16, m.top8)], inside g x.1 = true ∧ flyOk x.1 x.2.1 x.2.2 = true ∧ x.2.2 < x.1 ∧ together x.1 = true
  ord : g.h0.byWeight < m.top1 ∧ g.h1.byWeight < m.top1 ∧ m.top1 < m.sh4 ∧ m.sh4 < m.top4 ∧ m.top4 < m.sh8 ∧ m.sh8 < m.top8 ∧ m.top8 < m.sh16 ∧ m.sh16 < m.top16 ∧ m.top16 < g.st ∧ m.abs0 < m.top1 ∧ m.top0 < m.top1 ∧ m.abs1 < m.top1
theorem peak_at {g : Piece} (hg : g ∈ pieces) {e : Nat} (he : e < 2) : PeakAt g (g.peak e) (32 * e) := by
  have h := List.all_eq_true.1 peaks_ok g hg
  rw [Bool.and_eq_true] at h
  have ord : (pieces.all fun g => [g.m0, g.m1].all fun m => decide (g.h0.byWeight < m.top1 ∧ g.h1.byWeight < m.top1 ∧ m.top1 < m.sh4 ∧ m.sh4 < m.top4 ∧ m.top4 < m.sh8 ∧ m.sh8 < m.top8 ∧ m.top8 < m.sh16 ∧ m.sh16 < m.top16 ∧ m.top16 < g.st ∧ m.abs0 < m.top1 ∧ m.top0 < m.top1 ∧ m.abs1 < m.top1)) = true := by decide +kernel
  have ord := List.all_eq_true.1 ord g hg
  obtain ⟨h1, h2⟩ : (g.peak e).ok g (32 * e) = true ∧ (g.peak e) ∈ [g.m0, g.m1] := by
    unfold Piece.peak
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · exact ⟨h.1, .head _⟩
    · exact ⟨h.2, .tail _ (.head _)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, of_decide_eq_true (List.all_eq_true.1 ord _ h2)⟩
  all_goals
    unfold Peak.ok at h1
    simp only [Bool.and_eq_true] at h1
  · have := List.all_eq_true.1 h1.1.1.1.1.1.1.1.1.1.1.1 x hx
    simp only [Bool.and_eq_true] at this; exact this.1
  · have := List.all_eq_true.1 h1.1.1.1.1.1.1.1.1.1.1.2 x hx
    simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at this; exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

theorem met_step : ∀ q < 8, ∀ s < 3, ∀ y < 8, (y / 2 ^ s = q / 2 ^ s ∨ y / 2 ^ s = (q ^^^ 2 ^ s) / 2 ^ s) ↔ y / 2 ^ (s + 1) = q / 2 ^ (s + 1) := by decide
theorem lane_step : ∀ l < 32, ∀ s < 3, (l ^^^ 4 * 2 ^ s) % 4 = l % 4 ∧ (l ^^^ 4 * 2 ^ s) / 4 = l / 4 ^^^ 2 ^ s ∧ l ^^^ 4 * 2 ^ s < 32 := by decide

theorem said_at {g : Piece} (hg : g ∈ pieces) {p : Nat} {o : AluOp} {ts : List Flow.Term} (h : inside g p = true ∧ isAlu g.hi p o ts = true) (H : Here W c w l T u i) (h1 : p < W.pc u i) (h2 : W.pc u i < g.hi) : o.gives (ts.map (Flow.Term.eval (W.ρ u i))) (W.ρ u i (ans p 0)) = true := by
  obtain ⟨a, -, b⟩ := inside_iff h.1
  exact said (ramps g hg) h.2 a b H.lt H.past h1 h2

/-- One more shuffle. -/
theorem stage_up {g : Piece} (hg : g ∈ pieces) {b v e s pv sh tp : Nat} (hs : s < 3) (hal : inside g tp = true ∧ isAlu g.hi tp (fl (.pick true false 2) 1) [a0 pv, a0 sh] = true) (hfl : inside g sh = true ∧ flyOk sh (4 * 2 ^ s) pv = true ∧ pv < sh ∧ together sh = true) (hlt : sh < tp)
    (IH : ∀ {u i l}, Here W c (w + b) l T u i → l % 4 = v → pv < W.pc u i → W.pc u i < g.hi → Tops (num W g c w v T e) (Met b (l / 4) s) (W.ρ u i (ans pv 0)))
    (H : Here W c (w + b) l T u i) (hv : l % 4 = v) (h1 : tp < W.pc u i) (h2 : W.pc u i < g.hi) : Tops (num W g c w v T e) (Met b (l / 4) (s + 1)) (W.ρ u i (ans tp 0)) := by
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt u
  obtain ⟨f1, f2, f3, f4⟩ := hfl
  obtain ⟨l1, l2, l3⟩ := lane_step l hl s hs
  have G := said_at hg hal H h1 h2
  have mine := IH H hv (by omega) h2
  -- the shuffle's record
  obtain ⟨a, b', c'⟩ := inside_iff f1
  obtain ⟨j, g1, g2, g3⟩ := climb (ramps g hg) a c' H.lt.le (by omega) h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hhi : g.hi ≤ 5124 := (by decide : ∀ g ∈ pieces, g.hi ≤ 5124) g hg
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := (region hj g2 g3 (by omega) m m1 m2).2
    have := (by decide : ∀ q ∈ barLs 2, 5124 < q) _ m3; change 5124 < W.pc u m at this; omega
  have Hj : Here W c (w + b) l T u j := ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩
  have hd4 : 4 * 2 ^ s ∈ [4, 8, 16] := by rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl <;> decide
  obtain ⟨u', i', H', p1, p2⟩ := flown f2 hd4 f4 Hj g2 (H.past j hj)
  have his := IH H' (l1.trans hv) (by omega) (by omega)
  have e1 : W.ρ u i (ans sh 0) = W.ρ u (j + 1) (ans sh 0) := (W.way u).hold_ans (by decide) (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ sh; omega
  rw [p2, Nat.mod_eq_of_lt (his.le.trans_lt (by decide))] at e1
  simp only [List.map_cons, List.map_nil, Flow.Term.eval] at G
  rw [e1] at G
  refine (mine.both his G).same fun x => ?_
  unfold Met
  rw [l2]
  by_cases hx : x < 32
  · have := met_step (l / 4) (by omega) s hs (x % 8) (by omega)
    constructor
    · rintro (⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩)
      · exact ⟨a1, a2, this.1 (.inl a3)⟩
      · exact ⟨a1, a2, this.1 (.inr a3)⟩
    · rintro ⟨a1, a2, a3⟩
      exact (this.2 a3).imp (fun h => ⟨a1, a2, h⟩) fun h => ⟨a1, a2, h⟩
  · constructor
    · rintro (⟨a1, -⟩ | ⟨a1, -⟩) <;> exact absurd a1 hx
    · rintro ⟨a1, -⟩; exact absurd a1 hx

/-- **After its last shuffle a lane has the largest of its warp's sixteen.** -/
theorem peak_warp {g : Piece} (hg : g ∈ pieces) {b v e : Nat} (hb : b < 2) (he : e < 2) (H : Here W c (w + b) l T u i) (hv : l % 4 = v) (h1 : (g.peak e).top16 < W.pc u i) (h2 : W.pc u i < g.hi) :
    Tops (num W g c w v T e) (fun x => x < 32 ∧ x / 16 = b) (W.ρ u i (ans (g.peak e).top16 0)) := by
  have P := peak_at hg he
  have s0 : ∀ {u i l}, Here W c (w + b) l T u i → l % 4 = v → (g.peak e).top1 < W.pc u i → W.pc u i < g.hi → Tops (num W g c w v T e) (Met b (l / 4) 0) (W.ρ u i (ans (g.peak e).top1 0)) := fun {u i l} H hv h1 h2 => by
    have hl : l < 32 := by rw [← H.lane]; exact ln_lt u
    obtain ⟨o1, o2, -, -, -, -, -, -, -, o3, o4, o5⟩ := P.ord
    have a1 := said_at hg (P.alu _ (.head _)) H (by omega) h2
    have a2 := said_at hg (P.alu _ (.tail _ (.head _))) H (by omega) h2
    have a3 := said_at hg (P.alu _ (.tail _ (.tail _ (.head _)))) H (by omega) h2
    have a4 := said_at hg (P.alu _ (.tail _ (.tail _ (.tail _ (.head _))))) H (by omega) h2
    simp only [List.map_cons, List.map_nil, Flow.Term.eval] at a1 a2 a3 a4
    have n0 := num_own (W := W) (w := w) hg (z := 0) (e := e) H hb hv (by decide) (by show g.h0.byWeight < _; omega) h2 rfl
    have n1 := num_own (W := W) (w := w) hg (z := 1) (e := e) H hb hv (by decide) (by show g.h1.byWeight < _; omega) h2 rfl
    have a1 : Magnitude f32 (num W g c w v T e (16 * b + 8 * 0 + l / 4)) (W.ρ u i (ans (g.peak e).abs0 0)) := by rw [n0]; exact a1
    have a3 : Magnitude f32 (num W g c w v T e (16 * b + 8 * 1 + l / 4)) (W.ρ u i (ans (g.peak e).abs1 0)) := by rw [n1]; exact a3
    refine (Tops.start (num_lt ..) (num_lt ..) a1 a2 a3 a4).same fun x => ?_
    unfold Met
    simp only [pow_zero, Nat.div_one]
    omega
  obtain ⟨-, -, o1, o2, o3, o4, o5, o6, -⟩ := P.ord
  have s1 := fun {u i l} => stage_up (W := W) (c := c) (w := w) (T := T) (b := b) (v := v) (e := e) (u := u) (i := i) (l := l) hg (by decide : 0 < 3) (P.alu _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))) (P.fly _ (.head _)) o2 s0
  have s2 := fun {u i l} => stage_up (W := W) (c := c) (w := w) (T := T) (b := b) (v := v) (e := e) (u := u) (i := i) (l := l) hg (by decide : 1 < 3) (P.alu _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) (P.fly _ (.tail _ (.head _))) o4 s1
  have s3 := stage_up (W := W) (c := c) (w := w) (T := T) (b := b) (v := v) (e := e) hg (by decide : 2 < 3) (P.alu _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))) (P.fly _ (.tail _ (.tail _ (.head _)))) o6 s2 H hv h1 h2
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt u
  refine s3.same fun x => ?_
  unfold Met
  constructor
  · rintro ⟨a, b, -⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨a, b, by omega⟩
end Lachesis.MegaMoeEightGpus.Num
