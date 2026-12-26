import Kernels.MegaMoeEightGpus.DataTails
import Kernels.MegaMoeEightGpus.NumQ
import Kernels.MegaMoeEightGpus.NumC
import Kernels.MegaMoeEightGpus.NumE

/-! # What a lane stores among the results is what a lane of its warp's half has rounded -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i i' j : Nat} {c w l T : Nat}

/-- The pieces' lines in shared memory, by kind and number. -/
theorem tail_uses : (tails.all fun g => Epi.useL.any (fun x => decide (x = (g.stm, 6, g.K % 4))) && Epi.useL.any (fun x => decide (x = (g.sld, 4, g.K % 4)))) = true := by decide +kernel
theorem Tail.use {g : Tail} (hg : g ∈ tails) : (g.stm, 6, g.K % 4) ∈ Epi.useL ∧ (g.sld, 4, g.K % 4) ∈ Epi.useL := by
  have := List.all_eq_true.1 tail_uses _ hg
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨_, a, rfl⟩, _, b, rfl⟩ := this
  exact ⟨a, b⟩
/-- **The byte of shared memory that a lane reads of a row** is where the lane that has the row's number puts it. -/
theorem who_result : ((List.range 4).all fun r => (List.range 2).all fun h => (List.range 4).all fun v => (List.range 32).all fun l => (List.range 4).all fun n => (List.range 4).all fun β =>
    let R := 8 * (l % 16) + (2 * n + β / 2); let y := 2 * v + l / 16
    decide (who true (plc 4 r (8 + 4 * h + v) l n + β) = (6, r, 8 + 4 * h + R / 32, 4 * (R % 8) + y / 2, 2 * (R / 8 % 4) + y % 2)) && Nat.beq (plc 6 r (8 + 4 * h + R / 32) (4 * (R % 8) + y / 2) (2 * (R / 8 % 4) + y % 2) + β % 2) (plc 4 r (8 + 4 * h + v) l n + β)) = true := by decide +kernel
theorem col_num {R y h : Nat} (hR : R < 128) (hy : y < 8) : 32 * ((8 + 4 * h + R / 32) % 4) + (8 * (R / 8 % 4) + (4 * (R % 8) + y / 2) / 4) = R := by
  have e1 : (8 + 4 * h + R / 32) % 4 = R / 32 := by omega
  have e2 : (4 * (R % 8) + y / 2) / 4 = R % 8 := by omega
  have e3 : R / 32 = R / 8 / 4 := (Nat.div_div_eq_div_mul R 8 4).symm
  rw [e1, e2, e3]; omega

/-- **What a lane's transposed store has of a row's number** is that number, rounded once. -/
theorem narrowed (F : Finished W) {g : Tail} (hg : g ∈ tails) (H : Here W c w l T u i) (hpc : W.pc u i = g.stm) {kd p s : Nat} {sum : Nat → Option Nat} (S : Shows W kd p sum) (hj : W.Tasked c T kd (p / 192) s) {h : Nat} (h5 : W.Posted c T 5 h) (hfit : p % 192 < h)
    {z e : Nat} (hz : z < 4) (he : e < 2) (hrow : p % 192 = 96 * ((w - 8) / 4) + 8 * g.K + (2 * (l % 4) + e)) {v : Nat} (hv : sum (128 * (2 * s + rk u) + (32 * (w % 4) + (8 * z + l / 4))) = some v) :
    Narrow v (bits (W.ρ u i (ans (g.f + z) 0)) (16 * e) 16) := by
  have O := Tail.all hg
  obtain ⟨o1, o2, o3, -, o5, o6, -, -, o9⟩ := O.ord
  have hl0 := List.all_eq_true.1 tail_loads _ hg
  rw [Bool.and_eq_true] at hl0
  have hld : g.ld0 ≤ g.ld (z / 2) ∧ g.ld (z / 2) < g.f ∧ ldIs (g.ld (z / 2)) g.K 4 (z / 2 = 1) = true := by
    unfold Tail.ld
    rcases (by omega : z / 2 = 0 ∨ z / 2 = 1) with h | h <;> rw [h]
    · rw [ite_eq_left rfl]; exact ⟨le_rfl, by omega, hl0.1⟩
    · rw [ite_eq_right (by decide)]; exact ⟨o1.le, o2, hl0.2⟩
  have G := narrow_at hg H hpc hz he
  -- the load
  have val : W.ρ u i (ans (g.ld (z / 2)) (2 * (z % 2) + e)) = v := by
    obtain ⟨m, m1, Hm, m2, m3⟩ := back_to O.ramp.1 ⟨o5, by omega⟩ H hld.1 (by omega) (by omega)
    have hw8 : 8 ≤ wp u := epi_warp Hm.lt Hm.past (.inl (by omega))
    have hrn : W.rnd u m = T + 1 := by have := turn_tk Hm.lt.le hw8 (.inr ⟨by omega, by omega⟩); have := Hm.task; omega
    obtain ⟨n', a1, a2, -⟩ := load_rows F.totals.toSums hw8 Hm.lt Hm.past (.inl (by omega))
    obtain rfl : n' = T := by omega
    rw [Hm.cta] at a2
    obtain rfl := posted_one h5 a2
    have hwt := Hm.warp
    have hlt := Hm.lane
    rw [m3 _ (by omega)]
    refine loaded F S hld.2.2 Hm.lt (H.past.mono m1) m2 hrn (by rw [Hm.cta]; exact hj) (by omega) (by rw [hwt, hlt]; omega) hfit ?_
    have hB : (if decide (z / 2 = 1) = true then 16 else 0) = 16 * (z / 2) := by rcases (by omega : z / 2 = 0 ∨ z / 2 = 1) with h | h <;> rw [h] <;> rfl
    rw [hB, hwt, hlt, ← hv]; congr 1; omega
  rw [val] at G; exact G

/-- **What a lane has loaded when it stores a row of results**: the row's numbers, rounded once. -/
theorem result_value (F : Finished W) {g : Tail} (hg : g ∈ tails) (H : Here W c w l T t i) (hpc : W.pc t i = g.st) {kd p s : Nat} {sum : Nat → Option Nat} (S : Shows W kd p sum) (hj : W.Tasked c T kd (p / 192) s) {h : Nat} (h5 : W.Posted c T 5 h) (hfit : p % 192 < h)
    {n e : Nat} (hn : n < 4) (he : e < 2) (hrow : p % 192 = 96 * ((w - 8) / 4) + 8 * g.K + (2 * (w % 4) + l / 16)) {v : Nat} (hv : sum (128 * (2 * s + rk t) + (8 * (l % 16) + (2 * n + e))) = some v) :
    Narrow v (bits (W.ρ t i (ans g.sld n)) (16 * e) 16) := by
  have O := Tail.all hg
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := O.ord
  obtain ⟨u1, u2⟩ := Tail.use hg
  obtain ⟨j, j1, Hj, j2, j3⟩ := back_to O.ramp.2 ⟨o7, by omega⟩ H le_rfl (by omega) (by omega)
  rw [j3 n (by omega)]
  have hw : 8 ≤ w ∧ w < 16 := by rw [← H.warp]; exact (comes_at Hj.lt Hj.past u2 j2).1
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt t
  obtain ⟨h1, hh⟩ : ∃ h, h = (w - 8) / 4 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * (l % 16) + (2 * n + e) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * (w % 4) + l / 16 := ⟨_, rfl⟩
  have ew : w = 8 + 4 * h1 + w % 4 := by omega
  obtain ⟨ev, v0, z, hev, hreg⟩ := load_value F.told u2 (.inr (.inr rfl)) Hj.lt (H.past.mono j1) j2 n hn
  have hof : W.Of ev t j := ⟨ev, 0, _, hev, .inl rfl⟩
  have hrd : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.mapR, Op.reads]
  have hrv : W.H.rv ev = v0 := by simp [Exec.rv, Exec.acc?, hev, Op.mapR, Op.rv?]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = plc 4 (g.K % 4) w l n := ⟨_, rfl⟩
  rw [Hj.warp, Hj.lane, ← hQ] at hev
  have hran : 30720 ≤ Q ∧ Q + 4 ≤ 47104 := by
    have a := (geo (kd := 4) (r := g.K % 4) (w := w) (l := l) (n := n) (o := Q) (by decide) (Nat.mod_lt _ (by decide)) hw hl rfl hn (by omega) (by rw [← hQ]; show Q < Q + 4; omega)).2.2.2
    have b := (geo (kd := 4) (r := g.K % 4) (w := w) (l := l) (n := n) (o := Q + 3) (by decide) (Nat.mod_lt _ (by decide)) hw hl rfl hn (by omega) (by rw [← hQ]; show Q + 3 < Q + 4; omega)).2.2.2
    rw [show Epi.two 4 = true from rfl, ite_eq_left rfl] at a b; omega
  have hfp : W.H.fp ev = piece k c Q 4 := by rw [fp_piece hev, H.cta]; rfl
  have use : ∀ b < 4, ∃ a, Epi.Use W c (Q + b) ev t j g.sld 4 (g.K % 4) a := fun b hb => by
    refine use_here F.told u2 j2 Hj.lt hof (.inl hrd) ?_ (.inl (by omega))
    unfold Exec.In; rw [hfp]; exact mem_piece.2 ⟨rfl, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ n, W.H.rv ev = .num n := read_number F hrd fun l' hl' => by
    unfold Exec.In at hl'; rw [hfp] at hl'
    unfold piece at hl'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, U⟩ := use b (List.mem_range.1 hb)
    exact ⟨_, _, _, _, _, _, _, _, rfl, U, rfl⟩
  have key : ∀ β < 2, ∃ u i', Here W c (8 + 4 * h1 + R / 32) (4 * (R % 8) + y / 2) T u i' ∧ W.pc u i' = g.stm ∧ bits m (8 * (2 * e + β)) 8 = bits (bits (W.ρ u i' (ans (g.f + R / 8 % 4) 0)) (16 * (y % 2)) 16) (8 * β) 8 := fun β hβ => by
    obtain ⟨a, U⟩ := use (2 * e + β) (by omega)
    obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total ev _ hrd U.on
    obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source F U rfl hrf
    have hk : Epi.two kd' = true := (V.one_kind U v2).1.trans rfl
    have hk7 : kd' < 7 := by have : ∀ kd < 8, puts kd = true → kd < 7 := by decide
                             exact this _ V.kind.1 v1
    obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
    have w2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 who_result (g.K % 4) (List.mem_range.2 (Nat.mod_lt _ (by decide)))) h1 (List.mem_range.2 (by omega))) (w % 4) (List.mem_range.2 (Nat.mod_lt _ (by decide)))) l (List.mem_range.2 hl)) n (List.mem_range.2 hn)) (2 * e + β) (List.mem_range.2 (by omega))
    dsimp only at w2
    rw [show (2 * e + β) / 2 = e by omega, show (2 * e + β) % 2 = β by omega, ← ew, ← hR, ← hy, ← hQ, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at w2
    obtain ⟨w2, w3⟩ := w2
    rw [hk, w2] at w1
    simp only [Prod.mk.injEq] at w1
    obtain ⟨rfl, rfl, x3, x4, x5⟩ := w1
    obtain ⟨sa, sb, s1, s2, s3⟩ := O.seg
    obtain rfl : p' = g.stm := line_same V.mem u1 rfl (by
      have := U.seg; rw [s2] at this; cases this
      rw [V.seg, s1, s3])
    refine ⟨u, i', ⟨V.cta, x3.symm, x4.symm, V.lt, V.past, v2.trans Hj.task⟩, V.pc, ?_⟩
    obtain ⟨m', y', ys, m1, m2, m3, m4, m5, m6⟩ := put_value V rfl
    have hm' : m' = 2 * (R / 8 % 4) + y % 2 := by
      obtain ⟨-, w6, -⟩ := geo (kd := 6) (r := g.K % 4) (w := wp u) (l := ln u) (n := m') (by decide) V.kind.2 V.warp (ln_lt u) rfl m1 m2 m3
      have w6 := w6 rfl
      rw [show Epi.two 6 = true from rfl, w2] at w6
      simp only [Prod.mk.injEq] at w6; exact w6.2.2.2.2.symm
    rw [← hm', x3, x4] at w3
    have h9 := byte_read hrf (q := 2 * e + β) (q' := β) (y := y') (by rw [hfp]; exact nth_piece (by omega)) (by rw [fp_piece m4, V.cta, ← w3]; exact nth_piece (w := 2) hβ) (by simp [Exec.wv, Exec.acc?, m4, Op.mapR]) (space_sm c _) hm
    rw [h9, m6]
    obtain ⟨a', xs, hln, hrg⟩ := O.stm
    rw [hln] at m5 ⊢
    have m5' := regs_vals hrg V.lt V.pc
    simp only [putOf] at m5
    rw [m5] at m5'
    obtain rfl := Option.some.inj m5'
    simp only [putWord, List.map_cons, List.map_nil, Flow.Term.eval]
    rw [hm', show (2 * (R / 8 % 4) + y % 2) / (4 / 2) = R / 8 % 4 by omega, show (2 * (R / 8 % 4) + y % 2) % (4 / 2) = y % 2 by omega, show 8 * 2 * (y % 2) = 16 * (y % 2) by omega]
    rcases (by omega : R / 8 % 4 = 0 ∨ R / 8 % 4 = 1 ∨ R / 8 % 4 = 2 ∨ R / 8 % 4 = 3) with h | h | h | h <;> rw [h] <;> rfl
  obtain ⟨u, i', H0, hp0, k0⟩ := key 0 (by decide)
  obtain ⟨u2', i2, H2, hp2, k1⟩ := key 1 (by decide)
  obtain rfl : u = u2' := (show Mate u u2' from ⟨Fin.ext (H0.cta.trans H2.cta.symm), H0.warp.trans H2.warp.symm⟩).eq (H0.lane.trans H2.lane.symm)
  obtain ⟨sa, sb, s1, -⟩ := O.seg
  obtain rfl := once H0.lt H2.lt hp0 hp2 (by rw [s1]; rfl) O.tail (H0.task.trans H2.task.symm)
  have hreg' : bits (W.ρ t (j + 1) (ans g.sld n)) (16 * e) 16 = bits (W.ρ u i' (ans (g.f + R / 8 % 4) 0)) (16 * (y % 2)) 16 := by
    rw [hreg, ← hrv, hm]
    change bits (m % 2 ^ 32) _ _ = _
    generalize hX : bits (W.ρ u i' (ans (g.f + R / 8 % 4) 0)) (16 * (y % 2)) 16 = X at *
    have hX' : X < 2 ^ 16 := by rw [← hX]; exact Nat.mod_lt _ (by decide)
    unfold bits at k0 k1 ⊢
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> norm_num at k0 k1 ⊢ <;> omega
  rw [hreg']
  have e3 : rk u = rk t := by unfold rk; rw [H0.cta, H.cta]
  exact narrowed F hg H0 hp0 S hj h5 hfit (by omega) (by omega) (by omega) (by rw [e3, ← hv, ← hR, col_num (by omega) (by omega)])
end Lachesis.MegaMoeEightGpus.Num
