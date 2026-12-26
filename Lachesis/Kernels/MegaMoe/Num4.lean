import Kernels.MegaMoe.Num3
import Kernels.MegaMoe.NumO

/-! # What a lane stores among the results is the second product's number, rounded -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j : Nat} {c w l T : Nat}

theorem regs_vals {p : Nat} : ∀ {xs : List (Src Nat)} {ts : List Flow.Term}, regsOk p xs ts = true → i < (W.runs t).length → W.pc t i = p → xs.mapM ((W.st t i).val (env k d t)) = some (ts.map (Flow.Term.eval (W.ρ t i))) := by
  intro xs
  induction xs with
  | nil => intro ts h _ _; cases ts <;> [simp; (simp [regsOk] at h)]
  | cons x xs ih =>
    intro ts h h1 h2
    cases ts with
    | nil => simp [regsOk] at h
    | cons u ts =>
      simp only [regsOk, List.length_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨h3, h4, h7⟩ := h
      have a := ih (ts := ts) (by simp only [regsOk, Bool.and_eq_true, Nat.beq_eq]; exact ⟨by omega, h7⟩) h1 h2
      split at h4
      · rename_i v hv
        have N := W.nx (List.getElem?_eq_getElem h1)
        have e1 := rd_ok N.win N.lt32 N.on.2 (a := x) (by rw [show (W.st t i).pc = p from h2]; exact hv)
        rw [← strip_eval, sameT_eq h4] at e1
        simp [List.mapM_cons, e1, a]
      · cases h4

theorem col_num {R y h : Nat} (hR : R < 128) (hy : y < 8) : 32 * ((8 + 4 * h + R / 32) % 4) + (8 * (R / 8 % 4) + (4 * (R % 8) + y / 2) / 4) = R := by
  have e1 : (8 + 4 * h + R / 32) % 4 = R / 32 := by omega
  have e2 : (4 * (R % 8) + y / 2) / 4 = R % 8 := by omega
  have e3 : R / 32 = R / 8 / 4 := (Nat.div_div_eq_div_mul R 8 4).symm
  rw [e1, e2, e3]; omega

/-- Back to an earlier line of a stretch, with what it gave. -/
theorem back_to {lo hi : Nat} (ok : rampOk lo hi [] = true) (h52 : 4952 ≤ lo ∧ hi ≤ 5391) (H : Here W c w l T u i) {p : Nat} (hp : lo ≤ p) (h1 : p < W.pc u i) (h2 : W.pc u i < hi) :
    ∃ j, j < i ∧ Here W c w l T u j ∧ W.pc u j = p ∧ ∀ n < 8, W.ρ u i (ans p n) = W.ρ u (j + 1) (ans p n) := by
  obtain ⟨j, g1, g2, g3⟩ := climb ok hp (List.not_mem_nil) H.lt.le h1.le h2
  have hj : j < i := by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h]
  have hjl : j < (W.runs u).length := hj.trans H.lt
  have hT : tk W u i = tk W u j := cntL_flat hj.le fun m m1 m2 m3 => by
    have := region hj g2 g3 (by omega) m m1 m2
    have := (by decide : ∀ q ∈ barLs 2, q < 4952 ∨ 5391 ≤ q) _ m3; change W.pc u m < 4952 ∨ 5391 ≤ W.pc u m at this; omega
  refine ⟨j, hj, ⟨H.cta, H.warp, H.lane, hjl, H.past.mono hj.le, hT.symm.trans H.task⟩, g2, fun n hn => ?_⟩
  exact (W.way u).hold_ans hn (by rw [← g2]; exact (W.way u).pc_lt hjl) hj H.lt.le fun m c1 c2 => by have := (g3 m c1 c2.le).1; change W.pc u m ≠ p; omega

/-- **What a lane's transposed store has of a row's number** is that number, rounded once. -/
theorem narrowed (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) {g : Tail} (hg : g ∈ tails) (H : Here W c w l T u i) (hpc : W.pc u i = g.stm) {p s : Nat} {sum : Nat → Option Nat} (S : Shows W 2 p sum) (hj : Job W c T 2 (p / 240) s) {px : Nat} (A : W.At p px)
    {z e : Nat} (hz : z < 4) (he : e < 2) (hrow : p % 240 = 120 * ((w - 8) / 4) + 8 * g.K + (2 * (l % 4) + e)) {v : Nat} (hv : sum (128 * (2 * s + rk u) + (32 * (w % 4) + (8 * z + l / 4))) = some v) :
    Narrow v (bits (W.ρ u i (ans (g.f + z) 0)) (16 * e) 16) := by
  have O := Tail.all hg
  obtain ⟨o1, o2, o3, -, o5, o6, -, -, o9⟩ := O.ord
  have hld : g.ld0 ≤ g.ld (z / 2) ∧ g.ld (z / 2) < g.f ∧ ldIs (g.ld (z / 2)) g.K (z / 2 = 1) = true := by
    unfold Tail.ld
    rcases (by omega : z / 2 = 0 ∨ z / 2 = 1) with h | h <;> rw [h]
    · rw [ite_eq_left rfl]; exact ⟨le_rfl, by omega, O.lds.1⟩
    · rw [ite_eq_right (by decide)]; exact ⟨o1.le, o2, O.lds.2⟩
  have G := said O.ramp.1 (O.cvt z hz) (by omega) (List.not_mem_nil) H.lt H.past (by omega) (by omega)
  simp only [List.map_cons, List.map_nil, Flow.Term.eval] at G
  obtain ⟨n0, n1⟩ := convert_two (by decide) rfl G
  -- the load
  have val : ∀ q, q = 2 * (z % 2) + e → W.ρ u i (ans (g.ld (z / 2)) q) = v := fun q hq => by
    obtain ⟨m, m1, Hm, m2, m3⟩ := back_to O.ramp.1 ⟨o5, by omega⟩ H hld.1 (by omega) (by omega)
    have hw8 : 8 ≤ wp u := epi_warp Hm.lt Hm.past (by omega)
    have hrn : World.rnd W u m = T + 1 := by rw [rnd_is hw8, task_no Hm.lt.le (.inr (by omega))]; exact congrArg (· + 1) Hm.task
    obtain ⟨n', a1, a2, -⟩ := load_rows TN Hm.lt Hm.past (by omega) hw8
    obtain rfl : n' = T := by omega
    rw [Hm.cta] at a2
    have hfit := at_fits A hj (by decide) a2
    have hwt := Hm.warp
    have hlt := Hm.lane
    rw [m3 q (by omega)]
    refine loaded TN hx S hld.2.2 Hm.lt (H.past.mono m1) m2 hrn (by rw [Hm.cta]; exact hj) (by omega : q < 4) (by rw [hwt, hlt]; omega) hfit ?_
    have hB : (if decide (z / 2 = 1) = true then 16 else 0) = 16 * (z / 2) := by rcases (by omega : z / 2 = 0 ∨ z / 2 = 1) with h | h <;> rw [h] <;> rfl
    rw [hB, hwt, hlt, ← hv]; congr 1; omega
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · have := val _ rfl; rw [Nat.add_zero] at this; rw [this] at n0; exact n0
  · rw [val _ rfl] at n1; exact n1

/-- **What a lane has loaded when it stores a row of results**: the row's numbers, rounded once. -/
theorem result_value (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) {g : Tail} (hg : g ∈ tails) (H : Here W c w l T t i) (hpc : W.pc t i = g.st) {p s : Nat} {sum : Nat → Option Nat} (S : Shows W 2 p sum) (hj : Job W c T 2 (p / 240) s) {px : Nat} (A : W.At p px)
    {n e : Nat} (hn : n < 4) (he : e < 2) (hrow : p % 240 = 120 * ((w - 8) / 4) + 8 * g.K + (2 * (w % 4) + l / 16)) {v : Nat} (hv : sum (128 * (2 * s + rk t) + (8 * (l % 16) + (2 * n + e))) = some v) :
    Narrow v (bits (W.ρ t i (ans g.sld n)) (16 * e) 16) := by
  have late : OldFirst W := old_first hx TN
  have O := Tail.all hg
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9⟩ := O.ord
  obtain ⟨u1, u2⟩ := O.use
  obtain ⟨j, j1, Hj, j2, j3⟩ := back_to O.ramp.2 ⟨o7, by omega⟩ H le_rfl (by omega) (by omega)
  rw [j3 n (by omega)]
  have hw : 8 ≤ w ∧ w < 16 := by rw [← H.warp]; exact (comes_at Hj.lt Hj.past u2 j2).1
  have hl : l < 32 := by rw [← H.lane]; exact ln_lt t
  obtain ⟨h, hh⟩ : ∃ h, h = (w - 8) / 4 := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 8 * (l % 16) + (2 * n + e) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = 2 * (w % 4) + l / 16 := ⟨_, rfl⟩
  have ew : w = 8 + 4 * h + w % 4 := by omega
  obtain ⟨x0, -, h1, -, h2⟩ := load_value TN u2 (.inr (.inr rfl)) Hj.lt (H.past.mono j1) j2
  obtain rfl := h1 (by decide)
  obtain ⟨ev, v0, z, hev, hreg⟩ := h2 n hn
  have hof : W.Of ev t j := ⟨ev, 0, _, hev, .inl rfl⟩
  have hrd : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.mapR, Op.reads]
  have hrv : W.H.rv ev = v0 := by simp [Exec.rv, Exec.acc?, hev, Op.mapR, Op.rv?]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = plc 4 (g.K % 5) w l 0 n := ⟨_, rfl⟩
  rw [Hj.warp, Hj.lane, ← hQ] at hev
  have hco : comes 4 w l = true := by
    have := (comes_at Hj.lt Hj.past u2 j2).2.1; rw [Hj.warp, Hj.lane] at this; exact this
  have hran : 17408 ≤ Q ∧ Q + 4 ≤ 37888 := by
    have a := (geo (kd := 4) (r := g.K % 5) (w := w) (l := l) (x := 0) (n := n) (o := Q) (by decide) (Nat.mod_lt _ (by decide)) hw hl hco (by decide) (fun _ => rfl) hn (by omega) (by rw [← hQ]; show Q < Q + 4; omega)).2.2.2
    have b := (geo (kd := 4) (r := g.K % 5) (w := w) (l := l) (x := 0) (n := n) (o := Q + 3) (by decide) (Nat.mod_lt _ (by decide)) hw hl hco (by decide) (fun _ => rfl) hn (by omega) (by rw [← hQ]; show Q + 3 < Q + 4; omega)).2.2.2
    rw [show two 4 = true from rfl, ite_eq_left rfl] at a b; omega
  have hfp : W.H.fp ev = piece c Q 4 := by simp only [Exec.fp, hev, Ev.fp, ← H.cta]; rfl
  have use : ∀ b < 4, ∃ a, Epi.Use W c (Q + b) ev t j g.sld 4 (g.K % 5) a := fun b hb => by
    refine use_here TN u2 j2 Hj.lt hof (.inl hrd) ?_ (.inl (by omega))
    unfold Exec.In; rw [hfp]; exact mem_piece.2 ⟨rfl, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ n, W.H.rv ev = .num n := read_number TN late hrd fun l' hl' => by
    unfold Exec.In at hl'; rw [hfp] at hl'
    unfold piece at hl'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, U⟩ := use b (List.mem_range.1 hb)
    exact ⟨_, _, _, _, _, _, _, _, rfl, U, rfl⟩
  have key : ∀ β < 2, ∃ u i', Here W c (8 + 4 * h + R / 32) (4 * (R % 8) + y / 2) T u i' ∧ W.pc u i' = g.stm ∧ bits m (8 * (2 * e + β)) 8 = bits (bits (W.ρ u i' (ans (g.f + R / 8 % 4) 0)) (16 * (y % 2)) 16) (8 * β) 8 := fun β hβ => by
    obtain ⟨a, U⟩ := use (2 * e + β) (by omega)
    obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total ev _ hrd U.on
    obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source TN late U rfl hrf
    have hk : two kd' = true := (V.one_kind U v2).1.trans rfl
    have hk7 : kd' < 7 := (by decide : ∀ kd < 8, puts kd = true → kd < 7) _ V.kind.1 v1
    obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
    have w2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 who_result (g.K % 5) (List.mem_range.2 (Nat.mod_lt _ (by decide)))) h (List.mem_range.2 (by omega))) (w % 4) (List.mem_range.2 (Nat.mod_lt _ (by decide)))) l (List.mem_range.2 hl)) n (List.mem_range.2 hn)) (2 * e + β) (List.mem_range.2 (by omega))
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
      obtain ⟨-, w6, -⟩ := geo (kd := 6) (r := g.K % 5) (w := wp u) (l := ln u) (x := 0) (n := m') (by decide) V.kind.2 V.warp (ln_lt u) rfl (by decide) (fun _ => rfl) m1 m2 m3
      have w6 := w6 rfl
      rw [show two 6 = true from rfl, w2] at w6
      simp only [Prod.mk.injEq] at w6; exact w6.2.2.2.2.symm
    rw [← hm', x3, x4] at w3
    have m4' : W.H.fp xw = piece c (plc 6 (g.K % 5) (wp u) (ln u) 0 m') 2 := by simp only [Exec.fp, m4, Ev.fp, ← V.cta]; rfl
    have h9 := byte_read hrf (q := 2 * e + β) (q' := β) (y := y') (by rw [hfp]; exact piece_at (by omega)) (by rw [m4', ← w3]; exact piece_at hβ) (by simp [Exec.wv, Exec.acc?, m4, Op.mapR]) (space_sm _ _) hm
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
  obtain ⟨u2, i2, H2, hp2, k1⟩ := key 1 (by decide)
  obtain rfl : u = u2 := (show Mate u u2 from ⟨Fin.ext (H0.cta.trans H2.cta.symm), H0.warp.trans H2.warp.symm⟩).eq (H0.lane.trans H2.lane.symm)
  obtain ⟨sa, sb, s1, -⟩ := O.seg
  obtain rfl := once H0.lt H2.lt hp0 hp2 (by rw [s1]; rfl) (by
    rw [Bool.eq_false_iff]; intro hb
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hb; omega) O.tail (H0.task.trans H2.task.symm)
  have hreg' : bits (W.ρ t (j + 1) (ans g.sld n)) (16 * e) 16 = bits (W.ρ u i' (ans (g.f + R / 8 % 4) 0)) (16 * (y % 2)) 16 := by
    rw [hreg, ← hrv, hm]
    change bits (m % 2 ^ 32) _ _ = _
    generalize hX : bits (W.ρ u i' (ans (g.f + R / 8 % 4) 0)) (16 * (y % 2)) 16 = X at *
    have hX' : X < 2 ^ 16 := by rw [← hX]; exact Nat.mod_lt _ (by decide)
    unfold bits at k0 k1 ⊢
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> norm_num at k0 k1 ⊢ <;> omega
  rw [hreg']
  have e3 : rk u = rk t := by change u.1.val % 2 = t.1.val % 2; rw [H0.cta, H.cta]
  exact narrowed TN hx hg H0 hp0 S hj A (by omega) (by omega) (by omega) (by rw [e3, ← hv, ← hR, col_num (by omega) (by omega)])
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.narrowed
#print axioms Lachesis.MegaMoe.Num.result_value
