import Kernels.MegaMoeEightGpus.NumK

/-! # The scales between the products: the loop that brings them, and that it is done -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i : Nat} {own : Bool}

/-- What a store to the device's memory leaves in a byte, by its operands. -/
theorem gst_value (F : Finished W) {w : Nat} {a : Src Nat} {xs : List (Src Nat)} {x : W.E} {n j : Nat} {l : Loc} {A : Nat} {b : Access Loc Empty .thread} (hx : W.H.ev x = .own t (t, i) j (.acc b)) (hl : line (W.pc t i) = (none, .st .weak (.sp .global) w a xs)) (ha : (W.st t i).val (env k t) a = some A) (hn : (W.H.fp x)[n]? = some l) :
    ∃ (m : Nat) (ys : List Nat) (l' : Front.Loc), m < xs.length ∧ n < w ∧ k.ℓ.allocLoc 1 (A + m * w + n) = some l' ∧ l = k.byte (k.own l') ∧ xs.mapM ((W.st t i).val (env k t)) = some ys ∧ W.H.wv x = .num (ys.getD m 0 % 2 ^ (8 * w)) := by
  have hi := ev_lt hx
  have hr := List.getElem?_eq_getElem hi
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl (valid_ev F.told hx)
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨A', b1, h⟩ := h
  rw [ha] at b1; cases b1
  replace h := bind_iff.1 h; obtain ⟨ls, b2, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, b3, h⟩ := h
  have hrc := (Prod.mk.inj (Option.some.inj h)).1
  obtain ⟨i', m, rc, g1, g2, g3⟩ := own_pos hx
  cases g1
  obtain rfl := Option.some.inj (hr.symm.trans g2)
  rw [← hrc] at g3
  obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
  have hj0 : j = 0 := by have := (List.getElem?_eq_some_iff.1 g4).1; simpa using this
  subst hj0
  obtain rfl := Option.some.inj g4
  rw [List.getElem?_map, Option.map_eq_some_iff] at g5
  obtain ⟨⟨fp, z⟩, g6, g7'⟩ := g5
  cases g7'
  obtain ⟨g7, g8⟩ := List.getElem?_zip_eq_some.1 g6
  rw [World.fp_own hx, List.getElem?_map, Option.map_eq_some_iff] at hn
  obtain ⟨l0, hn, rfl⟩ := hn
  change fp[n]? = some l0 at hn
  unfold Env.elems at b2
  replace b2 := bind_iff.1 b2; obtain ⟨_, -, b2⟩ := b2
  obtain ⟨m', g9, g10⟩ := mapM_nth b2 g7
  have hm : m < xs.length := by have := (List.getElem?_eq_some_iff.1 g9).1; simpa using this
  rw [List.getElem?_range hm] at g9
  cases g9
  obtain ⟨n', g11, g12⟩ := mapM_nth g10 hn
  have hnw : n < w := by have := (List.getElem?_eq_some_iff.1 g11).1; simpa using this
  rw [List.getElem?_range hnw] at g11
  cases g11
  rw [W.set.global] at g12
  obtain ⟨l', g13, rfl⟩ := Option.map_eq_some_iff.1 g12
  exact ⟨m, ys, l', hm, hnw, g13, rfl, b3, by simp [Exec.wv, Exec.acc?, hx, Op.mapR, List.getD_eq_getElem?_getD, g8]⟩

/-- The rounds' lines: the store, the load seven lines before, and the round. -/
def scaleL : List (Nat × Nat × Nat) := [(4055, 4048, 0), (4589, 4582, 1), (5141, 5134, 2)]
theorem scale_text : (scaleL.all fun (q, p, rr) => Epi.useL.any (fun x => decide (x = (p, 3, 0))) && Nat.ble (headOf q) p && Nat.beq q (p + 7) && Nat.beq (firstRow q) (32 * rr) && Nat.blt 3437 p && Nat.blt q 5156 && midL.any (fun x => Nat.beq x.1 q) && within path1 q &&
    (match line q with | (none, .st .weak (.sp .global) 2 _ [z]) => (match rd (bankAt q) z with | some u => sameT (strip u) (a0 p) | none => false) | _ => false) && (match line p with | (none, .ld .weak (.sp .shared) 2 [_] _) => true | _ => false) &&
    (List.range 4).all fun q' => match pieces[4 * rr + q']? with
    | some g => (match tab segT g.s0, tab segT g.s1, tab segT p with | some a, some b, some c => decide (a = c - 1 ∧ b = c - 1) | _, _, _ => false) | none => false) = true := by decide +kernel
theorem who_scale : ((List.range 2).all fun h => (List.range 32).all fun x0 => (List.range 2).all fun z => decide (who false (38912 + 64 * h + 2 * x0 + z) = (2, 2 * (x0 / 8) + x0 % 2, 8 + 4 * h + 2 * z, x0 % 8 / 2, 0))) = true := by decide +kernel

/-- **A byte that a lane brings to the scales between** is the scale of its row, as a lane of the half has reckoned it in this task. -/
theorem copied_scale (F : Finished W) {w : W.E} {n q p rr j0 : Nat} {l : Loc} {b0 : Access Loc Empty .thread} (hev0 : W.H.ev w = .own t (t, i) j0 (.acc b0)) (hx : (q, p, rr) ∈ scaleL) (hq : W.pc t i = q) (hn : (W.H.fp w)[n]? = some l) :
    n < 2 ∧ (∃ (a : Src Nat) (A : Nat) (l' : Front.Loc), (∃ z, line q = (none, .st .weak (.sp .global) 2 a [z])) ∧ (W.st t i).val (env k t) a = some A ∧ k.ℓ.allocLoc 1 (A + n) = some l' ∧ l = k.byte (k.own l')) ∧
    ∃ v, W.H.wv w = .num v ∧ ∃ g, (g, 4 * rr + ln t / 8) ∈ pieces.zipIdx ∧
      ∃ u i', Here W t.1.val (8 + 4 * ((wp t - 8) / 4) + 2 * n) (ln t % 8 / 2) (tk W t i) u i' ∧ W.pc u i' = (if ln t % 2 = 0 then g.s0 else g.s1) ∧ bits v (8 * n) 8 = scaleOf (W.ρ u i' (ans (g.top (ln t % 2)) 0)) := by
  have hi := ev_lt hev0
  have hp := past_of hev0
  have T := W.way t
  have ht := List.all_eq_true.1 scale_text _ hx
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Nat.beq_eq, blt_dec, ble_dec] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hu, rfl⟩, hHq⟩, hqp⟩, -⟩, hlo⟩, hhi⟩, -⟩, hpath⟩, hlq⟩, hlp⟩, hpieces⟩ := ht
  have hrr : rr < 3 := by simp only [scaleL, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega
  have hqlen : q < len := by unfold len; omega
  -- the store's place and number
  obtain ⟨a, z, hln⟩ : ∃ a z, line q = (none, .st .weak (.sp .global) 2 a [z]) := by
    split at hlq
    · rename_i a z h; exact ⟨a, z, h⟩
    · cases hlq
  have N0 := W.nx (List.getElem?_eq_getElem hi)
  have hln' : line (W.pc t i) = _ := (congrArg line hq).trans hln
  obtain ⟨A, hva⟩ : ∃ A, (W.st t i).val (env k t) a = some A := by
    obtain ⟨told, pick, h⟩ := N0.step_of hln' (valid_ev F.told hev0)
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨A', b1, h⟩ := h
    exact ⟨_, b1⟩
  obtain ⟨m, ys, l', m1, hn2, m3, m3', m4, m5⟩ := gst_value F hev0 hln' hva hn
  obtain rfl : m = 0 := by simpa using m1
  rw [Nat.zero_mul, Nat.add_zero] at m3
  refine ⟨hn2, ⟨a, A, l', ⟨z, hln⟩, hva, m3, m3'⟩, _, m5, ?_⟩
  -- the load, seven lines before
  obtain ⟨s1, s2⟩ := T.stretch hi.le hq hqlen
  have s2 : ∀ m ≤ q - headOf q, W.pc t (i - m) = q - m := s2
  obtain ⟨j, hj⟩ : ∃ j, i = j + 7 := ⟨i - 7, by omega⟩
  have hjp : W.pc t j = p := by have := s2 7 (by omega); rw [show i - 7 = j by omega] at this; omega
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono (by omega)
  have mid : ∀ m, j ≤ m → m < i → p ≤ W.pc t m ∧ W.pc t m < q := fun m a b => by have := s2 (i - m) (by omega); rw [show i - (i - m) = m by omega] at this; omega
  have hans : W.ρ t i (ans p 0) = W.ρ t (j + 1) (ans p 0) := T.hold_ans (by decide) (by unfold len; omega) (by omega) hi.le fun m a b => by have := s2 (i - m) (by omega); rw [show i - (i - m) = m by omega] at this; change W.pc t m ≠ p; omega
  have hT : tk W t i = tk W t j := cntL_flat (by omega) fun m a b h3 => by
    have := (mid m a b).2
    have := (by decide : ∀ q ∈ barLs 2, 5159 < q) _ h3; change 5159 < W.pc t m at this; omega
  -- its number
  obtain ⟨ev, v0, z0, hev, hreg⟩ := load_value F.told hu (.inr (.inl rfl)) hjl hpj hjp 0 (by decide)
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = ln t := ⟨_, rfl⟩
  have hx32 : x0 < 32 := hx0 ▸ ln_lt t
  rw [← hx0]
  have hadr : Epi.plc 3 0 (wp t) (ln t) 0 = 38912 + 64 * ((wp t - 8) / 4) + 2 * x0 := by rw [hx0]; rfl
  rw [hadr] at hev
  have hofe : W.Of ev t j := ⟨ev, 0, _, hev, .inl rfl⟩
  have hrd : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.mapR, Op.reads]
  have hrv : W.H.rv ev = v0 := by simp [Exec.rv, Exec.acc?, hev, Op.mapR, Op.rv?]
  have hfp : W.H.fp ev = piece k t.1 (38912 + 64 * ((wp t - 8) / 4) + 2 * x0) 2 := fp_piece hev
  have wh : (wp t - 8) / 4 < 2 := by have := W.wp_lt t; omega
  have use : ∀ b < 2, ∃ a, Epi.Use W t.1 (38912 + 64 * ((wp t - 8) / 4) + 2 * x0 + b) ev t j p 3 0 a := fun b hb => by
    refine use_here F.told hu hjp hjl hofe (.inl hrd) ?_ (.inl (by omega))
    unfold Exec.In; rw [hfp]; exact mem_piece.2 ⟨rfl, by omega, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, W.H.rv ev = .num M := F.num hrd (by simp [Exec.obj, Exec.acc?, hev, Op.mapR, Op.obj])
  -- the number stored is the number loaded
  have hy0 : ys.getD 0 0 = M % 2 ^ 16 := by
    split at hlq
    · rename_i a'' z'' h9
      rw [hln] at h9; cases h9
      split at hlq
      · rename_i u hu'
        have r0 := rd_ok N0.win N0.lt32 N0.on.2 (a := z) (by rw [show (W.st t i).pc = q from hq]; exact hu')
        rw [← strip_eval, sameT_eq hlq] at r0
        simp only [List.mapM_cons, List.mapM_nil, r0, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at m4
        subst m4
        rw [List.getD_cons_zero]
        show W.ρ t i (ans p 0) = _
        rw [hans, hreg, ← hrv, hM]; rfl
      · cases hlq
    · cases hlq
  -- the lane that stored it
  obtain ⟨a1, U⟩ := use n hn2
  obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total ev _ hrd U.on
  obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source F U rfl hrf
  have hk : Epi.two kd' = false := (V.one_kind U v2).1.trans rfl
  have hk7 : kd' < 7 := (by decide : ∀ kd < 8, puts kd = true → kd < 7) _ V.kind.1 v1
  obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
  have w2 := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 who_scale _ (List.mem_range.2 wh)) _ (List.mem_range.2 hx32)) _ (List.mem_range.2 hn2))
  rw [hk, w2] at w1
  simp only [Prod.mk.injEq] at w1
  obtain ⟨rfl, rfl, w3, w4, -⟩ := w1
  have hpq := List.all_eq_true.1 hpieces (x0 / 8) (List.mem_range.2 (by omega))
  split at hpq
  swap
  · cases hpq
  rename_i g hg
  have hgx : (g, 4 * rr + x0 / 8) ∈ pieces.zipIdx := mem_zipIdx_of_getElem? hg
  have hgp : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  obtain ⟨-, -, -, u4, u5⟩ := uses hgx
  rw [show (4 * rr + x0 / 8) % 4 = x0 / 8 by omega] at u4 u5
  rw [U.seg] at hpq
  split at hpq
  swap
  · cases hpq
  rename_i a2 b2 c2 k1 k2 k3
  cases k3
  obtain ⟨k4, k5⟩ := of_decide_eq_true hpq
  have hpe : p' = if x0 % 2 = 0 then g.s0 else g.s1 := by
    rcases Nat.mod_two_eq_zero_or_one x0 with h | h
    · rw [ite_eq_left h]
      refine line_same V.mem (by rw [h, Nat.add_zero]; exact u4) rfl (by rw [V.seg, k1, k4])
    · rw [ite_eq_right (by omega)]
      refine line_same V.mem (by rw [h]; exact u5) rfl (by rw [V.seg, k2, k5])
  have HV : Here W t.1.val (8 + 4 * ((wp t - 8) / 4) + 2 * n) (x0 % 8 / 2) (tk W t i) u i' := ⟨V.cta, w3.symm, w4.symm, V.lt, V.past, v2.trans hT.symm⟩
  refine ⟨g, hgx, u, i', HV, V.pc.trans hpe, ?_⟩
  obtain ⟨m', y, ys', n1, n2, n3, n4, n5, n6⟩ := put_value V rfl
  obtain rfl : m' = 0 := by change m' < 1 at n1; omega
  have hfw : W.H.fp xw = piece k t.1 (Epi.plc 2 (2 * (x0 / 8) + x0 % 2) (wp u) (ln u) 0) 1 := by rw [fp_piece n4, show u.1.val = t.1.val from V.cta]; rfl
  have hoo : 38912 + 64 * ((wp t - 8) / 4) + 2 * x0 + n = Epi.plc 2 (2 * (x0 / 8) + x0 % 2) (wp u) (ln u) 0 := by change _ < _ + 1 at n3; omega
  have h9 := byte_read hrf (q := n) (q' := 0) (y := y) (by rw [hfp]; exact nth_piece hn2) (by rw [hfw, hoo]; exact nth_piece (w := 1) (j := 0) (by decide)) (by simp [Exec.wv, Exec.acc?, n4, Op.mapR]) (space_sm _ _) hM
  have L := last_at hgp
  have hpc' : g.stm ≤ W.pc u i' ∧ W.pc u i' < g.hi ∧ g.top (x0 % 2) < W.pc u i' := by
    have l1 := (L.alu _ (.head _)).2.2
    have l2 := (L.alu _ (.tail _ (.head _))).2.2
    have l3 := L.ord
    have l1 : g.p0 < g.stm := l1
    have l2 : g.p1 < g.stm := l2
    rw [V.pc, hpe]
    unfold Piece.top
    rcases Nat.mod_two_eq_zero_or_one x0 with h | h <;> rw [h] <;> simp only [ite_true, one_ne_zero, ite_false] <;> omega
  have hbig := biggest (W := W) (tells F) hgp (w := 8 + 4 * ((wp t - 8) / 4) + 2 * n) (b := 0) (e := x0 % 2) (by omega) (by decide) (Nat.mod_lt _ (by decide)) HV rfl hpc'.2.2 hpc'.2.1
  have hsw := sca_word hgp (Nat.mod_lt x0 (by decide)) hpe V.lt V.pc hbig.le n5
  rw [hsw] at n6
  have h254 := (scal_is hbig.le).2.2
  rw [hy0, ← n6]
  rw [← n6] at h254
  have e1 : bits y (8 * 0) 8 = y := by unfold bits; norm_num; omega
  rw [e1] at h9
  rw [← h9]
  unfold bits
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num <;> omega

/-- **Where a store of scales writes**: its lane's row's two bytes. -/
theorem sca_value (F : Finished W) {i u v : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, u) ∈ midL) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) (hv : (W.st t i).val (env k t) y.1 = some v) :
    v = C.buffer k.r k.r + scaB (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) (rk t) (96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t) 0 := by
  have ok := List.all_eq_true.1 scalesM_ok _ hx
  unfold midOk at ok
  simp only [Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq, List.all_eq_true, Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a1, -⟩, -⟩, a3⟩, a4⟩, a5⟩, a6⟩ := ok
  obtain ⟨tm, b1, b2⟩ := (Option.any_eq_true _ _).1 (a1 y hy).2
  obtain rfl := sameT_eq b2
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv' := rd_ok N.win N.lt32 N.on.2 b1
  rw [hv] at hv'
  have hs := List.all_eq_true.1 scale_terms _ hx
  simp only [Bool.and_eq_true] at hs
  obtain ⟨hs, hpath⟩ := hs
  obtain ⟨tu, c1, c2⟩ := (Option.any_eq_true _ _).1 hs
  rw [Bool.and_eq_true] at c2
  have h24 : 24 ≤ W.pc t i ∧ W.pc t i < 6503 := by omega
  have hwp : 8 ≤ wp t ∧ wp t < 16 := ⟨epi_warp hi hp (by omega), W.wp_lt t⟩
  obtain ⟨n, -, -, hkd, hsl, hb⟩ := first_task F.told hi hp hwp hpath
  have h284 : W.ρ t i 284 = wp t := (fit hi.le hp h24).1.base 284 rfl
  have hr0 := rank_num (W := W) (t := t) hi.le
  have hrow : firstRow (W.pc t i) ∈ [0, 32, 64] := by unfold firstRow; cases Nat.ble (W.pc t i) 4055 <;> cases Nat.ble (W.pc t i) 4601 <;> decide
  have hln := ln_lt t
  have hu := (W.way t).gave_raw (q := u) hi.le rfl (by change W.pc t i < len; unfold len; omega) a3 a4 c1 c2.2
  rw [← strip_eval, sameT_eq c2.1, strip_eval] at hu
  simp only [Term.eval, tileM_is rfl hb, wordT_eval hrow h284 hwp (ln_num hi.le) hln, op_add, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)] at hu
  have hy192 : 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t < 192 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow; omega
  have hsc := scr_lt hy192
  generalize 96 * ((wp t - 8) / 4) + firstRow (W.pc t i) + ln t = Y at *
  have hbf : W.ρ t i 1036 = C.buffer k.r k.r := buf_at hi.le hp (by omega) (by change W.pc t i < 6503; omega)
  obtain ⟨-, h64, -⟩ := buf_room W W.set.gpu
  obtain ⟨z1, z2, z3, z4⟩ : W.ρ t i 144800 = (rowsS (W.ρ t i 27604 + 1)).1 ∧ W.ρ t i 144801 = (rowsS (W.ρ t i 27604 + 1)).2.1 ∧ (rowsS (W.ρ t i 27604 + 1)).1 ≤ 1870732032 ∧ (rowsS (W.ρ t i 27604 + 1)).2.1 ≤ 983040 := by
    rcases base_kind hi.le hp ⟨a5, a6⟩ with ⟨g1, g2, g3, -⟩ | ⟨g1, g2, g3, -⟩ <;> rcases hkd with g4 | ⟨g4, -⟩ <;> rw [g4] at g1 ⊢ <;> rw [g2, g3]
    · exact absurd g1 (by decide)
    · decide
    · decide
    · exact absurd g1 (by decide)
  have hA := adrM_is (c := u) hbf h64 z1 z3 z2 z4 rfl hsl hr0 (rk_lt t) (show W.ρ t i (ans u 0) = 256 * W.ρ t i 27612 + scr Y by change W.ρ t i (ans u 0) = _ at hu; rw [hu]; omega) (by omega)
  rw [Option.some.inj hv', hA, scaB]; omega

/-- **And whoever writes a scale there** has it from a lane that has the largest of the 32. -/
theorem scale_lane (F : Finished W) {c' n b s r y z h : Nat} (J : W.Tasked c' n (kindOf own false) b s) (h5 : W.Posted c' n 5 h) (hr : r < 2) (hy : y < h) (hy' : y < 192) (hz : z < 2) {g : Piece} (hg : pieces[pieceOf y]? = some g) :
    (∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w (buf k (scaleIn own b s r y z))) ∧ ∀ w, W.Mine w → W.H.Writes w → W.H.In w (buf k (scaleIn own b s r y z)) →
      ∃ u i, Here W (ld c' + r) (8 + 4 * (y / 96) + 2 * z) (y % 8 / 2) n u i ∧ W.pc u i = (if y % 2 = 0 then g.s0 else g.s1) ∧ LeavesAt W.X w (buf k (scaleIn own b s r y z)) (scaleOf (W.ρ u i (ans (g.top (y % 2)) 0))) := by
  have S := F.totals.toSums
  obtain ⟨hs, hb⟩ := slice_few F J
  simp only [Bool.false_eq_true, ite_false] at hs
  have hb6 : b < 640 := by unfold linesOf at hb; split at hb <;> omega
  have hk : kindOf own false = 1 ∨ kindOf own false = 3 ∧ b < 11 := by
    have := tasked_low J
    unfold Kinds at this; cases own <;> simp [kindOf] at this ⊢; omega
  rw [scale_in own hr hy' hz]
  have lines : ∀ {q u}, (q, u) ∈ midL → ∃ p rr, (q, p, rr) ∈ scaleL ∧ firstRow q = 32 * rr ∧ rr < 3 ∧ within path1 q = true ∧ 3437 ≤ q ∧ q < 5161 := fun {q u} h =>
    (by decide : ∀ x ∈ midL, ∃ y ∈ scaleL, x.1 = y.1 ∧ firstRow x.1 = 32 * y.2.2 ∧ y.2.2 < 3 ∧ within path1 x.1 = true ∧ 3437 ≤ x.1 ∧ x.1 < 5161) _ h |>.elim fun y ⟨h1, h2, h3⟩ => ⟨y.2.1, y.2.2, by obtain ⟨a, b, c⟩ := y; simp only at h2; subst h2; exact h1, h3⟩
  have task : ∀ {t : Thread k} {i u : Nat}, i < (W.runs t).length → W.Past t i → (W.pc t i, u) ∈ midL → 8 ≤ wp t ∧ wp t < 16 ∧ ∃ n1, W.rnd t i = n1 + 1 ∧ W.Tasked t.1 n1 (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) ∧ (W.ρ t i 27604 = 1 ∨ W.ρ t i 27604 = 3 ∧ W.ρ t i 27612 < 11) ∧ W.ρ t i 27676 < 24 ∧ W.ρ t i 27612 < 640 := fun {t i u} hi hp hl => by
    obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := lines hl
    have hw : 8 ≤ wp t := epi_warp hi hp (.inl (by omega))
    exact ⟨hw, W.wp_lt t, first_task F.told hi hp ⟨hw, W.wp_lt t⟩ h1⟩
  -- what a store there is
  have uni : ∀ w, W.Mine w → W.H.Writes w → W.H.In w (buf k (scaB (kindOf own false) b s r y z)) →
      ∃ u i, Here W (ld c' + r) (8 + 4 * (y / 96) + 2 * z) (y % 8 / 2) n u i ∧ W.pc u i = (if y % 2 = 0 then g.s0 else g.s1) ∧ LeavesAt W.X w (buf k (scaB (kindOf own false) b s r y z)) (scaleOf (W.ρ u i (ans (g.top (y % 2)) 0))) := by
    intro w mw hw hl
    have hR : Midway (scaB (kindOf own false) b s r y z) := by
      have := (mid_span hk hb6 hs hr hy').2 hz
      unfold Midway; split at this <;> omega
    obtain ⟨t, i, n1, kd1, b1, s1, y1, cp, P⟩ := mid_put F.told (mid_use F.told (fetches_all W) World.tails mw (.inr hw) hl hR) hw
    have hy1 : y1 < 192 := by have := P.row; have := P.warp; have : firstRow (W.pc t i) ≤ 64 := by { unfold firstRow; cases Nat.ble (W.pc t i) 4055 <;> cases Nat.ble (W.pc t i) 4601 <;> decide }; omega
    cases cp with
    | true =>
      exfalso
      obtain ⟨-, ⟨z1, hz1, e⟩, -⟩ := P.copy rfl
      exact (mid_inj P.kind hk P.tile hb6 P.slice hs (rk_lt t) hr hy1 hy').2.2 hz1 hz e.symm
    | false =>
      obtain ⟨⟨u0, hu0⟩, e4, ⟨z1, hz1, e3⟩, j0, a, L⟩ := P.store rfl
      obtain ⟨x0, x1, x2, x3, x4⟩ := (mid_inj hk P.kind hb6 P.tile hs P.slice hr (rk_lt t) hy' hy1).2.1 hz hz1 e3
      have d2 := P.task
      rw [← x0, ← x1, ← x2] at d2
      obtain ⟨p0, rr, hx, f1, f2, f3, f4, f5⟩ := lines hu0
      obtain ⟨y0, rfl⟩ := World.job_once F.uses S F.opened J d2 (kind_pos own false)
      have hct : t.1.val = ld c' + r := by rw [y0, x3]; unfold ld rk; omega
      have htk : tk W t i = n := by have := turn_tk P.lt.le P.warp.1 (.inl ⟨f4, f5⟩); have := P.turn; omega
      have hln := ln_lt t
      have hwp := P.warp
      -- the store's address
      obtain ⟨ad, zz, hld⟩ := mid_forms _ hu0
      have at_ : ∀ {m}, (W.H.fp w)[m]? = some (buf k (scaB (kindOf own false) b s r y z)) → ∃ (v : Nat), W.H.wv w = .num v ∧ ∃ u i, Here W (ld c' + r) (8 + 4 * (y / 96) + 2 * z) (y % 8 / 2) n u i ∧ W.pc u i = (if y % 2 = 0 then g.s0 else g.s1) ∧ bits v (8 * m) 8 = scaleOf (W.ρ u i (ans (g.top (y % 2)) 0)) := fun {m} hm => by
        obtain ⟨hm2, ⟨a1, A, l', ⟨z2, g1⟩, g2, g3, g4⟩, v, g5, g0, g6, u, i', H, g7, g8⟩ := copied_scale F L.ev hx rfl hm
        -- the byte's number in the word is the place's
        have hmz : m = z := by
          have e := sca_value F P.lt P.past hu0 (y := (a1, 2)) (by rw [g1]; exact .head _) g2
          have hroom := (mid_span P.kind P.tile P.slice (rk_lt t) hy1).2 hm2
          have h0 : ∀ y z, scaB kd1 b1 s1 (rk t) y z = scaB kd1 b1 s1 (rk t) y 0 + z := fun y z => by unfold scaB; omega
          obtain ⟨a', A', -, -, -, rfl⟩ := allocLoc_byte g3
          obtain ⟨q1, q2, q3⟩ : W.ρ t i 27604 = kd1 ∧ W.ρ t i 27612 = b1 ∧ W.ρ t i 27676 = s1 := by
            obtain ⟨-, -, n2, r1, r2, -⟩ := task P.lt P.past hu0
            obtain rfl : n2 = n := by have := P.turn; omega
            exact ⟨World.posted_one r2.1 P.task.1, World.posted_one r2.2.1 P.task.2.1, World.posted_one r2.2.2 P.task.2.2⟩
          rw [q1, q2, q3, ← e4] at e
          obtain ⟨h6, h7⟩ := (Addr.of g3).same W.set W.set.gpu (z := scaB kd1 b1 s1 (rk t) y1 0 + m) (by rw [e]; omega) (by rw [← h0]; split at hroom <;> unfold At.size <;> omega)
          rw [Job.byte_heap, h6, h7, e3, h0 y1 z1] at g4
          have h8 : scaB kd1 b1 s1 (rk t) y1 0 + z1 = scaB kd1 b1 s1 (rk t) y1 0 + m := by injection g4 with _ g4; injection g4
          have h9 : z = z1 := by rw [← x0, ← x1, ← x2, ← x3, ← x4] at e3; unfold scaB at e3; omega
          omega
        subst hmz
        have hidx : pieces[pieceOf y]? = some g0 := by
          have := List.mk_mem_zipIdx_iff_getElem?.1 g6
          rw [← this]; congr 1; unfold pieceOf; omega
        obtain rfl : g0 = g := Option.some.inj (hidx.symm.trans hg)
        rw [hct, htk, show 8 + 4 * ((wp t - 8) / 4) + 2 * m = 8 + 4 * (y / 96) + 2 * m by omega, show ln t % 8 = y % 8 by omega] at H
        rw [show ln t % 2 = y % 2 by omega] at g7 g8
        exact ⟨v, g5, u, i', H, g7, g8⟩
      obtain ⟨m0, hm0⟩ := List.mem_iff_getElem?.1 hl
      obtain ⟨v, e1, u, i', H, h6, h7⟩ := at_ hm0
      refine ⟨u, i', H, h6, hw, hl, fun m hm => ?_⟩
      obtain ⟨v', e1', u', i'', H', h6', h7'⟩ := at_ hm
      obtain ⟨rfl, rfl⟩ := Here.one_rec (List.mem_of_getElem? hg) (by split <;> [exact .inr (.inr (.inl rfl)); exact .inr (.inr (.inr rfl))]) H H' h6 h6'
      rw [e1']
      exact congrArg some h7'
  refine ⟨?_, uni⟩
  -- it is written
  obtain ⟨v, v1, v2, v3⟩ := W.thread (ld c' + r) (9 + 4 * (y / 96)) (y % 32) (by
    obtain ⟨us, is, J0⟩ := J.1
    have h1 := W.set.cta us; have h2 : us.1.val = ld c' := J0.2.2.2.1; unfold ld at h2 ⊢; omega) (by omega) (by omega)
  have hv : ld v.1 = ld c' := by rw [v1]; unfold ld; omega
  obtain ⟨i, a1, a2, a3, a4⟩ := scaler F J (rr := y % 96 / 32) (v := v) (by omega) hv h5 (by omega) (by omega)
  obtain ⟨u0, hu0, hfr⟩ : ∃ u0, (W.pc v i, u0) ∈ midL ∧ firstRow (W.pc v i) = 32 * (y % 96 / 32) := by
    rw [a3]
    exact (by decide : ∀ rr < 3, ∃ x ∈ midL, scaleStore rr = x.1 ∧ firstRow (scaleStore rr) = 32 * rr) _ (show y % 96 / 32 < 3 by omega) |>.elim fun x ⟨h1, h2, h3⟩ => ⟨x.2, by rw [h2]; exact h1, h3⟩
  obtain ⟨-, -, n1, b1, b2, -⟩ := task a1 a2 hu0
  obtain rfl : n1 = n := by omega
  have hu : ld c' = ld v.1 := hv.symm
  have hrk : rk v = r := by unfold rk; rw [v1]; unfold ld; omega
  obtain ⟨ad, zz, hld⟩ := mid_forms _ hu0
  have hrec := List.getElem?_eq_getElem a1
  have N0 := W.nx hrec
  obtain ⟨A, ys, hA, hys⟩ : ∃ A n, (W.st v i).val (env k v) ad = some A ∧ (W.st v i).val (env k v) zz = some n := by
    obtain ⟨told, pick, h⟩ := N0.step_of hld (done_valid F.told a1 (W.done_of F.runs v i))
    simp only [Instr.step] at h
    replace h := bind_iff.1 h; obtain ⟨A', h1, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
    replace h := bind_iff.1 h; obtain ⟨ys, h2, h⟩ := h
    simp only [List.mapM_cons, List.mapM_nil] at h2
    obtain ⟨n, h3, -⟩ := bind_iff.1 h2
    exact ⟨_, n, h1, h3⟩
  have e := sca_value F a1 a2 hu0 (y := (ad, 2)) (by rw [hld]; exact .head _) hA
  rw [← post_pair S J.1 b2.1 hu, ← post_pair S J.2.1 b2.2.1 hu, ← post_pair S J.2.2 b2.2.2 hu, hrk, hfr, v2, v3, show 96 * ((9 + 4 * (y / 96) - 8) / 4) + 32 * (y % 96 / 32) + y % 32 = y by omega] at e
  have h0 : ∀ z, scaB (kindOf own false) b s r y z = scaB (kindOf own false) b s r y 0 + z := fun z => by unfold scaB; omega
  have hroom := (mid_span hk hb6 hs hr hy').2 (show 1 < 2 by decide)
  have hby := W.set.bytes_buf v (q := k.r) (o := scaB (kindOf own false) b s r y 0) (w := 2) W.set.gpu (by rw [h0] at hroom; split at hroom <;> unfold At.size <;> omega) (by decide) (by decide) (by cases own <;> simp only [kindOf, Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, scaB_1, scaB_3] <;> omega)
  rw [e] at hA
  have hrc := N0.rec_st1 hld hA hby hys
  obtain ⟨w, hw⟩ := W.done_of F.runs v i ((own_of hrec).2 (by rw [hrc]; rfl) : ownAt W.X.all v i 0 0 = some (.acc _))
  refine ⟨w, ⟨v, by simp [Exec.thOf, hw]⟩, by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR], ?_⟩
  unfold Exec.In
  rw [fp_word W.set.gpu hw, h0]
  exact mem_word.2 ⟨z, hz, rfl⟩
end Lachesis.MegaMoeEightGpus.Num
