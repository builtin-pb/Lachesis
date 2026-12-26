import Kernels.MegaMoe.NumN

/-! # What stands in the pool of scales between -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t : Thread k} {i : Nat}

/-- Which scale a loop loads: that of the row of its lane loop. -/
theorem sca_row (TN : Totals W N) {i v : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hbv : (W.pc t i, v) ∈ [(3598, 144546), (4234, 148384), (4873, 152224)]) {ds : List Nat} {a : Src Nat} (hl : line (W.pc t i) = (none, .ld .weak (.sp .shared) 2 ds a)) (hd : ds.length = 1) : W.ρ t i v < 40 ∧ (W.st t i).val (env k d t) a = some (sa (rk t) (27648 + 80 * ((wp t - 8) / 4) + 2 * W.ρ t i v)) := by
  have hb : W.pc t i ∈ [3598, 4234, 4873] := by
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hbv ⊢; omega
  have hx : (⟨a, 2, false, false⟩ : Tp) ∈ taps (line (W.pc t i)).2 := by rw [hl]; simp only [taps, hd]; exact .head _
  have hg := owed_all TN t i hi.le hp
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hr : 2836 ≤ W.pc t i ∧ W.pc t i < 5396 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  have hf := (fit hi.le hp (by omega)).1
  have e284 : W.ρ t i 284 = wp t := hf.base 284 rfl
  have hw : 8 ≤ W.ρ t i 284 ∧ W.ρ t i 284 < 16 := by rw [e284]; exact late_warp hi hp hr
  have h4 : W.ρ t i 4 = rk t * 2 ^ 24 := by rw [hf.base 4 rfl]; rfl
  obtain ⟨g1, -⟩ := World.wide facts_ok ranges_ok owed_ok hi.le hp hg
  have hs := starts_ok W t
  have fin : ∀ {tm : Term} {x : Nat}, rd (bankAt (W.pc t i)) a = some tm → tm.eval (W.ρ t i) = rk t * 2 ^ 24 + 1024 + (27648 + 80 * ((W.ρ t i 284 - 8) / 4) + 2 * x) → x ≤ 39 → x < 40 ∧ (W.st t i).val (env k d t) a = some (sa (rk t) (27648 + 80 * ((wp t - 8) / 4) + 2 * x)) := fun {tm x} h1 h2 h3 =>
    ⟨by omega, by rw [rd_ok N.win N.lt32 N.on.2 h1, h2, e284]; rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hbv
  rcases hb with h | h | h
  · obtain rfl : v = 144546 := by omega
    have h5 := List.all_eq_true.1 s3598_ok _ (h ▸ hx)
    rw [Bool.and_eq_true] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    obtain ⟨m, st⟩ := at_head W (q := 3590) hi.le h (by decide) (by decide +kernel) (by decide)
    obtain ⟨a1, a2, a3⟩ := loop3590 (i := i - (3598 - 3590)) (by omega) (hp.mono (Nat.sub_le ..)) m
    rw [← st 144545 (.inl (by decide)), ← st 144546 (.inl (by decide)), ← st 284 (.inr (by decide)), ← st 4 (.inr (by decide)), h4] at a3
    rw [← st 144546 (.inl (by decide))] at a1
    refine fin (x := W.ρ t i 144546) (by rw [h]; exact h1) ?_ a1
    have := rk_lt t
    rw [← strip_eval, sameT_eq h2, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, a3]; omega
  · obtain rfl : v = 148384 := by omega
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 sca_ok (4234, 148384) (by find)) _ (h ▸ hx)
    rw [Bool.and_eq_true] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    have h3 : W.ρ t i 148384 ≤ 39 := (inIv_zero hs (g1 (148384, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    exact fin (by rw [h]; exact h1) (by rw [← strip_eval, sameT_eq h2]; exact sca_eval hw (rk_lt t) h4 h3) h3
  · obtain rfl : v = 152224 := by omega
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 sca_ok (4873, 152224) (by find)) _ (h ▸ hx)
    rw [Bool.and_eq_true] at h5
    obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 h5.2
    have h3 : W.ρ t i 152224 ≤ 39 := (inIv_zero hs (g1 (152224, ⟨0, 0, 39, 1, 0⟩) (List.mem_append_left _ (by unfold ranges; find))) rfl).2.1
    exact fin (by rw [h]; exact h1) (by rw [← strip_eval, sameT_eq h2]; exact sca_eval hw (rk_lt t) h4 h3) h3


/-- What a store to the device's memory leaves in a byte, by its operands. -/
theorem gst_value {w : Nat} {a : Src Nat} {xs : List (Src Nat)} {x : W.E} {n : Nat} {l : Loc} {A : Nat} (h0 : 0 < w) (hof : W.Of x t i) (hw : W.H.Writes x) (hl : line (W.pc t i) = (none, .st .weak (.sp .global) w a xs)) (ha : (W.st t i).val (env k d t) a = some A) (hn : (W.H.fp x)[n]? = some l) :
    ∃ (m : Nat) (ys : List Nat), m < xs.length ∧ n < w ∧ k.allocLoc 1 (A + m * w + n) = some l ∧ xs.mapM ((W.st t i).val (env k d t)) = some ys ∧ W.H.wv x = .num (ys.getD m 0 % 2 ^ (8 * w)) := by
  have hin : W.H.In x l := List.mem_of_getElem? hn
  obtain ⟨i0, j0, y0, h1, h2⟩ := id hof
  have hi := own_lt h1
  have hr := List.getElem?_eq_getElem hi
  have hf := gst_good hof hl hin hr
  have hv := good_valid hr hf
  obtain ⟨told, pick, h⟩ := (W.nx hr).step_of hl hv
  simp only [Instr.step] at h
  replace h := bind_iff.1 h; obtain ⟨A', b1, h⟩ := h
  rw [ha] at b1; cases b1
  replace h := bind_iff.1 h; obtain ⟨ls, b2, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨ys, b3, h⟩ := h
  have hrc := (Prod.mk.inj (Option.some.inj h)).1
  have hx : W.H.ev x = .own t (t, i) j0 y0 := by
    rcases h2 with rfl | h2
    · exact h1
    · exfalso
      obtain ⟨b, hb⟩ : ∃ b, W.H.ev x = .unit i0 b := by
        unfold Exec.issueOf at h2; split at h2
        · rename_i b hb; cases h2; exact ⟨b, hb⟩
        · cases h2
      obtain ⟨t', n', u', j', rc', b0, x', c1, c2, c3, -⟩ := unit_pos hb
      rw [h1] at c3; cases c3
      obtain rfl := Option.some.inj (hr.symm.trans c1)
      rw [← hrc] at c2; simp at c2
  obtain ⟨i', m, rc, g1, g2, g3⟩ := own_pos hx
  cases g1
  obtain rfl := Option.some.inj (hr.symm.trans g2)
  rw [← hrc] at g3
  obtain ⟨st, g4, g5⟩ := Option.bind_eq_some_iff.1 g3
  have hj0 : j0 = 0 := by have := (List.getElem?_eq_some_iff.1 g4).1; simpa using this
  subst hj0
  obtain rfl := Option.some.inj g4
  rw [List.getElem?_map, Option.map_eq_some_iff] at g5
  obtain ⟨⟨fp, z⟩, g6, rfl⟩ := g5
  obtain ⟨g7, g8⟩ := List.getElem?_zip_eq_some.1 g6
  have hfp : W.H.fp x = fp := by simp only [Exec.fp, hx]; rfl
  rw [hfp] at hn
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
  exact ⟨m, ys, hm, hnw, g12, b3, by simp [Exec.wv, Exec.acc?, hx, Op.mapR, List.getD_eq_getElem?_getD, g8]⟩

/-- The loops' lines: the store, the load seven lines before, the head, the lane's row, and the round. -/
def scaleL : List (Nat × Nat × Nat × Nat × Nat) := [(3605, 3598, 3590, 144546, 0), (4241, 4234, 4223, 148384, 1), (4880, 4873, 4862, 152224, 2)]
theorem scale_text : (scaleL.all fun (q, p, H, v, rr) => scaG.any (fun x => decide (x = (q, 40 * rr, v))) && useL.any (fun x => decide (x = (p, 3, 0))) && Nat.beq (headOf q) H && Nat.beq (headOf p) H && Nat.beq q (p + 7) && Nat.blt H p &&
    (match line q with | (none, .st .weak (.sp .global) 2 _ [z]) => (match rd (bankAt q) z with | some u => sameT (strip u) (a0 p) | none => false) | _ => false) && (match line p with | (none, .ld .weak (.sp .shared) 2 [_] _) => true | _ => false) &&
    (List.range 5).all fun q' => match pieces[5 * rr + q']? with
    | some g => (match tab segT g.s0, tab segT g.s1, tab segT p with | some a, some b, some c => decide (a = c - 1 ∧ b = c - 1) | _, _, _ => false) | none => false) = true := by decide +kernel
theorem who_scale : ((List.range 2).all fun h => (List.range 40).all fun x0 => (List.range 2).all fun z => decide (who false (27648 + 80 * h + 2 * x0 + z) = (2, 2 * (x0 / 8) + x0 % 2, 8 + 4 * h + 2 * z, x0 % 8 / 2, 0))) = true := by decide +kernel

/-- **A byte that a loop brings to the pool of scales between** is the scale of a row, as a lane has reckoned it in this task. -/
theorem copied_scale (TN : Totals W N) (late : OldFirst W) {w : W.E} {n q p H vr rr : Nat} {l : Loc} (hw : W.H.Writes w) (hof : W.Of w t i) (hx : (q, p, H, vr, rr) ∈ scaleL) (hq : W.pc t i = q) (hn : (W.H.fp w)[n]? = some l) :
    ∃ v, W.H.wv w = .num v ∧ ∃ x0 < 40, ∃ z < 2, k.allocLoc 1 (bufA k + scaB (W.ρ t i 23468) (W.ρ t i 23532) (rk t) (120 * ((wp t - 8) / 4) + 40 * rr + x0) z) = some l ∧ ∃ g, (g, 5 * rr + x0 / 8) ∈ pieces.zipIdx ∧
      ∃ u i', Here W t.1.val (8 + 4 * ((wp t - 8) / 4) + 2 * z) (x0 % 8 / 2) (tk W t i) u i' ∧ W.pc u i' = (if x0 % 2 = 0 then g.s0 else g.s1) ∧ bits v (8 * n) 8 = scaleOf (W.ρ u i' (ans (g.top (x0 % 2)) 0)) := by
  obtain ⟨i0, j0, y0, h1, h2⟩ := id hof
  have hi := own_lt h1
  have hp := past_of h1
  have T := W.way t
  have ht := List.all_eq_true.1 scale_text _ hx
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, Nat.beq_eq, blt_dec] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hsg, rfl⟩, _, hu, rfl⟩, hHq⟩, hHp⟩, hqp⟩, hH⟩, hlq⟩, hlp⟩, hpieces⟩ := ht
  have small : ∀ y ∈ scaleL, 3000 < y.2.2.1 ∧ y.1 < 4900 ∧ (y.2.1, y.2.2.2.1) ∈ [(3598, 144546), (4234, 148384), (4873, 152224)] ∧ 100000 ≤ y.2.2.2.1 := by decide
  obtain ⟨hs1, hs2, hsv, hsv'⟩ := small _ hx
  dsimp only at hs1 hs2 hsv hsv'
  have hqlen : q < len := by unfold len; omega
  -- the store's place and number
  obtain ⟨a, z, hln, x0, hx0, hxv, -, hva⟩ := scale_at TN hi hp hsg hq
  obtain ⟨m, ys, m1, m2, m3, m4, m5⟩ := gst_value (by decide) hof hw hln hva hn
  obtain rfl : m = 0 := by simpa using m1
  rw [Nat.zero_mul, Nat.add_zero] at m3
  -- the load, seven lines before
  obtain ⟨s1, s2⟩ := T.stretch hi.le hq hqlen
  rw [hHq] at s1 s2
  have s2 : ∀ m ≤ q - H, W.pc t (i - m) = q - m := s2
  obtain ⟨j, hj⟩ : ∃ j, i = j + 7 := ⟨i - 7, by omega⟩
  have hjp : W.pc t j = p := by have := s2 7 (by omega); rw [show i - 7 = j by omega] at this; omega
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono (by omega)
  have mid : ∀ m, j ≤ m → m < i → p ≤ W.pc t m ∧ W.pc t m < q := fun m a b => by have := s2 (i - m) (by omega); rw [show i - (i - m) = m by omega] at this; omega
  have hans : W.ρ t i (ans p 0) = W.ρ t (j + 1) (ans p 0) := T.hold_ans (by decide) (by omega) (by omega) hi.le fun m a b => by have := s2 (i - m) (by omega); rw [show i - (i - m) = m by omega] at this; change W.pc t m ≠ p; omega
  have hvr : W.ρ t i vr = W.ρ t j vr := by
    obtain ⟨-, e1⟩ := at_head W (q := H) hi.le hq hqlen hHq (by omega)
    obtain ⟨-, e2⟩ := at_head W (q := H) hjl.le hjp (by omega) hHp hH
    rw [e1 vr (.inl hsv'), e2 vr (.inl hsv'), show i - (q - H) = j - (p - H) by omega]
  have hT : tk W t i = tk W t j := cntL_flat (by omega) fun m a b h3 => by
    have := (mid m a b).2
    have := (by decide : ∀ q ∈ barLs 2, 4902 < q) _ h3; change 4902 < W.pc t m at this; omega
  -- its number
  split at hlp
  swap
  · cases hlp
  rename_i a' ds' heq
  obtain ⟨r1, r2⟩ := sca_row TN (v := vr) hjl (hpj.mono (Nat.le_succ j)) (by rw [hjp]; exact hsv) ((congrArg line hjp).trans heq) rfl
  obtain ⟨x1, -, -, hadr, hval⟩ := load_value TN hu (.inr (.inl rfl)) hjl hpj hjp
  rw [← hvr, ← hxv] at r2
  have hadr := hadr rfl _ _ _ heq r2 (by omega) (by have := W.wp_lt t; omega)
  obtain ⟨ev, v0, z0, hev, hreg⟩ := hval 0 (by decide)
  rw [hadr] at hev
  have hofe : W.Of ev t j := ⟨ev, 0, _, hev, .inl rfl⟩
  have hrd : W.H.Reads ev := by simp [Exec.Reads, Exec.acc?, hev, Op.mapR, Op.reads]
  have hrv : W.H.rv ev = v0 := by simp [Exec.rv, Exec.acc?, hev, Op.mapR, Op.rv?]
  have hfp : W.H.fp ev = piece t.1 (27648 + 80 * ((wp t - 8) / 4) + 2 * x0) 2 := by simp only [Exec.fp, hev, Ev.fp]; rfl
  have wh : (wp t - 8) / 4 < 2 := by have := W.wp_lt t; omega
  have use : ∀ b < 2, ∃ a, Epi.Use W t.1 (27648 + 80 * ((wp t - 8) / 4) + 2 * x0 + b) ev t j p 3 0 a := fun b hb => by
    refine use_here TN hu hjp hjl hofe (.inl hrd) ?_ (.inl (by omega))
    unfold Exec.In; rw [hfp]; exact mem_piece.2 ⟨rfl, by omega, by omega⟩
  obtain ⟨M, hM⟩ : ∃ M, W.H.rv ev = .num M := read_number TN late hrd fun l' hl' => by
    unfold Exec.In at hl'; rw [hfp] at hl'
    unfold piece at hl'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl'
    obtain ⟨a, U⟩ := use b (List.mem_range.1 hb)
    exact ⟨_, _, _, _, _, _, _, _, rfl, U, rfl⟩
  -- the number stored is the number loaded
  have hy0 : ys.getD 0 0 = M % 2 ^ 16 := by
    have hln' : line q = (none, .st .weak (.sp .global) 2 a [z]) := (congrArg line hq).symm.trans hln
    split at hlq
    · rename_i a'' z'' h9
      rw [hln'] at h9; cases h9
      split at hlq
      · rename_i u hu'
        have N0 := W.nx (List.getElem?_eq_getElem hi)
        have r0 := rd_ok N0.win N0.lt32 N0.on.2 (a := z) (by rw [show (W.st t i).pc = q from hq]; exact hu')
        rw [← strip_eval, sameT_eq hlq] at r0
        simp only [List.mapM_cons, List.mapM_nil, r0, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at m4
        subst m4
        rw [List.getD_cons_zero]
        show W.ρ t i (ans p 0) = _
        rw [hans, hreg, ← hrv, hM]; rfl
      · cases hlq
    · cases hlq
  refine ⟨_, m5, x0, hx0, n, m2, by rw [← m3]; congr 1; unfold scaB; omega, ?_⟩
  -- the lane that stored it
  obtain ⟨a1, U⟩ := use n m2
  obtain ⟨xw, hrf⟩ := W.ha.wf.rf_total ev _ hrd U.on
  obtain ⟨u, i', p', kd', r', V, v1, v2⟩ := source TN late U rfl hrf
  have hk : two kd' = false := (V.one_kind U v2).1.trans rfl
  have hk7 : kd' < 7 := (by decide : ∀ kd < 8, puts kd = true → kd < 7) _ V.kind.1 v1
  obtain ⟨n', w1⟩ := (V.tells hk7).1 v1
  have w2 := of_decide_eq_true (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 who_scale _ (List.mem_range.2 wh)) _ (List.mem_range.2 hx0)) _ (List.mem_range.2 m2))
  rw [hk, w2] at w1
  simp only [Prod.mk.injEq] at w1
  obtain ⟨rfl, rfl, w3, w4, -⟩ := w1
  have hpq := List.all_eq_true.1 hpieces (x0 / 8) (List.mem_range.2 (by omega))
  split at hpq
  swap
  · cases hpq
  rename_i g hg
  have hgx : (g, 5 * rr + x0 / 8) ∈ pieces.zipIdx := mem_zipIdx_of_getElem? hg
  have hgp : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  obtain ⟨-, -, -, u4, u5⟩ := uses hgx
  rw [show (5 * rr + x0 / 8) % 5 = x0 / 8 by omega] at u4 u5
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
  have hfw : W.H.fp xw = piece t.1 (Epi.plc 2 (2 * (x0 / 8) + x0 % 2) (wp u) (ln u) 0 0) 1 := by simp only [Exec.fp, n4, Ev.fp]; rw [show u.1.val = t.1.val from V.cta]; rfl
  have hoo : 27648 + 80 * ((wp t - 8) / 4) + 2 * x0 + n = Epi.plc 2 (2 * (x0 / 8) + x0 % 2) (wp u) (ln u) 0 0 := by change _ < _ + 1 at n3; omega
  have h9 := byte_read hrf (q := n) (q' := 0) (y := y) (by rw [hfp]; exact piece_at m2) (by rw [hfw, hoo]; exact piece_at (w := 1) (j := 0) (by decide)) (by simp [Exec.wv, Exec.acc?, n4, Op.mapR]) (space_sm _ _) hM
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
  have hbig := biggest (W := W) TN late hgx (w := 8 + 4 * ((wp t - 8) / 4) + 2 * n) (b := 0) (e := x0 % 2) (by omega) (by decide) (Nat.mod_lt _ (by decide)) HV rfl hpc'.2.2 hpc'.2.1
  have hsw := sca_word hgp (Nat.mod_lt x0 (by decide)) hpe V.lt V.pc hbig.le n5
  rw [hsw] at n6
  have h254 := (scal_is hbig.le).2
  rw [hy0, ← n6]
  rw [← n6] at h254
  have e1 : bits y (8 * 0) 8 = y := by unfold bits; norm_num; omega
  rw [e1] at h9
  rw [← h9]
  unfold bits
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> norm_num <;> omega
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.copied_scale
