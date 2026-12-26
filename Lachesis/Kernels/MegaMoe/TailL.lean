import Kernels.MegaMoe.TailC
import Kernels.MegaMoe.TailW

/-! # What a lane loads of its row -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem ld_dsts : ∀ x ∈ lastLd, (Instr.dsts (line x.1).2).Nodup ∧ (Instr.dsts (line x.1).2).length = 4 := by decide +kernel
theorem copy_tabs : together 5454 = true ∧ together 5801 = true := by decide +kernel

namespace World
/-- **The copy of a round** is made by a mate at the same row. -/
theorem round_copy {t : Thread k} {i i0 : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h0 : i0 + 263 + (W.pc t i - 5806) = i) (hc : W.pc t i ∈ outLs) (R : RowWay W t i0 i) {u : Thread k} {j m : Nat} (hm : Mate u t) (hu : W.pc u j = 5507) (hj : j < (W.runs u).length) (hpu : W.Past u j) (h1 : i0 ≤ m) (h2 : m ≤ i0 + 257)
    (hn : trnL W u j = trnL W t m) : W.ρ u j 160416 = W.ρ t i 160416 := by
  obtain ⟨s1, s2, s3, s4, s5, s7, s8, s9⟩ := last_sole
  have p0 : W.pc t i0 = 5509 := R.first 0 (by omega) (by omega)
  have hr := (by decide : ∀ p ∈ outLs, 5806 < p ∧ p ≤ 5871) _ hc
  have hi0 : i0 < (W.runs t).length := by omega
  have x1 := (late_is (W := W) (t := t) (i := i0) hi0.le (hp.mono (by omega))).picked (by omega)
  obtain ⟨u', j', b1, b2, b3, b4, -, b6⟩ := chosen_at s1 s2 (by decide) (by decide) s5 s7 s8 k5486 (β := 1) (by decide) hi0 (hp.mono (by omega)) p0 (by omega)
  have c1 := b6 5801 copy_tabs.2 (.inr (by decide))
  have c2 := b6 5454 copy_tabs.1 (.inl (by decide))
  have c3 : trnL W t m = trnL W t i0 := cnt_same h1 fun a a1 a2 => by
    change W.pc t a ≠ _
    rcases Nat.lt_or_ge a (i0 + 78) with h3 | h3
    · have := R.first (a - i0) (by omega) (by omega); rw [show i0 + (a - i0) = a by omega] at this; omega
    · have := R.second (a - i0 - 78) (by omega) (by omega); rw [show i0 + 78 + (a - i0 - 78) = a by omega] at this; omega
  obtain ⟨rfl, rfl⟩ := late_lone (W := W) (t := u) (u := u') ⟨hm.1.trans b1.1.symm, hm.2.trans b1.2.symm⟩ (.inl rfl) hj b3 hpu b4 hu b2 (by rw [hn, c3]; exact c1.symm)
  obtain ⟨-, r1⟩ := row_is hj hpu (by omega)
  obtain ⟨-, r2⟩ := row_is hi0 (hp.mono (by omega)) (by omega)
  have r3 : W.ρ t i 160416 = W.ρ t i0 160416 := row_stays hi.le (by omega) fun a b c => by have := R.lines h0 hc b c; omega
  rw [r3]
  rw [hm.1, hm.2] at r1
  change cnt (W.st u) 5454 j = _ at c2
  omega

/-- **A byte that a lane loads of its row** is the one that the epilogue wrote. -/
theorem load_byte (hx : (k.prog d).Executes W.runs W.H) (TN : Totals W N) {t : Thread k} {m δ q b v row : Nat} (hm : m < (W.runs t).length) (hp : W.Past t (m + 1)) (hL : (W.pc t m, δ) ∈ lastLd) (hq : q < 4) (hb : b < 4)
    (hrow : ∀ {u : Thread k} {j : Nat}, Mate u t → W.pc u j = 5507 → j < (W.runs u).length → W.Past u j → trnL W u j = trnL W t m → W.ρ u j 160416 = row)
    (h : W.Wrote (MegaMoe.buf (300532992 + 4096 * row + (16 * ln t + δ + 4 * q + b))) v) : bits (W.ρ t (m + 1) (ans (W.pc t m) q)) (8 * b) 8 = v := by
  have hpi := hp.mono (Nat.le_succ m)
  have Rs := safe_results TN
  obtain ⟨ds, a, l1, l2, l3⟩ := lastLd_line hL
  have hr := (by decide : ∀ x ∈ lastLd, 5582 ≤ x.1 ∧ x.1 < 5802 ∧ x.2 ≤ 3584 ∧ x.2 % 16 = 0) _ hL
  dsimp only at hr
  obtain ⟨e1, -⟩ := slot_out hm hpi ⟨hr.1, hr.2.1⟩
  have hw8 := tail_warp hm hpi (by omega)
  have hw16 := W.wp_lt t
  have hln := ln_lt t
  have hs : trnL W t m % 2 < 2 := Nat.mod_lt _ (by decide)
  have va := val hm hpi rfl (by omega) _ _ l3 (fun h => by simp only [h _ (.head _)])
  rw [e1, sa_adr] at va
  obtain ⟨o, ho⟩ : ∃ o, lastAt (wp t) (trnL W t m % 2) + 16 * ln t + δ = o := ⟨_, rfl⟩
  rw [ho] at va
  have hob : o + 16 ≤ 65536 ∧ o % 16 = 0 := by unfold lastAt at ho; omega
  have hrc := List.getElem?_eq_getElem hm
  have N0 := W.nx hrc
  have hd : W.Done t m := hp m (Nat.lt_succ_self m)
  have hv := done_valid TN hm hd
  obtain ⟨v0, ls, x, pk, g1, g2, g3, g4⟩ := N0.rec_ld l1 hv
  rw [va] at g1; cases g1
  rw [l2, elems_own W.set (by decide) (show o + 4 * 4 ≤ smBytes by unfold smBytes; omega) (by decide) (by omega) (by decide)] at g2
  cases g2
  -- the event
  obtain ⟨r, hrv⟩ := hd ((own_of hrc).2 (by rw [g3]; simp only [List.getElem?_cons_zero, Option.bind_some, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_range hq, Option.map_some, Nat.zero_add]) : ownAt W.runs t m 0 q = some (.acc ⟨piece t.1 (o + 4 * q) 4, .read .weak .ret (x q)⟩))
  have hrd : W.H.Reads r := by simp [Exec.Reads, Exec.acc?, hrv, Op.reads, Op.mapR]
  have hfp : W.H.fp r = piece t.1 (o + 4 * q) 4 := by simp only [Exec.fp, hrv, Ev.fp]
  have hval : W.H.rv r = x q := by simp [Exec.rv, Exec.acc?, hrv, Op.rv?, Op.mapR]
  -- whose write each byte is
  have from_ : ∀ {w : W.E} {o' : Nat}, o' < 65536 → W.H.rf w (sm t.1 o') r → ∃ (u : Thread k) (j : Nat) (e0 r' : W.E), Mate u t ∧ W.pc u j = 5507 ∧ trnL W u j = trnL W t m ∧ W.H.ev e0 = .own u (u, j) 0 (.issue .bulkMb) ∧ Copies W u j e0 r' w := fun h1 h2 => by
    obtain ⟨u, j, e0, k1, k2, k3, k4, k5⟩ := last_from hx TN Rs hrv hL h1 h2
    obtain ⟨hw, -, hl1, -⟩ := W.ha.wf.rf_wf _ _ _ h2
    obtain ⟨r', k6⟩ := copies_at TN k4 k2 k5 hw hl1 h1
    exact ⟨u, j, e0, r', k1, k2, k3, k4, k6⟩
  have num : ∃ n, W.H.rv r = .num n := (W.ha.wf.rv_wf r hrd).number fun w l hrf => by
    obtain ⟨-, -, -, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
    unfold Exec.In at hl2; rw [hfp] at hl2
    obtain ⟨y, y1, rfl⟩ := List.mem_map.1 hl2
    rw [List.mem_range] at y1
    obtain ⟨u, j, e0, r', -, -, -, -, ⟨ls', v', k1, k2, k3⟩, ld', k4, -⟩ := from_ (by omega) hrf
    obtain ⟨n, hn⟩ := bytes_read TN (r := r') (by simp [Exec.Reads, Exec.acc?, k1, Op.reads]) fun l hl => by
      unfold Exec.In Exec.fp at hl; rw [k1] at hl
      obtain ⟨m', hm'⟩ := List.mem_iff_getElem?.1 (show l ∈ ls' from hl)
      have := (List.getElem?_eq_some_iff.1 hm').1
      rw [k3 m' (by omega)] at hm'; cases hm'
      exact .inl ⟨_, _, rfl⟩
    simp only [Exec.wv, k4, Exec.acc?] 
    rw [hn]; rfl
  have hat : (W.H.fp r)[b]? = some (sm t.1 (o + 4 * q + b)) := by rw [hfp]; unfold piece; rw [List.getElem?_map, List.getElem?_range hb]; rfl
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd (List.mem_of_getElem? hat)
  obtain ⟨u, j, e0, r', k1, k2, k3, k4, k5⟩ := from_ (by omega) hrf
  have k6 := hrow k1 k2 (ev_lt k4) (past_of k4) k3
  have k7 := copied_byte TN k4 k2 k5 (p := 16 * ln t + δ + 4 * q + b) (by omega) (by rw [k6]; exact h)
  obtain ⟨ld', k8, k9, k10⟩ := k5.writes
  have k11 := k10 (16 * ln t + δ + 4 * q + b) (by omega)
  rw [k1.1, k1.2, k3, show lastAt (wp t) (trnL W t m % 2) + (16 * ln t + δ + 4 * q + b) = o + 4 * q + b by omega] at k11
  have k12 := read_part hrf num (by rw [(home_sm W t.1 _).2.1]; rfl) hat (show (W.H.fp w)[_]? = _ by unfold Exec.fp; rw [k8]; exact k11) k7
  -- the register
  obtain ⟨n, hn⟩ := num
  rw [hn] at k12
  have hnd := ld_dsts _ hL
  rw [show line (W.pc t m) = _ from l1] at hnd
  obtain ⟨dq, hdq⟩ : ∃ dq, ds[q]? = some dq := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have h9 : (W.st t (m + 1)).regs dq = some ((x q).loaded 4 (pk q)) := by
    rw [g4]
    have := load_regs (fun j => (x j).loaded 4 (pk j)) ds 0 (W.st t m) hnd.1 q dq hdq
    rwa [Nat.zero_add] at this
  have hlt := (W.way t).pc_lt hm
  rw [ans_is W hm (by unfold ans; unfold len at hlt; change _ < _ at hlt; omega) (by unfold ans; omega), l1, show ans (W.pc t m) q - ans (W.pc t m) 0 = q by unfold ans; omega]
  change ((ds[q]?).bind (W.st t (m + 1)).regs).getD 0 |> fun y => bits y _ _ = v
  rw [hdq, Option.bind_some, h9, ← hval, hn]
  simp only [Option.getD_some, Val.loaded]
  simp only [Val.part, Option.some.injEq] at k12
  rw [← k12]
  simp only [bits]
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals (norm_num; try omega)

theorem ld_at : ∀ n < 8, (5632 + 21 * n, 512 * n) ∈ lastLd := by decide
/-- **A half that a lane loads** is a result of its row. -/
theorem load_half (hx : (k.prog d).Executes W.runs W.H) (TN : Totals W N) {t : Thread k} {i i0 n q g a : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h0 : i0 + 263 + (W.pc t i - 5806) = i) (hc : W.pc t i ∈ outLs) (R : RowWay W t i0 i) (hn : n < 8) (hq : q < 4) (hg : g < 2) (ha : a < 2 ^ 16)
    (h : ∀ b < 2, W.Wrote (MegaMoe.buf (300532992 + 4096 * W.ρ t i 160416 + 2 * (256 * n + 8 * ln t + 2 * q + g) + b)) (bits a (8 * b) 8)) : bits (W.ρ t (i0 + 262) (halfW (8 * n + 2 * q + g))) (16 * g) 16 = a := by
  have T := W.way t
  have hpc : W.pc t (i0 + 78 + (12 + 21 * n)) = 5632 + 21 * n := by have := R.second (12 + 21 * n) (by omega) (by omega); omega
  obtain ⟨m, hm⟩ : ∃ m, i0 + 78 + (12 + 21 * n) = m := ⟨_, rfl⟩
  rw [hm] at hpc
  refine two_bytes ha fun b hb => ?_
  have e : W.ρ t (i0 + 262) (halfW (8 * n + 2 * q + g)) = W.ρ t (m + 1) (ans (W.pc t m) q) := by
    unfold halfW
    rw [show (8 * n + 2 * q + g) / 8 = n by omega, show (8 * n + 2 * q + g) / 2 % 4 = q by omega, hpc]
    exact T.hold_ans (by omega) (by unfold len; omega) (by omega) (by omega) fun j j1 j2 => by
      have := R.second (j - i0 - 78) (by omega) (by omega)
      rw [show i0 + 78 + (j - i0 - 78) = j by omega] at this
      change W.pc t j ≠ _; omega
  rw [e]
  refine load_byte hx TN (δ := 512 * n) (row := W.ρ t i 160416) (by omega) (hp.mono (by omega)) (by rw [hpc]; exact ld_at n hn) hq (by omega) (fun hm hu hj hpu ht => round_copy hi hp h0 hc R hm hu hj hpu (by omega) (by omega) ht) ?_
  have := h b hb
  rwa [show 300532992 + 4096 * W.ρ t i 160416 + 2 * (256 * n + 8 * ln t + 2 * q + g) + b = 300532992 + 4096 * W.ρ t i 160416 + (16 * ln t + 512 * n + 4 * q + (2 * g + b)) by omega] at this
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.load_half
