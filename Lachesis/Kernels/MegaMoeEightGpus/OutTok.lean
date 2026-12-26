import Kernels.MegaMoeEightGpus.Late
import Kernels.MegaMoeEightGpus.Told4
import Kernels.MegaMoeEightGpus.FarewellPoll

/-!
# The last loop's row: its experts, and their ranks' word

Lanes 0 to 5 of a warp each look up one of the row's six experts, line 5842, among the rank's own tokens. Where there is one, the lane waits until that expert's rank has said that its products are in our buffer, line 5857. So the ballot is the row's experts, and whoever is past the warp's barrier behind comes after all these waits. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem d279 : domOk 279 [(280, 6502)] = true := by decide +kernel
theorem p5858 : ∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5836, 0), (5836, 5859, 1), (5859, 6483, 0), (6492, 6502, 0)]) [(5835, 1), (5858, -1)] q = true := tab_ok (by decide +kernel)
theorem tab_past {p : Nat} (h1 : 5859 ≤ p) (h2 : p < 6483) : tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5836, 0), (5836, 5859, 1), (5859, 6483, 0), (6492, 6502, 0)] p = some 0 := by
  have : ((List.range 624).all fun j => decide (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5836, 0), (5836, 5859, 1), (5859, 6483, 0), (6492, 6502, 0)] (5859 + j) = some 0)) = true := by decide +kernel
  have := List.all_eq_true.1 this (p - 5859) (List.mem_range.2 (by omega))
  rwa [show 5859 + (p - 5859) = p by omega, decide_eq_true_eq] at this
theorem d5846 : domOk 5846 [(5847, 6483)] = true := by decide +kernel
theorem row_together : together 5835 = true ∧ together 5846 = true ∧ syncLs [5858] = true := by decide +kernel
theorem heads5843 : ((List.range 15).all fun j => Nat.beq (headOf (5843 + j)) 5843) = true := by decide +kernel
theorem wait279 : line 279 = (none, .asyncWait .grid) := by decide +kernel
/-- The address of a row's expert, by its place. -/
def tokT : Term := .disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.ternary (.madLo 32) (.binary (.shr 32 false) (.var 164000) (.lit 1)) (.lit 6) (.unary .mov (.var 2))) (.lit 8))) 64 293183232
theorem tok_line : line 5842 = (none, .ld .weak (.sp .global) 4 [5189] (.disp 5192 64 293183232)) ∧ rd (bankAt 5842) (.disp 5192 64 293183232) = some tokT ∧ headOf 5842 = 5835 ∧ (164256, some (Term.var 46836)) ∈ edge 5842 5843 := by decide +kernel
/-- Whether a lane has an expert: it is one of the first six, and what it holds is no -1. -/
def hasT : Term := .binary (.and 1) (.binary (.setp .lt 32 false) (.unary .mov (.var 2)) (.lit 6)) saysT
def backAt : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.shl 64) (.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 164256) (.lit 2863311531)) (.lit 5))) (.lit 0) hasT) (.lit 3))) (.lit 128)) 64 0
theorem back_line : line 5857 = (none, .spin (.strong .acquire .sys) (.sp .global) 8 5206 (.disp 5204 64 0) [(.setp .ne 64 false, 5207, [.reg 5206, .imm 0])] 5207 true) ∧ rd (bankAt 5857) (.disp 5204 64 0) = some backAt ∧ headOf 5857 = 5843 ∧ headOf 5856 = 5843 ∧ predT 5858 = [5856, 5857] ∧
    line 5856 = (some (5205, true), .bra 5858) ∧ look (bankAt 5856) 5205 = some (.unary (.not 1) hasT) := by decide +kernel

/-- What `setp.gt.s32 x, -1` says of an expert's number, or of none. -/
theorem says_num : (∀ x < 384, AluOp.apply (.setp .gt 32 true) [x, 4294967295] = 1) ∧ AluOp.apply (.setp .gt 32 true) [(2 ^ 64 - 1) % 2 ^ 32, 4294967295] = 0 := by decide +kernel
theorem says_expert {x : Nat} (hx : x < 384 ∨ x = 2 ^ 64 - 1) : AluOp.apply (.setp .gt 32 true) [x % 2 ^ 32, 4294967295] = if x < 384 then 1 else 0 := by
  rcases hx with hx | rfl
  · rw [ite_eq_left hx, Nat.mod_eq_of_lt (by omega)]; exact says_num.1 _ hx
  · rw [says_num.2]; exact (ite_eq_right (by norm_num)).symm
theorem has_num : AluOp.apply (.and 1) [1, 1] = 1 ∧ AluOp.apply (.not 1) [1] = 0 := by decide +kernel
theorem expert_num {B h l : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hh : h < 4096) (hl : l < 6) : (((B + (h % 2 ^ 32 / 2 ^ 1 * 6 + l) % 2 ^ 32 % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64) + 293183232) % 2 ^ 64 = B + (293183232 + 8 * (6 * (h / 2) + l)) := by
  rw [show (h % 2 ^ 32 / 2 ^ 1 * 6 + l) % 2 ^ 32 % 2 ^ 32 = 6 * (h / 2) + l by omega, show 8 % 2 ^ 32 = 8 by decide]; omega
theorem over48 : ∀ x < 384, x % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 5 = x / 48 := by decide +kernel
theorem ready_num {B x : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hx : x < 384) : (((B + x % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 5 % 2 ^ 32 % 2 ^ 64 * 2 ^ 3 % 2 ^ 64) % 2 ^ 64 + 128) % 2 ^ 64 + 0) % 2 ^ 64 = B + (128 + 8 * (x / 48)) := by
  rw [over48 x hx]; omega

/-- `backAt`, of the rank's number. -/
def backTo (T : Term) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.shl 64) T (.lit 3))) (.lit 128)) 64 0
theorem has_eval {ρ : Valuation} {x : Nat} (h1 : ρ 2 < 6) (h2 : ρ 164256 = x) (hx : x < 384) : hasT.eval ρ = 1 := by
  simp only [hasT, saysT, Term.eval, op_mov, op_lt, h2, says_num.1 x hx]
  rw [ite_eq_left (by omega)]; exact has_num.1
theorem backAt_eval {ρ : Valuation} {B x : Nat} (h64 : B + 3699186432 ≤ 2 ^ 64) (hx : x < 384) (h1 : ρ 1036 = B) (h2 : ρ 164256 = x) (h3 : hasT.eval ρ = 1) : backAt.eval ρ = B + (128 + 8 * (x / 48)) := by
  have e1 : (Term.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 164256) (.lit 2863311531)) (.lit 5))) (.lit 0) hasT).eval ρ = x % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 5 % 2 ^ 32 % 2 ^ 64 := by
    have e5 : (Term.lit 5).eval ρ = 5 := rfl
    have e7 : (Term.lit 2863311531).eval ρ = 2863311531 := rfl
    have e8 : (Term.var 164256).eval ρ = x := h2
    rw [Term.eval, h3, op_sel, ite_eq_right Nat.one_ne_zero, Term.eval, op_cvt, Term.eval, e5, op_shr _ _ _ (show 5 ≤ 32 by decide) (show 5 < 2 ^ 32 by decide), Term.eval, e7, e8, op_hi]
  have e2 : backAt = backTo (.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 164256) (.lit 2863311531)) (.lit 5))) (.lit 0) hasT) := rfl
  rw [e2]
  generalize Term.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.var 164256) (.lit 2863311531)) (.lit 5))) (.lit 0) hasT = T at e1
  rw [backTo, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_add, op_shl _ _ _ (show 3 ≤ 64 by decide) (show 3 < 2 ^ 32 by decide), h1, e1]
  exact ready_num h64 hx

/-- A wait for asynchronous operations or launches records itself. -/
theorem wait_rec {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} {d : AsyncWait} (N : Nx e ρ s r s') (hl : line s.pc = (none, .asyncWait d)) : r = ⟨[[.asyncWait d]], []⟩ := by
  have h : ∀ told pick, (Instr.asyncWait d : Instr Nat).step e s told pick = some (⟨[[.asyncWait d]], []⟩, s.adv) := fun told pick => by simp only [Instr.step]; rfl
  obtain ⟨told, pick, hs⟩ := N.step_of hl (N.takes (N.valid_of hl (h ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all)))
  rw [h] at hs
  exact (Prod.mk.inj (Option.some.inj hs)).1.symm

namespace World
/-- **Behind line 279 a thread is past its wait for the writer.** -/
theorem past_wait {e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (h : 279 < W.pc t i ∧ W.pc t i < 6502) : PastWait W e := by
  have T := W.way t
  have hi := ev_lt he
  obtain ⟨i0, h1, h2, -⟩ := T.since_dom d279 hi.le (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by change W.pc t i < tlen; unfold tlen; omega)
  have hi0 : i0 < (W.runs t).length := by omega
  have N := W.nx (List.getElem?_eq_getElem hi0)
  have hl : line (W.st t i0).pc = (none, .asyncWait .grid) := (congrArg line h2).trans wait279
  have hr : (W.runs t)[i0] = ⟨[[.asyncWait .grid]], []⟩ := wait_rec N hl
  obtain ⟨w, hw⟩ := there hi0 (past_of he i0 h1) hr
  exact ⟨w, t, i0, 0, hw, .inl (po hw he (.inl h1))⟩

/-- **The experts' lookup**: which place a lane asks for, and what it is told. -/
theorem expert_low (K : Experts W) {u : Thread k} {m : Nat} (hm : m < (W.runs u).length) (hp : W.Past u (m + 1)) (hpc : W.pc u m = 5842) :
    ln u < 6 ∧ W.ρ u (m + 1) 46836 = C.expert k.j k.r (W.ρ u m 164000 / 2) (ln u) % 2 ^ 32 := by
  have hpi := hp.mono (Nat.le_succ m)
  obtain ⟨l1, l2, l3, -⟩ := tok_line
  obtain ⟨-, -, -, -, ⟨a4, a5⟩, a6⟩ := ballot_tabs
  have hln : ln u < 6 := by
    have := passed_br hm.le hpc (by decide) a6 (by decide) a4 a5 (by decide) (by decide)
    simp only [Term.eval, op_mov, op_gt, ln_num hm.le] at this
    have := ite01 this; have := ln_lt u; omega
  refine ⟨hln, ?_⟩
  obtain ⟨-, -, hh, -⟩ := half_is hm.le hpi (by omega)
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  obtain ⟨h64, -⟩ := W.set.buf_low W.set.gpu
  have N := W.nx (List.getElem?_eq_getElem hm)
  have hva : (W.st u m).val (env k u) (.disp 5192 64 293183232) = some (C.buffer k.r k.r + (At.expert + 8 * (6 * (W.ρ u m 164000 / 2) + ln u))) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st u m).pc = 5842 from hpc]; exact l2), tokT, show (293183232 : Int) = ((293183232 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, op_add, op_mad, op_wide32, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), buf_at hm.le hpi (by omega) (by unfold tlen; omega), ln_num hm.le]
    exact congrArg some (expert_num h64 (by omega) hln)
  have hx : 6 * (W.ρ u m 164000 / 2) + ln u < 6 * k.rows := by omega
  have hby := W.set.bytes_buf u (q := k.r) (o := At.expert + 8 * (6 * (W.ρ u m 164000 / 2) + ln u)) (w := 4) W.set.gpu (by simp only [At.size, At.expert]; omega) (by decide) (by decide) (by simp only [At.expert]; omega)
  obtain ⟨v, pk, h1, h2⟩ := N.rec_ld1 ((congrArg line hpc).trans l1) hva hby
  obtain ⟨ev, hev⟩ := there hm (hp m (Nat.lt_succ_self m)) h1
  have h3 := K hev (by omega) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads]) hx (.inl rfl) (fp_word W.set.gpu hev)
  have h4 : W.H.rv ev = v := by simp [Exec.rv, Exec.acc?, hev, Op.rv?, Op.mapR]
  rw [ans_is W hm (by decide) (by rw [hpc]; decide), hpc, l1]
  change ((W.st u (m + 1)).regs 5189).getD 0 = _
  rw [h2, ← h4, h3]
  simp only [Val.loaded, expertAt, Option.getD_some, show (6 * (W.ρ u m 164000 / 2) + ln u) / 6 = W.ρ u m 164000 / 2 by omega, show (6 * (W.ρ u m 164000 / 2) + ln u) % 6 = ln u by omega]
  norm_num

/-- The half row changes at the loop's head alone. -/
theorem own_head' {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : W.ρ t (i + 1) 164000 ≠ W.ρ t i 164000) : W.pc t (i + 1) = 5835 := by
  by_contra hne
  refine h ((W.way t).keep hi (by have := (W.way t).pc_lt hi; unfold ans; unfold len at this; omega) ?_)
  by_contra ho
  have ho := Bool.eq_true_of_not_eq_false ho
  rcases (W.way t).goes hi with h1 | ⟨h1, -⟩
  · rw [(W.way t).ownBy_end h1] at ho; cases ho
  · have hl := (((W.way t).nx hi).on.1.next h1).2.1
    have := List.all_eq_true.1 own5835 _ (List.mem_range.2 hl)
    rw [ho] at this; exact hne (by simpa using this)

/-- What a lane of the first six holds behind its lookup. -/
theorem held_expert (K : Experts W) {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (h : 5843 ≤ W.pc u i ∧ W.pc u i < 5858) (hl : ln u < 6) : W.ρ u i 164256 = C.expert k.j k.r (W.ρ u i 164000 / 2) (ln u) % 2 ^ 32 := by
  obtain ⟨-, -, a2, -, ⟨a4, a5⟩, a6⟩ := ballot_tabs
  have hh : headOf (W.pc u i) = 5843 := by
    have := List.all_eq_true.1 heads5843 (W.pc u i - 5843) (List.mem_range.2 (by omega))
    rwa [show 5843 + (W.pc u i - 5843) = W.pc u i by omega, Nat.beq_eq] at this
  obtain ⟨a, ha1, ha2⟩ : ∃ a ≤ i, W.pc u a = 5843 ∧ ∀ v, 100000 ≤ v ∨ v < ans 5843 0 → W.ρ u i v = W.ρ u a v := by
    rcases Nat.lt_or_ge 5843 (W.pc u i) with h1 | h1
    · obtain ⟨b1, b2⟩ := at_head W hi.le rfl (by unfold len; omega) hh h1
      exact ⟨_, Nat.sub_le .., b1, b2⟩
    · exact ⟨i, le_rfl, by omega, fun _ _ => rfl⟩
  obtain ⟨b1, b2⟩ := ha2
  obtain ⟨m, rfl⟩ := stepped b1 (by decide) (by decide)
  have hml : m < (W.runs u).length := by omega
  have h3 := came_from W hml b1 (by decide) (by decide) (by decide +kernel)
  rw [a2] at h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
  have h4 : W.pc u m = 5842 := h3.resolve_left fun h5 => by
    have := (took_br hml h5 a4 a5).1 (by rw [b1]; decide)
    simp only [Term.eval, op_mov, op_gt, ln_num hml.le] at this
    have := ite10 this; omega
  obtain ⟨-, h5⟩ := expert_low K hml (hp.mono ha1) h4
  have h6 : W.ρ u (m + 1) 164256 = W.ρ u (m + 1) 46836 := by
    rw [(W.way u).enters' hml h4 b1 rfl tok_line.2.2.2]
    refine Eq.trans ?_ (ans_is W hml (show 46836 < 100000 by decide) (by rw [h4]; decide)).symm
    rw [h4]; rfl
  have h7 : W.ρ u i 164000 = W.ρ u m 164000 := (b2 164000 (.inl (by decide))).trans (by
    by_contra hc
    have := own_head' (W := W) hml hc; omega)
  rw [b2 164256 (.inl (by decide)), h6, h5, h7]
/-- **A row's ballot**: 64, and a bit for each place that has an expert. -/
theorem ballot_row (K : Experts W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5847 ≤ W.pc t i ∧ W.pc t i < 6483) :
    ∃ m < 64, W.ρ t i 46868 = 64 + m ∧ ∀ q < 6, m.testBit q = true ↔ C.expert k.j k.r (W.ρ t i 164000 / 2) q < 384 := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5846 hi (by change within _ (W.pc t i) = true; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by change W.pc t i < tlen; unfold tlen; omega)
  have h2 : W.pc t j = 5846 := h2
  have h3 : ∀ m, j < m → m ≤ i → 5847 ≤ W.pc t m ∧ W.pc t m < 6483 := fun m a b => by
    have := h3 m a b
    change within _ (W.pc t m) = true at this
    simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using this
  have hj : j < (W.runs t).length := by omega
  have hpj := hp.mono h1.le
  obtain ⟨m, hm, e1, e2⟩ := ballot_is hj (hp.mono h1) h2
  have e3 : W.ρ t i 46868 = W.ρ t (j + 1) 46868 := T.hold_ans (K := 5846) (k := 0) (by decide) (by decide) h1 hi fun m a b => by
    have := h3 m a (by omega); change W.pc t m ≠ _; omega
  have e4 : W.ρ t i 164000 = W.ρ t j 164000 := T.hold (H := 5835) (v := 164000) (fun q hq ho => by
      have := List.all_eq_true.1 own5835 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi fun m a b => by have := h3 m a b; change W.pc t m ≠ _; omega
  refine ⟨m, hm, e3.trans e1, fun q hq => ?_⟩
  obtain ⟨n, ⟨u, i', d1, d2, d3, d4, d5, d6, d7, d8⟩, d9⟩ := e2 q hq
  have d7 := d7.trans h2
  obtain ⟨-, M⟩ := at_meet (W := W) ⟨d1.symm, d2.symm⟩ hj d4 hpj d5 (by rw [h2]; decide) (by rw [d7]; decide) d6.symm
  obtain ⟨-, r1, r3, -⟩ := half_is hj.le hpj (by omega)
  obtain ⟨-, r2, -⟩ := half_is d4.le d5 (by omega)
  have hrow : W.ρ u i' 164000 = W.ρ t j 164000 := by
    have := M.cnt 5835 row_together.1
    rw [← this, d1, d2] at r2; omega
  have hv := held_expert K d4 d5 (by omega) (by omega)
  rw [hrow, d3] at hv
  obtain ⟨-, -, -, -, hR⟩ := out_room W
  obtain ⟨_, hc, -⟩ := W.set.all
  have hx := (hc.experts _ _ W.set.rows _ W.set.gpu (W.ρ t j 164000 / 2) (by omega) q hq).1
  rw [e4, d9, d8]
  simp only [saysT, Term.eval, hv, says_expert hx]
  split <;> simp_all

/-- What `5857` records: a read of the rank's word that finds 0. -/
theorem ready_rec {v : Thread k} {m s : Nat} (hm : m < (W.runs v).length) (hp : W.Past v (m + 1)) (hpc : W.pc v m = 5857) (hs : s < 8) (ha : (W.st v m).val (env k v) (.disp 5204 64 0) = some (C.buffer k.r k.r + (128 + 8 * s))) :
    ∃ r c, W.H.ev r = .own v (v, m) 1 (.acc ⟨bytesOf k k.r (128 + 8 * s) 8, .read (.strong .acquire .sys) (.wait c) (.num 0)⟩) ∧ ∀ o, c ≠ .parity o := by
  have N := W.nx (List.getElem?_eq_getElem hm)
  have hl := (congrArg line hpc).trans back_line.1
  have hby := W.set.bytes_buf v (q := k.r) (o := 128 + 8 * s) (w := 8) W.set.gpu (by simp only [At.size]; omega) (by decide) (by decide) (by omega)
  have hv := spin_valid hm (hp.mono (Nat.le_succ m)) (by omega) hl W.set.gpu (by decide) (by decide) (by simp only [At.size]; omega) (by omega) ha
  have hS : ∀ z, iter (env k v) (W.st v m) 5206 [(.setp .ne 64 false, 5207, [.reg 5206, .imm 0])] z = some (((W.st v m).set 5206 z).set 5207 (AluOp.apply (.setp .ne 64 false) [z, 0])) := fun z => by
    have h1 : ((W.st v m).set 5206 z).val (env k v) (.reg 5206) = some z := by simp [TState.val, TState.set]
    have h2 : ((W.st v m).set 5206 z).val (env k v) (.imm 0) = some 0 := rfl
    simp only [iter, runBody, List.mapM_cons, List.mapM_nil, h1, h2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, guard, List.length_cons, List.length_nil]
    rfl
  obtain ⟨c, u0, u1, pk, h1, h2, ⟨b, q, rfl⟩, -⟩ := N.rec_spin hl hv ha hby (by simp) hS (f := fun z => AluOp.apply (.setp .ne 64 false) [z, 0]) (fun z => by simp [TState.set])
  obtain ⟨r, hr⟩ := hp m (Nat.lt_succ_self m) ((own_of (runs := W.X.all) (List.getElem?_eq_getElem hm)).2 (by rw [h1]; rfl) : ownAt W.X.all v m 1 0 = some _)
  have ans : (Cond.exits b q true).eval u1 = some true := by simpa [Op.answers] using W.ha.blocks_answers hr rfl
  obtain ⟨n, rfl⟩ : ∃ n, u1 = .num n := by cases u1 <;> first | exact ⟨_, rfl⟩ | cases ans
  have hfp := fp_word W.set.gpu hr
  have hlt := W.ha.rv_num_lt (r := r) (by simp [Exec.Reads, Exec.acc?, hr, Op.reads, Op.mapR]) (m := n) (by simp [Exec.rv, Exec.acc?, hr, Op.rv?, Op.mapR])
  have h64 : ((W.H.fp r).map fun l => (W.H.space l).bits).sum = 64 := by
    rw [hfp, List.map_congr_left (g := fun _ => 8) fun l hl => W.X.space_word l hl]; rfl
  rw [h64] at hlt
  have : n = 0 := by
    rw [h2, op_ne, Nat.mod_eq_of_lt hlt] at ans
    by_contra h0
    rw [ite_eq_left (by simpa using h0)] at ans; cases ans
  subst this
  exact ⟨r, _, hr, by simp⟩

/-- A lane of the first six that comes to its warp's barrier 5858 with an expert has waited for the expert's rank. -/
theorem has_waited (K : Experts W) {v : Thread k} {m : Nat} (hml : m < (W.runs v).length) (hpv : W.Past v (m + 1)) (g2 : W.pc v (m + 1) = 5858) (hq : ln v < 6) (hx : C.expert k.j k.r (W.ρ v m 164000 / 2) (ln v) < 384) :
    ∃ r c, W.H.ev r = .own v (v, m) 1 (.acc ⟨bytesOf k k.r (128 + 8 * (C.expert k.j k.r (W.ρ v m 164000 / 2) (ln v) / 48)) 8, .read (.strong .acquire .sys) (.wait c) (.num 0)⟩) ∧ ∀ o, c ≠ .parity o := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := back_line
  have hpm := hpv.mono (Nat.le_succ m)
  have h3 := came_from W hml g2 (by decide) (by decide) (by decide +kernel)
  rw [b5] at h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
  have hv := held_expert K hml hpm (by omega) hq
  generalize C.expert k.j k.r (W.ρ v m 164000 / 2) (ln v) = x at hx hv ⊢
  have hv : W.ρ v m 164256 = x := by rw [hv]; exact Nat.mod_eq_of_lt (by omega)
  have hhas : hasT.eval (W.ρ v m) = 1 := has_eval ((ln_num hml.le).trans_lt hq) hv hx
  have h4 : W.pc v m = 5857 := h3.resolve_left fun h5 => by
    have := (took_br hml h5 b6 b7).1 (by rw [g2]; decide)
    rw [Term.eval, hhas] at this; exact this has_num.2
  have N := W.nx (List.getElem?_eq_getElem hml)
  obtain ⟨h64, -⟩ := W.set.buf_low W.set.gpu
  refine ready_rec hml hpv h4 (show x / 48 < 8 by omega) ?_
  rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st v m).pc = 5857 from h4]; exact b2)]
  exact congrArg some (backAt_eval h64 hx (buf_at hml.le hpm (by omega) (by unfold tlen; omega)) hv hhas)

/-- The mate at lane `q` of whoever is behind the row's waits, at the barrier behind them: at the same half row, and before. -/
theorem row_mate {u : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own u (u, i) j y) (hc : W.H.tcgen05 e = false) (h : 5858 < W.pc u i ∧ W.pc u i < 6483) {q : Nat} (hq : q < 32) :
    ∃ (v : Thread k) (m : Nat) (a : W.E) (ja : Nat) (ya : Ev Loc), ln v = q ∧ m < (W.runs v).length ∧ W.Past v (m + 1) ∧ W.pc v (m + 1) = 5858 ∧ W.ρ v m 164000 = W.ρ u i 164000 ∧ W.H.ev a = .own v (v, m + 1) ja ya ∧ W.H.tcgen05 a = false ∧ W.H.BasePath a e := by
  have hi := ev_lt he
  have hpu := past_of he
  have U := W.way u
  have cL : ∀ (st : Nat → State) i, cntL [5858] st i = cnt st 5858 i := fun st i => by
    induction i with
    | zero => rfl
    | succ i ih => simp only [cntL, cnt, ih, List.mem_singleton]
  have z1 := U.pot p5858 (i := i) hi.le (a := 0) (by change W.pc u i < tlen; unfold tlen; omega) (tab_past (by change 5859 ≤ W.pc u i; omega) (by change W.pc u i < 6483; omega))
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z1
  obtain ⟨-, r1, r3, -⟩ := half_is hi.le hpu (by omega)
  obtain ⟨n, hn⟩ : ∃ n, cnt (W.st u) 5858 i = n + 1 := Nat.exists_eq_succ_of_ne_zero (by have := W.set.cta u; have := W.wp_lt u; omega)
  obtain ⟨v, v1, v2, v3⟩ := W.thread u.1.val (wp u) q (W.set.cta u) (W.wp_lt u) hq
  have hm : Mate v u := ⟨Fin.ext v1, v2⟩
  obtain ⟨iv, a, ja, ya, g1, g2, g3, g4, g5, g6, -, i', g7, g8, g9, M⟩ := warp_heard hm row_together.2.2 he hc (n := n) (by rw [cL]; omega)
  have g2 : W.pc v iv = 5858 := List.mem_singleton.1 g2
  have g8 : W.pc u i' = 5858 := List.mem_singleton.1 g8
  rw [cL] at g9
  have z2 := U.pot p5858 (i := i') (by omega) (a := 1) (by change W.pc u i' < tlen; rw [g8]; decide) (by change tab _ (W.pc u i') = _; rw [g8]; decide +kernel)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at z2
  have hpv := past_of g4
  obtain ⟨-, r2, -⟩ := half_is g1.le hpv (by omega)
  have M5 := M.cnt 5835 row_together.1
  have hrow : W.ρ v iv 164000 = W.ρ u i 164000 := by rw [v1, v2] at r2; omega
  obtain ⟨m, rfl⟩ := stepped g2 (by decide) (by decide)
  refine ⟨v, m, a, ja, ya, v3, by omega, hpv, g2, ?_, g4, g5, g6⟩
  rw [← hrow]; by_contra hc
  have := own_head' (W := W) (show m < _ by omega) (Ne.symm hc); omega

/-- **Whoever is behind the row's waits comes after the word of each of its experts' ranks.** -/
theorem fetched (K : Experts W) {u : Thread k} {i j : Nat} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own u (u, i) j y) (hc : W.H.tcgen05 e = false) (h : 5858 < W.pc u i ∧ W.pc u i < 6483) {q : Nat} (hq : q < 6) (hx : C.expert k.j k.r (W.ρ u i 164000 / 2) q < 384) :
    ∃ (d s : Fin 8) (r : W.E), d.val = k.r ∧ s.val = C.expert k.j k.r (W.ρ u i 164000 / 2) q / 48 ∧ W.X.ranks.fetch k.j d s r ∧ W.H.BasePath r e := by
  obtain ⟨v, m, a, ja, ya, rfl, g1, g2, g3, g4, g5, g6, g7⟩ := row_mate he hc h (show q < 32 by omega)
  rw [← g4] at hx ⊢
  obtain ⟨r, c, f1, f2⟩ := has_waited K g1 g2 g3 hq hx
  have hcr : W.H.tcgen05 r = false := by simp [Exec.tcgen05, f1]
  have hs : C.expert k.j k.r (W.ρ v m 164000 / 2) (ln v) / 48 < 8 := by omega
  exact ⟨⟨k.r, W.set.gpu⟩, ⟨_, hs⟩, r, rfl, rfl, ⟨⟨v, W.set.number, ⟨_, _, _, f1⟩, hcr⟩, ⟨_, _, _, _, _, f1, (fun o h => by cases h), fp_word W.set.gpu f1⟩⟩, (path f1 g5 (.inl (Nat.lt_succ_self m)) hcr g6).trans g7⟩
end World
end Lachesis.MegaMoeEightGpus
