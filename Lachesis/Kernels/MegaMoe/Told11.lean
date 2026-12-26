import Kernels.MegaMoe.Told10

/-! # The total, stored once, and read by whoever waits for it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem mark_num (x : Nat) : AluOp.apply (.or 64) [AluOp.apply (.and 64) [x, 4294967295], 4294967296] = x % 2 ^ 32 + 4294967296 := by
  rw [op_and, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show x % 2 ^ 32 < 2 ^ 64 by omega), or_mark (Nat.mod_lt _ (by decide))]
/-- The waits for a total. -/
theorem total_waits : (∀ x ∈ [(346, 248, 249, 247), (1199, 889, 890, 888)], line x.1 = (none, .spin (.strong .acquire .sys) (.sp .global) 8 x.2.1 (.disp x.2.2.2 64 0) [(.setp .lt 64 false, x.2.2.1, [.reg x.2.1, .imm 4294967296])] x.2.2.1 true) ∧
    rd (bankAt x.1) (.disp x.2.2.2 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.unary .mov (.var 2)) (.lit 8))) (.lit 33536)) 64 0) ∧ x.2.1 ≠ x.2.2.1) ∧
    line 1195 = (some (884, true), .bra 1201) ∧ look (bankAt 1195) 884 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 15)) ∧ headOf 1199 ≤ 1195 ∧ headOf 346 ≤ 342 ∧ roleAt 1199 = 16384 ∧ roleAt 346 = 255 := by decide +kernel

namespace World
/-- **What lines 304 and 306 store for expert `e` is how many rows it has.** -/
theorem total304 (W : World k d C) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 304 ∨ W.pc t i = 306) : AluOp.apply (.add 64) [W.ρ t i 2436, W.ρ t i 2396] % 2 ^ 32 = rowsOf C (rows k) t.2.val := by
  have h := (total_held W hi hp hpc).1
  rw [(few_at hi hp (by rcases hpc with h | h <;> rw [h] <;> decide)).2.2, ← h, op_add]
  omega

/-- The total of expert `e` is told, line 306. -/
def Final (W : World k d C) (e : Nat) (a : W.E) : Prop := ∃ (t : Thread k) (i : Nat) (u : Val), W.pc t i = 306 ∧ wp t = 0 ∧ ln t = e ∧ e < 16 ∧
  W.H.ev a = .own t (t, i) 0 (.acc ⟨exw k 33536 e, .rmw (.strong (.relaxed, .relaxed) .sys) (.atom (.alu (.add 64)) [rowsOf C (rows k) e + 4294967296] 8) none u⟩)
theorem rows_le (W : World k d C) {e : Nat} : rowsOf C (rows k) e ≤ 17280 := by
  have h : rowsOf C (rows k) e ≤ (List.range (rows k)).length := List.countP_le_length
  rw [List.length_range] at h; exact h.trans (out_room W).2.2.2
theorem final_at {t : Thread k} {i j : Nat} {y : Ev Loc} {a : W.E} (h : W.H.ev a = .own t (t, i) j y) (hpc : W.pc t i = 306) : Final W (ln t) a := by
  have hi := ev_len h
  have hp := past_of h
  obtain ⟨h1, h2, h3⟩ := few_at hi hp (by rw [hpc]; decide)
  obtain ⟨u, h4⟩ := at306 hi hp hpc
  obtain ⟨rfl, rfl⟩ := rec_one h (List.getElem?_eq_getElem hi) (by rw [h4])
  have h5 := total304 W hi hp (.inr hpc)
  have hv : sumT.eval (W.ρ t i) % 2 ^ (8 * 8) = rowsOf C (rows k) (ln t) + 4294967296 := by
    unfold sumT; simp only [Term.eval, mark_num]
    rw [h5, h3]; have := rows_le W (e := ln t); omega
  exact ⟨t, i, u, hpc, h1, rfl, h2, by rw [h]; rw [← hv]⟩
/-- It is told once. -/
theorem final_one {e : Nat} {a b : W.E} (ha : Final W e a) (hb : Final W e b) : a = b := by
  obtain ⟨t, i, u, h1, h2, h3, h4, h6⟩ := ha
  obtain ⟨t', i', u', g1, g2, g3, g4, g6⟩ := hb
  have hi := ev_len h6
  obtain ⟨-, x, k1, k2, k3⟩ := total_held W hi (past_of h6) (.inr h1)
  obtain ⟨-, y, l1, l2, l3⟩ := total_held W (ev_len g6) (past_of g6) (.inr g1)
  rw [h3] at k1 k3; rw [g3] at l1 l3
  have hxy : x = y := by
    rcases k3 y l1 with h | h
    · exact h.symm
    · rcases l3 x k1 with h' | h'
      · exact h'
      · exact (W.ha.co_cycle h h').elim
  obtain rfl := thr_ext (k2.symm.trans ((congrArg _ hxy).trans l2)) (h2.trans g2.symm) (h3.trans g3.symm)
  obtain rfl := only_once once292.2 hi (ev_len g6) h1 g1
  obtain ⟨u, h7⟩ := at306 hi (past_of h6) h1
  exact own_one (List.getElem?_eq_getElem hi) (by rw [h7]; rfl) h6 g6
/-- What a read of the word before the farewell finds there. -/
theorem final_src {r w : W.E} {l : Loc} {t : Thread k} {i j : Nat} {y : Ev Loc} {e : Nat} (hr : W.H.ev r = .own t (t, i) j y) (he : e < 16) (hf : W.H.fp r = exw k 33536 e) (h1 : Fore W t i) (h2 : W.H.tcgen05 r = false) (h3 : W.H.proxy r = .generic) (hrf : W.H.rf w l r) : W.H.IsInit w ∨ Final W e w := by
  obtain ⟨hw, -, hwl, hrl⟩ := W.ha.wf.rf_wf _ _ _ hrf
  by_cases hi : W.H.IsInit w
  · exact .inl hi
  right
  unfold Exec.In at hrl; rw [hf] at hrl
  obtain ⟨q, hq, hl⟩ := exw_mem hrl
  obtain ⟨t', i', j', b, g1, g2, g3, ⟨g4, g5, g6⟩ | ⟨g4, g5, g6⟩ | g4⟩ := tell_write hwl hi hw hl (by omega)
  · omega
  · rw [show e = ln t' by omega]; exact final_at g1 g4
  · exact (W.ha.not_cause_rf hrf (fore_aft hr g1 h1 g4 h2 g2 h3 g3)).elim
/-- What it leaves in the word. -/
theorem final_value {e : Nat} {a : W.E} (ha : Final W e a) : W.H.Writes a ∧ ¬W.H.IsInit a ∧ W.H.fp a = exw k 33536 e ∧ W.H.wv a = .num (rowsOf C (rows k) e + 4294967296) := by
  have ha' := ha
  obtain ⟨t, i, u, h1, h2, h3, h4, h⟩ := ha
  have hr : W.H.Reads a := by simp [Exec.Reads, Exec.acc?, h, Op.reads]
  have hf : W.H.fp a = exw k 33536 e := by simp only [Exec.fp, h, Ev.fp]
  have hv := fresh_word W (by omega) hr hf fun w l hrf => by
    refine (final_src h h4 hf (fore_low (ev_len h) (by omega) (by omega)) (by simp [Exec.tcgen05, h]) (proxy_own h (by simp)) hrf).resolve_right fun hw => ?_
    obtain rfl := final_one hw ha'
    exact W.ha.rf_self hrf (not_init_own h)
  obtain rfl : u = .num 0 := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hv
  refine ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], not_init_own h, hf, ?_⟩
  have := rows_le W (e := e)
  rw [show W.H.wv a = ((Upd.atom (.alu (.add 64)) [rowsOf C (rows k) e + 4294967296] 8).eval (.num 0)).getD (.num 0) by simp only [Exec.wv, h, Exec.acc?, Op.rmw_mapR], add64, Option.getD_some, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

/-- **A wait for expert `e`'s total ends with it.** -/
theorem total_waited {t : Thread k} {i : Nat} {x : Nat × Nat × Nat × Nat} (hx : x ∈ [(346, 248, 249, 247), (1199, 889, 890, 888)]) (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = x.1) (h1 : Fore W t i) (h2 : ln t < 16) :
    (W.st t (i + 1)).regs x.2.1 = some (rowsOf C (rows k) (ln t) + 4294967296) := by
  obtain ⟨l1, l2, l3⟩ := total_waits.1 x hx
  have h118 : 118 ≤ W.pc t i ∧ W.pc t i ≠ 2674 ∧ W.pc t i ≠ 2677 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only at hpc <;> omega
  have hpi := hp.mono (Nat.le_succ i)
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have hva : (W.st t i).val (env k d t) (.disp x.2.2.2 64 0) = some (bufA k + 33536 + 8 * ln t) := by
    rw [rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = x.1 from hpc]; exact l2), show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
    simp only [Term.eval, op_mov, op_add, op_wide32, buf hi.le hpi h118.1 N.lt, ln_num hi.le]
    exact congrArg some (ex_num (by omega) (by omega) h64)
  have hl := (congrArg line hpc).trans l1
  have hv := spin_valid hi hl h118.2 ⟨_, hva, by omega, by omega, by omega, by decide⟩
  obtain ⟨r, n, c, g1, g2, g3⟩ := spin_head hi hp hl l3 hva (by omega) (by omega) (by omega) (by decide) hv
  obtain ⟨f1, f2, f3⟩ := read_facts g1
  have hsrc : ∀ w l, W.H.rf w l r → W.H.IsInit w ∨ Final W (ln t) w := fun w l => final_src g1 h2 f1 h1 (by simp [Exec.tcgen05, g1]) (proxy_own g1 (by simp))
  -- some byte is of the total
  obtain ⟨a, la, ha, hF⟩ : ∃ a l, W.H.rf a l r ∧ Final W (ln t) a := by
    by_contra hc
    have := fresh_word W (by omega) f2 f1 fun w l hrf => (hsrc w l hrf).resolve_right fun h => hc ⟨w, l, hrf, h⟩
    rw [f3] at this
    rw [Val.num.inj this, op_lt, ite_eq_left (by decide)] at g2; cases g2
  obtain ⟨a1, a2, a3, a4⟩ := final_value hF
  have hat : W.H.AtomicWith r a := by
    obtain ⟨t', i', u, -, -, -, -, h⟩ := hF
    exact gpu_atomic g1 h (.inr rfl) (.inr rfl)
  have hall : ∀ l, W.H.In r l → W.H.rf a l r := fun l hl => by
    obtain ⟨w, hw⟩ := W.ha.wf.rf_total r l f2 hl
    rcases hsrc w l hw with h | h
    · exfalso
      have hwf := W.ha.wf.rf_wf _ _ _ hw
      exact W.ha.atomic hw hat (.inr ⟨la, ha⟩) (W.ha.wf.co_init w a h a1 ⟨l, hwf.2.2.1, by unfold Exec.In at hl ⊢; rw [a3]; rwa [f1] at hl⟩ fun h' => a2 (h' ▸ h))
    · rw [final_one hF h]; exact hw
  have hle := rows_le W (e := ln t)
  have hrv := W.ha.rv_eq f2 hall (a3.trans f1.symm) (.inr ⟨_, 8, a4, by rw [f1]; exact exw_bits W, by rw [f1, (exw_at W (o := 33536) (e := ln t) (by omega)).1]; omega⟩)
  rw [f3, a4] at hrv
  rw [g3, Val.num.inj hrv]
  exact congrArg some (Nat.mod_eq_of_lt (by omega))

theorem fore_seven {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hw : wp t = 7) (hpc : W.pc t i = 1199) : Fore W t i := by
  unfold Fore
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  have := lap_at ct9 (by decide) hi (a := 0) (by rw [hpc]; rfl)
  exact ⟨by omega, by rw [hpc]; decide⟩
end World
end Lachesis.MegaMoe
