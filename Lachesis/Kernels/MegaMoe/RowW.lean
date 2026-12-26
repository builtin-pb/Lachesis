import Kernels.MegaMoe.Words

/-! # The two polled words that a lane's own numbers do not settle -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem lines_last : line 5459 = (none, .ld .weak (.sp .global) 4 [4970] (.disp 4972 64 192106752)) ∧ rd (bankAt 5459) (.disp 4972 64 192106752) = some (.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.var 160416) (.lit 8))) 64 192106752) ∧
    (160672, some (Term.var 43772)) ∈ edge 5459 5460 ∧ headOf 5473 = 5460 ∧ headOf 5459 = 5454 ∧ line 5472 = (some (4984, true), .bra 5474) ∧ (gtaps (line 5473).2) = [(.disp 4983 64 0, 8)] := by decide +kernel
def pickT : Term := .binary (.and 1) (.binary (.setp .eq 32 false) (.unary .mov (.var 2)) (.lit 0)) (.binary (.setp .gt 32 true) (.var 160672) (.lit 4294967295))
theorem terms_last : look (bankAt 5472) 4984 = some (.unary (.not 1) pickT) ∧ rd (bankAt 5473) (.disp 4983 64 0) = some (.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.shl 64) (.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.var 160672) (.lit 4))) (.lit 0) pickT) (.lit 3))) (.lit 128)) 64 0) := by decide +kernel
theorem pick_none (l : Nat) : AluOp.apply (.not 1) [AluOp.apply (.and 1) [AluOp.apply (.setp .eq 32 false) [l, 0], 0]] ≠ 0 := by
  rw [op_and, Nat.and_zero, op_not]; decide
theorem last_num {B x p : Nat} (h64 : B + 371311872 ≤ 2 ^ 64) (hx : x < 16) : (((B + AluOp.apply (.shl 64) [if p = 0 then 0 else (x % 2 ^ 32 / 2 ^ 4) % 2 ^ 32 % 2 ^ 64, 3]) % 2 ^ 64 + 128) % 2 ^ 64 + 0) % 2 ^ 64 = B + 128 := by
  have : (if p = 0 then 0 else (x % 2 ^ 32 / 2 ^ 4) % 2 ^ 32 % 2 ^ 64) = 0 := by split <;> omega
  rw [this, op_shl _ _ _ (by decide) (by decide), Nat.zero_mul, Nat.zero_mod]; omega

theorem exp_num {B r : Nat} (h64 : B + 371311872 ≤ 2 ^ 64) (hr : r < 17280) : ((B + r % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + 192106752) % 2 ^ 64 = B + 192106752 + 8 * r := by omega
theorem exp_room {B r : Nat} (h16 : 16 ∣ B) (hr : r < 17280) : B ≤ B + 192106752 + 8 * r ∧ B + 192106752 + 8 * r + 4 ≤ B + 192314112 ∧ (B + 192106752 + 8 * r) % 4 = 0 := by omega

namespace World
/-- **The last part's counter is the buffer's**, at byte 128. -/
theorem poll5473 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 5473) : ∀ x ∈ gtaps (line (W.pc t i)).2, ∃ v, (W.st t i).val (env k d t) x.1 = some v ∧ InBuf k v x.2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := lines_last
  obtain ⟨b1, b2⟩ := terms_last
  intro x hx
  rw [hpc, a7, List.mem_singleton] at hx; subst hx
  have T := W.way t
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hv := rd_ok N.win N.lt32 N.on.2 (a := .disp 4983 64 0) (by rw [show (W.st t i).pc = 5473 from hpc]; exact b2)
  refine ⟨_, hv, ?_⟩
  have hc := T.passed1 (i := i) (p := 5473) (q := 5472) (r := 4984) (u := 5474) hi.le hpc (by decide) (by omega) (by decide) a6 b1 (by decide)
  obtain ⟨g1, g⟩ := at_head W hi.le hpc (by decide) a4 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (5473 - 5460) = m + 1 := by
    cases h : i - (5473 - 5460) with
    | zero => rw [h] at g1; exact absurd (T.pc0.symm.trans g1) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at g1 g
  have hml : m < (W.runs t).length := by omega
  have hpm : W.Past t (m + 1) := hp.mono (by omega)
  have hpr := came_from W hml g1 (by decide) (by decide +kernel)
  rw [late_edges.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have key : ∀ z, W.ρ t i 160672 = z → z = 4294967295 → False := fun z h1 h2 => by
    simp only [Term.eval, pickT, h1, h2, minus_one] at hc
    exact pick_none _ hc
  rcases hpr with h | h
  · exact (key _ (g 160672 (.inl (by decide))) (edge_far W hml h g1 rfl late_edges.2.1 rfl)).elim
  · have hrow := row_out (i := m) hml.le (hpm.mono (Nat.le_succ m)) (by rw [h]; decide)
    have hr := (out_room W).2.2.2
    have Nm := W.nx (List.getElem?_eq_getElem hml)
    have hva := rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .disp 4972 64 192106752) (by rw [show (W.st t m).pc = 5459 from h]; exact a2)
    have hb := buf hml.le (hpm.mono (Nat.le_succ m)) (by rw [h]; decide) (by rw [h]; decide)
    have e : (Term.disp (.binary (.add 64) (.unary .mov (.var 1036)) (.binary (.mulWide 32 false) (.var 160416) (.lit 8))) 64 192106752).eval (W.ρ t m) = bufA k + 192106752 + 8 * W.ρ t m 160416 := by
      rw [show (192106752 : Int) = ((192106752 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, op_mov, op_wide32, hb]
      exact exp_num h64 (hrow.trans_le hr)
    rw [e] at hva
    obtain ⟨ev, n, h1, h2⟩ := ld_head hml hpm (by rw [h]; exact a1) hva (exp_room h16 (hrow.trans_le hr)).1 (exp_room h16 (hrow.trans_le hr)).2.1 (exp_room h16 (hrow.trans_le hr)).2.2 (by decide)
    obtain ⟨f1, f2, f3⟩ := read_facts h1
    have h3 := expert_word (row := W.ρ t m 160416) W hrow (show 4 ≤ 8 by decide) f1 f2 f3
    have h4 := (W.set.host.experts _ hrow).1
    have h5 : W.ρ t i 160672 = n % 2 ^ 32 := by
      rw [g 160672 (.inl (by decide)), (W.way t).enters' hml h g1 rfl a3]
      have : bump 5459 (W.st t (m + 1)) (W.ρ t m) 43772 = W.ρ t (m + 1) 43772 := by rw [ans_is W hml (by decide) (by rw [h]; decide), h]; rfl
      change bump 5459 (W.st t (m + 1)) (W.ρ t m) 43772 = _
      rw [this, ans_is W hml (by decide) (by rw [h]; decide), h, a1]
      change ((W.st t (m + 1)).regs 4970).getD 0 = _
      rw [h2, Option.getD_some, show 8 * 4 = 32 by rfl]
    rw [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num] at h3
    have hx : W.ρ t i 160672 < 16 := by
      rcases h4 with h4 | h4
      · rw [h5, h3, Nat.mod_eq_of_lt (h4.trans (by decide))]; exact h4
      · exact (key _ h5 (by rw [h3, h4]; decide)).elim
    have hb' := buf hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)
    have e2 : (Term.disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.shl 64) (.ternary .selp (.unary (.cvt 64 32 false) (.binary (.shr 32 false) (.var 160672) (.lit 4))) (.lit 0) pickT) (.lit 3))) (.lit 128)) 64 0).eval (W.ρ t i) = bufA k + 128 := by
      rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
      simp only [Term.eval, op_add, op_sel, op_cvt, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide), hb']
      exact last_num h64 hx
    rw [e2]
    refine ⟨by omega, ?_, ?_, by decide⟩
    · change bufA k + 128 + 8 ≤ _; omega
    · change (bufA k + 128) % 8 = 0; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.poll5473
