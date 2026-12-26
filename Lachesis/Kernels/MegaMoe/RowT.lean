import Kernels.MegaMoe.RowW

/-! # A word of the table of rows is a row and one, or 0 -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem lines_row : line 335 = (none, .st (.strong .relaxed .sys) (.sp .global) 4 (.disp 240 64 0) [.reg 241]) ∧ rd (bankAt 335) (.reg 241) = some (.binary (.add 32) (.binary (.add 32) (.var 104096) (.unary .mov (.var 2))) (.lit 1)) ∧
    line 317 = (some (226, true), .bra 336) ∧ look (bankAt 317) 226 = some (.binary (.or 1) (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 31)) (.binary (.setp .ge 32 false) (.binary (.add 32) (.var 104096) (.unary .mov (.var 2))) (.var 2084))) ∧ headOf 335 ≤ 317 ∧
    line 663 = (none, .spin (.strong .relaxed .sys) (.sp .global) 4 498 (.disp 497 64 0) [(.setp .eq 32 false, 499, [.reg 498, .imm 0])] 499 true) := by decide +kernel
theorem or_bits (a b : Prop) [Decidable a] [Decidable b] : (((if a then 1 else 0) ||| (if b then 1 else 0)) % 2 ^ 1 = 0) ↔ ¬a ∧ ¬b := by by_cases a <;> by_cases b <;> simp [*]
theorem row_num {r l R : Nat} (hl : l < 32) (hR : R ≤ 17280) (h : ¬ R % 2 ^ 32 ≤ (r + l) % 2 ^ 32 % 2 ^ 32) : ((r + l) % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ 32 ≤ 17280 := by omega

namespace World
/-- What line 335 writes: a row and one. -/
theorem put335 (W : World k d C) {t : Thread k} {j j' : Nat} {b : Access Loc Empty .thread} {rc : Rec} {e : W.E} (hev : W.H.ev e = .own t (t, j) j' (.acc b)) (hr : (W.runs t)[j]? = some rc) (hv : Valid (env k d t) (W.st t j) rc (W.st t (j + 1))) (hp : W.Past t j) (hst : ∃ st ∈ rc.own, Ev.acc b ∈ st) (hpc : W.pc t j = 335) :
    ∃ v m, v % 4 = 0 ∧ (bufA k ≤ v → v + 4 ≤ bufA k + 371311872 → b.fp = gl k v 4) ∧ b.op = .write (.strong .relaxed .sys) m ∧ m ≤ 17280 ∧ (∀ l ∈ b.fp, ∃ i < 4, k.allocLoc 1 (v + i) = some l) := by
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := lines_row
  obtain ⟨st, h1, h2⟩ := hst
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hl : line (W.pc t j) = _ := (congrArg line hpc).trans a1
  obtain ⟨v, y, g1, g2, g3, g4, g5⟩ := one_write W hr hv hl h1 h2
  have N := W.nx hr
  have hy := rd_ok N.win N.lt32 N.on.2 (a := .reg 241) (by rw [show (W.st t j).pc = 335 from hpc]; exact a2)
  rw [g2] at hy
  have hc := (W.way t).passed1 (i := j) (p := 335) (q := 317) (r := 226) (u := 336) hi.le hpc (by decide) a5 (by decide) a3 a4 (by decide)
  have hln : W.ρ t j 2 = ln t := ln_num hi.le
  simp only [Term.eval, op_or, op_gt, op_ge, op_add, op_mov, hln] at hc hy
  rw [or_bits] at hc
  have hW := wide plainF_ok plainR_ok plainG_ok hi.le hp (plain_given W j hi.le hp)
  have hR : W.ρ t j 2084 ≤ 17280 := by
    obtain ⟨z, e, -, g, -⟩ := hW.1 (2084, ⟨0, 0, 17280, 1, 0⟩) (List.mem_append_right _ (by simp [plainG]))
    have e : W.ρ t j 2084 = 0 + z := e
    have g : z ≤ 17280 := g
    omega
  refine ⟨v, _, g3, g4, g5, ?_, ?_⟩
  · rw [Option.some.inj hy]
    exact row_num (ln_lt t) hR hc.2
  · obtain ⟨y', v', e1, e2, e3⟩ := store_fp W.set N hv hl rfl h1 h2
    obtain rfl : (⟨.disp 240 64 0, 4 * 1⟩ : Src Nat × Nat) = y' := List.singleton_inj.1 e1
    rw [show (W.st t j).val (env k d t) (.disp 240 64 0) = some v from g1] at e2; cases e2
    exact e3

/-- **The word of the table of rows that a lane waits for is a row and one.** -/
theorem row_word (TN : Totals W N) : RowWord W := by
  intro t i hi hp hpc
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨-, -, -, -, -, a6⟩ := lines_row
  obtain ⟨e, he, s, hs, hadr⟩ := poll663 TN hi hpi hpc
  have hNe := TN.each e (by omega)
  have N' := W.nx (List.getElem?_eq_getElem hi)
  have hva := rd_ok N'.win N'.lt32 N'.on.2 (a := .disp 497 64 0) (by rw [show (W.st t i).pc = 663 from hpc]; exact line663.2.1)
  rw [hadr] at hva
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hroom : bufA k ≤ bufA k + 21140224 + 4 * (17280 * e + s) ∧ bufA k + 21140224 + 4 * (17280 * e + s) + 4 ≤ bufA k + 22246144 ∧ (bufA k + 21140224 + 4 * (17280 * e + s)) % 4 = 0 := by omega
  obtain ⟨v, hv⟩ : ∃ v, v = bufA k + 21140224 + 4 * (17280 * e + s) := ⟨_, rfl⟩
  have hlow : bufA k + 21140224 ≤ v := by omega
  rw [← hv] at hva hroom
  clear hv hadr
  have hl : line (W.pc t i) = _ := (congrArg line hpc).trans a6
  have hvalid := spin_valid hi hl (by omega) ⟨v, hva, hroom.1, by omega, hroom.2.2, by decide⟩
  obtain ⟨r, n, c, h1, h2, h3⟩ := spin_head hi hp hl (by decide) hva hroom.1 (by omega) hroom.2.2 (by decide) hvalid
  obtain ⟨f1, f2, f3⟩ := read_facts h1
  have hreg : W.ρ t (i + 1) 5404 = n % 2 ^ 32 := by
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, a6]
    change ((W.st t (i + 1)).regs 498).getD 0 = _
    rw [h3, Option.getD_some, show 8 * 4 = 32 by rfl]
  rw [hreg]
  have hne : n % 2 ^ 32 ≠ 0 := fun h0 => by
    rw [op_eq, ite_eq_left (by rw [h0]; rfl)] at h2; cases h2
  refine ⟨Nat.pos_of_ne_zero hne, ?_⟩
  -- each byte is 0 or a store's at line 335
  have byte : ∀ i0 < 4, n / 256 ^ i0 % 256 = 0 ∨ ∃ (e : W.E) (l : Loc) (u : Thread k) (j j' m : Nat), W.H.rf e l r ∧ m ≤ 17280 ∧ W.H.ev e = .own u (u, j) j' (.acc ⟨gl k v 4, .write (.strong .relaxed .sys) m⟩) ∧ n / 256 ^ i0 % 256 = m / 256 ^ i0 % 256 := fun i0 hi0 => by
    obtain ⟨e, l, hrf, hal, h4⟩ := byte_from W f1 f2 f3 hroom.1 (by omega) hi0
    obtain ⟨-, hg⟩ := gl_at W hroom.1 (show v + 4 ≤ bufA k + 371311872 by omega)
    rcases h4 with ⟨-, h4⟩ | ⟨u, j, j', b, rc, g1, g2, g3, g4, g5, g6, g7⟩
    · left
      have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (v + i0 - bufA k) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
        rw [show inBuffer k (v + i0 - bufA k) + 0 = v + i0 by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
      rw [h4 _ hz]; simp
    · rcases g7 with ⟨g7, -⟩ | ⟨x, g7, -, g8, g9⟩ | ⟨g7, -, -⟩
      · left
        obtain ⟨st, k1, k2⟩ := g5
        obtain ⟨sm, k3⟩ := zero_write W g2 g3 g7 k1 k2
        have hwv : W.H.wv e = .num 0 := by rcases b with ⟨fp, op⟩; simp only at k3; subst k3; simp [Exec.wv, g1, Exec.acc?, Op.mapR]
        have hin : l ∈ b.fp := by have := (W.ha.wf.rf_wf _ _ _ hrf).2.2.1; simp only [Exec.In, Exec.fp, g1] at this; exact this
        obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hin
        rw [g6 0 hwv q hq]; simp
      · exfalso
        have := (by decide : ∀ x ∈ putL, x.2.2 ≤ 21140224 ∨ 22246144 ≤ x.2.1) x g7
        omega
      · right
        obtain ⟨v', m, k1, k2, k3, k4, k5⟩ := put335 W g1 g2 g3 g4 g5 g7
        have hin : l ∈ b.fp := by have := (W.ha.wf.rf_wf _ _ _ hrf).2.2.1; simp only [Exec.In, Exec.fp, g1] at this; exact this
        obtain ⟨i1, k6, k7⟩ := k5 l hin
        have k8 := KLaunch.allocLoc_inj k7 hal
        obtain rfl : v' = v := by have := hroom.2.2; omega
        obtain rfl : i1 = i0 := by omega
        have k9 := k2 hroom.1 (by omega)
        rcases b with ⟨fp, op⟩
        simp only at k3 k9; subst k3 k9
        refine ⟨e, l, u, j, j', m, hrf, k4, g1, ?_⟩
        obtain ⟨l', q1, q2⟩ := hg i1 hi0
        obtain rfl := Option.some.inj (q2.symm.trans hal)
        exact g6 m (by simp [Exec.wv, g1, Exec.acc?, Op.mapR]) i1 q1
  -- one store
  have one : ∃ m ≤ 17280, ∀ i0 < 4, n / 256 ^ i0 % 256 = 0 ∨ n / 256 ^ i0 % 256 = m / 256 ^ i0 % 256 := by
    by_cases hz : ∀ i0 < 4, n / 256 ^ i0 % 256 = 0
    · exact ⟨0, by decide, fun i0 h => .inl (hz i0 h)⟩
    simp only [not_forall] at hz
    obtain ⟨i0, h4, h5⟩ := hz
    obtain ⟨e0, l0, u0, j0, j0', m0, r1, r2, r3, r4⟩ := (byte i0 h4).resolve_left h5
    refine ⟨m0, r2, fun i1 h6 => ?_⟩
    rcases byte i1 h6 with h7 | ⟨e1, l1, u1, j1, j1', m1, s1, s2, s3, s4⟩
    · exact .inl h7
    right
    have at_ : ∀ {e : W.E} {u : Thread k} {j j' m : Nat}, W.H.ev e = .own u (u, j) j' (.acc ⟨gl k v 4, .write (.strong .relaxed .sys) m⟩) → W.H.AtomicWith r e := fun h => .inl (.of_acc h1 h (.inr ⟨by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, h1, Op.scope?, Op.mapR], by simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, h, Op.scope?, Op.mapR]⟩))
    have he : e0 = e1 := by
      by_contra hne
      have hw0 := (W.ha.wf.rf_wf _ _ _ r1).1
      have hw1 := (W.ha.wf.rf_wf _ _ _ s1).1
      have hin : W.H.In e1 l0 := by
        have := (W.ha.wf.rf_wf _ _ _ r1).2.2.1
        simp only [Exec.In, Exec.fp, r3, s3] at this ⊢; exact this
      rcases W.ha.wf.co_total e0 e1 hw0 hw1 ⟨l0, (W.ha.wf.rf_wf _ _ _ r1).2.2.1, hin⟩ hne with hc | hc
      · exact W.ha.atomic r1 (at_ s3) (.inr ⟨_, s1⟩) hc
      · exact W.ha.atomic s1 (at_ r3) (.inr ⟨_, r1⟩) hc
    subst he
    rw [r3] at s3
    have : m0 = m1 := by simpa using (Event.own.inj s3).2.2.2
    rw [s4, this]
  obtain ⟨m, hm, hb⟩ := one
  refine (byte_le (w := 4) (Nat.mod_lt _ (by decide)) fun i0 hi0 => ?_).trans hm
  have : n % 2 ^ 32 / 256 ^ i0 % 256 = n / 256 ^ i0 % 256 := by interval_cases i0 <;> omega
  rw [show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num, this]; exact hb i0 hi0
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.row_word
