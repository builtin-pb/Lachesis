import Kernels.MegaMoe.Told8
import Kernels.MegaMoe.Farewell

/-! # Who writes the experts' words on the device -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem tell_lines : line 292 = (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 8 (.alu (.add 64)) 208 (.disp 207 64 0) [.reg 204]) ∧ line 306 = (none, .red (.strong (.relaxed, .relaxed) .sys) (.sp .global) 8 1 (.alu (.add 64)) (.disp 218 64 0) [.reg 213]) ∧ line 287 = (none, .ld .weak (.sp .shared) 4 [203] (.disp 202 32 0)) ∧
    headOf 292 = 278 ∧ headOf 304 = 278 ∧ headOf 306 = 278 := by decide +kernel
/-- The word of the lane's expert in the table that begins at byte `o`. -/
def exT (o : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.unary .mov (.var 1)) (.lit 8))) (.lit o)) 64 0
/-- The total and its mark. -/
def sumT : Term := .binary (.or 64) (.binary (.and 64) (.binary (.add 64) (.var 2436) (.var 2396)) (.lit 4294967295)) (.lit 4294967296)
theorem tell_ops : rd (bankAt 292) (.disp 207 64 0) = some (exT 768) ∧ rd (bankAt 306) (.disp 218 64 0) = some (exT 33536) ∧ rd (bankAt 292) (.reg 204) = some (.binary (.or 64) (.var 2396) (.lit 4294967296)) ∧ rd (bankAt 306) (.reg 213) = some sumT := by decide +kernel
/-- The lines that clear, but for two of the first part's own, are behind the farewell. -/
theorem zero_late : ((List.range len).all fun p => !zeroSt p || Nat.blt (roleAt p) 256 && (Nat.ble 578 p && Nat.blt p 616 || Nat.ble 852 p && Nat.blt p 1170) || [511, 778].any (Nat.beq p) && inTab p 155357952 155611392) = true := by decide +kernel
theorem put_tell : ∀ x ∈ putL, x.1 = 292 ∧ x.2 = (768, 896) ∨ x.1 = 306 ∧ x.2 = (33536, 33664) ∨ x.2.2 ≤ 768 ∨ 896 ≤ x.2.1 ∧ x.2.2 ≤ 33536 ∨ 33664 ≤ x.2.1 := by decide
theorem ex_num {B e o : Nat} (he : e < 512) (ho : o ≤ 33536) (hB : B + 371311872 ≤ 2 ^ 64) : (((B + e % 2 ^ 32 * (8 % 2 ^ 32)) % 2 ^ 64 + o) % 2 ^ 64 + 0) % 2 ^ 64 = B + o + 8 * e := by omega
theorem or_mark {x : Nat} (h : x < 2 ^ 32) : AluOp.apply (.or 64) [x, 4294967296] = x + 4294967296 := by
  rw [op_or, Nat.lor_comm, show (4294967296 : Nat) = 2 ^ 32 * 1 by rfl, ← Nat.two_pow_add_eq_or_of_lt h]; omega

namespace Nx
variable {e : Env Nat Loc} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx e ρ s r s')
include N
/-- An update of one word that gives nothing. -/
theorem rec_red1 {sem : Strength (Rd × Wr)} {sp : Win} {w v y : Nat} {o : AluOp} {a x : Src Nat} {l : List Loc} (hl : line s.pc = (none, .red sem sp w 1 (.alu o) a [x])) (ho : (AtomOp.alu o).arity = 1) (ha : s.val e a = some v) (hb : e.bytes sp w w v = some l) (hx : s.val e x = some y) :
    ∃ u, r = ⟨[[.acc ⟨l, .rmw sem (.atom (.alu o) [y % 2 ^ (8 * w)] w) none u⟩]], []⟩ := by
  have he : e.elems sp w 1 v = some [l] := by rw [Env.elems_one, hb]; rfl
  have hy : [x].mapM (s.val e) = some [y] := by simp [hx]
  have step : ∀ told pick, (Instr.red sem sp w 1 (.alu o) a [x]).step e s told pick = some (⟨[[.acc ⟨l, .rmw sem (.atom (.alu o) [y % 2 ^ (8 * w)] w) none (told.own 0)⟩]], []⟩, s.adv) := fun told pick => by
    simp only [Instr.step, ha, he, hy, ho, guard, List.length_singleton, Option.bind_eq_bind, Option.bind_some, ite_true, Option.pure_def, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, bits, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  have hv := N.takes (N.valid_of hl (step ⟨fun _ => .num 0, fun _ _ => .num 0, fun _ => none⟩ .all))
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  rw [step] at h
  exact ⟨_, (Prod.mk.inj (Option.some.inj h)).1.symm⟩
end Nx

namespace World
theorem few_at {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [287, 292, 293, 304, 306]) : wp t = 0 ∧ ln t < 16 ∧ t.2.val = ln t := by
  obtain ⟨σ, h1, -⟩ := tried hi hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega) (List.all_eq_true.1 few_lanes.1 _ h)
  rw [Bool.and_eq_true, Nat.beq_eq, blt_dec, decide_eq_true_eq] at h1
  exact ⟨h1.1, h1.2, by have h2 := h1.1; unfold wp at h2; unfold ln; omega⟩
theorem ex_addr {t : Thread k} {i o : Nat} {a : Src Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [287, 292, 293, 304, 306]) (ho : o = 768 ∨ o = 33536) (ha : rd (bankAt (W.pc t i)) a = some (exT o)) :
    (W.st t i).val (env k d t) a = some (bufA k + o + 8 * ln t) ∧ (env k d t).bytes (.sp .global) 8 8 (bufA k + o + 8 * ln t) = some (gl k (bufA k + o + 8 * ln t) 8) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨h1, h2, h3⟩ := few_at hi hp h
  refine ⟨?_, W.set.glBytes t hB (by omega) (by omega) (by decide) (by omega)⟩
  rw [rd_ok N.win N.lt32 N.on.2 ha, exT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [Term.eval, op_mov, op_add, op_wide32, buf hi.le hp (by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega) N.lt, (tid_num hi.le).1, h3]
  exact congrArg some (ex_num (by omega) (by omega) h64)

/-- What a lane has read of its block's count, further on. -/
theorem count_held {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ [292, 304, 306]) : W.ρ t i 2396 = (cellRows C (rows k) t.1 (ln t)).card := by
  obtain ⟨-, -, l287, h1, h2, h3⟩ := tell_lines
  have hh : headOf (W.pc t i) ≤ 287 ∧ 287 < W.pc t i := by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with h | h | h <;> rw [h] <;> omega
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi rfl hh.1 hh.2
  rw [show (2396 : Nat) = ans 287 0 from rfl, m4 0 (by decide), l287]
  change ((W.st t _).regs 203).getD 0 = _
  rw [(own_count m1 (hp.mono (by omega)) m3).2.2]; rfl

/-- **Line 292: a block tells its count**, and that it did. -/
theorem at292 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 292) :
    ∃ u pk, (W.runs t)[i] = ⟨[[.acc ⟨gl k (bufA k + 768 + 8 * ln t) 8, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 64)) [(cellRows C (rows k) t.1 (ln t)).card + 4294967296] 8) (some .ret) u⟩]], []⟩ ∧ (W.st t (i + 1)).regs 208 = some (u.loaded 8 pk) := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  have hm : W.pc t i ∈ [287, 292, 293, 304, 306] := by rw [hpc]; decide
  obtain ⟨a1, a2⟩ := ex_addr hi hp hm (.inl rfl) (by rw [hpc]; exact tell_ops.1)
  have hc := rowsAt_card (C := C) (n := rows k) (c := t.1) (e := ln t)
  have hx : [Src.reg 204].mapM ((W.st t i).val (env k d t)) = some [(cellRows C (rows k) t.1 (ln t)).card + 4294967296] := by
    have := rd_ok N.win N.lt32 N.on.2 (a := .reg 204) (by rw [show (W.st t i).pc = 292 from hpc]; exact tell_ops.2.2.1)
    simp only [Term.eval, count_held hi hp (by rw [hpc]; decide)] at this
    rw [or_mark (by omega)] at this
    simp only [List.mapM_cons, List.mapM_nil, this]; rfl
  obtain ⟨u, pk, h1, h2⟩ := N.rec_atom ((congrArg line hpc).trans tell_lines.1) a1 a2 hx rfl
  refine ⟨u, pk, ?_, h2⟩
  rw [h1, List.map_singleton, Nat.mod_eq_of_lt (by omega)]

/-- Line 306, as far as its number is not looked at. -/
theorem at306 {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 306) :
    ∃ u, (W.runs t)[i] = ⟨[[.acc ⟨gl k (bufA k + 33536 + 8 * ln t) 8, .rmw (.strong (.relaxed, .relaxed) .sys) (.atom (.alu (.add 64)) [sumT.eval (W.ρ t i) % 2 ^ (8 * 8)] 8) none u⟩]], []⟩ := by
  have N := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨a1, a2⟩ := ex_addr hi hp (by rw [hpc]; decide) (.inr rfl) (by rw [hpc]; exact tell_ops.2.1)
  exact N.rec_red1 ((congrArg line hpc).trans tell_lines.2.1) rfl a1 a2 (rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 306 from hpc]; exact tell_ops.2.2.2))

/-- **Who writes a word of the two tables of counts**: line 292 in the first, line 306 in the second, each in its expert's word; or a clearing behind the farewell. -/
theorem tell_write {w : W.E} {l : Loc} {o : Nat} (hl : W.H.In w l) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) (hal : k.allocLoc 1 (bufA k + o) = some l) (ho : 768 ≤ o ∧ o < 896 ∨ 33536 ≤ o ∧ o < 33664) :
    ∃ (t : Thread k) (i j : Nat) (b : Access Loc Empty .thread), W.H.ev w = .own t (t, i) j (.acc b) ∧ W.H.tcgen05 w = false ∧ W.H.proxy w = .generic ∧
      ((W.pc t i = 292 ∧ o < 896 ∧ (o - 768) / 8 = ln t) ∨ (W.pc t i = 306 ∧ 33536 ≤ o ∧ (o - 33536) / 8 = ln t) ∨ Aft W t i) := by
  obtain ⟨t, i, j, b, rc, hev, hr, hv, hp, ⟨st, hst, hbs⟩, hpl, hgw, y, hy, v, j', h1, h2, h3, h4⟩ := head_write hl hi hw hal (by omega)
  have hil := ev_len hev
  have pw : W.H.proxy w = .generic := proxy_thread hev (.inr (.inr hw))
  have N := W.nx hr
  have hlt : W.pc t i < len := N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have key : (W.pc t i = 292 ∧ o < 896 ∧ (o - 768) / 8 = ln t) ∨ (W.pc t i = 306 ∧ 33536 ≤ o ∧ (o - 33536) / 8 = ln t) ∨ Aft W t i := by
    rcases put_by hil hp hgw hy h1 h2 h4 (by omega) with ⟨h5, -⟩ | ⟨x, h5, h6, h7, h8⟩ | ⟨-, h5, -⟩
    · refine .inr (.inr ?_)
      have h6 := List.all_eq_true.1 zero_late _ (List.mem_range.2 hlt)
      simp only [h5, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, blt_dec, ble_dec, decide_eq_true_eq] at h6
      rcases h6 with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · have hrole := role hil hp (by omega)
        have hw4 : wp t < 4 := by
          by_contra hc
          rw [Nat.testBit_lt_two_pow (show roleAt (W.pc t i) < 2 ^ (2 * wp t + rk t) from h6.trans_le ((by norm_num : (256 : Nat) = 2 ^ 8).le.trans (Nat.pow_le_pow_right (by decide) (by omega))))] at hrole
          cases hrole
        refine .inl ⟨hw4, ?_⟩
        have := lap_at ct1 (by decide) hil (a := 2) (by
          have rng : ∀ {a b p : Nat}, (Nat.ble a p && Nat.blt p b) = decide (a ≤ p ∧ p < b) := fun {a b p} => by rw [ble_dec, blt_dec]; simp
          simp only [tab, rng]
          rcases h7 with h7 | h7
          · simp [show ¬W.pc t i < 365 by omega, show ¬W.pc t i < 578 by omega, show ¬616 ≤ W.pc t i by omega, show ¬5924 ≤ W.pc t i by omega, h7.1, h7.2]
          · simp [show ¬W.pc t i < 365 by omega, show ¬W.pc t i < 578 by omega, show ¬W.pc t i < 852 by omega, show ¬W.pc t i < 616 by omega, show ¬5924 ≤ W.pc t i by omega, h7.1, h7.2])
        omega
      · have := table_at hil hp h7 hy h1 h2 h4; omega
    · have h9 := put_tell x h5
      have hs : ∀ {p o0 : Nat} {a : Src Nat}, W.pc t i = p → p ∈ [287, 292, 293, 304, 306] → (o0 = 768 ∨ o0 = 33536) → (gtaps (line p).2) = [(a, 8)] → rd (bankAt p) a = some (exT o0) → o0 ≤ o ∧ (o - o0) / 8 = ln t := fun {p o0 a} g1 g2 g3 g4 g5 => by
        rw [g1, g4, List.mem_singleton] at hy; subst hy
        rw [(ex_addr hil hp (by rw [g1]; exact g2) g3 (by rw [g1]; exact g5)).1] at h1
        have := Option.some.inj h1
        have h2 : j' < 8 := h2
        omega
      rcases h9 with ⟨h9, h10⟩ | ⟨h9, h10⟩ | h9 | h9 | h9
      · rw [h10] at h7 h8
        exact .inl ⟨h6.symm.trans h9, h8, (hs (h6.symm.trans h9) (by decide) (.inl rfl) (by rw [tell_lines.1]; rfl) tell_ops.1).2⟩
      · rw [h10] at h7 h8
        exact .inr (.inl ⟨h6.symm.trans h9, h7, (hs (h6.symm.trans h9) (by decide) (.inr rfl) (by rw [tell_lines.2.1]; rfl) tell_ops.2.1).2⟩)
      all_goals omega
    · omega
  refine ⟨t, i, j, b, hev, ?_, pw, key⟩
  rcases b with ⟨fp, op⟩
  rcases hpl with h | ⟨sm, n, h⟩ | ⟨sm, a, xs, w, bk, v, h⟩ <;> simp only at h
  · exfalso
    simp [Exec.Writes, Exec.acc?, hev, h] at hw
  · subst h; simp [Exec.tcgen05, hev]
  · subst h; simp [Exec.tcgen05, hev]
end World
end Lachesis.MegaMoe
