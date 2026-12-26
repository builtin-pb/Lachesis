import Kernels.MegaMoeEightGpus.PutA
import Kernels.MegaMoeEightGpus.Told4

/-! # What stands among the row words

Whatever is stored in the table of a rank's pulls (`At.slot`), in any call and by any kernel, is 0 or, at line 480, the number of a row and a place and one: at most 12,288 (`World.row_store`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem line480 : line 480 = (none, .st (.strong .relaxed .sys) (.sp .global) 4 (.disp 347 64 0) [.reg 348]) ∧ rd (bankAt 480) (.reg 348) = some (.binary (.add 32) (.ternary (.madLo 32) (.var 104608) (.lit 6) (.unary .mov (.var 2))) (.lit 1)) ∧ headOf 480 = 445 := by decide +kernel
theorem row_clear_lines : (rowLs.all fun x => match line x.1 with | (none, .st .weak (.sp .global) 4 _ [.imm n]) => Nat.beq n 0 | _ => false) = true := by decide +kernel
theorem row_sites : (siteL.all fun x => Nat.ble x.2.2.2 21140224 || Nat.ble 47682304 x.2.2.1 || Nat.beq x.1 480 || rowLs.any fun y => Nat.beq y.1 x.1) = true := by decide +kernel
theorem store_num {b l r n : Nat} (h1 : b = 5 * r) (h2 : 30 * r + l < 6 * n) (h3 : l < 30) (h4 : n ≤ 2048) : ((b * 6 + l) % 2 ^ 32 + 1) % 2 ^ 32 % 2 ^ 32 = 30 * r + l + 1 ∧ 30 * r + l + 1 ≤ 12288 := by omega

/-- What the thread of a store of one number in global memory has done: it stored there, and its address is a multiple of the size. -/
theorem Nx.did_st1 (h : Setup k C) {t : Thread k} {ρ : Valuation} {s s' : State} {r : Rec} (N : Nx (env k t) ρ s r s') (hv : Valid (env k t) s r s') {sem : Strength Wr} {w : Nat} {a x : Src Nat} (hl : line s.pc = (none, .st sem (.sp .global) w a [x])) :
    ∃ v l y, s.val (env k t) a = some v ∧ (env k t).bytes (.sp .global) w w v = some l ∧ v % w = 0 ∧ s.val (env k t) x = some y ∧ r = ⟨[[.acc ⟨l, .write sem (y % 2 ^ (8 * w))⟩]], []⟩ := by
  obtain ⟨told, pick, hs⟩ := N.step_of hl hv
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨v, h1, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨ls, h2, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨ys, h3, -⟩ := hs
  rw [List.length_singleton, Env.elems_one] at h2
  obtain ⟨l, h4, -⟩ := Option.map_eq_some_iff.1 h2
  obtain ⟨y, h5⟩ : ∃ y, s.val (env k t) x = some y := by
    cases hx : s.val (env k t) x with
    | none => simp [hx] at h3
    | some y => exact ⟨y, rfl⟩
  refine ⟨v, l, y, h1, h4, ?_, h5, N.rec_st1 hl h1 h4 h5⟩
  obtain ⟨_, h6, -⟩ := bind_iff.1 (show (guard ((env k t).locate (.sp .global) w v).isSome >>= fun _ => _) = some l from h4)
  rw [guard_iff, h.global t, Option.isSome_map] at h6
  obtain ⟨p, h7⟩ := Option.isSome_iff_exists.1 h6
  unfold KLaunch.allocLoc at h7
  split at h7
  · assumption
  · cases h7

namespace World
/-- **Every store among the row words**, by its launch: 0, or a row and a place and one, to all at once. -/
theorem row_store {x : W.E} (hm : W.Mine x) (hw : W.H.Writes x) {q o : Nat} (hq : q < 8) (ho : 21140224 ≤ o ∧ o < 47682304) (hl : W.H.In x (bufOf q o)) :
    W.H.wv x = .num 0 ∨ ∃ (t : Thread k) (i j o' v : Nat), W.H.ev x = .own t (t, i) j (.acc ⟨bytesOf k q o' 4, .write (.strong .relaxed .sys) v⟩) ∧ o' % 4 = 0 ∧ v ≤ 12288 := by
  rcases put_site hm hw hq hl with ⟨t, i, j, a, L, z, hz, h1, -, h2, h3⟩ | ⟨-, -, h⟩
  swap
  · omega
  have h4 := List.all_eq_true.1 row_sites z hz
  simp only [Bool.or_eq_true, ble_dec, beq_dec, decide_eq_true_eq] at h4
  obtain ⟨rc, hr, hv, st, hst, ha⟩ := L.has
  have N := W.nx hr
  have h5 : W.pc t i = 480 ∨ ∃ y ∈ rowLs, y.1 = W.pc t i := by
    rcases h4 with ((h4 | h4) | h4) | h4
    · omega
    · omega
    · exact .inl (h1.symm.trans h4)
    · obtain ⟨y, hy, h5⟩ := List.any_eq_true.1 h4
      exact .inr ⟨y, hy, (Nat.eq_of_beq_eq_true h5).trans h1⟩
  rcases h5 with h5 | ⟨y, hy, h5⟩
  · right
    obtain ⟨l480, o480, h480⟩ := line480
    obtain ⟨v, l, n, g1, g2, g3, g4, rfl⟩ := N.did_st1 W.set hv ((congrArg line h5).trans l480)
    obtain ⟨y, hy, v', j', e1, e2, e3⟩ := L.at_
    rw [h5, l480] at hy
    obtain rfl := List.mem_singleton.1 hy
    rw [g1] at e1; cases e1
    obtain ⟨e4, e5⟩ := e3.buffer W.set hq
    have e2 : j' < 4 := e2
    have hB := (W.set.buf_low hq).2
    obtain ⟨z', rfl⟩ : ∃ z', v = C.buffer k.r q + z' := ⟨v - C.buffer k.r q, by omega⟩
    have e6 : z' % 4 = 0 := by omega
    have e7 : l = bytesOf k q z' 4 := Option.some.inj (g2.symm.trans (W.set.bytes_buf t hq (by unfold At.size; omega) (by decide) (by decide) e6))
    obtain rfl := List.mem_singleton.1 hst
    obtain rfl := Ev.acc.inj (List.mem_singleton.1 ha)
    refine ⟨t, i, j, z', _, by rw [← e7]; exact L.ev, e6, ?_⟩
    obtain ⟨hln, hi⟩ := (none_at (.tail _ (.head _)) L.lt.le L.past h5 (by decide) h480 (by decide)).1 ((W.way t).passed1 (i := i) (p := 480) (q := 449) (r := 320) (u := 481) L.lt.le h5 (by decide) (by rw [h480]; decide) (by decide) count_tests.2.1.1 count_tests.2.1.2 (by decide))
    have hb := base_kept (.tail _ (.head _)) L.lt.le L.past h5 (by decide) h480 (by decide)
    have e8 := rd_ok N.win N.lt32 N.on.2 (by rw [show (W.st t i).pc = 480 from h5]; exact o480)
    rw [g4] at e8
    simp only [Term.eval, op_add, op_mad, op_mov, hb, ln_num L.lt.le] at e8
    rw [Option.some.inj e8]
    unfold item at hi
    obtain ⟨h6, h7⟩ := store_num (b := 5 * wp t + 20 * t.1.val) (r := wp t + 4 * t.1.val) (l := ln t) (by omega) (by omega) hln W.set.rows_le
    exact h6.le.trans h7
  · left
    have h6 := List.all_eq_true.1 row_clear_lines y hy
    rw [h5] at h6
    split at h6
    · rename_i a n hl'
      obtain rfl := Nat.eq_of_beq_eq_true h6
      obtain ⟨v, l, n, -, -, -, g4, rfl⟩ := N.did_st1 W.set hv hl'
      obtain rfl := List.mem_singleton.1 hst
      obtain rfl := Ev.acc.inj (List.mem_singleton.1 ha)
      cases g4
      simp [Exec.wv, L.ev, Exec.acc?, Op.mapR]
    · cases h6
end World
end Lachesis.MegaMoeEightGpus
