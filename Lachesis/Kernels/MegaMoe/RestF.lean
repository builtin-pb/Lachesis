import Kernels.MegaMoe.RestC
import Kernels.MegaMoe.OutM
import Kernels.MegaMoe.OthersH

/-! # A run that ends has written all of the output

Row `r` of the last copy is block `r % 1184 % 148`'s, its warp `r % 1184 / 148` of the last eight, in the loop's round `r / 1184`; and in each round each lane makes its eight stores. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat}

/-- How often a lane of the last eight warps has been at line 5434, by its line. -/
def z5434 : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5435, 0), (5435, 5873, 1), (5923, 5924, 1)]
/-- How much oftener a lane has been at the loop's head than at line `p` of the loop, by its line. -/
def zLoop (p : Nat) : List (Nat × Nat × Int) := [(0, 27, 0), (117, 122, 0), (138, 143, 0), (240, 245, 0), (246, 248, 0), (1170, 1172, 0), (1184, 1189, 0), (2731, 2738, 0), (2739, 5455, 0), (5455, p + 1, 1), (p + 1, 5873, 0), (5923, 5924, 0)]
theorem loop_tabs : tabX 4294901760 [] z5434 [(5434, 1)] = true ∧ ∀ p ∈ 5871 :: outLs, tabX 4294901760 [] (zLoop p) [(5454, 1), (p, -1)] = true := by decide +kernel
/-- The first row of a warp. -/
def rowB : Term := .ternary (.madLo 32) (.binary (.add 32) (.var 284) (.lit 4294967288)) (.lit 148) (.unary .mov (.var 3))
theorem loop_brs : (line 5434 = (some (4949, true), .bra 5923) ∧ look (bankAt 5434) 4949 = some (.binary (.setp .ge 32 false) rowB (.var 43516))) ∧ (line 5871 = (some (5327, true), .bra 5454) ∧ look (bankAt 5871) 5327 = some (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 160416) (.lit 1184)) (.var 43516))) ∧
    flatOn 5435 19 = true := by decide +kernel

namespace World
/-- What a store of the last part records: its element `q` holds the output's byte that the row, the lane, the store and `q` say. -/
theorem Ended.out_there (E : W.Ended) (hi : i < (W.runs t).length) {n q b : Nat} (hn : outLs[n]? = some (W.pc t i)) (hq : q < 4) (hb : b < 4) (hx : 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * q + b < Arr.size k .output) :
    ∃ w, W.H.Writes w ∧ ¬W.H.IsInit w ∧ W.H.In w (.heap 1 (4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * q + b)) := by
  have hln := List.all_eq_true.1 out_lines _ (List.mem_of_getElem? hn)
  split at hln
  swap
  · cases hln
  rename_i a x0 x1 x2 x3 heq
  have hv0 := out_val hi (E.past t i) hn (by rw [eq_of_beq hln]; exact .head _)
  simp only at hv0
  have Nx := W.nx (List.getElem?_eq_getElem hi)
  obtain ⟨told, pick, hst⟩ := Nx.step_of (show line (W.st t i).pc = _ from heq) (E.valid hi)
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hst
  obtain ⟨v', e1, ls, e2, xs, e3, e4, -⟩ := hst
  rw [hv0] at e1; cases e1
  have hxs : xs.length = 4 := by simpa using (Front.mapM_getElem? e3).1
  unfold Env.elems at e2
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at e2
  obtain ⟨_, -, e2⟩ := e2
  obtain ⟨hls, e5⟩ := Front.mapM_getElem? e2
  have hls : ls.length = 4 := by rw [hls]; rfl
  have e5 := e5 q
  rw [show (List.range [x0, x1, x2, x3].length)[q]? = some q from List.getElem?_range hq, Option.bind_some, List.getElem?_eq_getElem (show q < ls.length by omega)] at e5
  have e6 := (Front.mapM_getElem? e5).2 b
  rw [List.getElem?_range hb, Option.bind_some, W.set.global, show Arr.output.addr k + 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + q * 4 + b = Arr.output.addr k + (4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * q + b) by omega, W.set.arr_loc .output hx] at e6
  have own : ownAt W.runs t i 0 q = some (.acc ⟨ls[q], .write .weak (xs[q] % 2 ^ (8 * 4))⟩) := by
    simp only [ownAt, List.getElem?_eq_getElem hi, Option.bind_eq_bind, Option.bind_some, ← e4, List.getElem?_cons_zero, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [List.length_zip]; omega), Option.map_some, List.getElem_zip]
  obtain ⟨w, hw⟩ := E.past t (i + 1) i (Nat.lt_succ_self i) own
  exact ⟨w, by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR], not_init_own hw, by simp only [Exec.In, Exec.fp, hw, Ev.fp]; exact List.mem_of_getElem? e6.symm⟩

/-- A line of the loop, since its loop's head. -/
theorem loop_head (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 5455 ≤ W.pc t i ∧ W.pc t i < 5872) : ∃ j < i, W.pc t j = 5454 ∧ W.ρ t i 160416 = W.ρ t j 160416 ∧ cnt (W.st t) 5454 i = cnt (W.st t) 5454 j + 1 := by
  have T := W.way t
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom d5454 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (T.pc_lt hi)
  have no : ∀ m, j < m → m ≤ i → W.pc t m ≠ 5454 := fun m h4 h5 h6 => by have := h3 m h4 h5; rw [show (W.st t m).pc = 5454 from h6] at this; cases this
  refine ⟨j, h1, h2, T.hold (H := 5454) (v := 160416) (fun q hq ho => by
      have := List.all_eq_true.1 own5454 q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this) (by decide) h1.le hi.le no, ?_⟩
  have h7 : cnt (W.st t) 5454 (j + 1) = cnt (W.st t) 5454 j + 1 := by simp only [cnt, show (W.st t j).pc = 5454 from h2, ite_true]
  rw [← h7]
  exact cnt_same (by omega) fun m h8 h9 => no m (by omega) h9.le

/-- **Every round that has a row is made**: a lane is at line `p` of the loop in round `q`, if its row in that round is one. -/
theorem Ended.round_there (E : W.Ended) (hw : 8 ≤ wp t) {p : Nat} (hp : p ∈ 5871 :: outLs) {q : Nat} (hq : 148 * (wp t - 8) + t.1.val + 1184 * q < rows k) : ∃ i < (W.runs t).length, W.pc t i = p ∧ W.ρ t i 160416 = 148 * (wp t - 8) + t.1.val + 1184 * q := by
  have T := W.way t
  have hm := mask_ep W hw
  have hR := (out_room W).2.2.2
  have hc := W.set.cta t
  have h16 := W.wp_lt t
  obtain ⟨I, hI, hIp⟩ := E.exit t
  have rng : ∀ p ∈ 5871 :: outLs, 5455 ≤ p ∧ p < 5872 ∧ tab (zLoop p) p = some 1 ∧ tab (zLoop p) 5923 = some 0 := by decide
  -- at the end each line has been come to as often as the head
  have total : ∀ p ∈ 5871 :: outLs, cnt (W.st t) p I = cnt (W.st t) 5454 I := fun p hp => by
    have := potX_at (tabX_all (loop_tabs.2 p hp)) hm shuns_nil (show I ≤ _ by omega) (E.past t I) (a := 0) (by rw [hIp]; decide) (by rw [hIp]; exact (rng p hp).2.2.2)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
  -- a visit's round, and its row
  have round : ∀ {p n : Nat}, p ∈ 5871 :: outLs → n < cnt (W.st t) p I → ∃ i < I, W.pc t i = p ∧ cnt (W.st t) 5454 i = n + 1 ∧ W.ρ t i 160416 = 148 * (wp t - 8) + t.1.val + 1184 * n := fun {p n} hp hn => by
    obtain ⟨i, h1, h2, h3⟩ := T.nth hn
    have h2 : W.pc t i = p := h2
    have hi : i < (W.runs t).length := by omega
    have h4 := potX_at (tabX_all (loop_tabs.2 p hp)) hm shuns_nil hi.le (E.past t i) (a := 1) (T.pc_lt hi) (by rw [h2]; exact (rng p hp).2.2.1)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3] at h4
    obtain ⟨j, g1, g2, g3, g4⟩ := loop_head hi (E.past t i) (by rw [h2]; exact ⟨(rng p hp).1, (rng p hp).2.1⟩)
    have g5 := (out_row (show j ≤ _ by omega) (E.past t j) g2).2
    exact ⟨i, h1, h2, by omega, by rw [g3, g5, show cnt (W.st t) 5454 j = n by omega]⟩
  have hQ : q < cnt (W.st t) 5454 I := by
    by_contra hQ
    have hb : rows k < 2 ^ 32 := lt_of_le_of_lt hR (by decide)
    rcases Nat.eq_zero_or_pos (cnt (W.st t) 5454 I) with h0 | h0
    · -- it goes into the loop
      obtain ⟨i, hi, hpc⟩ := E.visits loop_tabs.1 rfl hm shuns_nil
      have g1 : W.pc t (i + 1) = 5435 := by
        by_contra hne
        refine (took_br hi hpc loop_brs.1.1 loop_brs.1.2).1 hne ?_
        obtain ⟨-, a2, a3⟩ := on_day hpc (by decide) E hi
        simp only [rowB, Term.eval, op_mov, op_add, op_mad, op_ge, a2, a3, rows_at hi.le (E.past t i) (by omega)]
        exact ite_eq_right (by omega)
      have g2 : i + 1 < (W.runs t).length := by
        by_contra h
        rw [show i + 1 = (W.runs t).length by omega, E.last t] at g1; revert g1; decide
      obtain ⟨g3, g4⟩ := ahead (t := t) (n := 19) le_rfl loop_brs.2.2 g1 g2.le fun n hn => by rw [E.last t]; unfold len; omega
      have g5 : i + 1 + 19 < I := by
        rcases Nat.lt_trichotomy (i + 1 + 19) I with h | h | h
        · exact h
        · rw [h, hIp] at g4; omega
        · rw [show i + 1 + 19 = (W.runs t).length by omega, E.last t] at g4; unfold len at g4; omega
      have := cnt_up (st := W.st t) (K := 5454) (show i + 1 + 19 + 1 ≤ I from g5)
      simp only [cnt, show (W.st t (i + 1 + 19)).pc = 5454 from g4, ite_true] at this
      omega
    · -- and round again
      obtain ⟨i, h1, h2, h3, h4⟩ := round (p := 5871) (n := cnt (W.st t) 5454 I - 1) (.head _) (by rw [total _ (.head _)]; omega)
      have hi : i < (W.runs t).length := by omega
      have g1 : W.pc t (i + 1) = 5454 := by
        by_contra hne
        have := (took_br hi h2 loop_brs.2.1.1 loop_brs.2.1.2).2 hne
        simp only [Term.eval, op_add, op_lt, rows_at hi.le (E.past t i) (by omega), h4] at this
        rw [ite_eq_left (by omega)] at this; cases this
      have g5 : i + 1 < I := by
        rcases Nat.lt_or_eq_of_le (show i + 1 ≤ I from h1) with h | h
        · exact h
        · rw [h, hIp] at g1; cases g1
      have := cnt_up (st := W.st t) (K := 5454) (show i + 1 + 1 ≤ I from g5)
      simp only [cnt, show (W.st t (i + 1)).pc = 5454 from g1, show (W.st t i).pc = 5871 from h2, ite_true] at this
      simp only [show ¬(5871 : Nat) = 5454 by decide, ite_false] at this
      omega
  obtain ⟨i, h1, h2, -, h4⟩ := round hp (by rw [total p hp]; exact hQ)
  exact ⟨i, by omega, h2, h4⟩

/-- **Every byte of the output is written.** -/
theorem Ended.full (E : W.Ended) {j : Nat} (hj : j < Arr.size k .output) : ∃ w, W.H.Writes w ∧ ¬W.H.IsInit w ∧ W.H.In w (.heap 1 j) := by
  have hsz : Arr.size k .output = 4096 * rows k := by simp [Arr.size]
  have hR := (out_room W).2.2.2
  obtain ⟨r, hr⟩ : ∃ r, r = j / 4096 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = j % 4096 / 512 := ⟨_, rfl⟩
  obtain ⟨t, t1, t2, t3⟩ := W.thread (r % 1184 % 148) (8 + r % 1184 / 148) (j % 512 / 16) (by omega) (by omega) (by omega)
  have hn8 : n < 8 := by omega
  have hp : outLs[n]? = some (outLs.getD n 0) ∧ outLs.getD n 0 ∈ 5871 :: outLs := (by decide : ∀ n < 8, outLs[n]? = some (outLs.getD n 0) ∧ outLs.getD n 0 ∈ 5871 :: outLs) n hn8
  have hrow : 148 * (wp t - 8) + t.1.val + 1184 * (r / 1184) = r := by omega
  obtain ⟨i, h1, h2, h3⟩ := E.round_there (t := t) (by omega) hp.2 (q := r / 1184) (by omega)
  rw [hrow] at h3
  have he : 4096 * W.ρ t i 160416 + 16 * ln t + 512 * n + 4 * (j % 16 / 4) + j % 4 = j := by rw [h3, t3]; omega
  have := E.out_there h1 (n := n) (q := j % 16 / 4) (b := j % 4) (by rw [h2]; exact hp.1) (by omega) (by omega) (by rw [he]; exact hj)
  rwa [he] at this
end World
end Lachesis.MegaMoe
