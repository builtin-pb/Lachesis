import Kernels.MegaMoeEightGpus.SlicesL
import Kernels.MegaMoeEightGpus.PoolD

/-! # Which maps the tokens' loader names, by its task's kind, and which bytes it reads -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The number of a low tile's map. -/
def lowTileT : Term := .binary (.add 64) (.binary (.add 64) (.lit 6029312) (.binary (.mulWide 32 false) (.binary (.add 32) (.var 9884) (.lit 4294967295)) (.lit 1792)))
  (.binary (.mulWide 32 false) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 10404) (.lit 15)) (.lit 4)) (.lit 4294967295)) (.lit 128))
theorem lowTile_num {y r : Nat} (h1 : 1 ≤ y) (h2 : y ≤ 4) (h3 : 1 ≤ r) (h4 : r ≤ 176) : ((6029312 + (y + 4294967295) % 2 ^ 32 % 2 ^ 32 * (1792 % 2 ^ 32)) % 2 ^ 64 + ((r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 4 + 4294967295) % 2 ^ 32 % 2 ^ 32 * (128 % 2 ^ 32)) % 2 ^ 64 = 6029312 + 1792 * (y - 1) + 128 * ((r + 15) / 16 - 1) := by
  rw [show (y + 4294967295) % 2 ^ 32 % 2 ^ 32 = y - 1 by omega, show ((r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 4 + 4294967295) % 2 ^ 32 % 2 ^ 32 = (r + 15) / 16 - 1 by omega]
  omega
theorem whole_line : line 1308 = (some (994, true), .bra 1316) ∧ look (bankAt 1308) 994 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 10404) (.lit 15)) (.lit 191)) ∧ (118432, some (.var 118176)) ∈ edge 1308 1316 ∧ (118432, some lowTileT) ∈ edge 1315 1316 ∧
    domOk 1316 [(1317, 1450)] = true ∧ predT 1316 = [1308, 1315] ∧ headOf 1315 ≤ 1308 ∧ headOfVar 118432 = some 1316 ∧ (cutOf 1316).isSome := by decide +kernel

/-- A tile's first row there: the tile's, or for the pair's second block the middle of what it has. -/
def tileT : Term := .ternary .selp (tile640 9892) (.var 9892) (.binary (.setp .lt 32 false) (.var 9884) (.lit 3))
def firstT : Term := .ternary (.madLo 32) tileT (.lit 192) (.ternary .selp (.binary (.and 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 10404) (.lit 15)) (.lit 1)) (.lit 2147483640)) (.lit 0) (.binary (.setp .ne 32 false) (.unary .mov (.var 0)) (.lit 0)))
theorem line1413 : line 1413 = (none, .cpBulk .cluster (.sp .global) (.disp 1084 32 0) (.reg 1038) (.tile [[.reg 1078, .reg 1034]]) (some (.disp 1082 32 0)) none false) ∧ rd (bankAt 1413) (.reg 1038) = some (mapAtT 118432) ∧ rd (bankAt 1413) (.reg 1078) = some (.binary (.shl 32) (.var 119969) (.lit 7)) ∧ rd (bankAt 1413) (.reg 1034) = some firstT := by decide +kernel
theorem line1417 : line 1417 = (none, .cpBulk .cluster (.sp .global) (.disp 1087 32 0) (.reg 1042) (.tile [[.reg 1032, .reg 1050]]) (some (.disp 1082 32 0)) none false) ∧ rd (bankAt 1417) (.reg 1042) = some (mapAtT 119200) ∧ rd (bankAt 1417) (.reg 1032) = some (.binary (.shl 32) tileT (.lit 8)) ∧ rd (bankAt 1417) (.reg 1050) = some (.var 119969) := by decide +kernel
theorem half_rows : ∀ r < 193, ((r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 1 &&& 2147483640) % 2 ^ 32 = (r + 15) / 16 * 8 := by decide +kernel
/-- The maps of the rows and of the scales, by the kind; and the low ones. -/
theorem maps_in {b : Nat} {a : Arr → Nat} {kd : Nat} (h : 1 ≤ kd ∧ kd ≤ 4) :
    (∃ lines, (2 ^ 42 + mapA kd, lineMap (b + (rowsA kd).1) (rowsA kd).2 lines 128 96) ∈ placed b a) ∧ (2 ^ 42 + mapS kd, scaleMap (b + (rowsS kd).1) (rowsS kd).2.1 (rowsS kd).2.2 256) ∈ placed b a ∧
      ∀ q < 11, ∃ lines, (2 ^ 42 + (6029312 + 1792 * (kd - 1) + 128 * q), lineMap (b + (rowsA kd).1) (rowsA kd).2 lines 128 (8 * (q + 1))) ∈ placed b a := by
  have hi : ∀ {i : Nat} {m : Tmap}, (eighteen b a)[i]? = some m → (2 ^ 42 + 2 ^ 18 * (i + 5), m) ∈ placed b a := fun {i m} h => by
    refine List.mem_append_left _ (List.mem_map.2 ⟨(m, 4 + i), ?_, ?_⟩)
    · rw [List.mk_mem_zipIdx_iff_le_and_getElem?_sub, Nat.add_sub_cancel_left]; exact ⟨Nat.le_add_right .., h⟩
    · show (place (4 + i), m) = _
      unfold place paramGeneric
      rw [show 4 + i + 1 = i + 5 by omega]
  have lo : ∀ {t : Nat} {off w l : Nat}, [(At.row, 7168, 122880), (At.inner, 3072, 122880), (At.token, 7168, 17280), (At.sharedInner, 3072, 17280)][t]? = some (off, w, l) → ∀ q < 11, (2 ^ 42 + (6029312 + 1792 * t + 128 * q), lineMap (b + off) w l 128 (8 * (q + 1))) ∈ placed b a := fun {t off w l} h q hq => by
    refine List.mem_append_right _ (List.mem_map.2 ⟨(128 * (14 * t + q), lineMap (b + off) w l 128 (8 * (q + 1))), List.mem_flatMap.2 ⟨((off, w, l), t), ?_, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩, ?_⟩)
    · rw [List.mk_mem_zipIdx_iff_le_and_getElem?_sub]; exact ⟨Nat.zero_le _, h⟩
    · show (place 22 + 128 * (14 * t + q), _) = _
      unfold place paramGeneric
      congr 1; omega
  obtain ⟨h1, h2⟩ := h
  interval_cases kd
  · exact ⟨⟨_, hi (i := 0) rfl⟩, hi (i := 1) rfl, fun q hq => ⟨_, lo (t := 0) rfl q hq⟩⟩
  · exact ⟨⟨_, hi (i := 5) rfl⟩, hi (i := 6) rfl, fun q hq => ⟨_, lo (t := 1) rfl q hq⟩⟩
  · exact ⟨⟨_, hi (i := 9) rfl⟩, hi (i := 10) rfl, fun q hq => ⟨_, lo (t := 2) rfl q hq⟩⟩
  · exact ⟨⟨_, hi (i := 14) rfl⟩, hi (i := 15) rfl, fun q hq => ⟨_, lo (t := 3) rfl q hq⟩⟩

namespace World
/-- A task has from 1 to 192 rows. -/
theorem task_height (S : Sums W) {c n kd b r : Nat} (hk : kd ∈ sorts) (h0 : W.Posted c n 0 kd) (h4 : W.Posted c n 4 b) (h5 : W.Posted c n 5 r) : 1 ≤ r ∧ r ≤ 192 := by
  obtain ⟨e, h1⟩ := word_all h0 (x' := 1) (by decide)
  obtain ⟨q, h2⟩ := word_all h0 (x' := 2) (by decide)
  simp only [sorts, List.mem_cons, List.not_mem_nil, or_false] at hk
  by_cases hk' : kd = 1 ∨ kd = 2
  · obtain ⟨-, a1, -, rfl⟩ := post_words S h0 hk' h1 h2 h4 h5
    exact ⟨Arith.tall_pos.2 a1, (Arith.tall_le _ _).2⟩
  · obtain ⟨-, -, a1, rfl⟩ := post_shared S h0 (by omega) h1 h2 h4 h5
    unfold Arith.blk at a1; omega

/-- **The maps of a task by its kind**: of the numbers, whole or of as many rows as the tile has, and of their scales. -/
theorem loader_map (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1329 ≤ W.pc t i ∧ W.pc t i < 1429) :
    (1 ≤ W.ρ t i 9884 ∧ W.ρ t i 9884 ≤ 4) ∧ W.ρ t i 119200 = mapS (W.ρ t i 9884) ∧ (1 ≤ W.ρ t i 10404 ∧ W.ρ t i 10404 ≤ 192) ∧
      (W.ρ t i 118432 = mapA (W.ρ t i 9884) ∧ 176 < W.ρ t i 10404 ∨ ∃ q < 11, (W.ρ t i 10404 + 15) / 16 = q + 1 ∧ W.ρ t i 118432 = 6029312 + 1792 * (W.ρ t i 9884 - 1) + 128 * q) := by
  have T := W.way t
  have hw := la_warp hi hp (by omega)
  obtain ⟨n, a1, a2, a3, a4, a5, -⟩ := la_words hi hp (by omega)
  have hr := task_height S a3 a2 a4 a5
  have hk : 1 ≤ W.ρ t i 9884 ∧ W.ρ t i 9884 ≤ 4 := (by decide : ∀ x ∈ sorts, 1 ≤ x ∧ x ≤ 4) _ a3
  obtain ⟨-, -, -, -, -, -, b6⟩ := la_task hw hi.le hp (by omega)
  refine ⟨hk, b6 (by omega), hr, ?_⟩
  obtain ⟨t1, t1', e1, e2, d1, d2, d3, d4, d5⟩ := whole_line
  obtain ⟨J, hJ, hJp, hin⟩ := T.since_dom d1 hi.le (winOne.2 (show 1317 ≤ W.pc t i ∧ W.pc t i < 1450 by omega)) (show W.pc t i < tlen by unfold tlen; omega)
  have hJp : W.pc t J = 1316 := hJp
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := by
    cases J with
    | zero => rcases T.code.cases with ⟨-, h0⟩ | ⟨-, h0⟩ <;> (have h1 := T.pc0; rw [h0] at h1; rw [show (W.st t 0).pc = 1316 from hJp] at h1; cases h1)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hmp := came_from W hm hJp (by decide) (by decide) d5
  rw [d2] at hmp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
  have hold : W.ρ t i 118432 = W.ρ t (m + 1) 118432 := T.same d4 (by decide) hJ.le hi.le fun q h1 h2 h3 => by have := (winOne.1 (hin q h1 h2)).1; omega
  have hv : ∀ q ∈ [1223, 1288], W.ρ t i (ans q 0) = W.ρ t m (ans q 0) := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    refine T.hold_ans (i := m) (by decide) (by unfold len; omega) (by omega) hi.le fun q' h1 h2 h3 => ?_
    change W.pc t q' = q at h3
    by_cases h4 : q' = m
    · subst h4; omega
    by_cases h5 : q' = m + 1
    · subst h5; omega
    have := (winOne.1 (hin q' (by omega) h2.le)).1
    change 1317 ≤ W.pc t q' at this; omega
  have k1 : W.ρ t i 9884 = W.ρ t m 9884 := hv 1223 (by simp)
  have k2 : W.ρ t i 10404 = W.ρ t m 10404 := hv 1288 (by simp)
  rw [k2] at hr
  rcases hmp with h' | h'
  · left
    have hc := (took_br hm h' t1 t1').1 (by rw [hJp]; decide)
    rw [Term.eval, op_gt] at hc
    have hc := ite10 hc
    simp only [Term.eval, op_add] at hc
    obtain ⟨-, -, -, -, -, b5, -⟩ := la_task (W := W) hw hm.le (hp.mono (by omega)) (by omega)
    rw [hold, edge_far W hm h' hJp rfl e1 (by decide), k1, k2]
    exact ⟨b5 (by omega), by omega⟩
  · right
    have hc := T.passed1 (i := m) (p := 1315) (q := 1308) (r := 994) (u := 1316) hm.le h' (by decide) d3 (by decide) t1 t1' (by decide)
    rw [Term.eval, op_gt] at hc
    have hc := ite01 hc
    simp only [Term.eval, op_add] at hc
    rw [k1] at hk
    refine ⟨(W.ρ t m 10404 + 15) / 16 - 1, by omega, by omega, ?_⟩
    rw [hold, edge_far W hm h' hJp rfl e2 (by decide), k1]
    simp only [lowTileT, Term.eval, op_add, op_wide32, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]
    exact lowTile_num hk.1 hk.2 hr.1 (by omega)

set_option maxHeartbeats 1600000 in
/-- **What the tokens' loader's copies read**: line 1413 rows of its task's tile, 1417 a column of their scales. `ρ 9884` is the task's kind, `ρ 9892` its tile, `ρ 10404` its rows, `ρ 119969` the step. -/
theorem loader_copy (S : Sums W) {e i0 : W.E} {b : Access Loc W.E .unit} {y : Ev Loc} {t : Thread k} {i o : Nat} (he : W.H.ev e = .unit i0 b) (h0 : W.H.ev i0 = .own t (t, i) 0 y) (hpc : W.pc t i = 1413 ∨ W.pc t i = 1417) (hw : ¬W.H.Writes e) (hm : W.H.IsMemOp e) (hl : W.H.In e (buf k o)) :
    (1 ≤ W.ρ t i 9884 ∧ W.ρ t i 9884 ≤ 4) ∧
      (W.pc t i = 1413 ∧ (∃ z < (W.ρ t i 10404 + 15) / 16 * 16, ∃ x < 128, o = (rowsA (W.ρ t i 9884)).1 + (rowsA (W.ρ t i 9884)).2 * (192 * W.ρ t i 9892 + z) + 128 * W.ρ t i 119969 + x) ∨
        W.pc t i = 1417 ∧ ∃ z < 256, ∃ x < 4, o = (rowsS (W.ρ t i 9884)).1 + 4 * ((rowsS (W.ρ t i 9884)).2.1 * W.ρ t i 119969 + 256 * W.ρ t i 9892 + z) + x) := by
  have me : W.Mine e := ⟨t, by simp [Exec.thOf, he, h0]⟩
  rcases lands me hm hl with ⟨t', i', j', a', L⟩ | ⟨t', i', Cp⟩
  · have := L.ev; rw [he] at this; cases this
  obtain ⟨i1, a1, x1, q1, q2⟩ := Cp.ev
  obtain ⟨rfl, rfl⟩ : t' = t ∧ i' = i := by
    rw [he] at q1; cases q1
    rw [h0] at q2; injection q2 with q2 q3
    exact ⟨(eq_of_heq (Sigma.mk.inj q2).2).symm, (Prod.mk.inj q3).2.symm⟩
  have hi := Cp.lt
  have hp := Cp.past
  have N := W.nx (List.getElem?_eq_getElem hi)
  have r1 : 1329 ≤ W.pc t' i' ∧ W.pc t' i' < 1429 := by omega
  have hstep := step_low hi.le (by omega : 1380 ≤ W.pc t' i' ∧ W.pc t' i' < 1429)
  obtain ⟨n, a1', a2, a3, a4, a5, a7⟩ := la_words hi hp (by omega)
  obtain ⟨g1, g2, g3, -⟩ := loader_map S hi hp r1
  have hs56 : W.ρ t' i' 119969 < 56 := by
    rcases posted_kind a2 a7 with h | ⟨-, h⟩ | ⟨-, h⟩
    · omega
    · rw [h] at hstep; omega
    · rw [h] at hstep; omega
  obtain ⟨s3, h3⟩ := word_all a2 (x' := 3) (by decide)
  have hb := tile_low S ⟨a2, a4, h3⟩ (by omega)
  have hB := buf_room W W.set.gpu
  have hBz := hB.2.1
  have hsz : At.size = 3699186432 := rfl
  have hrk : W.ρ t' i' 0 = rk t' := (fit hi.le hp (by omega)).1.base 0 rfl
  have htile : tileT.eval (W.ρ t' i') = W.ρ t' i' 9892 := by
    simp only [tileT, Term.eval, tile640_eval rfl hb, op_sel]; split <;> rfl
  obtain ⟨dw, sw, dst, src, sz, mb, hln, vd, vs, hvd, hvs, hcp⟩ := Cp.at_
  have key : ∀ {r0 r1 : Nat} {m : Tmap} {x0 x1 : Nat} {sz' : Span Nat}, sz = sz' → sz' = .tile [[.reg r0, .reg r1]] → (env k t').tmap vs = some m → (W.st t' i').regs r0 = some x0 → (W.st t' i').regs r1 = some x1 → sw = .sp .global → dw = .cluster →
      ∃ sh ps, m.bytes [toInt 32 x0, toInt 32 x1] sh = some ps ∧ ∃ p ∈ ps, p.1 = some (C.buffer k.r k.r + o) := fun {r0 r1 m x0 x1 sz'} e1 e2 e3 e4 e5 e6 e7 => by
    subst e1 e2 e6 e7
    rw [ite_eq_left rfl, e3] at hcp
    rcases hcp with ⟨h, -⟩ | ⟨M, ps, h5, h6, h7⟩
    · cases h
    obtain rfl : M = some m := h6.resolve_right fun h => by cases h.1
    rcases h7 with ⟨h, -⟩ | ⟨-, -, p, h7, q, h8, h9⟩
    · exact absurd h hw
    rw [Env.copies_tile] at h5
    obtain ⟨cs', hcs, h5⟩ := bind_iff.1 h5
    simp only [List.mapM_cons, List.mapM_nil, TState.val, e4, e5, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hcs
    subst hcs
    simp only [Option.bind_eq_bind, Option.bind_some] at h5
    obtain ⟨_, -, h5⟩ := bind_iff.1 h5
    simp only [ite_true] at h5
    obtain ⟨_, -, h5⟩ := bind_iff.1 h5
    exact ⟨_, ps, h5, p, h7, by rw [h8]; exact congrArg some (h9.buffer W.set W.set.gpu).1⟩
  refine ⟨g1, ?_⟩
  rcases hpc with hpc | hpc
  · left
    refine ⟨hpc, ?_⟩
    obtain ⟨l1, l2, l3, l4⟩ := line1413
    rw [hpc, l1] at hln
    obtain ⟨-, hln⟩ := Prod.mk.inj hln
    injection hln with c1 c2 c3 c4 c5 c6
    subst c4
    have v1 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1038) (by rw [show (W.st t' i').pc = 1413 from hpc]; exact l2)
    have v2 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1078) (by rw [show (W.st t' i').pc = 1413 from hpc]; exact l3)
    have v3 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1034) (by rw [show (W.st t' i').pc = 1413 from hpc]; exact l4)
    rw [hvs] at v1
    have v1 := Option.some.inj v1
    have e2 : (Term.binary (.shl 32) (.var 119969) (.lit 7)).eval (W.ρ t' i') = 128 * W.ρ t' i' 119969 := by simp only [Term.eval, op_shl _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]; omega
    have e3 : ∃ z0, firstT.eval (W.ρ t' i') = 192 * W.ρ t' i' 9892 + z0 ∧ z0 ≤ (W.ρ t' i' 10404 + 15) / 16 * 8 := by
      simp only [firstT, Term.eval, htile, op_mad, op_sel, op_and, op_add, op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), half_rows _ (show W.ρ t' i' 10404 < 193 by omega)]
      split
      · exact ⟨0, by omega, Nat.zero_le _⟩
      · exact ⟨_, by omega, le_rfl⟩
    obtain ⟨z0, e3, e4⟩ := e3
    rw [e2] at v2; rw [e3] at v3
    have hw7 : (rowsA (W.ρ t' i' 9884)).2 ≤ 7168 := (by decide : ∀ x ≤ 4, (rowsA x).2 ≤ 7168) _ g1.2
    have fin : ∀ {box lines : Nat}, (env k t').tmap vs = some (lineMap (C.buffer k.r k.r + (rowsA (W.ρ t' i' 9884)).1) (rowsA (W.ρ t' i' 9884)).2 lines 128 box) → (W.ρ t' i' 10404 + 15) / 16 * 8 + box ≤ (W.ρ t' i' 10404 + 15) / 16 * 16 → ∃ z < (W.ρ t' i' 10404 + 15) / 16 * 16, ∃ x < 128, o = (rowsA (W.ρ t' i' 9884)).1 + (rowsA (W.ρ t' i' 9884)).2 * (192 * W.ρ t' i' 9892 + z) + 128 * W.ρ t' i' 119969 + x := fun {box lines} hm' hbox => by
      obtain ⟨sh, ps, f1, p, f2, f3⟩ := key c5.symm rfl hm' v2 v3 c2.symm c1.symm
      obtain ⟨x, y, b', -, -, h3, h4, h5, h6, h7, h8⟩ := tile_two f1 (a0 := ⟨(rowsA (W.ρ t' i' 9884)).2, 1, 128, 1⟩) (a1 := ⟨lines, (rowsA (W.ρ t' i' 9884)).2, box, 1⟩) rfl rfl rfl p f2 _ f3
      have h6 := h6 rfl
      rw [toInt_low (by omega)] at h5 h6
      rw [toInt_low (by omega)] at h3 h4
      have h8 : C.buffer k.r k.r + o = C.buffer k.r k.r + (rowsA (W.ρ t' i' 9884)).1 + (x * 1 + y * (rowsA (W.ρ t' i' 9884)).2) + b' := h8
      have h7 : b' < 1 := h7
      have h6 : (x : Int) < (128 * W.ρ t' i' 119969 : Nat) + (128 : Nat) := h6
      have h4 : (y : Int) < (192 * W.ρ t' i' 9892 + z0 : Nat) + (box : Int) := h4
      obtain ⟨z, rfl⟩ : ∃ z, y = 192 * W.ρ t' i' 9892 + z := ⟨y - 192 * W.ρ t' i' 9892, by omega⟩
      obtain ⟨x', rfl⟩ : ∃ x', x = 128 * W.ρ t' i' 119969 + x' := ⟨x - 128 * W.ρ t' i' 119969, by omega⟩
      refine ⟨z, by omega, x', by omega, ?_⟩
      rw [Nat.mul_comm (rowsA _).2 _]; omega
    rcases (loader_map S hi hp r1).2.2.2 with ⟨g4, g5⟩ | ⟨q, g4, g5, g6⟩
    · obtain ⟨lines, hM⟩ := (maps_in (b := C.buffer k.r k.r) (a := Arr.addr k.g) g1).1
      rw [mapAtT_eval g4 (by have : mapA (W.ρ t' i' 9884) ≤ 4980736 := (by decide : ∀ x ≤ 4, mapA x ≤ 4980736) _ g1.2; omega)] at v1
      exact fin (by rw [v1]; exact W.set.tmap t' hM) (by omega)
    · obtain ⟨lines, hM⟩ := (maps_in (b := C.buffer k.r k.r) (a := Arr.addr k.g) g1).2.2 q g4
      rw [mapAtT_eval g6 (by omega)] at v1
      exact fin (by rw [v1]; exact W.set.tmap t' hM) (by omega)
  · right
    refine ⟨hpc, ?_⟩
    obtain ⟨l1, l2, l3, l4⟩ := line1417
    rw [hpc, l1] at hln
    obtain ⟨-, hln⟩ := Prod.mk.inj hln
    injection hln with c1 c2 c3 c4 c5 c6
    subst c4
    have v1 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1042) (by rw [show (W.st t' i').pc = 1417 from hpc]; exact l2)
    have v2 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1032) (by rw [show (W.st t' i').pc = 1417 from hpc]; exact l3)
    have v3 := rd_ok N.win N.lt32 N.on.2 (a := .reg 1050) (by rw [show (W.st t' i').pc = 1417 from hpc]; exact l4)
    rw [hvs] at v1
    have v1 := Option.some.inj v1
    have e2 : (Term.binary (.shl 32) tileT (.lit 8)).eval (W.ρ t' i') = 256 * W.ρ t' i' 9892 := by simp only [Term.eval, htile, op_shl _ _ _ (show 8 ≤ 32 by decide) (show 8 < 2 ^ 32 by decide)]; omega
    rw [e2] at v2
    rw [mapAtT_eval g2 (by have : mapS (W.ρ t' i' 9884) ≤ 5242880 := (by decide : ∀ x ≤ 4, mapS x ≤ 5242880) _ g1.2; omega)] at v1
    obtain ⟨sh, ps, f1, p, f2, f3⟩ := key c5.symm rfl (by rw [v1]; exact W.set.tmap t' (maps_in (b := C.buffer k.r k.r) (a := Arr.addr k.g) g1).2.1) v2 v3 c2.symm c1.symm
    obtain ⟨x, y, b', -, -, h3, h4, h5, h6, h7, h8⟩ := tile_two f1 (a0 := ⟨(rowsS (W.ρ t' i' 9884)).2.1, 4, 256, 1⟩) (a1 := ⟨(rowsS (W.ρ t' i' 9884)).2.2, 4 * (rowsS (W.ρ t' i' 9884)).2.1, 1, 1⟩) rfl rfl rfl p f2 _ f3
    have h6 := h6 rfl
    rw [toInt_low (by omega)] at h5 h6
    simp only [Term.eval] at h3 h4
    rw [toInt_low (by omega)] at h3 h4
    have h8 : C.buffer k.r k.r + o = C.buffer k.r k.r + (rowsS (W.ρ t' i' 9884)).1 + (x * 4 + y * (4 * (rowsS (W.ρ t' i' 9884)).2.1)) + b' := h8
    have h7 : b' < 4 := h7
    have h6 : (x : Int) < (256 * W.ρ t' i' 9892 : Nat) + (256 : Nat) := h6
    have h4 : (y : Int) < (W.ρ t' i' 119969 : Int) + (1 : Nat) := h4
    obtain rfl : y = W.ρ t' i' 119969 := by omega
    obtain ⟨z, rfl⟩ : ∃ z, x = 256 * W.ρ t' i' 9892 + z := ⟨x - 256 * W.ρ t' i' 9892, by omega⟩
    refine ⟨z, by omega, b', h7, ?_⟩
    rw [show W.ρ t' i' 119969 * (4 * (rowsS (W.ρ t' i' 9884)).2.1) = 4 * ((rowsS (W.ρ t' i' 9884)).2.1 * W.ρ t' i' 119969) by ring] at h8
    omega
end World
end Lachesis.MegaMoeEightGpus
