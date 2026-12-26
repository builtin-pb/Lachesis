import Kernels.MegaMoeEightGpus.StageA2
import Kernels.MegaMoeEightGpus.StageB
import Kernels.MegaMoeEightGpus.StageO
import Kernels.MegaMoeEightGpus.Jobs4
import Kernels.MegaMoeEightGpus.Room

/-!
# What the loaders' copies bring to a stage

In step `g` a stage gets four tiles: tokens (`j = 3`), their scales (4), weights (5) and theirs (6). Tokens have 64 bytes a row, of the tile's rows up to a multiple of 16; an expert's weights are FP4 and lie in eight bytes of each sixteen (`InStage`). -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- Where a stage begins, by the kind of what fills it (`fullL`): 3 the tokens, 4 their scales, 5 the weights, 6 theirs. -/
def stOff (j s : Nat) : Nat := bif Nat.beq j 3 then 47104 + 12288 * s else bif Nat.beq j 4 then 219136 + 1024 * s else bif Nat.beq j 5 then 120832 + 16384 * s else 225280 + 512 * s
/-- How many bytes it has. -/
def stLen (j : Nat) : Nat := bif Nat.beq j 3 then 12288 else bif Nat.beq j 4 then 1024 else bif Nat.beq j 5 then 16384 else 512
/-- The copies into the stages, by kind. -/
def putCp : List (Nat × Nat) := fullL.filter fun x => Nat.ble 3 x.2
/-- The number that names a copy's map. -/
def putV (j : Nat) : Nat := bif Nat.beq j 3 then 118432 else bif Nat.beq j 4 then 119200 else bif Nat.beq j 5 then 124064 else 124832
theorem puts_full : ∀ x ∈ putCp, x ∈ fullL ∧ 3 ≤ x.2 ∧ x.2 ≤ 6 := by decide
theorem put_lines : ∀ x ∈ fullL, 3 ≤ x.2 → x ∈ putCp := by decide

theorem stOff_eq {j : Nat} (h : 3 ≤ j ∧ j ≤ 6) (s : Nat) : stOff j s = stOff j 0 + stLen j * s ∧ stOff j 0 + 6 * stLen j ≤ 228352 ∧ 47104 ≤ stOff j 0 ∧ 512 ≤ stLen j ∧ stLen j ≤ 16384 ∧ stOff j s % 128 = 0 ∧ stLen j % 128 = 0 := by
  obtain ⟨h1, h2⟩ := h
  interval_cases j <;> refine ⟨?_, by decide, by decide, by decide, by decide, ?_, by decide⟩ <;> simp only [stOff, stLen, Nat.beq, Bool.cond_true, Bool.cond_false] <;> omega

/-- The copies' places name the stage of the step, and their maps are at the kind's number. -/
def dstOk (x : Nat × Nat) : Bool := Nat.ble 24 x.1 && Nat.blt x.1 6503 && match line x.1 with
  | (none, .cpBulk .cluster (.sp .global) dst src (.tile [_]) (some _) none false) => decide ((rd (bankAt x.1) src).bind mapT = some (putV x.2)) && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt x.1).testBit (2 * w + r) || (Nat.beq w (if x.2 = 3 ∨ x.2 = 4 then 4 else 5) && match rd (bankAt x.1) dst, termAt (lapOf w r).T x.1 with
    | some T, some F => eqOk x.1 r T (addT (addT (.var 4) (.lit (1024 + stOff x.2 0))) (mulT (remT (addT F (.lit 5)) 6) (stLen x.2)))
    | _, _ => false)
  | _ => false
theorem dsts_ok : (putCp.all dstOk) = true := by decide +kernel

/-- An entry that says that a step of the round has been waited for. -/
def deepOk : Stand → Bool
  | .by_ _ R d => [56, 24].all fun M => (R M).all fun x => Nat.ble 1 (x + d) && Nat.ble (x + d) M
  | _ => false
theorem deeps_ok : ((fullL ++ emptyL ++ [(2364, 0)]).all fun (p, _) => Nat.ble 24 p && Nat.blt p 6503 && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || (Nat.ble 4 w && Nat.ble w 6 && (standAt (walkOf w r).T p).any deepOk)) = true := by decide +kernel

variable {k : Job} {C : Calls} {W : World k C}

/-- How many bytes a copy of a kind brings, in step `g` of block `c`. -/
noncomputable def World.bytesOf (W : World k C) (c g j : Nat) : Nat := if j = 3 then tileB W c (turnOf W c g) else if j = 5 then matB W c (turnOf W c g) else stLen j
/-- Byte `o` of the shared array is one that step `g` fills with kind `j` of its data. -/
def World.InStage (W : World k C) (c g j o : Nat) : Prop := stOff j (g % 6) ≤ o ∧ o < stOff j (g % 6) + (if j = 3 then tileB W c (turnOf W c g) else stLen j) ∧ (j = 5 → halfAt W c (turnOf W c g) → o % 16 < 8)

/-- The number of a low tile's map. -/
def lowMapT : Term := .binary (.add 64) (.binary (.add 64) (.lit 6029312) (.binary (.mulWide 32 false) (.binary (.add 32) (.var 9884) (.lit 4294967295)) (.lit 1792)))
  (.binary (.mulWide 32 false) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 10404) (.lit 15)) (.lit 4)) (.lit 4294967295)) (.lit 128))
theorem low_num {y r : Nat} (h1 : 1 ≤ y) (h2 : y ≤ 4) (h3 : 1 ≤ r) (h4 : r ≤ 176) : ((6029312 + (y + 4294967295) % 2 ^ 32 % 2 ^ 32 * (1792 % 2 ^ 32)) % 2 ^ 64 + ((r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 4 + 4294967295) % 2 ^ 32 % 2 ^ 32 * (128 % 2 ^ 32)) % 2 ^ 64 = 6029312 + 128 * (14 * (y - 1) + ((r + 15) / 16 - 1)) := by
  rw [show (y + 4294967295) % 2 ^ 32 % 2 ^ 32 = y - 1 by omega, show ((r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 4 + 4294967295) % 2 ^ 32 % 2 ^ 32 = (r + 15) / 16 - 1 by omega]
  omega
theorem la_whole : line 1308 = (some (994, true), .bra 1316) ∧ look (bankAt 1308) 994 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 10404) (.lit 15)) (.lit 191)) ∧ (118432, some (.var 118176)) ∈ edge 1308 1316 ∧ (118432, some lowMapT) ∈ edge 1315 1316 := by decide +kernel

namespace World
theorem rowsAt_eq {c n r : Nat} (h1 : 1 ≤ r) (h2 : r ≤ 192) (h : W.Posted c n 5 r) : rowsAt W c n = r := by
  have he : ∃ r, 1 ≤ r ∧ r ≤ 192 ∧ W.Posted c n 5 r := ⟨r, h1, h2, h⟩
  unfold rowsAt; rw [dite_eq_left he]
  exact posted_one he.choose_spec.2.2 h
theorem rowsAt_in (W : World k C) (c n : Nat) : 1 ≤ rowsAt W c n ∧ rowsAt W c n ≤ 192 := by
  unfold rowsAt; split
  · rename_i h; exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
  · decide
theorem tileB_in (W : World k C) (c n : Nat) : 0 < tileB W c n ∧ tileB W c n ≤ 12288 ∧ tileB W c n % 1024 = 0 := by
  have := rowsAt_in W c n; unfold tileB; omega
theorem matB_in (W : World k C) (c n : Nat) : matB W c n = 8192 ∨ matB W c n = 16384 := by unfold matB; split <;> simp
theorem half_iff {c n y : Nat} (h : W.Posted c n 0 y) : halfAt W c n ↔ y = 1 ∨ y = 2 :=
  by
  unfold halfAt
  constructor
  · rintro (h' | h')
    · exact .inl (posted_one h h')
    · exact .inr (posted_one h h')
  · rintro (rfl | rfl)
    · exact .inl h
    · exact .inr h
theorem in_stage (W : World k C) {c g j o : Nat} (hj : 3 ≤ j ∧ j ≤ 6) (h : W.InStage c g j o) : stOff j (g % 6) ≤ o ∧ o < stOff j (g % 6) + stLen j := by
  refine ⟨h.1, h.2.1.trans_le (Nat.add_le_add_left ?_ _)⟩
  split
  · rename_i h; subst h; exact (tileB_in W _ _).2.1
  · exact le_rfl
/-- What an update by a copy adds. -/
theorem bytes_upd (W : World k C) {c g j : Nat} (h : 3 ≤ j ∧ j ≤ 6) : updOf W c g j = .mb 0 (-(W.bytesOf c g j : Int)) ∧ 0 < W.bytesOf c g j ∧ W.bytesOf c g j ≤ stLen j := by
  obtain ⟨h1, h2⟩ := h
  have ht := tileB_in W c (turnOf W c g)
  have hm := matB_in W c (turnOf W c g)
  interval_cases j
  · exact ⟨rfl, ht.1, ht.2.1⟩
  · exact ⟨rfl, show 0 < stLen 4 by decide, show stLen 4 ≤ stLen 4 by decide⟩
  · exact ⟨rfl, show 0 < matB W c _ by omega, show matB W c _ ≤ stLen 5 by change _ ≤ 16384; omega⟩
  · exact ⟨rfl, show 0 < stLen 6 by decide, show stLen 6 ≤ stLen 6 by decide⟩

/-- **In which round a step is waited for.** -/
theorem in_round {t : Thread k} {i : Nat} (hw : 4 ≤ wp t ∧ wp t ≤ 6) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i < tlen) {s : Stand} (hs : standAt (walkOf (wp t) (rk t)).T (W.pc t i) = some s) (hd : deepOk s = true) :
    ∃ n g, rnd W t i = n + 1 ∧ stp W t i = g + 1 ∧ turnOf W t.1 g = n := by
  have h := stands hw hi hp hl hs
  cases s with
  | by_ vs R d =>
    obtain ⟨n, x, h1, h2, -, h3⟩ := h
    have h4 := List.all_eq_true.1 (List.all_eq_true.1 hd (lenAt W t.1 n) (by rcases len_two W t.1 n with h | h <;> rw [h] <;> simp)) x h2
    rw [Bool.and_eq_true, ble_dec, ble_dec, decide_eq_true_eq, decide_eq_true_eq] at h4
    refine ⟨n, stepsTo (lenAt W t.1) n + (x + d) - 1, h1, by omega, round_is (len_pos W t.1) (by omega) (by simp only [stepsTo]; omega)⟩
  | _ => cases hd
/-- **A thread at a line that updates a word of the stages is in some step**, of its round. -/
theorem act_round {p j : Nat} (hx : (p, j) ∈ fullL ++ emptyL ++ [(2364, 0)]) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) :
    (24 ≤ p ∧ p < 6503) ∧ (4 ≤ wp t ∧ wp t ≤ 6) ∧ ∃ n g, rnd W t i = n + 1 ∧ stp W t i = g + 1 ∧ turnOf W t.1 g = n := by
  have h := List.all_eq_true.1 deeps_ok _ hx
  simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h
  obtain ⟨h24, h⟩ := h
  have h := List.all_eq_true.1 (List.all_eq_true.1 h (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  have h7 := role hi hp (by rw [hpc]; exact h24)
  rw [hpc] at h7
  rw [h7, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨hw, h⟩ := h
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).1 h
  exact ⟨h24, hw, in_round hw hi.le hp (by rw [hpc]; unfold tlen; omega) (by rw [hpc]; exact h1) h2⟩

/-! ## The tokens' rows and their map -/

/-- **A task has 1 to 192 rows.** -/
theorem rows_in (TN : Sums W) {c n y r : Nat} (h : W.Posted c n 0 y) (hy : y ≠ 0) (h5 : W.Posted c n 5 r) : 1 ≤ r ∧ r ≤ 192 := by
  have all : ∀ x < 8, ∃ z, W.Posted c n x z := fun x hx => by
    obtain ⟨u, iu, a1, a2, a3, a4, a5, a6, T, tm, a7, a8, a9⟩ := id h
    have := List.getElem?_eq_getElem (l := T) (i := x) (by rw [row_len a7]; exact hx)
    exact ⟨_, u, iu, a1, a2, a3, a4, a5, a6, T, _, a7, this, rfl⟩
  obtain ⟨e, h1⟩ := all 1 (by decide); obtain ⟨q, h2⟩ := all 2 (by decide); obtain ⟨b, h4⟩ := all 4 (by decide)
  have hk := kind_le h
  rcases (by omega : (y = 1 ∨ y = 2) ∨ y = 3 ∨ y = 4) with hk | hk
  · obtain ⟨-, a1, -, rfl⟩ := post_words TN h hk h1 h2 h4 h5
    exact ⟨Arith.tall_pos.2 a1, (Arith.tall_le _ _).2⟩
  · obtain ⟨-, -, a1, rfl⟩ := post_shared TN h hk h1 h2 h4 h5
    unfold Arith.blk at a1; omega

theorem _root_.Lachesis.MegaMoeEightGpus.la_rows_doms : domOk 1288 [(1289, 1450)] = true ∧ domOk 1316 [(1317, 1450)] = true ∧ predT 1316 = [1308, 1315] ∧ headOf 1315 = 1307 ∧ headOfVar 118432 = some 1316 ∧ (cutOf 1316).isSome := by decide +kernel
/-- **The rows of the tokens' loader's task**: 1 to 192; from line 1289 on. -/
theorem la_rows (TN : Sums W) {t : Thread k} (hw : wp t = 4) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 1289 ≤ W.pc t i ∧ W.pc t i < 1450) :
    ∃ n, rnd W t i = n + 1 ∧ W.Posted t.1 n 5 (W.ρ t i (ans 1288 0)) ∧ 1 ≤ W.ρ t i (ans 1288 0) ∧ W.ρ t i (ans 1288 0) ≤ 192 := by
  have hl : (lp t).K = 1221 := by unfold lp lpOf; rw [hw]; rfl
  obtain ⟨n, h1, h2⟩ := word_seen (p := 1288) (x := 5) (m := 1) (a := 117152) (j := 0) (D := [(1289, 1450)]) (by decide) la_rows_doms.1 (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide +kernel) (by rw [hl]; decide) hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (by decide)
  obtain ⟨n', h3, h4, h5, -⟩ := la_task hw hi hp ⟨by omega, h.2⟩
  obtain rfl : n = n' := by omega
  have h6 := rows_in TN h4 (fun h0 => by rw [h0] at h5; exact absurd h5 (by decide)) h2
  exact ⟨n, h1, h2, h6⟩

/-- **The map of the tokens' tile**: of 96 rows a block, or for an expert's last tile one of as many as it has, up to a multiple of 8. -/
theorem la_map (TN : Sums W) {t : Thread k} (hw : wp t = 4) {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 1317 ≤ W.pc t i ∧ W.pc t i < 1450) :
    (W.ρ t i 118432, 1, 0, 64 * ((W.ρ t i (ans 1288 0) + 15) / 16 * 16)) ∈ mapsL := by
  have T := W.way t
  obtain ⟨-, d1, d2, d3, d4, d5⟩ := la_rows_doms
  have win' : ∀ {a b q : Nat}, within [(a, b)] q = true → a ≤ q ∧ q < b := fun h => by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using h
  obtain ⟨J, hJ, hJp, hin⟩ := T.since_dom d1 hi (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h) (by change W.pc t i < tlen; unfold tlen; omega)
  have hJp : W.pc t J = 1316 := hJp
  obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := by
    cases J with
    | zero => have := T.pc0; have := T.code.cases; have hJp : (W.st t 0).pc = 1316 := hJp; omega
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hmp : W.pc t m ∈ predT 1316 := came_from W hm hJp (by decide) (by decide) d5
  rw [d2] at hmp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
  have hold : W.ρ t i 118432 = W.ρ t (m + 1) 118432 := T.same d4 (by decide) hJ.le hi fun q h1 h2 h3 => by have := (win' (hin q h1 h2)).1; omega
  have hv : ∀ q ∈ [1223, 1288], W.ρ t i (ans q 0) = W.ρ t m (ans q 0) := fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    refine T.hold_ans (i := m) (by decide) (by unfold len; omega) (by omega) hi fun q' h1 h2 h3 => ?_
    by_cases h4 : q' = m
    · subst h4; have : W.pc t q' = q := h3; omega
    by_cases h5 : q' = m + 1
    · subst h5; have : W.pc t (m + 1) = q := h3; omega
    have := (win' (hin q' (by omega) h2.le)).1; omega
  obtain ⟨-, -, -, r1, r2⟩ := la_rows TN hw hi hp ⟨by omega, h.2⟩
  obtain ⟨-, -, -, hk, -, hf, -⟩ := la_task hw hm.le (hp.mono (by omega)) (by omega)
  have hf := hf (by omega)
  rw [hold]
  rw [hv 1288 (by simp)] at r1 r2 ⊢
  generalize hr : W.ρ t m (ans 1288 0) = r at r1 r2 ⊢
  generalize hy' : W.ρ t m (ans 1223 0) = y at hk hf
  have hy' : W.ρ t m 9884 = y := hy'
  have hr : W.ρ t m 10404 = r := hr
  have hy : 1 ≤ y ∧ y ≤ 4 := by simp only [sorts, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  -- the maps of whole tiles, and of low ones
  have hwhole : ∀ y, 1 ≤ y → y ≤ 4 → ([0, 1310720, 2621440, 3670016, 4980736].getD y 0, 1, 0, 12288) ∈ mapsL := by decide
  have hlow : ∀ y' < 4, ∀ q < 11, (6029312 + 128 * (14 * y' + q), 1, 0, 1024 * (q + 1)) ∈ mapsL := fun y' hy' q hq => List.mem_append_right _ (List.mem_flatMap.2 ⟨y', List.mem_range.2 hy', List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩⟩)
  obtain ⟨hb1, hb2⟩ := la_whole
  rcases hmp with h | h
  · have hb := (took_br hm h hb1 hb2.1).1 (by rw [hJp]; decide)
    simp only [Term.eval, op_gt, op_add, hr] at hb
    have hr' : 176 < r := by
      by_contra hc
      rw [ite_eq_right (by omega)] at hb; exact hb rfl
    rw [show 64 * ((r + 15) / 16 * 16) = 12288 by omega, edge_far W hm h hJp rfl hb2.2.1 (by decide)]
    change (W.ρ t m 118176, _, _, _) ∈ _
    rw [hf]
    exact hwhole y hy.1 hy.2
  · have hb := passed_br hm.le h (by decide) (q := 1308) (by decide +kernel) (by decide) hb1 hb2.1 (by decide) (by decide)
    simp only [Term.eval, op_gt, op_add, hr] at hb
    have hr' : r ≤ 176 := by
      by_contra hc
      rw [ite_eq_left (by omega)] at hb; cases hb
    rw [edge_far W hm h hJp rfl hb2.2.2 (by decide)]
    have key : lowMapT.eval (W.ρ t m) = 6029312 + 128 * (14 * (y - 1) + ((r + 15) / 16 - 1)) := by
      simp only [lowMapT, Term.eval, hy', hr, op_add, op_wide32, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]
      exact low_num hy.1 hy.2 r1 hr'
    rw [key]
    have := hlow (y - 1) (by omega) ((r + 15) / 16 - 1) (by omega)
    rwa [show 1024 * ((r + 15) / 16 - 1 + 1) = 64 * ((r + 15) / 16 * 16) by omega] at this
end World
end Lachesis.MegaMoeEightGpus
