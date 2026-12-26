import Kernels.MegaMoe.StageO

/-!
# What the loaders' copies bring

A tile's copy signals as many bytes as its map gives, inside the tensor or not: 1,024 and 512 for the scales, 16,384 for the weights, and for the tokens 64 of each row, of the expert's last block's rows up to a multiple of 16. The tokens' loader announces the same. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- How many bytes a tile takes. -/
def _root_.Lachesis.Tmap.amt (m : Tmap) : Nat := (m.axes.map fun a => (a.box + a.step - 1) / a.step).prod * ((m.axes.head?.map (·.stride)).getD 0)

theorem tile_amount {m : Tmap} {cs : List Int} {sh : Nat} {ps : List (Option Nat × Nat)} (h : m.bytes cs sh = some ps) : ps.length = m.amt := by
  unfold Tmap.bytes at h
  cases ha : m.axes with
  | nil => simp [ha] at h
  | cons a axes =>
    have hhead : m.axes.head? = some a := by simp [ha]
    simp only [hhead, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul, List.length_zipIdx]
    rw [samples_length, Tmap.amt, hhead]; rfl

theorem amt_pool (s b x : Nat) : (poolMap s b x).amt = (poolMap s 0 x).amt := rfl
theorem amt_scale (b r c x : Nat) : (scaleMap b r c x).amt = (scaleMap 0 r c x).amt := rfl
theorem amt_matrix (H : Bool) (b n : Nat) : (matrixMap H b n).amt = (matrixMap true 0 n).amt := rfl
/-- Every map's place and bytes. -/
def amts : List (Nat × Nat) := (placed true spots).map fun x => (x.1, x.2.amt)
theorem amts_def : amts = (placed true spots).map fun x => (x.1, x.2.amt) := rfl
def bringL : List (Nat × Nat) := (scaL.map (·, 1024)) ++ (matL.map (·, 16384)) ++ (wsL.map (·, 512)) ++ ([1310720, 3670016, 4980736, 2621440].map (·, 15360)) ++ (List.range 28).map fun q => (6029312 + 128 * q, 1024 * (q % 14 + 1))
theorem amts_ok : (bringL.all fun (x, n) => Nat.blt x (2 ^ 24) && amts.any fun y => Nat.beq y.1 (2 ^ 42 + x) && Nat.beq y.2 n) = true := by decide +kernel
section
attribute [local irreducible] Tmap.amt
theorem amts_all (H : Bool) (a : Arr → Nat) : (placed H a).map (fun x => (x.1, x.2.amt)) = (placed true spots).map (fun x => (x.1, x.2.amt)) := by
  simp only [placed, List.map_append, List.map_map, nine, low, List.zipIdx, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, Function.comp_def,
    amt_pool _ (_ + _), amt_scale (_ + _), amt_scale (a _), amt_scale (spots _), amt_matrix _ (a _), amt_matrix _ (spots _)]
end

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem map_brings {x n : Nat} (h : (x, n) ∈ bringL) : x < 2 ^ 24 ∧ ∃ m, (2 ^ 42 + x, m) ∈ placed C.halves (Arr.addr k) ∧ m.amt = n := by
  have h1 := List.all_eq_true.1 amts_ok _ h
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at h1
  obtain ⟨⟨a, b⟩, h2, h3⟩ := List.any_eq_true.1 h1.2
  simp only [Bool.and_eq_true, Nat.beq_eq] at h3
  obtain ⟨rfl, rfl⟩ := h3
  rw [amts_def, ← amts_all C.halves (Arr.addr k)] at h2
  obtain ⟨⟨p, m⟩, h3, h4⟩ := List.mem_map.1 h2
  cases h4
  exact ⟨h1.1, m, h3, rfl⟩

namespace World
/-- **A tile's copy**: its reads and writes, its signal of the bytes that its map gives, and the zeros outside the tensor. -/
theorem tile_rec {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {dst src mb0 : Src Nat} {bs : List (Src Nat)} (hl : line (W.pc t i) = (none, .cpBulk .cluster (.sp .global) dst src (.tile [bs]) (some mb0) none false))
    {v n c o : Nat} (hmv : mapv (W.pc t i) src = some v) (hx : (W.ρ t i v, n) ∈ bringL) (hmb : ∀ a, (W.st t i).val (env k d t) mb0 = some a → (env k d t).mbar .cluster a = some (mb c o))
    (hp : W.Past t i) (h24 : 24 ≤ W.pc t i) (hroom : ∀ m, (env k d t).tmap (2 ^ 42 + W.ρ t i v) = some m → m.room ≤ bif big (W.pc t i) then 16384 else 1024) :
    ∃ a1 a2 rest u, rc = ⟨[[.issue .bulkMb]], [[a1, a2, .signal (mb c o) (.mb 0 (-(n : Int))) u] ++ rest]⟩ ∧ a1.op.writes = false ∧ (∀ s q w v, a2.op ≠ .rmw s q w v) ∧ (∀ a ∈ rest, ∀ s q w v, a.op ≠ .rmw s q w v) ∧ ∀ a, a = a2 ∨ a ∈ rest → ∀ c o, 205568 ≤ o → o < 205936 → sm c o ∉ a.fp := by
  have N := W.nx hr
  obtain ⟨hsmall, m, hm, hamt⟩ := map_brings (k := k) (C := C) hx
  obtain ⟨ts, s1, s2⟩ := Option.bind_eq_some_iff.1 (show (rd (bankAt (W.pc t i)) src).bind mapT = some v from hmv)
  have e1 := (mapT_ok s2 (W.ρ t i)).2 hsmall
  have vs := rd_ok N.win N.lt32 N.on.2 s1
  have htm : (env k d t).tmap (ts.eval (W.ρ t i)) = some m := by rw [e1]; exact Setup.tmap (t := t) W.set hm
  obtain ⟨vd, vs', vm, ps, ls, ld', lf, sg, u0, u1, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := N.rec_bulk hl hv (.inr fun x hx => by rw [ite_eq_left rfl, vs] at hx; cases hx; rw [htm]; rfl)
  rw [vs] at g2; cases g2
  cases hq : (W.st t i).val (env k d t) mb0 with
  | none => simp only [Option.mapM_some, hq] at g3; cases g3
  | some q =>
    simp only [Option.mapM_some, hq] at g3; cases g3
    simp only [Option.mapM_some, hmb q hq] at g8
    cases g8
    have ⟨hrow, hlen⟩ : (∀ p ∈ ps, vd ≤ p.2 ∧ p.2 < vd + m.room) ∧ ps.length = n := by
      rw [ite_eq_left rfl, htm] at g4
      rw [← hamt]
      simp only [Env.copies] at g4
      replace g4 := bind_iff.1 g4; obtain ⟨cs, h1, g4⟩ := g4
      replace g4 := bind_iff.1 g4; obtain ⟨m', h2, g4⟩ := g4
      cases h2
      replace g4 := bind_iff.1 g4; obtain ⟨_, -, g4⟩ := g4
      simp only [ite_true] at g4
      replace g4 := bind_iff.1 g4; obtain ⟨_, h3, g4⟩ := g4
      simp only [List.mapM_cons, List.mapM_nil] at h1
      replace h1 := bind_iff.1 h1; obtain ⟨c0, -, h1⟩ := h1
      cases h1
      have one : m.rows [c0] vd = m.bytes c0 vd := by cases hb : m.bytes c0 vd <;> simp [Tmap.rows, hb]
      obtain ⟨l0, h3⟩ := Option.isSome_iff_exists.1 (guard_iff.1 h3)
      have h3 : (env k d t).locate .cluster 128 vd = some l0 := h3
      exact ⟨tile_room (one.symm.trans g4) (al128 W.set h3), tile_amount (one.symm.trans g4)⟩
    -- no byte of the tile is a control word's
    have hdata : ∀ p ∈ ps, ∀ c o, 205568 ≤ o → o < 205936 → (env k d t).locate .cluster 1 p.2 ≠ some (sm c o) := fun p hp' c o h1 h2 h7 => by
      obtain ⟨c', o', h8, h9, h10, h11, h12⟩ := W.set.both_inv t h7
      obtain ⟨rfl, rfl⟩ := sm_inj h12
      obtain ⟨r1, r2⟩ := hrow p hp'
      have hR := hroom m (by rw [← e1]; exact htm)
      have hmem : (dst, bif big (W.pc t i) then 16384 else 1024) ∈ spots' (W.pc t i) := by unfold spots'; rw [hl]; exact .head _
      have h17 := List.all_eq_true.1 (List.all_eq_true.1 spots_away _ (List.mem_range.2 N.lt)) _ hmem
      have hn : (bif big (W.pc t i) then 16384 else 1024) ≤ 16384 := by cases big (W.pc t i) <;> decide
      exact outside_no (apart hi hp h24 h17 g1) (by simp only; omega) (show p.2 - vd < bif big (W.pc t i) then 16384 else 1024 by omega) (by omega : vd + (p.2 - vd) = adr c o) h1 h2 h10
    refine ⟨⟨ls, .read .weak (.feed .src) u0⟩, ⟨ld', .copy 0⟩, (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]), u1, ?_, rfl, by intros; simp, ?_, ?_⟩
    · rw [g9, hlen]; rfl
    · intro a ha s q w v
      split at ha
      · cases ha
      · rw [List.mem_singleton.1 ha]; simp
    · intro a ha c o h1 h2 hm
      have key : ∀ {l : List (Option Nat × Nat)} {ls : List Loc}, l ⊆ ps → l.mapM (fun p => (env k d t).locate .cluster 1 p.2) = some ls → sm c o ∉ ls := fun {l ls} h3 h4 h5 => by
        obtain ⟨p, h6, h7⟩ := mapM_mem h4 _ h5
        exact hdata p (h3 h6) c o h1 h2 h7
      rcases ha with rfl | ha
      · exact key (fun x hx => (List.mem_filter.1 hx).1) g6 hm
      · split at ha
        · cases ha
        · rw [List.mem_singleton.1 ha] at hm; exact key (fun x hx => (List.mem_filter.1 hx).1) g7 hm

/-- **The tokens' loader's task**: `r` rows, 1 to 240; from line 1384 on. -/
theorem token_rows {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within [(1384, 1534)] (W.pc t i) = true) :
    ∃ n, rnd W t i = n + 1 ∧ Posted W t.1 n 5 (W.ρ t i (ans 1383 0)) ∧ 1 ≤ W.ρ t i (ans 1383 0) ∧ W.ρ t i (ans 1383 0) ≤ 240 ∧ (W.ρ t i (ans 1379 0) = 1 ∨ W.ρ t i (ans 1379 0) = 2) := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom doms.2.1 hi.le h (T.pc_lt hi)
  have hK : W.pc t j = 1383 := hK
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  have hr1 : (1379, 0, 1, 121248) ∈ infos ∧ (1383, 5, 1, 121248) ∈ infos := by decide
  obtain ⟨c1, c2, c3, c4⟩ := ans_seen W hjl hK (q := 1379) (by decide +kernel) (by decide)
  obtain ⟨n, y0, u, iu, f1, f2, h0⟩ := read_task hr1.1 c1 (hpj _ (by omega)) (hpj.mono (by omega)) c3 (j := 0) (by decide) (dj := 1055) rfl (by decide)
  obtain ⟨n', y5, u', iu', g1, g2, h5⟩ := read_task hr1.2 hjl (hpj _ (by omega)) (hpj.mono (by omega)) hK (j := 0) (by decide) (dj := 1061) rfl (by decide)
  have hrnd : rnd W t j = rnd W t (j - (1383 - 1379)) := by
    have e1 := (W.way t).pot laW hjl.le (T.pc_lt hjl) (a := 0) (by rw [show (W.st t j).pc = 1383 from hK]; decide)
    have e2 := (W.way t).pot laW c1.le (T.pc_lt c1) (a := 0) (by rw [show (W.st t (j - (1383 - 1379))).pc = 1379 from c3]; decide)
    have hw : wp t = 4 := by
      have := role hjl (hpj.mono (by omega)) (by rw [hK]; decide)
      rw [hK] at this
      exact (by decide +kernel : ∀ w < 16, ∀ r < 2, (roleAt 1383).testBit (2 * w + r) = true → w = 4) _ (W.wp_lt t) _ (rk_lt t) this
    have hl : (lp t).K = 1377 := by unfold lp lpOf; rw [hw]; rfl
    have e3 : cnt (W.st t) 1372 j = cnt (W.st t) 1372 (j - (1383 - 1379)) := cnt_same (by omega) fun m h1 h2 => by
      obtain ⟨-, k2⟩ := T.stretch hjl.le hK (by decide)
      have k3 := k2 (j - m) (by have : headOf 1383 = 1372 := by decide +kernel
                                omega)
      rw [show j - (j - m) = m by omega] at k3; rw [k3]; omega
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
    unfold rnd; rw [hl]; omega
  obtain rfl : n = n' := by omega
  obtain ⟨rfl, rfl⟩ := told_one h0 h5
  have hh0 : W.ρ t (j + 1) (ans 1379 0) = y0 := by
    rw [keep_ans W hjl (by decide) (.inl (by rw [hK]; decide)), c4 0 (by decide)]
    change ((W.st t (j - (1383 - 1379) + 1)).regs 1055).getD 0 = _
    rw [f2]; rfl
  have hh5 : W.ρ t (j + 1) (ans 1383 0) = y5 := by
    rw [ans_is W hjl (by decide) (by rw [hK]; decide), hK]
    change ((W.st t (j + 1)).regs 1061).getD 0 = _
    rw [g2]; rfl
  rw [← hh0] at h0
  rw [← hh5] at h5
  obtain ⟨-, ⟨a1, a2, a3⟩, -⟩ := stops
  have hc := T.passed1 (i := j) (p := 1383) (q := 1382) (r := 1060) (u := 5873) hjl.le hK (by decide) a3 (by decide) a1 a2 (by decide)
  simp only [Term.eval, op_eq] at hc
  have hk0 : W.ρ t (j + 1) (ans 1379 0) = W.ρ t j 11132 := keep_ans W hjl (by decide) (.inl (by rw [hK]; decide))
  have hne : W.ρ t (j + 1) (ans 1379 0) ≠ 0 := by rw [hk0]; exact eq0_no hc
  have hr := word_rows TN.toLanes h0 h5 hne
  have hx2 : W.ρ t (j + 1) (ans 1379 0) ≤ 2 := by
    obtain ⟨b1, b2, -, -, -, -, b3⟩ := h0
    rcases b3 with ⟨-, tm, b5, b6⟩ | ⟨-, b5⟩
    · obtain rfl : tm = .var 138404 := (Option.some.inj b5).symm
      obtain ⟨y, e, -, g, -⟩ := (wide (F := []) rfl schedT_ok schedG_ok b1.le b2 (sched_given (sums_given TN) iu b1.le b2)).1 (138404, ⟨0, 0, 2, 1, 0⟩) (List.mem_append_left _ (by simp [schedT]))
      have e : W.ρ u iu 138404 = 0 + y := e
      have g : y ≤ 2 := g
      simp only [Term.eval] at b6; omega
    · rw [b5]; decide
  have k0 := kept W (H := 0) (p := 1379) hj hi.le hs (by decide) (by decide)
  have k5 := kept W (H := 0) (p := 1383) hj hi.le hs (by decide) (by decide)
  rw [k0, k5]
  refine ⟨n, ?_, ⟨_, _, h5⟩, hr.1, hr.2, by omega⟩
  have hw : wp t = 4 := by
    have := role hjl (hpj.mono (by omega)) (by rw [hK]; decide)
    rw [hK] at this
    exact (by decide +kernel : ∀ w < 16, ∀ r < 2, (roleAt 1383).testBit (2 * w + r) = true → w = 4) _ (W.wp_lt t) _ (rk_lt t) this
  have hl : (lp t).K = 1377 := by unfold lp lpOf; rw [hw]; rfl
  rw [← g1]
  refine cnt_same (by omega) fun m h1 h2 => ?_
  rw [hl]
  rcases Nat.lt_or_ge j m with h3 | h3
  · intro h4
    have := hs m h3 h2.le
    rw [show (W.st t m).pc = 1377 from h4] at this; revert this; decide
  · obtain rfl : m = j := by omega
    rw [show (W.st t m).pc = 1383 from hK]; decide

/-- **The map of the tokens' tile** is one of the block's whole 240 rows, or for an expert's last block one of as many rows as it has, up to a multiple of 16. -/
theorem token_map {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : within [(1424, 1534)] (W.pc t i) = true) :
    (W.ρ t i 122272, 64 * ((W.ρ t i (ans 1383 0) + 15) / 16 * 16)) ∈ bringL := by
  have T := W.way t
  have hin : ∀ p, within [(1424, 1534)] p = true → 1424 ≤ p ∧ p < 1534 := fun p h => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; exact h
  obtain ⟨h1424, h1534⟩ := hin _ h
  obtain ⟨j2, hj2, hK2, hs2⟩ := T.since_dom doms.2.2.2.1 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; change 1412 ≤ W.pc t i ∧ W.pc t i < 1555; omega) (T.pc_lt hi)
  have hK2 : W.pc t j2 = 1411 := hK2
  obtain ⟨m, rfl⟩ : ∃ m, j2 = m + 1 := by
    cases j2 with
    | zero => exact absurd (T.pc0.symm.trans hK2) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hmp : W.pc t m ∈ predT 1411 := came_from W hm hK2 (by decide) (by decide +kernel)
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := edges1411
  rw [e0] at hmp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
  have hold : W.ρ t i 122272 = W.ρ t (m + 1) 122272 := by
    refine T.hold (H := 1411) (fun q hq ho => ?_) (by decide) hj2.le hi.le fun q h1 h2 h3 => ?_
    · have := List.all_eq_true.1 (by decide +kernel : ((List.range len).all fun p => !ownBy p 122272 || Nat.beq p 1411) = true) q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this
    · have := hs2 q h1 h2; rw [h3] at this; revert this; decide
  have hv : ∀ q ∈ [1379, 1383], W.ρ t i (ans q 0) = W.ρ t m (ans q 0) := fun q hq => by
    refine T.hold_ans (i := m) (by decide) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; unfold len; omega) (by omega) hi.le fun q' h1 h2 h3 => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    by_cases h4 : q' = m
    · subst h4; rw [show (W.st t q').pc = W.pc t q' from rfl] at h3; omega
    by_cases h5 : q' = m + 1
    · subst h5; rw [show (W.st t (m + 1)).pc = 1411 from hK2] at h3; omega
    have := hs2 q' (by omega) h2.le
    rw [h3] at this
    rcases hq with rfl | rfl <;> revert this <;> decide
  obtain ⟨n, -, -, r1, r2, hx⟩ := token_rows TN (i := i) hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  rw [hold]
  rw [hv 1379 (by simp)] at hx
  rw [hv 1383 (by simp)] at r1 r2 ⊢
  have memL : ∀ q < 28, (6029312 + 128 * q, 1024 * (q % 14 + 1)) ∈ bringL := fun q hq => List.mem_append_right _ (List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩)
  generalize hr : W.ρ t m (ans 1383 0) = r at r1 r2 ⊢
  rcases hmp with h | h
  · have hb := (took_br hm h e3 e4).1 (by rw [hK2]; decide)
    simp only [Term.eval, op_gt, op_add, show W.ρ t m 11164 = r from hr] at hb
    have hr240 : 224 < r := by
      by_contra hc
      rw [ite_eq_right (by omega)] at hb; exact hb rfl
    rw [show 64 * ((r + 15) / 16 * 16) = 15360 by omega]
    have f1 : W.ρ t (m + 1) 122272 = W.ρ t m 122016 := edge_far W hm h hK2 rfl e1 (by decide)
    rw [f1]
    have := T.consts c1402 hm.le (.inl (T.dom doms.2.2.2.2 hm.le (by rw [show (W.st t m).pc = 1403 from h]; decide) (T.pc_lt hm)))
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨_, this, rfl⟩))
  · have f1 := edge_far W hm h hK2 rfl e2 (by decide)
    rw [f1]
    have hb := T.passed1 (i := m) (p := 1410) (q := 1403) (r := 1071) (u := 1411) hm.le h (by decide) e5 (by decide) e3 e4 (by decide)
    simp only [Term.eval, op_gt, op_add, show W.ρ t m 11164 = r from hr] at hb
    have hr224 : r ≤ 224 := by
      by_contra hc
      rw [ite_eq_left (by omega)] at hb; cases hb
    have key : lastT.eval (W.ρ t m) = 6029312 + 128 * (14 * (W.ρ t m (ans 1379 0) - 1) + ((r + 15) / 16 - 1)) := by
      have hx' : W.ρ t m 11132 = W.ρ t m (ans 1379 0) := rfl
      simp only [lastT, Term.eval, hx', show W.ρ t m 11164 = r from hr, op_add, op_wide32, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]
      generalize W.ρ t m (ans 1379 0) = x at hx
      rcases hx with rfl | rfl <;> omega
    rw [key]
    have := memL (14 * (W.ρ t m (ans 1379 0) - 1) + ((r + 15) / 16 - 1)) (by rcases hx with e | e <;> rw [e] <;> omega)
    rw [show 1024 * ((14 * (W.ρ t m (ans 1379 0) - 1) + ((r + 15) / 16 - 1)) % 14 + 1) = 64 * ((r + 15) / 16 * 16) by omega] at this
    exact this
end World
end Lachesis.MegaMoe
