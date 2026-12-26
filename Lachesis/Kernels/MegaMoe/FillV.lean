import Kernels.MegaMoe.FillG
import Kernels.MegaMoe.FillO
import Kernels.MegaMoe.LoadM

/-! # From a write to the byte that a read finds -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- A bulk copy writes in the pair's shared memory or in the device's. -/
theorem bulk_to : ((List.range len).all fun p => match line p with | (_, .cpBulk dw ..) => decide (dw = .cluster ∨ dw = .sp .global) | _ => true) = true := by decide +kernel
/-- No copy into these places is the matrix unit's or the relay's; and line 5430 is the epilogue's. -/
theorem load_roles : (loadLs.all fun p => (List.range 2).all fun r => !(roleAt p).testBit (2 * 6 + r)) = true := by decide +kernel
theorem role5430 : ((List.range 16).all fun w => (List.range 2).all fun r => !(roleAt 5430).testBit (2 * w + r) || Nat.ble 8 w) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

/-- What is read of such bytes is a number. -/
theorem bytes_read (TN : Totals W N) {r : W.E} (hr : W.H.Reads r) (hB : ∀ l, W.H.In r l → Bytes l) : ∃ n, W.H.rv r = .num n := by
  refine (W.ha.wf.rv_wf r hr).number fun w l hrf => ?_
  obtain ⟨hw, -, hl1, hl2⟩ := W.ha.wf.rf_wf _ _ _ hrf
  by_cases hi : W.H.IsInit w
  · obtain ⟨l0, v, hz⟩ := hi
    obtain rfl : l0 = l := by simpa [Exec.In, Exec.fp, hz, eq_comm] using hl1
    simp only [Exec.wv, hz, W.he.initial_value hz, Exec.acc?]
    rcases hB _ hl2 with ⟨a, x, rfl⟩ | ⟨c, o, -, -, rfl⟩
    · exact KLaunch.init_byte_obj k d (l := .heap _ _) (p := none) (by simp [Loc.ByteAt])
    · exact KLaunch.init_byte_obj k d (l := sm c o) (p := some (c, none)) (by rw [sm_def]; simp [Loc.ByteAt])
  · obtain ⟨n, hn⟩ := bytes_num TN w hi hw ⟨l, hl1, hB l hl2⟩
    rw [hn]; rfl

/-- **A read has of a byte what the write that it reads from left there.** -/
theorem read_part {w r : W.E} {l : Loc} {p u v : Nat} (hrf : W.H.rf w l r) (hn : ∃ n, W.H.rv r = .num n) (h8 : (W.H.space l).bits = 8) (hp : (W.H.fp r)[p]? = some l) (hu : (W.H.fp w)[u]? = some l) (hv : (W.H.wv w).part 8 u = some v) : (W.H.rv r).part 8 p = some v := by
  obtain ⟨n, hn⟩ := hn
  obtain ⟨-, hr, -, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  rcases W.ha.wf.rv_wf r hr with ⟨ho, -⟩ | ⟨-, parts⟩
  · rw [hn] at ho; cases ho
  · have := (parts w l hrf).2 p u v hp hu (by rw [h8]; exact hv)
    rwa [h8] at this

/-- A byte that a copy brings into a stage is found there. -/
theorem brought (TN : Totals W N) {w r : W.E} {c o u p a v : Nat} (hB : W.Brings w u a) (hrf : W.H.rf w (sm c o) r) (hn : ∃ n, W.H.rv r = .num n) (hp : (W.H.fp r)[p]? = some (sm c o)) (hu : (W.H.fp w)[u]? = some (sm c o))
    (hv : ∀ {q i1 w2 : W.E} {ls : List Loc} {z : Val} {l : Loc}, W.H.ev q = .unit i1 ⟨ls, .read .weak (.feed .src) z⟩ → W.H.issueOf w = some i1 → k.allocLoc 1 a = some l → W.H.rf w2 l q → ∃ j, (W.H.fp w2)[j]? = some l ∧ (W.H.wv w2).part 8 j = some v) (ho : 1024 ≤ o ∧ o < 205632) : (W.H.rv r).part 8 p = some v := by
  obtain ⟨i0, q, i1, b, ls, z, l, h1, h2, h3, h4, h5⟩ := hB
  obtain ⟨fp, op⟩ := b
  simp only at h2; subst h2
  have hin : sm c o ∈ fp := by have := List.mem_of_getElem? hu; simpa only [Exec.fp, h1] using this
  obtain ⟨k1, k2, ⟨i2, k3, k4⟩, k5⟩ := copy_src TN h1 hin (.inr ⟨c, o, ho.1, ho.2, rfl⟩)
  have hi : i1 = i2 := by simpa [Exec.issueOf, h3] using k3
  subst hi
  have hlq : W.H.In q l := List.mem_of_getElem? h4
  obtain ⟨w2, hw2⟩ := W.ha.wf.rf_total q l k1 hlq
  obtain ⟨j, j1, j2⟩ := hv h3 k4 h5 hw2
  have hg : (W.H.space l).bits = 8 := by
    obtain ⟨_, _, _, _, _, rfl⟩ := allocLoc_byte h5
    rw [space_heap]; rfl
  have hq := read_part hw2 (bytes_read TN k1 k5) hg h4 j1 j2
  refine read_part hrf hn (by rw [(home_sm W c o).2.1]; rfl) hp hu ?_
  simp only [Exec.wv, h1, Exec.acc?]
  exact hq

/-- **The host's matrices stay as they are**: whoever reads them finds the first bytes. -/
theorem host_source (TN : Totals W N) {q w2 : W.E} {l : Loc} {y : Arr} {x : Nat} (hy : y ∈ Host) (hx : x < y.size k) (hl : k.allocLoc 1 (y.addr k + x) = some l) (hrf : W.H.rf w2 l q) : ∃ j, (W.H.fp w2)[j]? = some l ∧ (W.H.wv w2).part 8 j = some (byte k d (y.addr k + x)) := by
  obtain ⟨hw, -, hl2, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hloc := W.set.arr_loc y hx
  rw [hl] at hloc
  obtain rfl := Option.some.inj hloc
  have hyo : y ≠ .output := by rintro rfl; simp [Host] at hy
  have hn0 : y.nth ≠ 0 ∧ y.nth ≠ 1 := by simp only [Host, List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> decide
  have hi : W.H.IsInit w2 := by
    by_contra hi
    rcases heap_event TN hl2 hi with ⟨o, h1, h2⟩ | ⟨j, h1, h2⟩ | ⟨h1, -⟩
    · have ho : o < Arr.size k .buffer := by
        obtain ⟨r, h3, -, h4⟩ := h1
        have : ∀ r ∈ regs, r.2 ≤ 371311872 := by decide
        exact lt_of_lt_of_le h4 (this r h3)
      have h3 := W.set.arr_loc .buffer ho
      rw [show Arr.addr k .buffer + o = bufA k + o from rfl, h2] at h3
      exact hn0.1 (Loc.heap.inj (Option.some.inj h3)).1
    · have h3 := W.set.arr_loc .output h1
      rw [h2] at h3
      exact hn0.2 (Loc.heap.inj (Option.some.inj h3)).1
    · exact h1.2 hw
  obtain ⟨l', v, hz⟩ := hi
  have hfp : W.H.fp w2 = [l'] := by simp only [Exec.fp, hz]
  obtain rfl : l' = .heap y.nth x := by simpa [Exec.In, hfp, eq_comm] using hl2
  refine ⟨0, by rw [hfp]; rfl, ?_⟩
  obtain ⟨n, hn⟩ := W.set.arr_num hyo hx
  have hinit : k.init d (.heap y.nth x) = .num n := hn
  have h256 : n < 256 := by
    change (match (k.allocs[y.nth]?).bind (·.init x) with | some n => Val.num n.val | none => .leftover) = _ at hn
    split at hn
    · rename_i z _; cases hn; exact z.isLt
    · cases hn
  have hb : byte k d (y.addr k + x) = n := by unfold byte; rw [hl, Option.map_some, hinit]
  rw [hb]
  have hwv : W.H.wv w2 = .num n := by simp only [Exec.wv, hz]; rw [W.he.initial_value hz]; exact hn
  rw [hwv]
  simp [Val.part, bits, Nat.mod_eq_of_lt h256]

/-- **Of a byte that is written so**, a read behind its write finds that. -/
theorem wrote_source {q w2 : W.E} {l : Loc} {v : Nat} (h : W.Wrote l v) (hrf : W.H.rf w2 l q) (hq : ¬W.H.Writes q) (hb : ∀ w, W.H.Writes w → ¬W.H.IsInit w → W.H.In w l → W.H.Cause w q) : ∃ j, (W.H.fp w2)[j]? = some l ∧ (W.H.wv w2).part 8 j = some v := by
  obtain ⟨hw, -, hl2, hlq⟩ := W.ha.wf.rf_wf _ _ _ hrf
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := h
  have hi : ¬W.H.IsInit w2 := fun hi => by
    have hne : w2 ≠ w := fun e => h2 (e ▸ hi)
    exact W.ha.no_read_overwritten hrf h1 h3 (fun e => hne e.symm) (fun e => hq (e ▸ h1)) (hb w h1 h2 h3) (W.ha.wf.co_init _ _ hi h1 ⟨l, hl2, h3⟩ hne)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl2
  obtain ⟨x, h5, h6⟩ := h4 w2 j hw hi hj
  exact ⟨j, hj, by rw [h5]; simp only [Val.part, h6]⟩

/-- Who writes in a block's shared memory is of its pair. -/
theorem writer_pair {w : W.E} {c o : Nat} (hl : W.H.In w (sm c o)) (hi : ¬W.H.IsInit w) (hw : W.H.Writes w) : ∃ (t : Thread k) (i j : Nat) (e0 : W.E) (y : Ev Loc), W.H.ev e0 = .own t (t, i) j y ∧ (e0 = w ∨ W.H.issueOf w = some e0) ∧ ld t.1 = ld c := by
  obtain ⟨t, i, rc, fp, hr, hv, hh, hm, hp, e0, j, y, h0, hroot⟩ := source hl hi (w := true) (by simp [hw]) (.inr hw)
  refine ⟨t, i, j, e0, y, h0, hroot, ?_⟩
  have N0 := W.nx hr
  obtain ⟨g, I, hln⟩ : ∃ g I, line (W.pc t i) = (g, I) := ⟨_, _, rfl⟩
  have near : ∀ {sp : Win} {al v : Nat}, sp = .cluster ∨ sp = .sp .shared → (env k d t).locate sp al v = some (sm c o) → ld t.1 = ld c := fun {sp al v} h h1 => by
    rcases h with rfl | rfl
    · obtain ⟨c', o', h2, -, -, -, h3⟩ := W.set.both_inv t h1
      obtain ⟨rfl, -⟩ := sm_inj h3; exact h2.symm
    · obtain ⟨o', -, -, h3⟩ := W.set.own_inv t h1
      obtain ⟨rfl, -⟩ := sm_inj h3; rfl
  cases hsp : special I with
  | false =>
    obtain ⟨_, -, -, _, _, -, -, -, h, -⟩ := tap_ok W.set N0 hln hsp hh hm
    exact h.symm
  | true =>
    obtain ⟨-, hs⟩ := sm_special W.set N0 hv hln hsp hh hm
    cases I with
    | cpBulk dw sw dst src sz mb cm gg =>
      have hdw : dw = .cluster ∨ dw = .sp .shared := by
        have := List.all_eq_true.1 bulk_to _ (List.mem_range.2 N0.lt)
        rw [show line (W.st t i).pc = _ from hln] at this
        rcases of_decide_eq_true this with h | h
        · exact .inl h
        · exfalso; subst h
          obtain ⟨_, _, -, -, ⟨_, _, -, -, _, -, h1⟩ | ⟨_, _, _, -, -, -, h1⟩⟩ := hs <;> exact global_ns W.set h1 _ _ rfl
      obtain ⟨_, _, -, -, ⟨_, _, -, -, _, -, h1⟩ | ⟨_, _, _, -, -, -, h1⟩⟩ := hs <;> exact near hdw h1
    | commit a m => obtain ⟨_, _, _, _, _, -, -, -, -, -, _, -, h1⟩ := hs; exact near (.inl rfl) h1
    | stmatrix n tr a xs => obtain ⟨_, _, _, _, _, _, -, -, -, -, -, _, -, h1⟩ := hs; exact near (.inr rfl) h1
    | alloc => obtain ⟨_, _, -, -, h1⟩ := hs; exact near (.inr rfl) h1
    | _ => cases hs

/-- **What the matrix unit takes is over in time**, too, for the epilogue behind its barrier with the matrix work. -/
theorem take_before (TN : Totals W N) {c g : Nat} {e i0 e' : W.E} {t t' : Thread k} {i i' j' δ : Nat} {b : Access Loc W.E .unit} {a : AsyncOp} {y : Ev Loc} (T : Takes W c g e t i δ i0 b a) (he : W.H.ev e' = .own t' (t', i') j' y) (hc : ld t'.1 = ld c) (hw : 8 ≤ wp t') (h : 0 < cntL (barLs 9) (W.st t') i') : W.H.Before e e' := by
  obtain ⟨n, m1, m2⟩ := epi_all hw (ev_lt he).le (past_of he) h
  have hgn : g / 16 < n := by
    by_contra hx
    obtain ⟨y, y1, y2⟩ := take_tasks T (Nat.not_lt.1 hx)
    exact y1 (post_pair y2 m1 (T.who.2.2.trans hc.symm))
  obtain ⟨jq, q, v, h1, h2, h3, h4, -⟩ := epi_there TN he (n := g / 16) (by omega)
  obtain ⟨⟨u, iu, s, is, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, -⟩ := tfull_told TN h4 h2 h3 le_rfl rfl
  have hy : (W.pc u iu, 2312) ∈ comL := by rw [g3]; decide
  obtain ⟨k1, k2⟩ := commit_ev g9.hit hy g1
  have hd := take_done T k1 k2 hy ⟨g8, g6, g7.trans (hc.trans T.who.2.2.symm)⟩ (by rw [g5]; omega)
  exact .head (.inl (.inr (.inr (.inl ⟨hd, fun h => (take_mem T).2.1 h.2⟩)))) (g9.before.tail (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, h4, Op.blocks]), po h4 he (.inl h1), .inl (acq_wait h4)⟩)))

/-- **A matrix unit's read in a step and the copy that it reads from.** -/
theorem step_fill (TN : Totals W N) {r : W.E} {c n q kd b s e j o p : Nat} (S : W.Step r c n q kd b s e) (hj : 3 ≤ j ∧ j ≤ 6) (h1 : stOff j ((16 * n + q) % 5) ≤ o) (h2 : o < stOff j ((16 * n + q) % 5) + stLen j) (hp : (W.H.fp r)[p]? = some (sm c o)) :
    ∃ (w : W.E) (u : Nat) (t : Thread k) (i : Nat) (i0 : W.E) (a : Access Loc W.E .unit) (c' : Nat), W.H.rf w (sm c o) r ∧ (W.H.fp w)[u]? = some (sm c o) ∧ Fills W c j (16 * n + q) w t i i0 a ∧ (∃ m, W.H.rv r = .num m) ∧ (1024 ≤ o ∧ o < 205632) ∧ ld c' = ld c ∧ Posted W c' n 0 kd ∧ Posted W c' n 1 e ∧ Posted W c' n 3 s ∧ Posted W c' n 4 b := by
  obtain ⟨⟨i0, t, i, jt, y, x, h0, hr, hw, hst, hc, ⟨hk0, hk4, hk3⟩, he⟩, hq, -⟩ := S
  have hin : W.H.In r (sm c o) := List.mem_of_getElem? hp
  have hb1 := stOff_eq hj ((16 * n + q) % 5)
  have ho : 37888 ≤ o ∧ o < 204288 := by
    obtain ⟨a1, a2, a3, -⟩ := hb1
    have := Nat.mul_le_mul_left (stLen j) (show (16 * n + q) % 5 + 1 ≤ 5 by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm _ 5] at this; omega
  -- a read
  have hri := unit_new hr
  have hrw : x.op.writes = false := by
    rcases shut TN (lo := 37888) (hi := 204288) (Ls := loadLs) (fun p hp => (shutL_iff.1 (off_all p hp)).imp_right fun h => ⟨_, fun _ _ h => h, h⟩) (by decide) (by decide) hin hri (by
        rcases x with ⟨f, op⟩; cases op <;> first | (left; simp [Exec.Reads, Exec.acc?, hr, Op.reads]; done) | (right; simp [Exec.Writes, Exec.acc?, hr, Op.writes]; done)) ho.1 ho.2 with ⟨t', i', hil, hp', hL, e0, _, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
    · exfalso
      rcases h2 with rfl | h2
      · rw [hr] at h1; cases h1
      · have : e0 = i0 := by simpa [Exec.issueOf, hr, eq_comm] using h2
        subst this
        rw [h0] at h1; cases h1
        have := List.all_eq_true.1 (List.all_eq_true.1 load_roles _ hL) (rk t) (List.mem_range.2 (rk_lt t))
        have hro := role hil hp' ((by decide : ∀ p ∈ loadLs, 24 ≤ p) _ hL)
        rw [hw] at hro
        rw [hro] at this; cases this
    · rw [hr] at h1; cases h1; exact h2
  obtain ⟨j1, hj1, t1, i1, δ, g, a, q1, q2, hP, T⟩ := take_of TN hr hrw hin ho.1
  have rng : ∀ {j}, j ∈ [3, 4, 5, 6] → 3 ≤ j ∧ j ≤ 6 := fun h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; omega
  have hT := T.issue
  rw [h0] at hT; cases hT
  have hg : g = 16 * n + q := by have := T.step; omega
  subst hg
  have hb := (W.bytes_upd (c := t.1) (g := 16 * n + q) (rng hj1)).2.2.1
  obtain ⟨rfl, -⟩ := one_stage hj (rng hj1) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) le_rfl hb h1 h2 q1 q2
  -- the step's fill
  obtain ⟨z, u, iu, i1, b1, F, hzin, hbc⟩ := take_covered TN T hj q1 q2 hP
  have hrd : W.H.Reads r := (take_mem T).1
  obtain ⟨w, hrf⟩ := W.ha.wf.rf_total r _ hrd hin
  obtain ⟨hww, -, hlw, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
  have hzw := (fill_mem F).1
  have p1 := fill_px F hzin
  have p2 := take_px T hin
  have hne : z ≠ r := by rintro rfl; exact (take_mem T).2.1 hzw
  have hcz : W.H.Cause z r := .inl (hbc.one_proxy hne (p1.1.trans p2.1.symm) (.inr (p1.2.trans p2.2.symm)))
  have num : ∃ m, W.H.rv r = .num m := bytes_read TN hrd fun l hl => by
    obtain ⟨o', rfl⟩ := (take_mem T).2.2.2.2 l hl
    obtain ⟨t', i', y', f1, -, -, -, f2⟩ := feeds TN hr hrw (show sm c o' ∈ x.fp by simpa only [Exec.In, Exec.fp, hr] using hl)
    rw [h0] at f1; cases f1
    rcases f2 with f2 | f2
    · exact absurd f2 ((by decide : ∀ x ∈ takeL, x.1 ∉ rowOuts) _ T.line)
    · exact .inr ⟨c, o', by omega, by omega, rfl⟩
  have fin : ∀ {t' i' i0' b'}, Fills W c j (16 * n + q) w t' i' i0' b' → ∃ (w : W.E) (u : Nat) (t : Thread k) (i : Nat) (i0 : W.E) (a : Access Loc W.E .unit) (c' : Nat), W.H.rf w (sm c o) r ∧ (W.H.fp w)[u]? = some (sm c o) ∧ Fills W c j (16 * n + q) w t i i0 a ∧ (∃ m, W.H.rv r = .num m) ∧ (1024 ≤ o ∧ o < 205632) ∧ ld c' = ld c ∧ Posted W c' n 0 kd ∧ Posted W c' n 1 e ∧ Posted W c' n 3 s ∧ Posted W c' n 4 b := fun {t' i' i0' b'} F' => by
    obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 hlw
    exact ⟨w, u, t', i', i0', b', t.1, hrf, hu, F', num, by omega, hc.symm, hk0, he, hk3, hk4⟩
  by_cases hwx : w = z
  · subst hwx; exact fin F
  have over : ¬W.H.co w z := fun hco => W.ha.no_read_overwritten hrf hzw hzin (fun e => hwx e.symm) hne hcz hco
  by_cases hin0 : W.H.IsInit w
  · exact absurd (W.ha.wf.co_init _ _ hin0 hzw ⟨_, hlw, hzin⟩ hwx) over
  have hold : Old W w := by
    obtain ⟨t', i', j', e0, y', f1, f2, f3⟩ := writer_pair hlw hin0 hww
    refine ⟨t', i', ⟨e0, j', y', f1, f2.imp_left Eq.symm⟩, ?_⟩
    by_contra hn
    have hil := ev_lt f1
    have hpp := past_of f1
    obtain ⟨m, m1, m2, -⟩ := (W.way t').last_visit (K := 5430) (i := i') (n := cnt (W.st t') 5430 i' - 1) (by omega)
    have m2 : W.pc t' m = 5430 := m2
    have hwt : 8 ≤ wp t' := by
      have h3 := role (i := m) (by omega) (hpp.mono m1.le) (by rw [m2]; decide)
      rw [m2] at h3
      have := List.all_eq_true.1 (List.all_eq_true.1 role5430 (wp t') (List.mem_range.2 (W.wp_lt t'))) (rk t') (List.mem_range.2 (rk_lt t'))
      rw [h3, Bool.not_true, Bool.false_or, ble_dec, decide_eq_true_eq] at this; exact this
    obtain ⟨m', m3, m4, -⟩ := (W.way t').since_dom dom5403 (i := m) (by omega) (by rw [show (W.st t' m).pc = 5430 from m2]; rfl) (by rw [show (W.st t' m).pc = 5430 from m2]; decide)
    have hcn := cntL_mono (L := barLs 9) (st := W.st t') (show m' + 1 ≤ i' by omega)
    have hinb : (W.st t' m').pc ∈ barLs 9 := by rw [m4]; decide
    simp only [cntL, hinb, ite_true] at hcn
    have hB := take_before TN T f1 f3 hwt (by omega)
    have hB2 : W.H.Before r w := by
      rcases f2 with rfl | f2
      · exact hB
      · exact hB.tail (.inl (.inr (.inl f2)))
    exact W.ha.noThinAir r (hB2.tail (.inr (.inr ⟨_, hrf⟩)))
  obtain ⟨j', hj', ⟨t', i', i0', b', g', r1, r2, F'⟩ | ⟨_, _, _, _, _, _, _, -, -, -, T'⟩⟩ := stage_use TN hlw hin0 (.inr hww) ho.1 ho.2 fun _ => hold
  swap
  · exact absurd hww (take_mem T').2.1
  obtain ⟨rfl, hs⟩ := one_stage (rng hj') hj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (W.bytes_upd (rng hj')).2.2.1 le_rfl r1 r2 h1 h2
  have p3 := fill_px F' hlw
  rcases Nat.lt_trichotomy g' (16 * n + q) with h | h | h
  · exfalso
    have h3 : W.H.Cause w z := .inl ((fill_fill TN F' F h hs).one_proxy hwx (p3.1.trans p1.1.symm) (.inr (p3.2.trans p1.2.symm)))
    rcases W.ha.wf.co_total _ _ hww hzw ⟨_, hlw, hzin⟩ hwx with h5 | h5
    · exact over h5
    · exact W.ha.cohCause _ _ (.inr (.inl h5)) h3
  · subst h; exact fin F'
  · exfalso
    have hne' : r ≠ w := by rintro rfl; exact (take_mem T).2.1 hww
    exact W.ha.not_cause_rf hrf (.inl ((take_fill TN T F' h hs.symm).one_proxy hne' (p2.1.trans p3.1.symm) (.inr (p2.2.trans p3.2.symm))))

theorem kinds (TN : Totals W N) {c n kd : Nat} (h : Posted W c n 0 kd) (h0 : kd ≠ 0) : kd = 1 ∨ kd = 2 := by
  obtain ⟨u, iu, h⟩ := h
  have := (word_low TN h).1 rfl; omega

/-- **A byte that the tokens' loader has from the buffer** is what was written there. -/
theorem from_buffer (TN : Totals W N) {c j g o u p v off : Nat} {w r i0 : W.E} {t : Thread k} {i : Nat} {a : Access Loc W.E .unit} (F : Fills W c j g w t i i0 a) (hj : j = 3 ∨ j = 4) (hB : W.Brings w u (bufA k + off)) (hoff : 192314112 ≤ off ∧ off < 300532992) (h : W.Wrote (MegaMoe.buf off) v)
    (hrf : W.H.rf w (sm c o) r) (hn : ∃ m, W.H.rv r = .num m) (hp : (W.H.fp r)[p]? = some (sm c o)) (hu : (W.H.fp w)[u]? = some (sm c o)) (ho : 1024 ≤ o ∧ o < 205632) : (W.H.rv r).part 8 p = some v := by
  refine brought TN hB hrf hn hp hu (fun {q i1 w2 ls z l} h1 h2 h3 h4 => ?_) ho
  have hl : l = .heap 0 off := by
    have := W.set.arr_loc .buffer (show off < Arr.size k .buffer by change off < 371311872; omega)
    rw [show Arr.addr k .buffer = bufA k from rfl, h3] at this; exact Option.some.inj this
  subst hl
  have hi : i0 = i1 := by simpa [Exec.issueOf, F.ev] using h2
  subst hi
  have hqw : ¬W.H.Writes q := by simp [Exec.Writes, Exec.acc?, h1, Op.writes]
  have hlq := (W.ha.wf.rf_wf _ _ _ h4).2.2.2
  refine wrote_source h h4 hqw fun w3 hw hi3 hl3 => ?_
  by_cases hm : off < 246465792
  · exact pool_first h3 (.inr ⟨hoff.1, hm⟩) hw hqw hi3 (unit_new h1) hl3 hlq
  · refine mid_first h3 (by omega) hoff.2 hw hi3 hl3 h1 F.issue ?_ rfl hlq
    rcases hj with rfl | rfl
    · exact .inl ((put34 _ F.line).1 rfl)
    · exact .inr ((put34 _ F.line).2 rfl)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.host_source
#print axioms Lachesis.MegaMoe.World.step_fill
