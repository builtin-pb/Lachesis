import Kernels.MegaMoe.PoolH
import Kernels.MegaMoe.Wrote

/-! # What the epilogue reads for a place: whose row it is -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem origin_lines : (∃ a, line 510 = (none, .st .weak (.sp .global) 4 a [.reg 286])) ∧ (∃ a, line 777 = (none, .st .weak (.sp .global) 4 a [.reg 286])) ∧ rd (bankAt 510) (.reg 286) = some (.var 105127) ∧ rd (bankAt 777) (.reg 286) = some (.var 110243) := ⟨⟨_, rfl⟩, ⟨_, rfl⟩, by decide +kernel⟩
theorem origin_ways : onceOk 510 [500] [(501, 511)] = true ∧ onceOk 777 [767] [(768, 778)] = true ∧ domOk 499 [(500, 575)] = true ∧ domOk 766 [(767, 847)] = true := by decide +kernel
theorem origin_held : ((List.range len).all fun p => !ownBy p 105127 || Nat.beq p 395) = true ∧ ((List.range len).all fun p => !ownBy p 110243 || Nat.beq p 678) = true ∧ ((List.range len).all fun p => !ownBy p 105125 || Nat.beq p 395) = true ∧ ((List.range len).all fun p => !ownBy p 110241 || Nat.beq p 678) = true := by decide +kernel
theorem owLd_lines : (owLd.all fun x => match line x.1 with | (none, .ld .weak (.sp .global) 4 [_] _) => true | _ => false) = true := by decide +kernel

namespace World
/-- **The lane that adds a row has stored its number in the turn.** -/
theorem origin_stored {t : Thread k} {i : Nat} (TN : Lanes W (rowsOf C (rows k))) (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) :
    ∃ m < i, (W.pc t m = 510 ∧ W.pc t i = 573 ∨ W.pc t m = 777 ∧ W.pc t i = 845) ∧ trn W t m = trn W t i ∧ ∀ v ∈ (if W.pc t i = 573 then [105125, 105127] else [110241, 110243]), W.ρ t i v = W.ρ t m v := by
  have T := W.way t
  obtain ⟨R, f, A⟩ := add_at TN hi hp hpc
  have hl := A.l; have hz := A.z
  obtain ⟨w1, w2, w3, w4⟩ := origin_ways
  obtain ⟨h1, h2, h3, h4⟩ := origin_held
  have hln : ∀ m ≤ (W.runs t).length, W.ρ t m 2 = ln t := fun m h => ln_num h
  have key : ∀ {B r u K a b H : Nat} {vs : List Nat} {c : Term}, domOk B [(B + 1, b)] = true → onceOk K [B + 1] [(B + 2, K + 1)] = true → line B = (some (r, true), .bra u) → look (bankAt B) r = some c → (∀ m ≤ (W.runs t).length, c.eval (W.ρ t m) = 0) → B + 1 < W.pc t i → K < W.pc t i → W.pc t i < b → W.pc t i = a → (846 < B + 1 ∨ b ≤ 847) → ¬(B < H ∧ H < b) → B ≠ H → (∀ v ∈ vs, 100000 ≤ v ∧ ((List.range len).all fun p => !ownBy p v || Nat.beq p H) = true) → u ≠ B + 1 → B < K → K < b →
      ∃ m < i, W.pc t m = K ∧ trn W t m = trn W t i ∧ ∀ v ∈ vs, W.ρ t i v = W.ρ t m v := fun {B r u K a b H vs c} e1 e2 e3 e4 e5 e6 e7 e8 _ e9 e10 e11 e12 e13 e14 e15 => by
    have rg : ∀ {q}, within [(B + 1, b)] q = true ↔ B + 1 ≤ q ∧ q < b := fun {q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
    obtain ⟨m0, g1, g2, g3⟩ := T.since_dom e1 hi.le (rg.2 ⟨by change B + 1 ≤ W.pc t i; omega, e8⟩) (T.pc_lt hi)
    have g2 : W.pc t m0 = B := g2
    have g3 : ∀ q, m0 < q → q ≤ i → B + 1 ≤ W.pc t q ∧ W.pc t q < b := fun q h h' => rg.1 (g3 q h h')
    have g4 : W.pc t (m0 + 1) = B + 1 := by
      by_contra h
      exact (took_br (by omega) g2 e3 e4).1 h (e5 _ (by omega))
    have hlt : m0 + 1 < i := by
      rcases Nat.lt_or_eq_of_le (show m0 + 1 ≤ i from g1) with h | h
      · exact h
      · rw [h] at g4; omega
    obtain ⟨m, c1, c2, c3⟩ := came_by (T.leaves e2 hlt hi (by rw [show (W.st t (m0 + 1)).pc = B + 1 from g4]; exact .head _) (by
      change within _ (W.pc t i) = false
      simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, ble_dec, blt_dec, decide_eq_false_iff_not]; omega))
    have c3 : W.pc t m = K := c3
    refine ⟨m, c2, c3, T.cnt_same c2.le fun q q1 q2 q3 => ?_, fun v hv => T.hold (H := H) (fun q hq ho => ?_) (e12 v hv).1 c2.le hi.le fun q q1 q2 q3 => ?_⟩
    · have := g3 q (by omega) q2.le; change W.pc t q = 846 at q3
      rcases Nat.lt_or_ge q (i - 0) with h | h
      · rcases e9 with e9 | e9
        · omega
        · have h846 : W.pc t q = 846 := q3
          -- from line 846 the turn is left
          have hq := T.goes (i := q) (by omega)
          rcases hq with h' | ⟨h', -⟩
          · have := g3 (q + 1) (by omega) (by omega); change W.pc t (q + 1) = len at h'; unfold len at h'; omega
          · rw [show (W.st t q).pc = 846 from h846] at h'
            have h' : W.pc t (q + 1) = 847 := List.mem_singleton.1 (show W.pc t (q + 1) ∈ [847] from h')
            have := g3 (q + 1) (by omega) (by omega); omega
      · omega
    · have := List.all_eq_true.1 (e12 v hv).2 q (List.mem_range.2 hq); rw [ho] at this; simpa using this
    · have := g3 q (by omega) q2; change W.pc t q = H at q3; omega
  obtain ⟨l1, l2, ⟨l3, l4⟩, -, -⟩ := lanes_st
  rcases hpc with h | h
  · obtain ⟨m, m1, m2, m3, m4⟩ := key (a := 573) (H := 395) (vs := [105125, 105127]) w3 w1 l1 l2 (fun m hm => by simp only [Term.eval, op_ne, op_mov, hln m hm, hz h]; rfl) (by omega) (by omega) (by omega) h (.inr (by decide)) (by decide) (by decide) (by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by decide, h3⟩
      · exact ⟨by decide, h1⟩) (by decide) (by decide) (by decide)
    exact ⟨m, m1, .inl ⟨m2, h⟩, m3, by rw [ite_eq_left h]; exact m4⟩
  · obtain ⟨m, m1, m2, m3, m4⟩ := key (a := 845) (H := 678) (vs := [110241, 110243]) w4 w2 l3 l4 (fun m hm => by simp only [Term.eval, op_gt, op_mov, hln m hm]; rw [ite_eq_right (by omega)]) (by omega) (by omega) (by omega) h (.inr (by decide)) (by decide) (by decide) (by
      intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact ⟨by decide, h4⟩
      · exact ⟨by decide, h2⟩) (by decide) (by decide) (by decide)
    exact ⟨m, m1, .inr ⟨m2, h⟩, m3, by rw [ite_eq_right (by omega)]; exact m4⟩

/-- **The store of the number of the row that an add counts.** -/
theorem origin_put (W : World k d C) {p iu : Nat} {u : Thread k} {a : W.E} (hd : W.AddOf p u iu a) (hlow : p ≤ 21119) :
    ∃ (x : Nat) (w : W.E) (m : Nat), W.At p x ∧ x ≤ 17279 ∧ W.H.ev w = .own u (u, m) 0 (.acc ⟨gl k (bufA k + 155357956 + 12 * p) 4, .write .weak x⟩) ∧ W.H.BasePath w a := by
  have TN := told_all_right W
  obtain ⟨hB, h64, h16⟩ := buf_room W
  obtain ⟨d1, d2, y0, d3⟩ := hd
  have hiu := ev_lt d3
  have hpu := past_of d3
  obtain ⟨m, m1, m2, m3, m4⟩ := origin_stored TN.toLanes hiu hpu d1
  have hml : m < (W.runs u).length := by omega
  have hpm := hpu.mono m1.le
  obtain ⟨x, hx1, hx2, a1, hl1, hr1⟩ : ∃ x, W.At p x ∧ x ≤ 17279 ∧ ∃ a1, line (W.pc u m) = (none, .st .weak (.sp .global) 4 a1 [.reg 286]) ∧ (W.st u m).val (env k d u) (.reg 286) = some x := by
    have Nm := W.nx (List.getElem?_eq_getElem hml)
    have hW := (wide facts_ok ranges_ok owed_ok hiu.le hpu (owed_all TN u iu hiu.le hpu)).1
    have small : ∀ v, (v, (⟨0, 0, 17279, 1, 0⟩ : Iv)) ∈ owed → W.ρ u iu v ≤ 17279 := fun v h => by
      obtain ⟨z, e, -, g, -⟩ := hW _ (List.mem_append_right _ h)
      have e : W.ρ u iu v = 0 + z := e
      have g : z ≤ 17279 := g
      omega
    obtain ⟨⟨b1, o1⟩, ⟨b2, o2⟩, o3, o4⟩ := origin_lines
    rcases m2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [ite_eq_left h'] at m4
      refine ⟨W.ρ u iu 105127, ⟨u, iu, hiu, hpu, .inl ⟨h', ?_, rfl⟩⟩, small _ (by simp [owed]), b1, (congrArg line h).trans o1, ?_⟩
      · rw [← d2, place, ite_eq_left h']
      · rw [rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .reg 286) (by rw [show (W.st u m).pc = 510 from h]; exact o3), m4 105127 (by simp)]; rfl
    · rw [ite_eq_right (by omega)] at m4
      refine ⟨W.ρ u iu 110243, ⟨u, iu, hiu, hpu, .inr ⟨h', ?_, rfl⟩⟩, small _ (by simp [owed]), b2, (congrArg line h).trans o2, ?_⟩
      · rw [← d2, place, ite_eq_right (by omega)]
      · rw [rd_ok Nm.win Nm.lt32 Nm.on.2 (a := .reg 286) (by rw [show (W.st u m).pc = 777 from h]; exact o4), m4 110243 (by simp)]; rfl
  have how : (W.pc u m, 4) ∈ owSt := by rcases m2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  have hplc : plc W u m = p := by
    rw [← d2]; unfold plc place
    rcases m2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [ite_eq_left h'] at m4
      rw [ite_eq_left (by omega), ite_eq_left h', m4 105125 (by simp)]
    · rw [ite_eq_right (by omega)] at m4
      rw [ite_eq_right (by omega), ite_eq_right (by omega), m4 110241 (by simp)]
  have hadr := ((plain_at hml hpm (.inr ⟨4, how⟩)).2.2.2 4 how (a1, 4) (by rw [hl1]; exact .head _)).2
  rw [hplc, show bufA k + 155357952 + 12 * p + 4 = bufA k + 155357956 + 12 * p by omega] at hadr
  have hrec := (W.nx (List.getElem?_eq_getElem hml)).rec_st1 (show line (W.st u m).pc = _ from hl1) hadr (W.set.glBytes u hB (by omega) (by omega) (by decide) (by omega)) hr1
  obtain ⟨w, hw⟩ := hpu m m1 ((own_of (List.getElem?_eq_getElem hml)).2 (by rw [hrec]; rfl) : ownAt W.runs u m 0 0 = some _)
  rw [Nat.mod_eq_of_lt (show x < 2 ^ (8 * 4) by omega)] at hw
  have hsto : W.pc u m ∈ pullSt := by rcases m2 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide
  exact ⟨x, w, m, hx1, hx2, hw, (pulled TN d3 d1).2.2 ⟨rfl, rfl⟩ hsto m3 hw⟩

/-- **Who stores by itself a byte that belongs to a place is all who write it.** -/
theorem lone_put (W : World k d C) {w w' : W.E} {u : Thread k} {r' : Thread k × Nat} {j' o : Nat} {z : Ev Loc} {l : Loc} (hw : W.H.ev w = .own u r' j' z) (hww : W.H.Writes w) (hlw : W.H.In w l) (h1 : W.H.Writes w') (hi0 : ¬W.H.IsInit w') (h2 : W.H.In w' l) (ho : k.allocLoc 1 (bufA k + o) = some l) (hR : Pooled o) : w' = w := by
  have TN := told_all_right W
  obtain ⟨t1, i1, q1, r1, r2, r3, r4, r5, r6⟩ := put_for TN h1 hi0 h2 ho hR
  obtain ⟨t2, i2, q2, s1, s2, s3, s4, s5, s6⟩ := put_for TN hww (not_init_own hw) hlw ho hR
  obtain ⟨rfl, rfl, -⟩ := put_one TN.toLanes r1 s1 r2 s2 r3 s3 r5 s5 r6 s6
  rcases put_same TN r4 s4 with h | ⟨i0, -, h⟩
  · exact h
  · simp [Exec.issueOf, hw] at h
theorem origin_pooled {b p j : Nat} (h : p ≤ 21119) (hj : j < 4) : Pooled (155357956 + 12 * p + j) ∧ b + (155357956 + 12 * p + j) = b + 155357956 + 12 * p + j := ⟨.inl (by omega), by omega⟩
theorem gl_bits (W : World k d C) {v n : Nat} {l : Loc} (hl : l ∈ gl k v n) : (W.H.space l).bits = 8 := by
  obtain ⟨j, -, h5⟩ := mem_gl hl
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte h5
  rw [hsp]; rfl
/-- **A load that comes after a store of its word finds what was stored**: nobody else stores there. -/
theorem origin_one (W : World k d C) {e w : W.E} {t u : Thread k} {r r' : Thread k × Nat} {j j' p x n v : Nat} (hv : v = bufA k + 155357956 + 12 * p) (he : W.H.ev e = .own t r j (.acc ⟨gl k v 4, .read .weak .ret (.num n)⟩)) (hw : W.H.ev w = .own u r' j' (.acc ⟨gl k v 4, .write .weak x⟩)) (hlow : p ≤ 21119) (hlen : (gl k v 4).length = 4) (hx : x ≤ 17279) (hcau : W.H.Cause w e) : n = x := by
  have hww : W.H.Writes w := by simp [Exec.Writes, Exec.acc?, hw, Op.writes, Op.mapR]
  have hwf : W.H.fp w = gl k v 4 := by simp only [Exec.fp, hw, Ev.fp]
  obtain ⟨f1, f2, f3⟩ := read_facts he
  have src : ∀ l, W.H.In e l → W.H.rf w l e := fun l hl => by
    have hlw : W.H.In w l := by unfold Exec.In; rw [hwf, ← f1]; exact hl
    obtain ⟨w', hrf⟩ := W.ha.wf.rf_total e l f2 hl
    obtain ⟨h1, -, h2, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    have hne : w ≠ e := by rintro rfl; rw [hw] at he; injection he with _ _ _ he; injection he with he; injection he with _ he; cases he
    by_cases hi0 : W.H.IsInit w'
    · exact (W.ha.no_read_init hrf hi0 hww hlw (not_init_own hw) hne hcau).elim
    obtain ⟨i, i1, i2⟩ := mem_gl (by rw [← f1]; exact hl : l ∈ gl k v 4)
    obtain ⟨g1, g2⟩ := origin_pooled (b := bufA k) hlow i1
    rw [← lone_put W hw hww hlw h1 hi0 h2 (by rw [g2, ← hv]; exact i2) g1]; exact hrf
  have hwv : W.H.wv w = .num x := by simp [Exec.wv, Exec.acc?, hw, Op.mapR]
  have hrv : W.H.rv e = W.H.wv w := W.ha.rv_eq f2 src (hwf.trans f1.symm) (.inr ⟨_, 8, hwv, fun l hl => gl_bits W (by rw [← f1]; exact hl), by rw [f1, hlen]; clear * - hx; omega⟩)
  rw [f3, hwv] at hrv; exact Val.num.inj hrv
/-- The place in a block of a load's address. -/
theorem origin_block {b p q z : Nat} (h : b + 155357956 + 12 * p = b + 155357956 + 12 * (240 * q + z)) (hz : z < 240) : p / 240 = q := by omega
theorem origin_near {b p : Nat} (h16 : 16 ∣ b) (h : p ≤ 21119) : b ≤ b + 155357956 + 12 * p ∧ b + 155357956 + 12 * p + 4 ≤ b + 192314112 ∧ (b + 155357956 + 12 * p) % 4 = 0 := by omega

/-- A load of a row's number is one read of four bytes, whose answer the lane then holds. -/
theorem origin_ev (W : World k d C) {t : Thread k} {i c v : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hx : (W.pc t i, c) ∈ owLd) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) (hv : (W.st t i).val (env k d t) y.1 = some v) (h : bufA k ≤ v ∧ v + 4 ≤ bufA k + 192314112 ∧ v % 4 = 0) :
    ∃ (e : W.E) (n : Nat), W.H.ev e = .own t (t, i) 0 (.acc ⟨gl k v 4, .read .weak .ret (.num n)⟩) ∧ W.ρ t (i + 1) (ans (W.pc t i) 0) = n % 2 ^ (8 * 4) := by
  obtain ⟨x0, a0, hln⟩ : ∃ x a, line (W.pc t i) = (none, .ld .weak (.sp .global) 4 [x] a) := by
    have := List.all_eq_true.1 owLd_lines _ hx
    split at this
    · exact ⟨_, _, ‹_›⟩
    · cases this
  have hy : y = (a0, 4) := by rw [hln] at hy; exact List.mem_singleton.1 hy
  rw [hy] at hv
  obtain ⟨e, n, he, hreg⟩ := ld_head hi hp hln hv h.1 h.2.1 h.2.2 (by decide)
  have hr : ans (W.pc t i) 0 < 100000 := by
    have := (by decide : ∀ x ∈ owLd, x.1 < 5395) _ hx
    unfold ans; clear * - this; omega
  refine ⟨e, n, he, ?_⟩
  rw [ans_is W hi hr ⟨le_rfl, by unfold ans; clear * -; omega⟩, Nat.sub_self, hln]
  exact congrArg (Option.getD · 0) hreg

/-- **The add of the row whose number an epilogue's load reads is before the load.** -/
theorem origin_heard (W : World k d C) {t : Thread k} {i c : Nat} {e : W.E} {z : Ev Loc} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, c) ∈ owLd) (he : W.H.ev e = .own t (t, i) 0 z) (ce : W.H.tcgen05 e = false) {P p f : Nat} (hs : Seat (rowsOf C (rows k)) P p f) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) (hv : (W.st t i).val (env k d t) y.1 = some (bufA k + 155357956 + 12 * p)) :
    ∃ (u : Thread k) (iu : Nat) (a : W.E), W.AddOf p u iu a ∧ W.H.BasePath a e := by
  have TN := told_all_right W
  have hrg : 2941 ≤ W.pc t i ∧ W.pc t i < 5395 ∧ W.pc t i ≠ 4923 := (by decide : ∀ x ∈ owLd, 2941 ≤ x.1 ∧ x.1 < 5395 ∧ x.1 ≠ 4923) _ hx
  obtain ⟨n0, u0, iu0, k1, k2, k3, k4⟩ := epi_task hi hp (by clear * - hrg; omega)
  obtain ⟨q, hq, -, q2⟩ := load_at hi hp (.inr ⟨c, hx⟩) ((word_low TN k3).2.2 rfl)
  have q3 := (q2 ⟨c, hx⟩ y hy).2
  rw [hv] at q3
  rw [(load_kind TN hi hp ((word_low TN k2).1 rfl)).2 ⟨c, hx⟩] at k2
  obtain ⟨u, iu, a, d1, -, d4⟩ := second_heard he ce (epi_warp hi hp (by clear * - hrg; omega)) ⟨hrg.1, hrg.2.1⟩ k1 ⟨⟨_, _, k2⟩, ⟨_, _, k3⟩, ⟨_, _, k4⟩⟩ hs (origin_block (Option.some.inj q3) hq)
  exact ⟨u, iu, a, d1, d4⟩

/-- **What a load of the epilogue's finds for a place that has a row is that row's number.** -/
theorem origin_read (W : World k d C) {t : Thread k} {i c : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hx : (W.pc t i, c) ∈ owLd) {P p f : Nat} (hs : Seat (rowsOf C (rows k)) P p f) {y : Src Nat × Nat} (hy : y ∈ gtaps (line (W.pc t i)).2) (hv : (W.st t i).val (env k d t) y.1 = some (bufA k + 155357956 + 12 * p)) :
    ∃ x, W.At p x ∧ W.ρ t (i + 1) (ans (W.pc t i) 0) = x := by
  have TN := told_all_right W
  have hlow := hs.low TN.each (sum_blk TN.small)
  obtain ⟨e, n, he, hreg⟩ := origin_ev W hi hp hx hy hv (origin_near (buf_room W).2.2 hlow)
  obtain ⟨u, iu, a, d1, d4⟩ := origin_heard W hi (hp.mono (Nat.le_succ i)) hx he (by simp [Exec.tcgen05, he]) hs hy hv
  obtain ⟨x, w, m, hx1, hx2, hw, d5⟩ := origin_put W d1 hlow
  have hx3 : x < 2 ^ (8 * 4) := by clear * - hx2; omega
  have hnx := origin_one W rfl he hw hlow (gl_at W (origin_near (buf_room W).2.2 hlow).1 (Nat.le_trans (origin_near (buf_room W).2.2 hlow).2.1 (by clear * -; omega))).1 hx2 (W.ha.base_cause (d5.trans d4) (proxy_own hw (by simp)) (proxy_own he (by simp)))
  exact ⟨x, hx1, hreg.trans (by rw [hnx]; exact Nat.mod_eq_of_lt hx3)⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.origin_read
