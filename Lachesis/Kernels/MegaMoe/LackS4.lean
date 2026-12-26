import Kernels.MegaMoe.LackS2
import Kernels.MegaMoe.LackS3
import Kernels.MegaMoe.PlacesM
import Kernels.MegaMoe.Others

/-! # Nobody lacks a row -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv Finset

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- **Each place of a block of rows is a row's.** -/
theorem seat_in {N : Nat → Nat} (hN : ∀ e < 16, N e ≤ 17280) {b r x : Nat} (h : BlockOf N b r) (hx : x < r) : ∃ R p f, Seat N R p f ∧ p / 240 = b ∧ p % 240 = x := by
  obtain ⟨e, h15, q, h1, rfl, rfl⟩ := h
  have hNe := hN e (by omega)
  have h0 : 0 < N e := by omega
  obtain ⟨g1, g2, -⟩ := per_facts h0 hNe
  have hc := cum_succ N h15
  generalize hm : per (N e) = m at *
  have a1 : (q * m + x) / m = q := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have a2 : (q * m + x) % m = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨b1, b2⟩ := div240 (q := sumTo N e + q) (r := x) (by omega)
  refine ⟨cum N e + (q * m + x), 240 * (sumTo N e + q) + x, _, ⟨e, h15, Nat.le_add_right _ _, by omega, ?_, rfl⟩, b1, b2⟩
  rw [hm, Nat.add_sub_cancel_left, a1, a2]

namespace World
theorem bits_gl {v w : Nat} (hv : bufA k ≤ v) (hw : v + w ≤ bufA k + 371311872) {l : Loc} (h : l ∈ gl k v w) : (W.H.space l).bits = 8 := by
  obtain ⟨j, -, h⟩ := mem_gl h
  obtain ⟨_, _, _, _, _, _, _, hsp, -⟩ := id W.he
  obtain ⟨_, A, _, _, _, rfl⟩ := allocLoc_byte h
  rw [hsp]; rfl

/-- **Before the farewell only adds come to a block's word.** -/
theorem rows_only (TN : Lanes W (rowsOf C (rows k))) (early : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2) {b : Nat} (hb : b ≤ 87) {w : W.E} {l : Loc} (hw : W.H.Writes w) (hl : l ∈ rowsW k b) (hwl : W.H.In w l) : W.H.IsInit w ∨ Adds W b w := by
  by_cases hi : W.H.IsInit w
  · exact .inl hi
  right
  obtain ⟨j2, h1, h2⟩ := mem_gl' W (o := 0) hb hl
  obtain ⟨t', i', j', x, rc, g1, g2, g3, g4, g5, g6 | ⟨y, g6, g7, g8, g9⟩ | ⟨-, g6, -⟩⟩ := writer hwl hi hw h2 (by omega)
  · exact absurd g6.2 (early g1)
  · have hy := (by decide : ∀ x ∈ putL, x.2.2 ≤ 37632 ∨ 37984 ≤ x.2.1 ∨ x.1 = 573 ∨ x.1 = 845) y g6
    have hpc : W.pc t' i' = 573 ∨ W.pc t' i' = 845 := by omega
    refine ⟨t', i', j', x, g1, hpc, ?_⟩
    obtain ⟨R, f, u, A, -, rfl, -⟩ := add_ev TN g1 hpc
    have hlow := A.seat.low TN.each (sum_blk TN.small)
    have hl2 : l ∈ rowsW k (place W t' i' / 240) := by simp only [Exec.In, Exec.fp, g1] at hwl; exact hwl
    obtain ⟨j3, h3, h4⟩ := mem_gl' W (o := 0) (by omega) hl2
    have := KLaunch.allocLoc_inj h2 h4; omega
  · omega

/-- **A block's word ends at 240**, in a run where all its rows are added and nobody is past the farewell. -/
theorem rows_last (S : W.Stopped) (early : ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2) {b r : Nat} (hb : b ≤ 87) (hB : BlockOf (rowsOf C (rows k)) b r) (h0 : 0 < r) :
    ∃ w, W.H.fp w = rowsW k b ∧ (∃ n, W.H.wv w = .num n ∧ n < 2 ^ 32 ∧ n % 2 ^ 32 = 240) ∧ ∀ w' l, l ∈ rowsW k b → W.LastW w' l → w' = w := by
  classical
  have TN := W.told_all_right
  obtain ⟨-, h64, -⟩ := buf_room W
  have hfin : {a | Adds W b a}.Finite := W.he.finite_noninitial.subset fun a ha => by
    obtain ⟨t, i, j, x, h1, -⟩ := ha; exact not_init_own h1
  let A := hfin.toFinset
  have hA : ∀ {a}, a ∈ A ↔ Adds W b a := by simp [A]
  have wv : ∀ {a}, Adds W b a → ∃ n, W.H.rv a = .num n ∧ W.H.wv a = .num ((n % 2 ^ 32 + amt W a) % 2 ^ 32) := fun {a} ha => by
    obtain ⟨t, i, R, f, u, -, hi, hp, A, -, h1⟩ := adds_ev TN.toLanes ha
    have hR : W.H.Reads a := by simp [Exec.Reads, Exec.acc?, h1, Op.reads, Op.mapR]
    obtain ⟨n, hn⟩ := head_read W hR fun l hl => by
      obtain ⟨j, h2, h3⟩ := mem_gl' W (o := 0) hb (by simp only [Exec.In, Exec.fp, h1] at hl; exact hl)
      exact ⟨_, by omega, h3⟩
    have hu : u = .num n := by simpa [Exec.rv, Exec.acc?, h1, Op.rv?, Op.mapR] using hn
    refine ⟨n, hn, ?_⟩
    rw [hu] at h1
    simp only [Exec.wv, h1, Exec.acc?, Op.mapR, Upd.eval, AtomOp.apply, op_add]; simp
  obtain ⟨g1, g2⟩ := gl_at W (v := bufA k + 37632 + 4 * b) (w := 4) (by omega) (by omega)
  have hne : rowsW k b ≠ [] := fun h => by rw [show gl k (bufA k + 37632 + 4 * b) 4 = [] from h] at g1; cases g1
  have h8 : ∀ l ∈ rowsW k b, (W.H.space l).bits = 8 := fun l hl => bits_gl (by omega) (by omega) hl
  have hC : W.H.CountedFp (rowsW k b) A := by
    refine ⟨hne, fun w l hw hl hwl => (rows_only TN.toLanes early hb hw hl hwl).imp_right fun h => .inl (hA.2 h), fun a ha => ?_, fun a ha b hb => .inl (hears_strong (adds_hears TN.toLanes (hA.1 ha)) (adds_hears TN.toLanes (hA.1 hb))), ⟨8, h8⟩, fun a ha m hm => ?_⟩
    · obtain ⟨n, -, h3⟩ := wv (hA.1 ha)
      obtain ⟨t, i, R, f, u, -, -, -, -, -, h1⟩ := adds_ev TN.toLanes (hA.1 ha)
      exact ⟨by simp [Exec.Reads, Exec.acc?, h1, Op.reads, Op.mapR], by simp [Exec.Writes, Exec.acc?, h1, Op.writes, Op.mapR], by simp only [Exec.fp, h1, Ev.fp], not_init_own h1, by rw [h3]; exact fun h => by cases h⟩
    · obtain ⟨n, -, h3⟩ := wv (hA.1 ha)
      rw [h3] at hm; cases hm
      have : ∀ fp : List Loc, (∀ l ∈ fp, (W.H.space l).bits = 8) → (fp.map fun l => (W.H.space l).bits).sum = 8 * fp.length := fun fp => by
        induction fp with
        | nil => intro _; rfl
        | cons x xs ih => intro hx; rw [List.map_cons, List.sum_cons, hx x (List.mem_cons_self ..), ih fun l hl => hx l (List.mem_cons_of_mem _ hl), List.length_cons]; ring
      rw [this _ h8, show (rowsW k b).length = 4 from g1]
      exact Nat.mod_lt _ (by decide)
  -- the rows
  have h4 : ∀ a ∈ A, spot W a < r ∧ r ≤ 240 ∧ amt W a = share r (spot W a) := fun a ha => by
    obtain ⟨t, i, R, f, u, -, -, -, A, g1, g2⟩ := adds_ev TN.toLanes (hA.1 ha)
    have e1 : spot W a = place W t i % 240 := by unfold spot; rw [g2]
    rw [e1, A.add]
    exact A.seat.row TN.each (g1 ▸ hB)
  have there : ∀ x < r, ∃ a ∈ A, spot W a = x := fun x hx => by
    obtain ⟨R, p, f, hs, rfl, rfl⟩ := seat_in TN.each hB hx
    obtain ⟨a, a1, a2⟩ := all_added TN (pulls_done S) hs
    exact ⟨a, hA.2 a1, a2⟩
  obtain ⟨a0, ha0, -⟩ := there 0 h0
  have start : ∀ a ∈ A, (∀ l w, W.H.rf w l a → W.H.IsInit w) → ∃ n, W.H.rv a = .num n ∧ n % 2 ^ 32 = (∑ a ∈ (∅ : Finset W.E), amt W a) % 2 ^ 32 := fun a ha hinit => by
    -- the host's zeros
    obtain ⟨m, h2, -⟩ := wv (hA.1 ha)
    obtain ⟨g1, -, g3, -⟩ := hC.rmw a ha
    refine ⟨m, h2, ?_⟩
    have z : ∀ i < 4, m / 256 ^ i % 256 = 0 := fun i hi => by
      obtain ⟨e0, l, hrf, hal, h1 | ⟨t', j2, j', x, rc, g1, -⟩⟩ := byte_from W (v := bufA k + 37632 + 4 * b) (w := 4) g3 g1 h2 (by omega) (by omega) hi
      · have hz := KLaunch.Holds.init W.set.admits (W.set.host.words.2 (37632 + 4 * b + i) (by omega) (by omega)) (j := 0) (l := l) (by decide) (by
          rw [show inBuffer k (37632 + 4 * b + i) + 0 = bufA k + 37632 + 4 * b + i by unfold inBuffer; change bufA k + _ + 0 = _; omega]; exact hal)
        rw [h1.2 _ hz]; simp
      · exact absurd (hinit _ _ hrf) (not_init_own g1)
    exact zero_word (z 0 (by decide)) (z 1 (by decide)) (z 2 (by decide)) (z 3 (by decide))
  have step : ∀ a ∈ A, ∀ B ⊆ A, a ∉ B → (∃ n, W.H.rv a = .num n ∧ n % 2 ^ 32 = (∑ a ∈ B, amt W a) % 2 ^ 32) → ∃ n, W.H.wv a = .num n ∧ n % 2 ^ 32 = (∑ a ∈ insert a B, amt W a) % 2 ^ 32 := fun a ha B _ haB h => by
    obtain ⟨m, h1, h2⟩ := h
    obtain ⟨m', h3, h5⟩ := wv (hA.1 ha)
    obtain rfl : m = m' := Val.num.inj (h1.symm.trans h3)
    exact ⟨_, h5, by rw [Finset.sum_insert haB]; omega⟩
  obtain ⟨w, w1, w2, ⟨n, w3, w4⟩, w5⟩ := last_counted S hC (fun hw hl hwl => (rows_only TN.toLanes early hb hw hl hwl).imp_right hA.2) ⟨a0, ha0⟩ (P := fun B v => ∃ n, v = .num n ∧ n % 2 ^ 32 = (∑ a ∈ B, amt W a) % 2 ^ 32) start step
  obtain ⟨m, -, h3⟩ := wv (hA.1 w1)
  rw [w3] at h3; cases h3
  refine ⟨w, w2, ⟨_, w3, Nat.mod_lt _ (by decide), ?_⟩, w5⟩
  have h5 : ∑ a ∈ A, amt W a = ∑ y ∈ A.image (spot W), share r y := by
    rw [Finset.sum_image fun a ha a' ha' h => spot_inj TN.toLanes (hA.1 ha) (hA.1 ha') h]
    exact Finset.sum_congr rfl fun a ha => (h4 a ha).2.2
  have h6 : A.image (spot W) = range r := by
    ext x
    simp only [mem_image, mem_range]
    exact ⟨fun ⟨a, ha, h⟩ => h ▸ (h4 a ha).1, fun hx => there x hx⟩
  rw [w4, h5, h6, share_sum h0 (h4 a0 ha0).2.1]; rfl

variable (S : W.Stopped)
include S
/-- **A loader's task**: where it halts among the waits, its kind is 1 or 2 where it is no end; and nobody is past the farewell. -/
theorem la_task {t : Thread k} {i : Nat} (h : W.Real t i) (hpc : 1381 ≤ W.pc t i ∧ W.pc t i < 1545) (hk : W.ρ t i 11132 ≠ 0) :
    ∃ n u iu, rnd W t i = n + 1 ∧ Told8 W t.1 n 0 (W.ρ t i 11132) u iu ∧ Told8 W t.1 n 4 (W.ρ t i 11140) u iu ∧ W.ρ t i 11132 ≤ 2 ∧ W.ρ t i 11140 ≤ 87 ∧
      ∀ {e : W.E} {u : Thread k} {i2 j2 : Nat} {y : Ev Loc}, W.H.ev e = .own u (u, i2) j2 y → ¬Aft W u i2 := by
  obtain ⟨-, j, a, h, -⟩ := h
  have TN := W.told_all_right
  obtain ⟨n, u, iu, a1, a2⟩ := la_word (p := 1379) (x := 0) (by simp) h.lt h.past hpc
  obtain ⟨n', u', iu', b1, b2⟩ := la_word (p := 1380) (x := 4) (by simp) h.lt h.past hpc
  obtain rfl : n = n' := by omega
  obtain ⟨rfl, rfl⟩ := told_one a2 b2
  obtain ⟨s, hj⟩ := job_of a2 b2
  have hw := la_warp h.lt h.past (by omega)
  exact ⟨n, u, iu, a1, a2, b2, (word_low TN a2).1 rfl, (word_low TN b2).2.2 rfl, fun he => halts_early h (c := t.1) ⟨by omega, by omega⟩ rfl a1.le hj hk he⟩

/-- **Nobody waits for a task of the fourth kind.** -/
theorem no_1443 {t : Thread k} {i : Nat} (h : W.Real t i) : W.pc t i ≠ 1443 := fun hpc => by
  have h' := h
  obtain ⟨-, j, a, h', -⟩ := h'
  obtain ⟨n, u, iu, a1, a2⟩ := la_word (p := 1379) (x := 0) (by simp) h'.lt h'.past (by omega)
  have h2 : W.ρ t i 11132 ≤ 2 := (word_low W.told_all_right a2).1 rfl
  obtain ⟨g1, g2⟩ := at_head W h'.lt.le hpc (by decide) (q := 1440) (by decide +kernel) (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - (1443 - 1440) = m + 1 := by
    cases h0 : i - (1443 - 1440) with
    | zero => rw [h0, show W.pc t 0 = 0 from (W.way t).pc0] at g1; cases g1
    | succ m => exact ⟨m, rfl⟩
  have hml : m < (W.runs t).length := by have := h'.lt; omega
  rw [hm] at g1 g2
  have hpr := came_from W hml g1 (by decide) (by decide +kernel)
  rw [show predT 1440 = [1430] by decide +kernel, List.mem_singleton] at hpr
  have hc := (took_br hml hpr la_tests.1.1 la_tests.1.2).1 (by rw [g1]; decide)
  have e1 : W.ρ t i 11132 = W.ρ t (m + 1) 11132 := g2 _ (.inr (by decide))
  have e2 : W.ρ t (m + 1) 11132 = W.ρ t m 11132 := (W.way t).hold_ans (K := 1379) (k := 0) (by decide) (by decide) (Nat.le_succ m) (by omega) fun q h1 h2 h3 => by
    obtain rfl : q = m := by omega
    rw [show (W.st t q).pc = 1430 from hpr] at h3; cases h3
  simp only [Term.eval, op_eq] at hc
  rw [ite_eq_right (by omega)] at hc; exact hc rfl

/-- **Nobody waits for a row**: all have been counted. -/
theorem no_1437 {t : Thread k} {i : Nat} (hR : W.Real t i) : W.pc t i ≠ 1437 := fun hpc => by
  have h' := hR
  obtain ⟨-, j, a, h, hno⟩ := h'
  have TN := W.told_all_right
  have hk1 : W.ρ t i 11132 = 1 := by
    have h := (W.way t).passed1 (i := i) (p := 1437) (q := 1432) (r := 1089) (u := 1445) h.lt.le hpc (by decide) (la_ways.2.2.2.2.trans (by decide)) (by decide) la_tests.2.1 la_tests.2.2 (by decide)
    simp only [Term.eval, op_ne] at h
    obtain ⟨n, u, iu, a1, a2⟩ := la_word (p := 1379) (x := 0) (by simp) (show i < _ from ‹W.Halts t i j a›.lt) ‹W.Halts t i j a›.past (by omega)
    have h2 : W.ρ t i 11132 ≤ 2 := (word_low TN a2).1 rfl
    by_contra hc; rw [ite_eq_left (by omega)] at h; cases h
  obtain ⟨n, u, iu, a1, a2, a3, -, h87, early⟩ := la_task S hR (by omega) (by omega)
  obtain ⟨e, he⟩ := a2.word (x' := 1) (by decide)
  obtain ⟨q0, hq0⟩ := a2.word (x' := 2) (by decide)
  obtain ⟨r, hr⟩ := a2.word (x' := 5) (by decide)
  obtain ⟨c1, c2, c3, c4⟩ := post_words ⟨_, _, a2⟩ (by omega) ⟨_, _, he⟩ ⟨_, _, hq0⟩ ⟨_, _, a3⟩ ⟨_, _, hr⟩
  rw [blocks_sum k C (by omega)] at c3
  have hBO : BlockOf (rowsOf C (rows k)) (W.ρ t i 11140) r := ⟨e, by omega, q0, c2, c3, c4⟩
  have hr0 : 0 < r := by
    have hNe := TN.each e (by omega)
    have h0 : 0 < rowsOf C (rows k) e := Nat.pos_of_ne_zero fun h => by rw [h] at c2; exact absurd c2 (by simp [blk])
    have := (step239 h0 hNe c2).1; omega
  obtain ⟨w, w1, ⟨m, w2, w3, w4⟩, w5⟩ := rows_last S early h87 hBO hr0
  obtain ⟨-, h64, h16⟩ := buf_room W
  have Nx := W.nx (List.getElem?_eq_getElem h.lt)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 1090) (by rw [show (W.st t i).pc = 1437 from hpc]; exact line1437.2.1)
  have e2 : (Term.ternary (.madLo 32) b88 (.lit 240) (.lit 240)).eval (W.ρ t i) = 240 := by
    simp only [Term.eval]; rw [b88_eval rfl h87]; decide
  rw [e2] at v2
  obtain ⟨c, u0, rfl, hc⟩ := h.spin hno ((congrArg line hpc).trans line1437.1) (.inr ⟨1090, rfl, by decide, v2⟩) (la_adr h.lt h.past hpc rfl h87) (by omega) (by omega) (by omega) (by decide)
  have hlen : (gl k (bufA k + 37632 + 4 * W.ρ t i 11140) 4).length = 4 := (gl_at W (by omega) (by omega)).1
  refine h.number S (fun l hl => bits_gl (by omega) (by omega) hl) (fun h0 => by rw [h0] at hlen; cases hlen) w1 w2 (by rw [hlen]; exact w3) w5 (hc _ ?_)
  rw [op_ne]; exact ite_eq_right (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.no_1443
#print axioms Lachesis.MegaMoe.World.no_1437
