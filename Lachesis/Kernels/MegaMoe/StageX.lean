import Kernels.MegaMoe.StageL

/-! # The rules of the accumulators' ring -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}
namespace World

theorem acc_full {c s m p : Nat} {a : W.E} : (accP W).arr ⟨true, c, s⟩ m p a ↔ s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + s + 1 ∧
    (W.pc t i = 2318 ∧ ld t.1 = ld c ∧ p = 0 ∨ W.pc t i = 1547 ∧ t.1.val = c ∧ p = 1) ∧ Hit W t i c (205744 + 8 * s) (.mb 1 0) a i0 := by
  simp only [accP, SW.offA, ite_true]
theorem acc_empty {c s m p : Nat} {a : W.E} : (accP W).arr ⟨false, c, s⟩ m p a ↔ s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + s + 1 ∧
    (W.pc t i ∈ backL ∧ ld t.1 = c ∧ p = seatE t) ∧ Hit W t i c (205760 + 8 * s) (.mb 1 0) a i0 := by
  simp only [accP, SW.offA, Bool.false_eq_true, ite_false]
theorem acc_wfull {c s m : Nat} {q : W.E} : (accP W).wait ⟨true, c, s⟩ m q ↔ s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ n % 2 = s ∧
    (W.pc t i = 2940 ∧ rnd W t i = n + 1 ∧ m = n / 2 + 1) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205744 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [accP, SW.offA, ite_true]
theorem acc_wempty {c s m : Nat} {q : W.E} : (accP W).wait ⟨false, c, s⟩ m q ↔ s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ n % 2 = s ∧
    ((W.pc t i = 2096 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2343 ∧ rnd W t i = n) ∧ m = n / 2) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205760 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [accP, SW.offA, Bool.false_eq_true, ite_false]

/-! ## Who writes -/

theorem acc_is {f : Bool} {s o : Nat} {w : SW} (hs : s < 2) (hw : w.s < 2) (h : (if f then 205744 else 205760) + 8 * s ≤ o ∧ o < (if f then 205744 else 205760) + 8 * s + 8) (ho : w.offA ≤ o ∧ o < w.offA + 8) : w = ⟨f, w.c, s⟩ := by
  obtain ⟨f', c, s'⟩ := w
  unfold SW.offA at ho
  simp only at hw ho
  cases f <;> cases f' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ho <;> first | (exfalso; omega) | (congr; omega)

/-- **An event that writes an accumulator's word** sets it up, or keeps to the plan. -/
theorem acc_hit {a : W.E} {w : SW} {o : Nat} (hs : w.s < 2) (hl : W.H.In a (sm w.c o)) (ho : w.offA ≤ o ∧ o < w.offA + 8) (hi : ¬W.H.IsInit a) (hw : W.H.Writes a) : Sets W w.c w.offA a ∨ ∃ m p, (accP W).arr w m p a := by
  have hoff : 205744 ≤ w.offA ∧ w.offA + 8 ≤ 205776 ∧ w.offA % 8 = 0 := by unfold SW.offA; split <;> omega
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, hld, hpc, h24, hil⟩ := zone_write (L2 := siL) (by decide) (by decide) acW_ok ac_far (fun {_ _} h1 h2 h3 {_ _} h4 h5 => acc_away h1 h2 h3 h4 h5) hl hi hw (by omega) (by omega)
  have own : ∀ {c0 f n : Nat} {x : Access Loc Empty .thread}, rc = ⟨[[.acc x]], []⟩ → x.fp = mb c0 f → e0 = a ∧ W.H.ev a = .own t (t, i) 0 (.acc x) ∧ sm w.c o ∈ mb c0 f := fun {c0 f n x} hrc hx => by
    obtain ⟨h1, h2⟩ := own_lone hr he0 hroot hrc
    exact ⟨h1, h2, by have h := hl; unfold Exec.In Exec.fp at h; rw [h2] at h; rw [← hx]; exact h⟩
  rcases List.mem_append.1 hpc with hpc | hpc
  · by_cases h47 : W.pc t i = 1547
    · obtain ⟨-, n, u, h1, h2⟩ := done_rec h47 hil hp hr hv
      obtain ⟨rfl, h3, h4⟩ := own (n := n) h2 rfl
      obtain ⟨h5, h6, h7⟩ := mem_mb.1 h4
      right
      rw [acc_is (f := true) (s := n % 2) (w := w) (by omega) hs (by simp only [ite_true]; omega) ho, h5]
      exact ⟨n / 2, 1, acc_full.2 ⟨by omega, t, i, _, hp, hil, by omega, .inr ⟨h47, rfl, rfl⟩, ⟨0, _, h3⟩, .inl ⟨rfl, _, _, _, h3, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩
    by_cases h18 : W.pc t i = 2318
    · obtain ⟨-, n, u0, u1, h1, -, h2⟩ := last_rec h18 hil hp hr hv
      obtain ⟨b, b0, u', j', x, hev, h3, h4, h5, h6, h7, h8⟩ := unit_lone hr he0 hroot hw (by rw [h2]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩)
      have h9 : ∃ r < 2, ∃ v, b0 = .signal (mb (ld t.1 + r) (205744 + 8 * (n % 2))) (.mb 1 0) v := by
        rw [h2] at h3
        obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h3
        have g1 := List.mem_of_getElem? g1
        have g2 := List.mem_of_getElem? g2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at g1
        rcases g1 with rfl | rfl
        · exact ⟨0, by decide, _, List.mem_singleton.1 g2⟩
        · exact ⟨1, by decide, _, List.mem_singleton.1 g2⟩
      obtain ⟨r, hr2, v, h9⟩ := h9
      have h10 : sm w.c o ∈ b0.fp := by have h := hl; unfold Exec.In Exec.fp at h; rw [hev] at h; rw [← h6]; exact h
      have h11 := signal_eq h6 h7 h9
      rw [h9] at h10
      obtain ⟨g5, g6, g7⟩ := mem_mb.1 h10
      right
      rw [acc_is (f := true) (s := n % 2) (w := w) (by omega) hs (by simp only [ite_true]; omega) ho, g5]
      exact ⟨n / 2, 0, acc_full.2 ⟨by omega, t, i, _, hp, hil, by omega, .inl ⟨h18, by unfold ld; omega, rfl⟩, ⟨0, _, h4⟩, .inr ⟨v, by rw [hev, h11]⟩⟩⟩
    left
    obtain ⟨⟨p, o', n0, n1⟩, h1, h2⟩ := (by decide : ∀ p ∈ [189, 192, 194, 196], ∃ y ∈ inits, y.1 = p) (W.pc t i) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc ⊢; omega)
    simp only at h2
    obtain ⟨-, n, -, h3⟩ := init_at h1 hil hp h2.symm
    have hr' := hr
    rw [List.getElem?_eq_getElem hil] at hr'
    rw [Option.some.inj hr'] at h3
    obtain ⟨-, h4, h5⟩ := own (n := 0) h3 rfl
    obtain ⟨h6, h7⟩ := word_eq h5 ho hoff.2.2 (init_facts h1).2.2.2.2.1
    subst h7
    exact ⟨p, n0, n1, t, i, n, h1, h6, h2.symm, hil, hp, by rw [h4, h6]⟩
  · obtain ⟨-, n, u, h1, h2⟩ := back_rec hpc hil hp hr hv
    obtain ⟨rfl, h3, h4⟩ := own (n := n) h2 rfl
    obtain ⟨h5, h6, h7⟩ := mem_mb.1 h4
    right
    rw [acc_is (f := false) (s := n % 2) (w := w) (by omega) hs (by simp only [Bool.false_eq_true, ite_false]; omega) ho, h5]
    exact ⟨n / 2, _, acc_empty.2 ⟨by omega, t, i, _, hp, hil, by omega, ⟨hpc, rfl, rfl⟩, ⟨0, _, h3⟩, .inl ⟨rfl, _, _, _, h3, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩

theorem acc_hits {w : SW} {m p : Nat} {a : W.E} (h : (accP W).arr w m p a) : w.s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + w.s + 1 ∧ (W.pc t i = 2318 ∨ W.pc t i = 1547 ∨ W.pc t i ∈ backL) ∧ ld t.1 = ld w.c ∧ Hit W t i w.c w.offA (.mb 1 0) a i0 := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, h1, h2, h3, h4, h5⟩ := acc_full.1 h
    exact ⟨hs, t, i, i0, h1, h2, h3, by omega, by rcases h4 with h4 | h4 <;> [exact h4.2.1; rw [h4.2.1]], h5⟩
  | false =>
    obtain ⟨hs, t, i, i0, h1, h2, h3, h4, h5⟩ := acc_empty.1 h
    exact ⟨hs, t, i, i0, h1, h2, h3, .inr (.inr h4.1), by change ld t.1 = ld c; rw [← h4.2.1]; unfold ld; omega, h5⟩

/-- **Whoever reads an accumulator's word as a barrier's comes after the opening.** -/
theorem acc_reader {b : W.E} {w : SW} {o : Nat} (hs : w.s < 2) (hl : W.H.In b (sm w.c o)) (ho : w.offA ≤ o ∧ o < w.offA + 8) (hi : ¬W.H.IsInit b) (hr : W.H.Reads b) (hob : W.H.obj b ∨ W.H.blocks b) : ∃ t i, ReadBy W b w.c t i := by
  have hoff : 205744 ≤ w.offA ∧ w.offA + 8 ≤ 205776 := by unfold SW.offA; split <;> omega
  by_cases hw : W.H.Writes b
  swap
  · exact read_only hl (by omega) hi hr hob hw
  rcases acc_hit hs hl ho hi hw with ⟨p, n0, n1, u, iz, n, -, -, -, -, -, h⟩ | ⟨m, p, h⟩
  · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
  obtain ⟨-, t, i, i0, hp, hil, -, hpc, hld, hh⟩ := acc_hits h
  have hr' := List.getElem?_eq_getElem hil
  have hv := hit_valid hh hr'
  have h242 : 242 ≤ W.pc t i := by
    rcases hpc with h | h | h
    · omega
    · omega
    · exact (by decide : ∀ p ∈ backL, 242 ≤ p) _ h
  have own : ∀ {x : Access Loc Empty .thread}, (W.runs t)[i] = ⟨[[.acc x]], []⟩ → ∃ t i, ReadBy W b w.c t i := fun {x} hrc => ⟨t, i, hit_read hh h242 hld fun e0 he => by
    obtain ⟨rfl, h1, -⟩ := hit_issue hh he hr'
    rw [hrc] at h1; exact absurd rfl h1⟩
  rcases hpc with h | h | h
  · obtain ⟨hw6, n, u0, u1, -, hg, hrc⟩ := last_rec h hil hp hr' hv
    rcases hh.upd with ⟨rfl, sm, w', v, h6, -⟩ | ⟨v, h6⟩
    · exfalso
      obtain ⟨i', n, rc, k1, k2, k3⟩ := own_pos h6
      cases k1
      obtain rfl := Option.some.inj (hr'.symm.trans k2)
      rw [hrc] at k3
      match n, k3 with
      | 0, k3 => cases k3
      | 1, k3 => cases k3
      | n + 2, k3 => simp at k3
    · obtain ⟨-, -, -, n', y, h7, h8⟩ := hit_issue hh (e0 := i0) (by simp [Exec.issueOf, h6]) hr'
      rw [hrc] at h8
      have hy : y = .issue .commit := by
        match n', h8 with
        | 0, h8 => cases h8; rfl
        | 1, h8 => cases h8; rfl
        | n' + 2, h8 => simp at h8
      subst hy
      obtain ⟨i1, h9⟩ := commit_read hw6 (g := 16 * n + 15) (by omega) hh ⟨v, h6⟩ ⟨0, h7⟩ hld
      exact ⟨t, i1, h9⟩
  · obtain ⟨-, n, u, -, hrc⟩ := done_rec h hil hp hr' hv; exact own hrc
  · obtain ⟨-, n, u, -, hrc⟩ := back_rec h hil hp hr' hv; exact own hrc

/-! ## One lane -/

theorem _root_.Lachesis.MegaMoe.cntL_one (K : Nat) (st : Nat → State) : ∀ i, cntL [K] st i = cnt st K i
  | 0 => rfl
  | i + 1 => by simp only [cntL, cnt, cntL_one K st i, List.mem_singleton]
theorem still_meets {t : Thread k} {a b : Nat} (hab : a ≤ b) (hb : b ≤ (W.runs t).length) (h : ∀ m, a ≤ m → m < b → (line (W.pc t m)).2.mask = none) : (W.st t b).meets = (W.st t a).meets := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ b ih =>
    by_cases h1 : a = b + 1
    · rw [h1]
    · rw [((W.way t).nx (i := b) (by omega)).meets0 (h b (by omega) (by omega)), ih (by omega) (by omega) fun m h2 h3 => h m h2 (by omega)]

theorem _root_.Lachesis.MegaMoe.last_lines : headOf 2318 = 2307 ∧ predT 2307 = [2303, 2306] ∧ headOf 2303 ≤ 2299 ∧ headOf 2306 ≤ 2299 ∧ (cutOf 2307).isSome ∧ (∀ p, 2300 ≤ p → p < 2312 → (line p).2.mask = none) ∧ soleOk 2312 2318 = true ∧ sharedVar (ans 2312 0) = true ∧ soleOk 1537 1547 = true ∧ sharedVar (ans 1537 0) = true ∧ (line 2312).2.mask.isSome ∧ (line 1537).2.mask.isSome := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, fun p h1 h2 => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  interval_cases p <;> rfl

/-- Before its signal for a round the matrix unit's lane was elected for the round's last step, and next for the signal. -/
theorem last_back {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 2318) (hw : wp t = 6 ∧ rk t = 0) :
    ∃ i0 < i, W.pc t i0 = 2299 ∧ (W.st t (i - 6)).meets = (W.st t i0).meets + 1 ∧ stp W t i = stp W t i0 ∧ (i = i0 + 16 ∧ W.pc t (i0 + 5) = 2307 ∨ i = i0 + 19 ∧ W.pc t (i0 + 5) = 2304) := by
  have T := W.way t
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := last_lines
  obtain ⟨b1, b2⟩ := T.stretch hi.le hpc (by decide)
  rw [a1] at b1 b2
  have b0 := b2 11 (by decide)
  obtain ⟨m, hm⟩ : ∃ m, i - 11 = m + 1 := by
    cases h : i - 11 with
    | zero => rw [h] at b0; exact absurd (T.pc0.symm.trans b0) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at b0
  have b0 : W.pc t (m + 1) = 2307 := b0
  have hml : m < (W.runs t).length := by omega
  have b3 := came_from W hml b0 (by decide) a5
  rw [a2] at b3
  have key : ∀ p0, W.pc t m = p0 → headOf p0 ≤ 2299 → 2299 < p0 → p0 < 2307 → (∀ z, 2299 ≤ z → z ≤ p0 → W.pc t (m - (p0 - z)) = z ∧ p0 - z ≤ m) := fun p0 h1 h2 h3 h4 z h5 h6 => by
    obtain ⟨c1, c2⟩ := T.stretch hml.le h1 (by unfold len; omega)
    have := c2 (p0 - z) (by omega)
    exact ⟨by change (W.st t _).pc = z; rw [this]; omega, by omega⟩
  have fin : ∀ p0, W.pc t m = p0 → headOf p0 ≤ 2299 → 2299 < p0 → p0 < 2307 → (m - (p0 - 2299) < i ∧ W.pc t (m - (p0 - 2299)) = 2299 ∧ (W.st t (i - 6)).meets = (W.st t (m - (p0 - 2299))).meets + 1 ∧ stp W t i = stp W t (m - (p0 - 2299))) := fun p0 h1 h2 h3 h4 => by
    have k := key p0 h1 h2 h3 h4
    obtain ⟨k1, k2⟩ := k 2299 le_rfl h3.le
    have at_ : ∀ z, m - (p0 - 2299) ≤ z → z < i → 2299 ≤ W.pc t z ∧ W.pc t z < 2318 ∧ (m - (p0 - 2299) < z → 2300 ≤ W.pc t z) ∧ (z < i - 6 → W.pc t z < 2312) := fun z h5 h6 => by
      by_cases h7 : z ≤ m
      · have := (k (p0 - (m - z)) (by omega) (by omega)).1
        rw [show m - (p0 - (p0 - (m - z))) = z by omega] at this
        rw [this]; omega
      · have := b2 (i - z) (by omega)
        rw [show i - (i - z) = z by omega] at this
        have : W.pc t z = 2318 - (i - z) := this
        rw [this]; omega
    refine ⟨by omega, k1, ?_, ?_⟩
    · have e1 := meets_next (u := t) (j := m - (p0 - 2299)) (by omega) (hp.mono (by omega)) (by rw [k1]; rfl)
      rw [← e1]
      exact still_meets (by omega) (by omega) fun z h5 h6 => by
        obtain ⟨c1, c2, c3, c4⟩ := at_ z (by omega) (by omega)
        exact a6 _ (c3 (by omega)) (c4 h6)
    · have : ∀ n, m - (p0 - 2299) + n ≤ i → stp W t (m - (p0 - 2299) + n) = stp W t (m - (p0 - 2299)) := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro h5
          rw [← ih (by omega)]
          obtain ⟨c1, c2, -⟩ := at_ (m - (p0 - 2299) + n) (by omega) (by omega)
          change cntL _ _ (m - (p0 - 2299) + n + 1) = _
          have : (W.st t (m - (p0 - 2299) + n)).pc ∉ stLs (wp t) (rk t) := by
            rw [hw.1, hw.2]
            change W.pc t (m - (p0 - 2299) + n) ∉ [2135, 2234]
            simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
          simp only [cntL, this, ite_false]; rfl
      have h9 := this (i - (m - (p0 - 2299))) (by omega)
      rwa [show m - (p0 - 2299) + (i - (m - (p0 - 2299))) = i by omega] at h9
  simp only [List.mem_cons, List.not_mem_nil, or_false] at b3
  rcases b3 with h | h
  · obtain ⟨g1, g2, g3, g4⟩ := fin _ h a3 (by decide) (by decide)
    have := (key _ h a3 (by decide) (by decide) 2299 le_rfl (by decide)).2
    exact ⟨_, g1, g2, g3, g4, .inl ⟨by omega, by rw [show m - (2303 - 2299) + 5 = m + 1 by omega]; exact b0⟩⟩
  · obtain ⟨g1, g2, g3, g4⟩ := fin _ h a4 (by decide) (by decide)
    have h8 := key _ h a4 (by decide) (by decide)
    have := (h8 2299 le_rfl (by decide)).2
    exact ⟨_, g1, g2, g3, g4, .inr ⟨by omega, by rw [show m - (2306 - 2299) + 5 = m - (2306 - 2304) by omega]; exact (h8 2304 (by decide) (by decide)).1⟩⟩

/-- **The signal for a round is one record's.** -/
theorem last_one {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = 2318) (hpc' : W.pc u i' = 2318) (hw : wp t = 6 ∧ rk t = 0) (h : stp W t i = stp W u i') : t = u ∧ i = i' := by
  have hw' : wp u = 6 ∧ rk u = 0 := ⟨hm.2.symm.trans hw.1, by rw [← hw.2]; unfold rk; rw [hm.1]⟩
  obtain ⟨i0, a1, a2, a3, a4, a5⟩ := last_back hi hp hpc hw
  obtain ⟨j0, b1, b2, b3, b4, b5⟩ := last_back hi' hp' hpc' hw'
  obtain ⟨-, -, -, -, -, -, c1, c2, -⟩ := last_lines
  obtain ⟨-, d2⟩ := elect_step (p := 2306) (K := 2299) (by decide) (i := i0) (by omega) (hp.mono (by omega)) a2
  obtain ⟨-, e2⟩ := elect_step (p := 2306) (K := 2299) (by decide) (i := j0) (by omega) (hp'.mono (by omega)) b2
  rw [hw.1, hw.2] at d2; rw [hw'.1, hw'.2] at e2
  have hel : elLs 6 0 = [2202, 2299] := rfl
  rw [hel] at d2 e2
  have hc : cntL [2202, 2299] (W.st t) i0 = cntL [2202, 2299] (W.st u) j0 := by omega
  have f1 := nth_meeting (L := [2202, 2299]) (by decide) (by decide +kernel) hm (i := i0) (i' := j0) (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) (by rw [a2]; decide) (by rw [b2]; decide) hc
  obtain rfl := same_lane W hm (sole_led hi hpc (W.clean hp) c1) (sole_led hi' hpc' (W.clean hp') c1)
  have f2 : i0 = j0 := cntL_inj (L := [2202, 2299]) (by rw [show (W.st t i0).pc = 2299 from a2]; decide) (by rw [show (W.st t j0).pc = 2299 from b2]; decide) hc
  subst f2
  refine ⟨rfl, ?_⟩
  rcases a5 with ⟨a5, a6⟩ | ⟨a5, a6⟩ <;> rcases b5 with ⟨b5, b6⟩ | ⟨b5, b6⟩
  · omega
  · rw [a6] at b6; cases b6
  · rw [a6] at b6; cases b6
  · omega

/-- **So is the loader's arrival.** -/
theorem done_one {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = 1547) (hpc' : W.pc u i' = 1547) (h : rnd W t i = rnd W u i') : t = u ∧ i = i' := by
  obtain ⟨-, -, -, -, -, -, -, -, c1, c2, -, c3⟩ := last_lines
  have hL : (1547, 121249, laL) ∈ accLp := by simp [accLp]
  have key : ∀ {t : Thread k} {i : Nat}, i < (W.runs t).length → W.Past t i → W.pc t i = 1547 → 10 ≤ i ∧ W.pc t (i - 10) = 1537 ∧ cntL [1537] (W.st t) (i - 10) + 1 = rnd W t i := fun {t i} hi hp hpc => by
    obtain ⟨-, a1, a2, -⟩ := sole hi hpc (W.clean hp) c1
    obtain ⟨-, -, hK, -⟩ := acc_role hL hi hp hpc
    have e1 := (W.way t).pot laB hi.le ((W.way t).pc_lt hi) (a := 0) (by rw [show (W.st t i).pc = 1547 from hpc]; decide)
    have e2 := (W.way t).pot laB (i := i - 10) (by omega) ((W.way t).pc_lt (by omega)) (a := 1) (by rw [show (W.st t (i - 10)).pc = 1537 from a2]; decide)
    have e3 : cnt (W.st t) 1377 i = cnt (W.st t) 1377 (i - 10) := cnt_same (by omega) fun m h1 h2 => by
      obtain ⟨-, k2⟩ := (W.way t).stretch hi.le hpc (by decide)
      have k3 := k2 (i - m) (by have : headOf 1547 = 1534 := by decide +kernel
                                omega)
      rw [show i - (i - m) = m by omega] at k3; rw [k3]; omega
    have e4 : cntL [1537] (W.st t) (i - 10) = cnt (W.st t) 1537 (i - 10) := cntL_one _ _ _
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at e1 e2
    refine ⟨a1, a2, ?_⟩
    unfold rnd; rw [hK, e4]; change _ = cnt _ 1377 i; omega
  obtain ⟨a1, a2, a3⟩ := key hi hp hpc
  obtain ⟨b1, b2, b3⟩ := key hi' hp' hpc'
  have hc : cntL [1537] (W.st t) (i - 10) = cntL [1537] (W.st u) (i' - 10) := by omega
  have f1 := nth_meeting (L := [1537]) (by decide) (by decide +kernel) hm (i := i - 10) (i' := i' - 10) (by omega) (by omega) (hp.mono (by omega)) (hp'.mono (by omega)) (by rw [a2]; decide) (by rw [b2]; decide) hc
  obtain rfl := same_lane W hm (sole_led hi hpc (W.clean hp) c1) (sole_led hi' hpc' (W.clean hp') c1)
  have := cntL_inj (L := [1537]) (by rw [show (W.st t (i - 10)).pc = 1537 from a2]; decide) (by rw [show (W.st t (i' - 10)).pc = 1537 from b2]; decide) hc
  exact ⟨rfl, by omega⟩
end World
end Lachesis.MegaMoe
