import Kernels.MegaMoeEightGpus.StageL

/-! # The rules of the accumulators' ring -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem acc_full {c s m p : Nat} {a : W.E} : (accP W).arr ⟨true, c, s⟩ m p a ↔ s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + s + 1 ∧
    (W.pc t i = 2364 ∧ ld t.1 = ld c ∧ p = 0 ∨ W.pc t i = 1442 ∧ t.1.val = c ∧ p = 1) ∧ Hit W t i c (229568 + 8 * s) (.mb 1 0) a i0 := by
  simp only [accP, SW.offA, ite_true]
theorem acc_empty {c s m p : Nat} {a : W.E} : (accP W).arr ⟨false, c, s⟩ m p a ↔ s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + s + 1 ∧
    (W.pc t i ∈ backL ∧ ld t.1 = c ∧ p = seatE t) ∧ Hit W t i c (229584 + 8 * s) (.mb 1 0) a i0 := by
  simp only [accP, SW.offA, Bool.false_eq_true, ite_false]
theorem acc_wfull {c s m : Nat} {q : W.E} : (accP W).wait ⟨true, c, s⟩ m q ↔ s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ n % 2 = s ∧
    (W.pc t i = 3458 ∧ rnd W t i = n + 1 ∧ m = n / 2 + 1) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c (229568 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [accP, SW.offA, ite_true]
theorem acc_wempty {c s m : Nat} {q : W.E} : (accP W).wait ⟨false, c, s⟩ m q ↔ s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (o : Rd) (sc : Scope) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ n % 2 = s ∧
    ((W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n) ∧ m = n / 2) ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb k c (229584 + 8 * s), .read (.strong o sc) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [accP, SW.offA, Bool.false_eq_true, ite_false]

/-! ## Who writes -/

theorem acc_is {f : Bool} {s o : Nat} {w : SW} (hs : s < 2) (hw : w.s < 2) (h : (if f then 229568 else 229584) + 8 * s ≤ o ∧ o < (if f then 229568 else 229584) + 8 * s + 8) (ho : w.offA ≤ o ∧ o < w.offA + 8) : w = ⟨f, w.c, s⟩ := by
  obtain ⟨f', c, s'⟩ := w
  unfold SW.offA at ho
  simp only at hw ho
  cases f <;> cases f' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ho <;> first | (exfalso; omega) | (congr; omega)

/-- **An event that writes an accumulator's word** sets it up, or keeps to the plan. -/
theorem acc_hit {a : W.E} {w : SW} {o : Nat} (hs : w.s < 2) (hl : W.H.In a (sm k w.c o)) (ho : w.offA ≤ o ∧ o < w.offA + 8) (hi : ¬W.H.IsInit a) (hw : W.H.Writes a) : Sets W w.c w.offA a ∨ ∃ m p, (accP W).arr w m p a := by
  have hoff : 229568 ≤ w.offA ∧ w.offA + 8 ≤ 229600 ∧ w.offA % 8 = 0 := by unfold SW.offA; split <;> omega
  obtain ⟨t, i, rc, hr, hv, hp, ⟨e0, j, y, he0, hroot⟩, hld, hpc, h24, hil⟩ := acc_write hl hi hw (by omega) (by omega)
  have own : ∀ {c0 f n : Nat} {x : Access Loc Empty .thread}, rc = ⟨[[.acc x]], []⟩ → x.fp = mb k c0 f → e0 = a ∧ W.H.ev a = .own t (t, i) 0 (.acc x) ∧ sm k w.c o ∈ mb k c0 f := fun {c0 f n x} hrc hx => by
    obtain ⟨h1, h2⟩ := own_lone hr he0 hroot hrc
    exact ⟨h1, h2, by rw [← hx]; exact (in_own h2).1 hl⟩
  rcases List.mem_append.1 hpc with hpc | hpc
  · by_cases h47 : W.pc t i = 1442
    · obtain ⟨-, n, u, h1, h2⟩ := done_rec h47 hil hp hr hv
      obtain ⟨rfl, h3, h4⟩ := own (n := n) h2 rfl
      obtain ⟨h5, h6, h7⟩ := mem_mb.1 h4
      right
      rw [acc_is (f := true) (s := n % 2) (w := w) (by omega) hs (by simp only [ite_true]; omega) ho, h5]
      exact ⟨n / 2, 1, acc_full.2 ⟨by omega, t, i, _, hp, hil, by omega, .inr ⟨h47, rfl, rfl⟩, ⟨0, _, h3⟩, .inl ⟨rfl, _, _, _, h3, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩
    by_cases h18 : W.pc t i = 2364
    · obtain ⟨-, n, u0, u1, h1, -, h2⟩ := last_rec h18 hil hp hr hv
      obtain ⟨b, b0, u', j', x, hev, h3, h4, h5, h6, h7, h8⟩ := unit_lone hr he0 hroot hw (by rw [h2]; intro st hst e he; rw [List.mem_singleton.1 hst] at he; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at he; exact ⟨_, he⟩)
      have h9 : ∃ r < 2, ∃ v, b0 = .signal (mb k (ld t.1 + r) (229568 + 8 * (n % 2))) (.mb 1 0) v := by
        rw [h2] at h3
        obtain ⟨un, g1, g2⟩ := Option.bind_eq_some_iff.1 h3
        have g1 := List.mem_of_getElem? g1
        have g2 := List.mem_of_getElem? g2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at g1
        rcases g1 with rfl | rfl
        · exact ⟨0, by decide, _, List.mem_singleton.1 g2⟩
        · exact ⟨1, by decide, _, List.mem_singleton.1 g2⟩
      obtain ⟨r, hr2, v, h9⟩ := h9
      have h10 : sm k w.c o ∈ b0.fp := by rw [← h6]; exact (in_unit hev).1 hl
      have h11 := signal_eq h6 h7 h9
      rw [h9] at h10
      obtain ⟨g5, g6, g7⟩ := mem_mb.1 h10
      right
      rw [acc_is (f := true) (s := n % 2) (w := w) (by omega) hs (by simp only [ite_true]; omega) ho, g5]
      exact ⟨n / 2, 0, acc_full.2 ⟨by omega, t, i, _, hp, hil, by omega, .inl ⟨h18, by unfold ld; omega, rfl⟩, ⟨0, _, h4⟩, .inr ⟨v, by rw [hev, h11]⟩⟩⟩
    left
    obtain ⟨⟨p, o', n0, n1⟩, h1, h2⟩ := (by decide : ∀ p ∈ [226, 229, 231, 233], ∃ y ∈ inits, y.1 = p) (W.pc t i) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc ⊢; omega)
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

theorem acc_hits {w : SW} {m p : Nat} {a : W.E} (h : (accP W).arr w m p a) : w.s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ rnd W t i = 2 * m + w.s + 1 ∧ (W.pc t i = 2364 ∨ W.pc t i = 1442 ∨ W.pc t i ∈ backL) ∧ ld t.1 = ld w.c ∧ Hit W t i w.c w.offA (.mb 1 0) a i0 := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, h1, h2, h3, h4, h5⟩ := acc_full.1 h
    exact ⟨hs, t, i, i0, h1, h2, h3, by omega, by rcases h4 with h4 | h4 <;> [exact h4.2.1; rw [h4.2.1]], h5⟩
  | false =>
    obtain ⟨hs, t, i, i0, h1, h2, h3, h4, h5⟩ := acc_empty.1 h
    exact ⟨hs, t, i, i0, h1, h2, h3, .inr (.inr h4.1), by change ld t.1 = ld c; rw [← h4.2.1]; unfold ld; omega, h5⟩

/-- **Whoever reads an accumulator's word as a barrier's comes after the opening.** -/
theorem acc_reader {b : W.E} {w : SW} {o : Nat} (hs : w.s < 2) (hl : W.H.In b (sm k w.c o)) (ho : w.offA ≤ o ∧ o < w.offA + 8) (hi : ¬W.H.IsInit b) (hr : W.H.Reads b) (hob : W.H.obj b ∨ W.H.blocks b) : ∃ t i, ReadBy W b w.c t i := by
  have hoff : 229568 ≤ w.offA ∧ w.offA + 8 ≤ 229600 := by unfold SW.offA; split <;> omega
  by_cases hw : W.H.Writes b
  swap
  · exact read_only hl (by omega) hi hr hob hw
  rcases acc_hit hs hl ho hi hw with ⟨p, n0, n1, u, iz, n, -, -, -, -, -, h⟩ | ⟨m, p, h⟩
  · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
  obtain ⟨-, t, i, i0, hp, hil, -, hpc, hld, hh⟩ := acc_hits h
  have hr' := List.getElem?_eq_getElem hil
  have hv := hit_valid hh hr'
  have h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503 := by
    rcases hpc with h | h | h
    · omega
    · omega
    · exact (by decide : ∀ p ∈ backL, 279 ≤ p ∧ p < 6503) _ h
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
      obtain ⟨i1, h9⟩ := commit_read hw6 (g := stp W t i - 1) (by have := le_steps (len_pos W t.1) (n + 1); change n + 1 ≤ begins W t.1 (n + 1) at this; omega) hh ⟨v, h6⟩ ⟨0, h7⟩ hld
      exact ⟨t, i1, h9⟩
  · obtain ⟨-, n, u, -, hrc⟩ := done_rec h hil hp hr' hv; exact own hrc
  · obtain ⟨-, n, u, -, hrc⟩ := back_rec h hil hp hr' hv; exact own hrc

/-! ## One lane -/

theorem _root_.Lachesis.MegaMoeEightGpus.last_ways : onceIn (stLs 6 0) [2364] [(1974, 2182), (2365, 2394), (6486, 6487)] = true ∧ onceOk 1221 [1442] [(1216, 1222), (1443, 1450)] = true := by decide +kernel
/-- **The signal for a round is one record's.** -/
theorem last_one {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = 2364) (hpc' : W.pc u i' = 2364) (hw : wp t = 6 ∧ rk t = 0) (h : stp W t i = stp W u i') : t = u ∧ i = i' := by
  obtain rfl := one_lane hm (by decide) (by decide) hi hi' hp hp' hpc hpc'
  unfold stp at h
  rw [hw.1, hw.2] at h
  exact ⟨rfl, (W.way t).once_turn_eq last_ways.1 hi hi' (List.mem_singleton.2 hpc) (List.mem_singleton.2 hpc') (by rw [turns_cntL, turns_cntL]; exact h)⟩

/-- **So is the loader's arrival.** -/
theorem done_one {t u : Thread k} (hm : Mate t u) {i i' : Nat} (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc t i = 1442) (hpc' : W.pc u i' = 1442) (h : rnd W t i = rnd W u i') : t = u ∧ i = i' := by
  obtain rfl := one_lane hm (by decide) (by decide) hi hi' hp hp' hpc hpc'
  obtain ⟨-, -, hK, -⟩ := acc_role (p := 1442) (v := 117153) (L := laL) (by simp [accLp]) hi hp hpc
  unfold rnd at h
  rw [hK] at h
  exact ⟨rfl, (W.way t).once_eq last_ways.2 hi hi' (List.mem_singleton.2 hpc) (List.mem_singleton.2 hpc') h⟩
end World
end Lachesis.MegaMoeEightGpus
