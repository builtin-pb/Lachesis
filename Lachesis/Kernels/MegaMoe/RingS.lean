import Proofs.Kit.Cut
import Kernels.MegaMoe.RingR

/-! # The ring of tasks keeps the ring's rules -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

theorem arr_fill {c s m p : Nat} {a : W.E} : (taskP W).arr ⟨true, c, s⟩ m p a ↔ s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ ld t.1 + ln t = c ∧ ln t < 2 ∧ cnt (W.st t) 1270 i = 2 * m + s + 1 ∧
    (p = 0 ∧ fillA (W.pc t i) = true ∧ a = i0 ∨ p = 1 + half (W.pc t i) ∧ fillS (W.pc t i) = true ∧ W.H.ev i0 = .own t (t, i) 0 (.issue .elem)) ∧ Hit W t i c (205904 + 8 * s) (if p = 0 then .mb 1 32 else .mb 0 (-16)) a i0 := by
  simp only [taskP, TW.off, ite_true]
theorem arr_free {c s m p : Nat} {a : W.E} : (taskP W).arr ⟨false, c, s⟩ m p a ↔ s < 2 ∧ ∃ (t : Thread k) (i : Nat) (i0 : W.E), W.Past t i ∧ i < (W.runs t).length ∧ Con t ∧ ld t.1 = c ∧ W.pc t i = (lp t).A ∧ cnt (W.st t) (lp t).A i = 2 * m + s ∧ p = seat t ∧ a = i0 ∧ Hit W t i c (205920 + 8 * s) (.mb 1 0) a i0 := by
  simp only [taskP, TW.off, Bool.false_eq_true, ite_false]
theorem wait_fill {c s m : Nat} {q : W.E} : (taskP W).wait ⟨true, c, s⟩ m q ↔ s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ n % 2 = s ∧ Con t ∧ W.pc t i = (lp t).K ∧ rnd W t i = n ∧ m = n / 2 + 1 ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205904 + 8 * s), .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [taskP, TW.off, ite_true]
theorem wait_free {c s m : Nat} {q : W.E} : (taskP W).wait ⟨false, c, s⟩ m q ↔ s < 2 ∧ ∃ (t : Thread k) (i n : Nat) (v : Val), i < (W.runs t).length ∧ t.1.val = c ∧ n % 2 = s ∧ (W.pc t i = 1270 ∨ W.pc t i = 2725) ∧ cnt (W.st t) 1270 i = n ∧ m = n / 2 ∧ W.H.ev q = .own t (t, i) 1 (.acc ⟨mb c (205920 + 8 * s), .read (.strong .relaxed .cluster) (.wait (.parity (m % 2 == 0))) v⟩) := by
  simp only [taskP, TW.off, Bool.false_eq_true, ite_false]

theorem seat_lt (W : World k d C) {t : Thread k} (h : Con t) : seat t < 704 := by
  obtain ⟨h1, h2⟩ := h
  have := rk_lt t; have := W.wp_lt t; have := ln_lt t
  unfold seat; split <;> omega
theorem thr_ext {t u : Thread k} (h1 : t.1.val = u.1.val) (h2 : wp t = wp u) (h3 : ln t = ln u) : t = u := by
  have a : t.2.val / 32 = u.2.val / 32 := h2
  have b : t.2.val % 32 = u.2.val % 32 := h3
  exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
theorem seat_inj (W : World k d C) {t u : Thread k} (h : Con t) (h' : Con u) (hc : ld t.1 = ld u.1) (hs : seat t = seat u) : t = u := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  have a1 := rk_lt t; have a2 := W.wp_lt t; have b2 := W.wp_lt u; have a3 := ln_lt t
  have b1 := rk_lt u; have b3 := ln_lt u
  have key : rk t = rk u ∧ wp t = wp u ∧ ln t = ln u := by
    unfold seat at hs
    split at hs <;> split at hs <;> omega
  refine thr_ext ?_ key.2.1 key.2.2
  have := key.1; unfold rk ld at *; omega

/-- A record of one stage of one event. -/
theorem lone {t : Thread k} {i j : Nat} {a : W.E} {x : Access Loc Empty .thread} (h : W.H.ev a = .own t (t, i) j (.acc x)) (hrc : ∀ {rc : Rec}, (W.runs t)[i]? = some rc → Valid (env k d t) (W.st t i) rc (W.st t (i + 1)) → ∃ x, rc = ⟨[[.acc x]], []⟩) {b : W.E} {j' : Nat} {y : Ev Loc} (h' : W.H.ev b = .own t (t, i) j' y) : a = b := by
  obtain ⟨i1, n, rc, h1, h2, h3⟩ := own_pos h
  cases h1
  obtain ⟨x', rfl⟩ := hrc h2 (valid_of_ev h (by simp) h2)
  obtain ⟨i2, n', rc', g1, g2, g3⟩ := own_pos h'
  cases g1
  obtain rfl := Option.some.inj (h2.symm.trans g2)
  have hj : j = 0 := by cases j with | zero => rfl | succ j => simp at h3
  have hj' : j' = 0 := by cases j' with | zero => rfl | succ j => simp at g3
  subst hj hj'
  exact own_one h2 rfl h h'


/-- The mode's fresh word. -/
theorem fresh_state (w : TW) (n : MbCount) (hn : n.1 = if w.fill then 1 else 704) : Val.mbar (MbState.fresh n.1) = ((taskP W).mode w).state 0 ∅ := by
  change _ = (if w.fill then Mode.ring 1 [16, 16] else .ring 704 []).state 0 ∅
  rw [hn]
  cases w.fill <;> simp [Mode.state, Mode.came, Mode.debt, Mode.brought, MbState.fresh]

theorem ring_arr {w : TW} {m p : Nat} {a : W.E} (h : (taskP W).arr w m p a) : p < ((taskP W).mode w).slots ∧ Update W.H a (((taskP W).mode w).upd p) ∧ W.H.obj a = true ∧ W.H.fp a = mb w.c w.off := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, -, -, -, -, -, hp, hh⟩ := arr_fill.1 h
    have hlt : p < 3 := by
      rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · decide
      · have : half (W.pc t i) ≤ 1 := by unfold half; cases Nat.beq (W.pc t i) 2691 || Nat.beq (W.pc t i) 2713 <;> decide
        omega
    have hu : ((taskP W).mode ⟨true, c, s⟩).upd p = if p = 0 then .mb 1 32 else .mb 0 (-16) := by
      change (Mode.ring 1 [16, 16]).upd p = _
      interval_cases p <;> rfl
    refine ⟨hlt, ?_⟩
    rw [hu]
    have ho : ∃ a x, (if p = 0 then Upd.mb 1 32 else .mb 0 (-16)) = .mb a x := by split <;> exact ⟨_, _, rfl⟩
    obtain ⟨a1, x1, ho⟩ := ho
    rw [ho] at hh ⊢
    rcases hh.upd with ⟨-, sm, w', v, h6, ⟨o', sc, rfl⟩, hw⟩ | ⟨v, h6⟩
    · refine ⟨⟨.thread, o', sc, w', v, by simp [Exec.acc?, h6], by rcases hw with rfl | rfl <;> trivial⟩, by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj], by simp only [Exec.fp, h6]; rfl⟩
    · refine ⟨⟨.unit, .release, .cluster, none, v, by simp [Exec.acc?, h6, Access.signal], trivial⟩, by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj, Access.signal], by simp only [Exec.fp, h6]; rfl⟩
  | false =>
    obtain ⟨hs, t, i, i0, -, -, hcon, -, -, -, rfl, -, hh⟩ := arr_free.1 h
    have hlt := seat_lt W hcon
    have hu : ((taskP W).mode ⟨false, c, s⟩).upd (seat t) = .mb 1 0 := by
      change (Mode.ring 704 []).upd (seat t) = _
      unfold Mode.upd; simp only [hlt, ite_true, List.sum_nil]; split <;> rfl
    refine ⟨hlt, ?_⟩
    rw [hu]
    rcases hh.upd with ⟨-, sm, w', v, h6, ⟨o', sc, rfl⟩, hw⟩ | ⟨v, h6⟩
    · refine ⟨⟨.thread, o', sc, w', v, by simp [Exec.acc?, h6], by rcases hw with rfl | rfl <;> trivial⟩, by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj], by simp only [Exec.fp, h6]; rfl⟩
    · refine ⟨⟨.unit, .release, .cluster, none, v, by simp [Exec.acc?, h6, Access.signal], trivial⟩, by simp [Exec.obj, Exec.acc?, h6, Op.obj, Upd.obj, Access.signal], by simp only [Exec.fp, h6]; rfl⟩

theorem ring_seat {w : TW} {m p j r : Nat} {a : W.E} (h : (taskP W).arr w m p a) (h' : (taskP W).arr w j r a) : m = j ∧ p = r := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, -, -, -, -, h1, hp, hh⟩ := arr_fill.1 h
    obtain ⟨-, t', i', i0', -, -, -, -, h1', hp', hh'⟩ := arr_fill.1 h'
    obtain ⟨rfl, rfl⟩ := hit_one hh hh'
    refine ⟨by omega, ?_⟩
    have no : ∀ q, fillA q = true → fillS q = true → False := fun q h1 h2 => by
      simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at h1 h2; omega
    rcases hp with ⟨rfl, h2, -⟩ | ⟨rfl, h2, -⟩ <;> rcases hp' with ⟨rfl, h2', -⟩ | ⟨rfl, h2', -⟩
    · rfl
    · exact (no _ h2 h2').elim
    · exact (no _ h2' h2).elim
    · rfl
  | false =>
    obtain ⟨hs, t, i, i0, -, -, hcon, -, -, h1, rfl, -, hh⟩ := arr_free.1 h
    obtain ⟨-, t', i', i0', -, -, -, -, -, h1', rfl, -, hh'⟩ := arr_free.1 h'
    obtain ⟨rfl, rfl⟩ := hit_one hh hh'
    exact ⟨by omega, rfl⟩

theorem ring_unique {w : TW} {m p : Nat} {a b : W.E} (h : (taskP W).arr w m p a) (h' : (taskP W).arr w m p b) : a = b := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, hpa, hi, h0, hln, h1, hp, hh⟩ := arr_fill.1 h
    obtain ⟨-, t', i', i0', hpa', hi', h0', hln', h1', hp', hh'⟩ := arr_fill.1 h'
    have hm : ∀ q, fillA q = true ∨ fillS q = true → q ∈ [1270, 2725, 2684, 2705, 2689, 2691, 2711, 2713] := fun q h => by
      simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at h; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨w1, r1⟩ := sched hi hpa (hm _ (hp.elim (fun h => .inl h.2.1) fun h => .inr h.2.1))
    obtain ⟨w2, r2⟩ := sched hi' hpa' (hm _ (hp'.elim (fun h => .inl h.2.1) fun h => .inr h.2.1))
    obtain rfl : t = t' := thr_ext (by unfold rk ld at *; omega) (w1.trans w2.symm) (by unfold ld at *; omega)
    have T := W.way t
    rcases hp with ⟨rfl, h2, rfl⟩ | ⟨h3, h2, h4⟩ <;> rcases hp' with ⟨h3', h2', h4'⟩ | ⟨h3', h2', h4'⟩
    · subst h4'
      have ok : ∀ q, fillA q = true → q ∈ [2684, 2705] := fun q h => by simp only [fillA, Bool.or_eq_true, Nat.beq_eq] at h; simpa using h
      obtain rfl := T.once_eq onceA hi hi' (ok _ h2) (ok _ h2') (h1.trans h1'.symm)
      rcases hh.upd with ⟨-, _, _, _, h5, -⟩ | ⟨v, h5⟩
      · obtain ⟨j', y', h6⟩ := hh'.root
        exact lone h5 (fun hr hv => by obtain ⟨n, u, -, h⟩ := sc_arr hi h2 hpa hr hv; exact ⟨_, h⟩) h6
      · obtain ⟨j', y', h6⟩ := hh.root; rw [h5] at h6; cases h6
    · omega
    · omega
    · have hhalf : half (W.pc t i) = half (W.pc t i') := by omega
      have hii : i = i' := by
        have ok : ∀ q, fillS q = true → (half q = 0 ∧ q ∈ [2689, 2711]) ∨ (half q = 1 ∧ q ∈ [2691, 2713]) := fun q h => by
          simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at h
          rcases h with ((rfl | rfl) | rfl) | rfl <;> decide
        rcases ok _ h2 with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> rcases ok _ h2' with ⟨g1', g2'⟩ | ⟨g1', g2'⟩
        · exact T.once_eq onceS0 hi hi' g2 g2' (h1.trans h1'.symm)
        · omega
        · omega
        · exact T.once_eq onceS1 hi hi' g2 g2' (h1.trans h1'.symm)
      subst hii
      have hp0 : p ≠ 0 := by omega
      have un : ∀ {a i0 : W.E}, Hit W t i c (205904 + 8 * s) (if p = 0 then .mb 1 32 else .mb 0 (-16)) a i0 → W.H.ev i0 = .own t (t, i) 0 (.issue .elem) → ∃ v, W.H.ev a = .unit i0 (.signal (mb c (205904 + 8 * s)) (.mb 0 (-16)) v) := fun {a i0} hh h4 => by
        rcases hh.upd with ⟨rfl, _, _, _, h5, -⟩ | ⟨v, h5⟩
        · rw [h4] at h5; cases h5
        · rw [ite_eq_right hp0] at h5; exact ⟨v, h5⟩
      obtain ⟨v, h5⟩ := un hh h4
      obtain ⟨v', h5'⟩ := un hh' h4'
      have hr := List.getElem?_eq_getElem hi
      obtain ⟨n, ls, ys, u, -, h6, -, h7⟩ := sc_sig hi h2 hpa hr (valid_of_ev h4 (by simp) hr)
      refine unit_one h5 h5' h4 h4' hr fun {u1 j1 u2 j2 a1 a2} g1 g2 f1 f2 _ _ => ?_
      rw [h7] at g1 g2
      have key : ∀ {u1 j1 : Nat} {a1 : Access Loc Nat .unit}, (([(ls.zip ys).map (fun (l, y) => (⟨l, .write .weak (y % 2 ^ 32)⟩ : Access Loc Nat .unit)) ++ [Access.signal (mb (ld t.1 + ln t) (205904 + 8 * (n % 2))) (.mb 0 (-16)) u]] : List (List (Access Loc Nat .unit)))[u1]?).bind (·[j1]?) = some a1 → a1.fp = mb c (205904 + 8 * s) → u1 = 0 ∧ j1 = (ls.zip ys).length := fun {u1 j1 a1} g f => by
        match u1, g with
        | 0, g =>
          refine ⟨rfl, ?_⟩
          simp only [List.getElem?_cons_zero, Option.bind_some] at g
          rcases Nat.lt_trichotomy j1 (ls.zip ys).length with h | h | h
          · exfalso
            rw [List.getElem?_append_left (by simpa using h)] at g
            obtain ⟨⟨l, y⟩, g3, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? g)
            have g4 := (List.of_mem_zip g3).1
            rw [h6] at g4
            obtain ⟨x0, g5, rfl⟩ := List.mem_map.1 g4
            have := congrArg List.length f
            simp [mb] at this
          · exact h
          · exfalso
            rw [List.getElem?_eq_none (by rw [List.length_append, List.length_map, List.length_singleton]; omega)] at g; cases g
        | u1 + 1, g => simp at g
      obtain ⟨rfl, rfl⟩ := key g1 f1
      obtain ⟨rfl, rfl⟩ := key g2 f2
      exact ⟨rfl, rfl⟩
  | false =>
    obtain ⟨hs, t, i, i0, hpa, hi, hcon, hc, h2, h1, rfl, rfl, hh⟩ := arr_free.1 h
    obtain ⟨-, t', i', i0', hpa', hi', hcon', hc', h2', h1', hse, rfl, hh'⟩ := arr_free.1 h'
    obtain rfl := seat_inj W hcon hcon' (hc.trans hc'.symm) hse
    obtain rfl := (W.way t).visit_eq h2 h2' (h1.trans h1'.symm)
    rcases hh.upd with ⟨-, _, _, _, h5, -⟩ | ⟨v, h5⟩
    · obtain ⟨j', y', h6⟩ := hh'.root
      exact lone h5 (fun hr hv => by obtain ⟨n, u, -, -, h⟩ := cons_arr hi h2 hpa hr hv; exact ⟨_, h⟩) h6
    · obtain ⟨j', y', h6⟩ := hh.root; rw [h5] at h6; cases h6

theorem active_root {w : TW} (h : (taskP W).Active w) : w.s < 2 ∧ (w.fill = false → w.c % 2 = 0) ∧ ∃ (e : W.E) (t : Thread k) (i j : Nat) (y : Ev Loc), W.H.ev e = .own t (t, i) j y ∧ 242 ≤ W.pc t i ∧ ld w.c = ld t.1 := by
  obtain ⟨f, c, s⟩ := w
  obtain ⟨e, ⟨m, p, h⟩ | ⟨m, h⟩⟩ := h
  · cases f with
    | true =>
      obtain ⟨hs, t, i, i0, hpa, hi, h0, hln, h1, hp, hh⟩ := arr_fill.1 h
      obtain ⟨j, y, hr⟩ := hh.root
      refine ⟨hs, by simp, i0, t, i, j, y, hr, ?_, by change ld c = _; unfold ld at *; omega⟩
      have : ∀ q, fillA q = true ∨ fillS q = true → 242 ≤ q := fun q h => by simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at h; omega
      exact this _ (hp.elim (fun h => .inl h.2.1) fun h => .inr h.2.1)
    | false =>
      obtain ⟨hs, t, i, i0, hpa, hi, hcon, hc, h2, h1, h3, rfl, hh⟩ := arr_free.1 h
      obtain ⟨j, y, hr⟩ := hh.root
      refine ⟨hs, fun _ => by change c % 2 = 0; unfold ld at hc; omega, e, t, i, j, y, hr, ?_, by change ld c = _; unfold ld at *; omega⟩
      rw [h2]; exact lp_ok t (fun L => 242 ≤ L.A) ⟨by decide, by decide, by decide, by decide, by decide⟩
  · cases f with
    | true =>
      obtain ⟨hs, t, i, n, v, hi, hc, hn, hcon, hpc, hr, hm, hq⟩ := wait_fill.1 h
      refine ⟨hs, by simp, e, t, i, _, _, hq, ?_, by rw [hc]⟩
      rw [hpc]; exact lp_ok t (fun L => 242 ≤ L.K) ⟨by decide, by decide, by decide, by decide, by decide⟩
    | false =>
      obtain ⟨hs, t, i, n, v, hi, hc, hn, hpc, hr, hm, hq⟩ := wait_free.1 h
      have := sched hi (past_of hq) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
      refine ⟨hs, fun _ => by change c % 2 = 0; rw [← hc]; exact this.2, e, t, i, _, _, hq, by omega, by rw [hc]⟩

theorem ring_word (W : World k d C) {w : TW} (h : (taskP W).Active w) : ∃ z, (taskP W).Word W.H w z := by
  obtain ⟨hs, hc2, e, t, i, j, y, he, hpc, hc⟩ := active_root h
  obtain ⟨p, hx⟩ : ∃ p, (p, w.off, (if w.fill then 1 else 704), if w.fill then 1 else 704) ∈ inits := by
    obtain ⟨f, c, s⟩ := w
    have hs : s < 2 := hs
    unfold TW.off
    cases f <;> interval_cases s <;> first | exact ⟨231, (by decide : (231, 205904, 1, 1) ∈ inits)⟩ | exact ⟨234, (by decide : (234, 205920, 704, 704) ∈ inits)⟩ | exact ⟨236, (by decide : (236, 205912, 1, 1) ∈ inits)⟩ | exact ⟨238, (by decide : (238, 205928, 704, 704) ∈ inits)⟩
  obtain ⟨u, iz, z, n, hu, -, hpz, hiz, hpaz, hz, hn, -⟩ := inited he hpc hc hx
  rw [ite_self] at hn
  have in_z : ∀ {l}, W.H.In z l ↔ l ∈ mb w.c w.off := fun {l} => by unfold Exec.In Exec.fp; rw [hz]; exact Iff.rfl
  have wz : W.H.Writes z := by simp [Exec.Writes, Exec.acc?, hz, Op.writes]
  have rz0 : ¬W.H.Reads z := by simp [Exec.Reads, Exec.acc?, hz, Op.reads]
  have h0 : sm w.c w.off ∈ mb w.c w.off := mem_mb.2 ⟨rfl, le_rfl, by omega⟩
  have one : ∀ {u' : Thread k} {iz' : Nat} {z' : W.E} {n' : MbCount}, u'.1.val = w.c → W.pc u' iz' = p → iz' < (W.runs u').length → W.Past u' iz' → W.H.ev z' = .own u' (u', iz') 0 (.acc ⟨mb w.c w.off, .fresh n'⟩) → z' = z := fun {u' iz' z' n'} h1 h2 h3 h4 h5 => by
    obtain ⟨rfl, rfl⟩ := init_once hx (Fin.ext (hu.trans h1.symm)) hiz hpaz hpz h3 h4 h2
    obtain ⟨-, n1, -, h6⟩ := init_at hx hiz hpaz hpz
    exact own_one (List.getElem?_eq_getElem hiz) (by rw [h6]; rfl) h5 hz
  have fp_of {a : W.E} (h : W.H.fp a = mb w.c w.off) : W.H.SameFp a z := fun l => by rw [in_z, Exec.In, h]
  have hread : ∀ b, W.H.Reads b → (W.H.obj b ∨ W.H.blocks b) → W.H.SameFp b z → ¬W.H.IsInit b → _ := fun b hr ho hf hi =>
    ring_reader hs ((hf _).2 (in_z.2 h0)) ⟨le_rfl, by omega⟩ hi hr ho hc2
  refine ⟨z, ⟨⟨_, in_z.2 h0⟩, wz, rz0, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [← fresh_state w n hn]
    simp [Exec.wv, hz, Exec.acc?]
  · intro a ha ⟨l, h1, h2⟩ _
    by_cases hi : W.H.IsInit a
    · exact .inl ⟨hi, by rintro ⟨_, _, h⟩; rw [hz] at h; cases h⟩
    right
    obtain ⟨j0, h3, rfl⟩ := List.mem_map.1 (in_z.1 h2)
    rw [List.mem_range] at h3
    rcases ring_hit hs h1 ⟨by omega, by omega⟩ hi ha hc2 with ⟨p', n0, n1, u', iz', n', g1, g2, g3, g4, g5, g6⟩ | ⟨m, q, h⟩
    · left
      have : p' = p := by
        have key : ∀ x ∈ inits, ∀ x' ∈ inits, x.2.1 = x'.2.1 → x.1 = x'.1 := by decide +kernel
        exact key _ g1 _ hx rfl
      subst this
      exact one g2 g3 g4 g5 g6
    · exact .inr ⟨m, q, h⟩
  · intro b hr ho hf hi
    right
    obtain ⟨hobj, t', i', j', e0, y', he0, h242, hld, hb⟩ := hread b hr ho hf hi
    obtain ⟨u', iz', z', n', h1, -, h2, h3, h4, h5, -, b', ib, v', h6, -, h7, h8⟩ := inited he0 h242 hld.symm hx
    obtain rfl := one h1 h2 h3 h4 h5
    have tcb : W.H.tcgen05 b' = false := by simp [Exec.tcgen05, h7]
    rcases hb with ⟨rfl, fp, hy⟩ | ⟨hiss, rfl⟩
    · have tce : W.H.tcgen05 b = false := by
        rcases hy with ⟨s, u, v, rfl⟩ | ⟨s, a, x, u, v, rfl⟩ <;> simp [Exec.tcgen05, he0]
      refine W.ha.base_cause (h8.trans (path h7 he0 (.inl h6) tcb tce)) (proxy_own h5 nofun) (proxy_own he0 fun _ v h => ?_)
      rcases hy with ⟨s, u, v, rfl⟩ | ⟨s, a, x, u, v, rfl⟩ <;> cases h
    · exact .inr (.inr (.inr ⟨⟨_, _, _, _, _, h5⟩, hobj, e0, hiss, BasePath.reach (h8.trans (path h7 he0 (.inl h6) tcb (by simp [Exec.tcgen05, he0, AsyncOp.tcgen05, AsyncOp.committed])))⟩))
  · rintro a ⟨m, q, h⟩; exact fp_of (ring_arr h).2.2.2
  · rintro q ⟨m, h⟩
    refine fp_of ?_
    obtain ⟨f, c, s⟩ := w
    cases f with
    | true => obtain ⟨-, t, i, n, v, -, -, -, -, -, -, -, hq⟩ := wait_fill.1 h; simp only [Exec.fp, hq]; rfl
    | false => obtain ⟨-, t, i, n, v, -, -, -, -, -, -, hq⟩ := wait_free.1 h; simp only [Exec.fp, hq]; rfl
  · rintro a ⟨m, q, h⟩ b hr ho hf hi
    exact .inr ⟨(ring_arr h).2.2.1, (hread b hr ho hf hi).1, fun l => ((fp_of (ring_arr h).2.2.2) l).trans (hf l).symm⟩

theorem ring_reuse {w : TW} {m p : Nat} {a : W.E} (h : (taskP W).arr w (m + 1) p a) (E1 : (taskP W).Earlier W.H a) : ∃ q, (taskP W).wait w (m + 1) q ∧ W.H.Before q a := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, i0, hpa, hi, h0, hln, h1, hp, hh⟩ := arr_fill.1 h
    have hm : ∀ q, fillA q = true ∨ fillS q = true → q ∈ [1270, 2725, 2684, 2705, 2689, 2691, 2711, 2713] := fun q h => by
      simp only [fillA, fillS, Bool.or_eq_true, Nat.beq_eq] at h; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨w1, r1⟩ := sched hi hpa (hm _ (hp.elim (fun h => .inl h.2.1) fun h => .inr h.2.1))
    have ht : ld t.1 = t.1 := by unfold rk ld at *; omega
    obtain ⟨jr, yr, hroot⟩ := hh.root
    -- its own wait in the round
    obtain ⟨jq, q1, v', h2, h3, h4, h5⟩ := sc_there hroot (n := 2 * (m + 1) + s) (by omega)
    have hw1 : (taskP W).wait ⟨false, t.1, s⟩ (m + 1) q1 := wait_free.2 ⟨hs, t, jq, _, v', by omega, rfl, by omega, .inl h3, h4, by omega, by
      rw [h5, show (2 * (m + 1) + s) % 2 = s by omega, show (2 * (m + 1) + s) / 2 = m + 1 by omega]⟩
    have hb1 : W.H.Before q1 a := by
      rcases hp with ⟨rfl, -, rfl⟩ | ⟨-, -, h6⟩
      · refine holds_ h5 hroot h2 (.inl ⟨rfl, ?_⟩)
        rcases hh.upd with ⟨-, _, _, _, h7, -⟩ | ⟨v, h7⟩
        · rw [h7] at hroot; cases hroot; exact ⟨_, _, _, _, _, rfl⟩
        · rw [h7] at hroot; cases hroot
      · refine holds_ h5 h6 h2 (.inr ⟨?_, _, rfl⟩)
        rcases hh.upd with ⟨rfl, _, _, _, h7, -⟩ | ⟨v, h7⟩
        · rw [h6] at h7; cases h7
        · simp [Exec.issueOf, h7]
    -- a lane of the block had freed the slot, after its wait
    obtain ⟨a1, h7, h8, -⟩ := E1 _ _ _ hw1 hb1 m (Nat.lt_succ_self m) (ln t * 352) (show ln t * 352 < 704 by omega)
    obtain ⟨-, u, iu, i1, hpu, hiu, hcon, hcu, h9, h10, h11, rfl, hhu⟩ := arr_free.1 h7
    have hu : rk u = ln t ∧ wp u = 4 ∧ ln u = 0 := by
      have a1 := rk_lt u; have a2 := W.wp_lt u; have a3 := ln_lt u
      obtain ⟨c1, c2⟩ := hcon
      unfold seat at h11
      split at h11 <;> omega
    have huc : u.1.val = c := by have := hu.1; unfold rk ld at *; omega
    obtain ⟨ju, yu, hrootu⟩ := hhu.root
    have hrnd : 2 * m + s < rnd W u iu := by
      obtain ⟨n, _, h12, h13, -⟩ := cons_arr hiu h9 hpu (List.getElem?_eq_getElem hiu) (valid_of_ev hrootu (by
        rcases hhu.upd with ⟨-, _, _, _, h7, -⟩ | ⟨v, h7⟩
        · rw [h7] at hrootu; cases hrootu; simp
        · rw [h7] at hrootu; cases hrootu) (List.getElem?_eq_getElem hiu))
      omega
    obtain ⟨jq2, q2, v2, g1, g2, g3, g4⟩ := cons_there hrootu hrnd
    refine ⟨q2, wait_fill.2 ⟨hs, u, jq2, _, v2, by omega, huc, by omega, hcon, g2, g3, by omega, ?_⟩, .trans (holds_ g4 hrootu g1 (.inl ⟨rfl, ?_⟩)) (.trans h8 hb1)⟩
    · rw [g4, huc, show (2 * m + s) % 2 = s by omega, show ((2 * m + s) / 2 % 2 == 1) = ((m + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]
    · rcases hhu.upd with ⟨-, _, _, _, h7, -⟩ | ⟨v, h7⟩
      · rw [h7] at hrootu; cases hrootu; exact ⟨_, _, _, _, _, rfl⟩
      · rw [h7] at hrootu; cases hrootu
  | false =>
    obtain ⟨hs, t, i, i0, hpa, hi, hcon, hc, h2, h1, h3, rfl, hh⟩ := arr_free.1 h
    obtain ⟨jr, yr, hroot⟩ := hh.root
    have hrm : ∃ fp s u w v', yr = .acc ⟨fp, .rmw s u w v'⟩ := by
      rcases hh.upd with ⟨-, _, _, _, h7, -⟩ | ⟨v, h7⟩
      · rw [h7] at hroot; cases hroot; exact ⟨_, _, _, _, _, rfl⟩
      · rw [h7] at hroot; cases hroot
    have hrnd : 2 * (m + 1) + s < rnd W t i := by
      obtain ⟨n, _, h12, h13, -⟩ := cons_arr hi h2 hpa (List.getElem?_eq_getElem hi) (valid_of_ev hroot (by obtain ⟨_, _, _, _, _, rfl⟩ := hrm; simp) (List.getElem?_eq_getElem hi))
      omega
    obtain ⟨jq, q1, v', g1, g2, g3, g4⟩ := cons_there hroot hrnd
    have hw1 : (taskP W).wait ⟨true, t.1, s⟩ (m + 2) q1 := wait_fill.2 ⟨hs, t, jq, _, v', by omega, rfl, by omega, hcon, g2, g3, by omega, by
      rw [g4, show (2 * (m + 1) + s) % 2 = s by omega, show ((2 * (m + 1) + s) / 2 % 2 == 1) = ((m + 2) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]⟩
    have hb1 := holds_ g4 hroot g1 (.inl ⟨rfl, hrm⟩)
    obtain ⟨a1, h7, h8, -⟩ := E1 _ _ _ hw1 hb1 (m + 1) (Nat.lt_succ_self _) 0 (show 0 < 3 by decide)
    obtain ⟨-, u, iu, i1, hpu, hiu, h0u, hlnu, h1u, hpu', hhu⟩ := arr_fill.1 h7
    obtain ⟨-, h9, rfl⟩ := hpu'.resolve_right fun h => by omega
    have hm : W.pc u iu ∈ [1270, 2725, 2684, 2705, 2689, 2691, 2711, 2713] := by
      simp only [fillA, Bool.or_eq_true, Nat.beq_eq] at h9; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨w1, r1⟩ := sched hiu hpu hm
    obtain ⟨ju, yu, hrootu⟩ := hhu.root
    obtain ⟨jq2, q2, v2, k1, k2, k3, k4⟩ := sc_there hrootu (n := 2 * (m + 1) + s) (by omega)
    refine ⟨q2, wait_free.2 ⟨hs, u, jq2, _, v2, by omega, by unfold rk ld at *; omega, by omega, .inl k2, k3, by omega, ?_⟩, .trans (holds_ k4 hrootu k1 (.inl ⟨rfl, ?_⟩)) (.trans h8 hb1)⟩
    · rw [k4, show (2 * (m + 1) + s) % 2 = s by omega, show (2 * (m + 1) + s) / 2 = m + 1 by omega, show u.1.val = c by unfold rk ld at *; omega]
    · rcases hhu.upd with ⟨-, _, _, _, h7, -⟩ | ⟨v, h7⟩
      · rw [h7] at hrootu; cases hrootu; exact ⟨_, _, _, _, _, rfl⟩
      · rw [h7] at hrootu; cases hrootu

theorem ring_floor {w : TW} {j : Nat} {q : W.E} (h : (taskP W).wait w (j + 2) q) : ∃ r, (taskP W).wait w (j + 1) r ∧ W.H.po r q := by
  obtain ⟨f, c, s⟩ := w
  cases f with
  | true =>
    obtain ⟨hs, t, i, n, v, hi, hc, hn, hcon, hpc, hr, hm, hq⟩ := wait_fill.1 h
    obtain ⟨jq, r, v', h1, h2, h3, h4⟩ := cons_there hq (n := n - 2) (by omega)
    refine ⟨r, wait_fill.2 ⟨hs, t, jq, n - 2, v', by omega, hc, by omega, hcon, h2, h3, by omega, ?_⟩, po h4 hq (.inl h1)⟩
    rw [h4, hc, show (n - 2) % 2 = s by omega, show ((n - 2) / 2 % 2 == 1) = ((j + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]
  | false =>
    obtain ⟨hs, t, i, n, v, hi, hc, hn, hpc, hr, hm, hq⟩ := wait_free.1 h
    obtain ⟨jq, r, v', h1, h2, h3, h4⟩ := sc_there hq (n := n - 2) (by omega)
    refine ⟨r, wait_free.2 ⟨hs, t, jq, n - 2, v', by omega, hc, by omega, .inl h2, h3, by omega, ?_⟩, po h4 hq (.inl h1)⟩
    rw [h4, hc, show (n - 2) % 2 = s by omega, show ((n - 2) / 2 % 2 == 0) = ((j + 1) % 2 == 0) by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega]

theorem rules (W : World k d C) : (taskP W).Rules W.H where
  finite := W.he.finite_noninitial
  valid w := by
    change (if w.fill then Mode.ring 1 [16, 16] else .ring 704 []).Valid
    split
    · exact ⟨by decide, by decide, by decide⟩
    · exact ⟨by decide, by decide, by decide⟩
  word w h := W.ring_word h
  bounds h := (ring_arr h).1
  unique h h' := ring_unique h h'
  seat h h' := ring_seat h h'
  update h := (ring_arr h).2.1
  test := by
    rintro ⟨f, c, s⟩ m q ⟨-, t, i, n, v, -, -, -, h⟩
    left
    cases f with
    | true =>
      rw [ite_eq_left rfl] at h
      exact ⟨rfl, _, _, _, _, _, _, _, h.2.2.2.2⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at h
      exact ⟨rfl, _, _, _, _, _, _, _, h.2.2.2⟩
  reuse h E1 := ring_reuse h E1
  floor h _ := ring_floor h
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.rules
