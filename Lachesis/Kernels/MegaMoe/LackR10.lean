import Kernels.MegaMoe.LackR9
import Kernels.MegaMoe.Turn
import Kernels.MegaMoe.JobsR

/-! # Whom the scheduler's wait for a free slot lacks -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- As `Halts.ring`, for a plan with one mode a word. -/
theorem Halts.ring1 (S : W.Stopped) {I : Type} {T : Plan I W.E} {w : I} {m : Nat} (H : T.Rules W.H) (hn : (T.mode w).named = false) {p c off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {sm' : Strength Rd} {v : Val} (h : W.Halts t i j ⟨mb c off, .read sm' (.wait (.parity (m % 2 == 0))) v⟩) {e : W.E} {j0 : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j0 y) (h242 : 242 ≤ W.pc t i) (hc : ld c = ld t.1)
    (hit : ∀ {a : W.E} {o : Nat}, W.H.In a (sm c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W c off a ∨ ∃ m p, T.arr w m p a) (hf : ∀ {a : W.E}, T.Arr w a → W.H.fp a = mb c off) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_cases ha : ∃ a, T.Arr w a
  · obtain ⟨a, ha⟩ := ha
    obtain ⟨z, hz⟩ := H.word w ⟨a, .inl ha⟩
    exact h.parity S H hz hn fun l => by rw [← hz.arr a ha l, Exec.In, hf ha]
  · left
    cases m with
    | zero => exact (h.fresh S hx he h242 hc fun h1 h2 h3 h4 => (hit h1 h2 h3 h4).resolve_right fun ⟨m, p, h5⟩ => ha ⟨_, m, p, h5⟩).elim
    | succ m =>
      refine ⟨m, rfl, fun hF => ?_⟩
      obtain ⟨a, h1⟩ := hF 0 (Mode.valid_slots (H.valid w))
      exact ha ⟨a, _, _, h1⟩

theorem task_inits (f : Bool) (c n : Nat) : ∃ p, (p, TW.off ⟨f, c, n % 2⟩, (if f then 1 else 704), (if f then 1 else 704)) ∈ inits := by
  have key : ∀ f, ∀ s < 2, ∃ y ∈ inits, y.2 = (TW.off ⟨f, 0, s⟩, (if f then 1 else 704), (if f then 1 else 704)) := by decide
  obtain ⟨⟨p, r⟩, h1, h2⟩ := key f (n % 2) (Nat.mod_lt _ (by decide))
  exact ⟨p, by simp only at h2; subst h2; exact h1⟩

/-- Who halts at a word of the ring of tasks. -/
theorem halt_task (S : W.Stopped) {f : Bool} {n m : Nat} (hf : f = false → t.1.val % 2 = 0) (h242 : 242 ≤ W.pc t i) {sm : Strength Rd} {v : Val} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) 0 y) (h : W.Halts t i j ⟨mb t.1 (TW.off ⟨f, t.1, n % 2⟩), .read sm (.wait (.parity (m % 2 == 0))) v⟩) :
    (∃ m', m = m' + 1 ∧ ¬(taskP W).Filled ⟨f, t.1, n % 2⟩ m') ∨ (taskP W).Filled ⟨f, t.1, n % 2⟩ m := by
  obtain ⟨p, hx⟩ := task_inits f t.1 n
  exact h.ring1 S (rules W) (by simp only [taskP]; split <;> rfl) hx he h242 rfl (fun g1 g2 g3 g4 => ring_hit (w := ⟨f, _, _⟩) (Nat.mod_lt _ (by decide)) g1 g2 g3 g4 hf) fun ⟨_, _, h⟩ => (ring_arr h).2.2.2

/-- The five loops' lines that free a slot are lines of whole warps. -/
theorem _root_.Lachesis.MegaMoe.frees_met : (conL.all fun (w, r) => together (lpOf w r).A) = true := by decide +kernel

/-- **A round of the scheduler that is followed by another had a task.** -/
theorem sched_task (S : W.Stopped) {t : Thread k} {i r : Nat} (h : W.Real t i) (hs : Sched t) (hp : W.pc t i = 1270 ∨ W.pc t i = 2725) (hr : r + 2 ≤ cnt (W.st t) 1270 i) : ∃ y, y ≠ 0 ∧ Posted W (ld t.1) r 0 y := by
  have T := W.way t
  have hld : ld t.1 = t.1.val := by have := hs.2; unfold rk at this; unfold ld; omega
  obtain ⟨-, j, a, h, -⟩ := h
  have ht := T.pot ends_tab h.lt.le (T.pc_lt h.lt) (a := 0) (by rcases hp with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ht
  obtain ⟨J, j1, j2, j3, j4⟩ := end_visit (n := r) h.lt.le h.past (by omega)
  obtain ⟨y, hy⟩ := comes S hs (j1.trans h.lt) j3 j2 j4 (c := ld t.1) (by rw [hld]; exact hld)
  refine ⟨y, ?_, hy⟩
  rintro rfl
  have h1 := (sched_ways W.told_lanes hs (j1.trans h.lt) (h.past.mono j1) j2 j4 (by unfold ld; omega) hy).2 rfl
  obtain ⟨q, q1, q2, q3⟩ := T.nth (show r + 1 < cnt (W.st t) 1270 i by omega)
  have q4 : J < q := by
    by_contra hn
    have := T.cnt_mono (K := 1270) (show q + 1 ≤ J from Nat.lt_of_le_of_ne (Nat.le_of_not_lt hn) fun h => by rw [h] at q2; exact absurd (q2.symm.trans j2) (by decide))
    simp only [cnt] at this; rw [ite_eq_left q2] at this; omega
  have q5 : J + 1 < q := Nat.lt_of_le_of_ne q4 fun h => by rw [← h] at q2; exact absurd (q2.symm.trans h1) (by decide)
  have hq : q ≤ (W.runs t).length := (q1.trans h.lt).le
  have h2 := T.inside end_stays q5 hq (T.pc_lt (q1.trans h.lt)) (by rw [show (W.st t (J + 1)).pc = 2700 from h1]; simp) (cnt_same q5.le fun m m1 m2 => Nat.ne_of_lt (T.pc_lt (by omega))).symm
  rw [q2] at h2; cases h2

variable (S : W.Stopped) (O : Past0 W)
include S O

/-- **A warp that hears tasks has freed the slot of round `n`** that had a task, if whoever halts in its loop has begun a later round. -/
theorem freed_all {u : Thread k} (hc : Con u) {n : Nat} (hL : Live W u.1 n) (H : ∀ (v : Thread k) (iv : Nat), W.Real v iv → Mate u v → n + 1 ≤ rnd W v iv ∧ (8 ≤ wp v → W.pc v iv = 2940 → n + 2 ≤ rnd W v iv)) :
    ∃ F ≤ (W.runs u).length, W.Past u F ∧ n < cnt (W.st u) (lp u).A F := by
  refine all_pass S told_all_right (P := Mate u) (fun h h' => ⟨h'.1.trans h.1, h'.2.trans h.2⟩) (con_all (P := fun w r => together (lpOf w r).A) frees_met W hc) (n := n + 1) (fun {v i} hm hs => ?_) u ⟨rfl, rfl⟩
  have hr : rk v = rk u := by unfold rk; rw [hm.1]
  have hcv : Con v := ⟨by rw [← hm.2]; exact hc.1, by rw [← hm.2]; exact hc.2⟩
  have hlp : lp u = lp v := by unfold lp; rw [hm.2, hr]
  rw [show (lpOf (wp u) (rk u)).A = (lp v).A from congrArg Lp.A hlp]
  rcases stand_where O hcv hs with h | ⟨h1, h2⟩
  · obtain ⟨N, j, k1, -, k3, k4, k5, k6⟩ := exit_late hcv hs.lt hs.past h hL (by rw [hm.1])
    have h4 := con_all (P := fun w r => freedAt w r (exitOf w r).2.1 1) (by
      have := freed_waits
      simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢
      exact fun x hx => (this x hx).1) W hcv
    have h5 := slot_freed (W := W) (i := j) (k3.trans hs.lt) (x := 1) (by rw [k4]; exact h4)
    omega
  · obtain ⟨h3, h4⟩ := H v i h2 hm
    have h7 := con_all (P := fun w r => (midL w r).all fun p => bif Nat.beq p (lpOf w r).K then freedAt w r p 0 else bif Nat.beq p 2940 then freedAt w r p 1 else freedAt w r p 0) (by
      have := freed_waits
      simp only [List.all_eq_true, Bool.and_eq_true] at this ⊢
      exact fun x hx => (this x hx).2) W hcv
    have h8 := List.all_eq_true.1 h7 _ h1
    by_cases h9 : W.pc v i = 2940
    · have h10 : 8 ≤ wp v := by
        have h1 := role hs.lt hs.past (by omega)
        rw [h9] at h1
        exact (by decide +kernel : ∀ w < 16, ∀ r < 2, (roleAt 2940).testBit (2 * w + r) = true → 8 ≤ w) _ (W.wp_lt v) _ (rk_lt v) h1
      have h11 := slot_freed (W := W) (x := 1) hs.lt (by
        rw [h9]
        have := con_all (P := fun w r => !Nat.ble 8 w || freedAt w r 2940 1) (by decide +kernel) W hcv
        rw [show Nat.ble 8 (wp v) = true by rw [ble_dec]; simpa using h10] at this; simpa using this)
      have := h4 h10 h9
      omega
    · have h11 := slot_freed (W := W) (x := 0) hs.lt (by
        rw [show Nat.beq (W.pc v i) 2940 = false by rw [beq_dec]; exact decide_eq_false h9, Bool.cond_false, Bool.cond_self] at h8; exact h8)
      omega

/-- The scheduler waits for a free slot: a warp of its pair has not freed it, two rounds ago. -/
theorem no_free {t : Thread k} {i n : Nat} (h : W.Real t i) (hs : Sched t) (hp : W.pc t i = 1270 ∨ W.pc t i = 2725) (hn : cnt (W.st t) 1270 i = n) :
    ∃ u iu, W.Real u iu ∧ Con u ∧ ld u.1 = ld t.1 ∧ (rnd W u iu + 2 ≤ n ∨ 8 ≤ wp u ∧ W.pc u iu = 2940 ∧ rnd W u iu + 1 = n) := by
  by_contra hcon
  push Not at hcon
  have hc0 : t.1.val % 2 = 0 := hs.2
  have hld : ld t.1 = t.1.val := by unfold ld; omega
  have h' := h
  obtain ⟨-, j, a, h, hno⟩ := h
  have hc148 := W.set.cta t
  obtain ⟨-, -, rc, hr, hv, -⟩ := h.wait hno
  obtain ⟨n', u0, u1, h1, h2⟩ := sc_wait h.lt hp h.past hr hv
  obtain rfl : n' = n := h1.symm.trans hn
  obtain ⟨rfl, e, y, he⟩ := h.second hr h2
  rcases halt_task S (f := false) (n := n') (m := n' / 2) (fun _ => hc0) (by omega) he h with ⟨m, h3, h4⟩ | h3
  · -- the lap before
    refine h4 fun p hp' => ?_
    have hp' : p < 704 := by simpa [taskP, Mode.slots] using hp'
    obtain ⟨u, g1, g2, g3⟩ := W.thread (t.1.val + p / 352) (if p % 352 / 32 < 3 then p % 352 / 32 + 4 else p % 352 / 32 + 5) (p % 32) (by omega) (by split <;> omega) (by omega)
    have hcu : Con u := ⟨by rw [g2]; split <;> omega, by rw [g2]; split <;> omega⟩
    have hlu : ld u.1 = t.1.val := by rw [g1]; unfold ld; omega
    obtain ⟨F, f1, f2, f3⟩ := freed_all S O hcu (n := n' - 2) (fun r hr' => by
      obtain ⟨y, k1, k2⟩ := sched_task S h' hs hp (r := r) (by omega)
      exact ⟨ld t.1, y, by rw [hlu]; unfold ld; omega, k1, k2⟩) fun v iv k1 k2 => by
        have hlv : ld v.1 = ld t.1 := by rw [← k2.1, hlu, hld]
        obtain ⟨k3, k4⟩ := hcon v iv k1 ⟨by rw [← k2.2]; exact hcu.1, by rw [← k2.2]; exact hcu.2⟩ hlv
        exact ⟨by omega, fun k5 k6 => by have := k4 k5 k6; omega⟩
    obtain ⟨iu, i1, i2, i3⟩ := (W.way u).nth f3
    have hil : iu < (W.runs u).length := by omega
    have hd : W.Done u iu := f2 iu i1
    have hr' := List.getElem?_eq_getElem hil
    obtain ⟨n1, v1, k1, k2, k3⟩ := cons_arr hil i2 (f2.mono i1.le) hr' (valid_done (told_all_right W) hil hd)
    obtain rfl : n1 = n' - 2 := k2.symm.trans i3
    rw [hlu, show (n' - 2) % 2 = n' % 2 by omega] at k3
    obtain ⟨b, hb⟩ := hd ((own_of hr').2 (by rw [k3]; rfl) : ownAt W.runs u iu 0 0 = some _)
    refine ⟨b, arr_free.2 ⟨Nat.mod_lt _ (by decide), u, iu, b, f2.mono i1.le, hil, hcu, hlu, i2, by omega, ?_, rfl, ⟨0, _, hb⟩, .inl ⟨rfl, _, _, _, hb, ⟨_, _, rfl⟩, .inr rfl⟩⟩⟩
    unfold seat rk; rw [g1, g2, g3]; split <;> split <;> omega
  · -- the lap itself
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [taskP, Mode.slots])
    obtain ⟨-, u, iu, i0, b1, b2, b3, b4, b5, b6, -, -, b7⟩ := arr_free.1 ha1
    obtain ⟨jr, yr, hroot⟩ := b7.root
    have hrn : n' < rnd W u iu := by
      have h1 := (W.way u).pot (lp1 u).hK b2.le ((W.way u).pc_lt b2) (by rw [show (W.st u iu).pc = (lp u).A from b5]; exact (lp2 u).pA.2.2.2.1)
      have h2 := (W.way u).pot (lp2 u).hA b2.le ((W.way u).pc_lt b2) (by rw [show (W.st u iu).pc = (lp u).A from b5]; exact (lp2 u).pA.2.2.2.2)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h1 h2
      unfold rnd; omega
    obtain ⟨v, iv, c1, c2, c3, c4, c5, c6, c7, -⟩ := heard_round b3 (h := 0) b2.le b1 hrn (by decide)
    have hm : Mate v t := ⟨Fin.ext (by rw [c4, b4]), by rw [c5, hs.1]⟩
    have hsv : Sched v := ⟨c5, by unfold rk; rw [c4, b4]; exact hc0⟩
    have h4 := (W.way v).pot ends_tab c2.le ((W.way v).pc_lt c2) (a := 0) (by
      simp only [fillS, Bool.or_eq_true, Nat.beq_eq] at c7
      rcases c7 with ((h | h) | h) | h <;> rw [show (W.st v iv).pc = _ from h] <;> rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h4
    obtain ⟨J, j1, j2, j3, j4⟩ := end_visit (n := n') c2.le c1 (by omega)
    have h5 := halts_end S hm hsv (j1.trans c2) j3 j2 j4 h hno
    have h6 := (W.way t).pot ends_tab h.lt.le ((W.way t).pc_lt h.lt) (a := 0) (by rcases hp with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h6
    omega
end World
end Lachesis.MegaMoe
