import Kernels.SparseScores.States

/-! # Warps 12 to 15 do what their traces say -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

/-- The registers of a state are among those known, their numbers written another way. -/
macro "kp" : term => `(by
  repeat (refine ⟨by first | exact rfl | exact (rfl : _ = some _).trans (congrArg some (by omega)), ?_⟩)
  trivial)

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {pc m m' : Nat} {F : List Entry}

theorem Gone.to {b b' : Regs} (h : Gone k d t pc m b' F) (e : m' = m) (hb : Keeps b b') : Gone k d t pc m' b F := (h.sel hb).cast e rfl
theorem Gonv.to {b b' : Nat → Regs} (h : Gonv k d t pc m b' F) (e : m' = m) (hb : ∀ v, Keeps (b v) (b' v)) : Gonv k d t pc m' b F := (h.sel hb).cast e rfl
theorem Gonf.to {b b' : (Nat → Nat) → (Nat → Nat) → Regs} (h : Gonf k d t pc m b' F) (e : m' = m) (hb : ∀ g x, Keeps (b g x) (b' g x)) : Gonf k d t pc m' b F := (h.sel hb).cast e rfl

theorem gone_exit (h : Setup k d) {b : Regs} : Gone k d t 1846 m b [] := ⟨0 + 2, Go.exit h rfl rfl⟩

/-- The thread is the lane that its warp elects. -/
abbrev Led (t : Thread k) : Prop := ln t = Elected k t.1 (wp t)
theorem led_yes (hE : Led t) : (if Elected k t.1 (wp t) = ln t then 1 else 0) = 1 := ite_eq_left hE.symm
theorem led_no (hE : ¬Led t) : (if Elected k t.1 (wp t) = ln t then 1 else 0) = 0 := ite_eq_right (Ne.symm hE)

theorem steps_succ (st : Nat → List Entry) (f g : Nat) : steps st (f + 1) g ++ F = st g ++ (steps st f (g + 1) ++ F) := List.append_assoc ..
theorem steps_task (hd_ tl_ : Nat → List Entry) (sp_ : Nat → Nat → List Entry) (c f i : Nat) :
    steps (task k c hd_ sp_ tl_) (f + 1) i = hd_ i ++ (steps (sp_ i) (sp k c i) (pre k c i) ++ (tl_ i ++ steps (task k c hd_ sp_ tl_) f (i + 1))) := by
  change (hd_ i ++ steps (sp_ i) (sp k c i) (pre k c i) ++ tl_ i) ++ _ = _
  simp only [List.append_assoc]

/-! ## Warp 13 -/

theorem t13_split (h : Setup k d) {B i j q : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hq : q < sp k t.1 i) (hm : m = 5 + 2 * j) (cont : Gone k d t 608 (m + 2) (b13_608 t B i j q) F) :
    Gone k d t 567 m (b13_567 t B i j q) (split13 (Led t) i j ++ F) := by
  by_cases hE : Led t
  · exact w13_split1 h hE rfl (led_yes hE) hB hb hq hm (cont.sel kp)
  · exact w13_split0 h hE rfl (led_no hE) hB hb hq hm (cont.sel kp)

theorem splits13 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (next : Gone k d t 531 (5 + 2 * pre k t.1 (i + 1)) (b13_531 t B (pre k t.1 (i + 1))) F) :
    ∀ f q, q + f = sp k t.1 i → 0 < f → Gone k d t 567 (5 + 2 * (pre k t.1 i + q)) (b13_567 t B i (pre k t.1 i + q) q) (steps (split13 (Led t) i) f (pre k t.1 i + q) ++ F) := by
  intro f
  induction f with
  | zero => intro q _ h0; omega
  | succ f ih =>
    intro q hq _
    have hp := pre_succ (k := k) t.1 i
    rw [steps_succ]
    refine t13_split h hB hb (by omega) rfl ?_
    by_cases hf : f = 0
    · subst hf; exact w13_turn1 h hB hb (by omega) (next.to (by omega) kp)
    · exact w13_turn0 h hB hb (by omega) ((ih (q + 1) (by omega) (by omega)).to (by omega) kp)

theorem tasks13 (h : Setup k d) : ∀ f i B, B = t.1.val + 148 * i → i + f = its k t.1 → 0 < f →
    Gone k d t 533 (5 + 2 * pre k t.1 i) (b13_533 t B (pre k t.1 i)) (steps (task k t.1 (fun _ => []) (split13 (Led t)) (fun _ => [])) f i) := by
  intro f
  induction f with
  | zero => intro i B _ _ h0; omega
  | succ f ih =>
    intro i B hB hi _
    have hc := h.cta t
    have hb : B < pairs k := by rw [hB]; exact (its_lt hc).1 (by omega)
    have hn := its_lt (k := k) (i := i + 1) hc
    have hp := pre_succ (k := k) t.1 i
    have tail : Gone k d t 531 (5 + 2 * pre k t.1 (i + 1)) (b13_531 t B (pre k t.1 (i + 1))) (steps (task k t.1 (fun _ => []) (split13 (Led t)) (fun _ => [])) f (i + 1)) := by
      by_cases hf : f = 0
      · subst hf; exact w13_next1 h hB hb (by omega) (gone_exit h)
      · exact w13_next0 h hB hb (by omega) ((ih (i + 1) (B + 148) (by omega) (by omega) (by omega)).to rfl kp)
    rw [steps_task]
    by_cases hs : sp k t.1 i = 0
    · rw [hs]; exact w13_head0 h hB hb hs (tail.to (by omega) kp)
    · exact w13_head1 h hB hb (by omega) ((splits13 h hB hb tail (sp k t.1 i) 0 (by omega) (by omega)).to (by omega) kp)

/-! ## Warp 12 -/

theorem t12_split (h : Setup k d) {B i j q : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hq : q < sp k t.1 i) (hm : m = 4 + 3 * (i + 1) + 2 * j) (cont : Gone k d t 525 (m + 2) (b12_525 t B i j q) F) :
    Gone k d t 482 m (b12_482 t B i j q) (split12 (Led t) i j ++ F) := by
  by_cases hE : Led t
  · exact w12_split1 h hE rfl (led_yes hE) hB hb hq hm (cont.sel kp)
  · exact w12_split0 h hE rfl (led_no hE) hB hb hq hm (cont.sel kp)
theorem t12_head (h : Setup k d) {B i j : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hm : m = 4 + 3 * i + 2 * pre k t.1 i) (cont : Gone k d t 475 (m + 3) (b12_475 t B i j) F) :
    Gone k d t 404 m (b12_404 t B i j) (head12 k t.1 (Led t) i ++ F) := by
  by_cases hE : Led t
  · exact w12_head1 h hE rfl (led_yes hE) hB hb hm (cont.sel kp)
  · exact w12_head0 h hE rfl (led_no hE) hB hb hm (cont.sel kp)

theorem splits12 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (next : Gone k d t 396 (4 + 3 * (i + 1) + 2 * pre k t.1 (i + 1)) (b12_396 t B i (pre k t.1 (i + 1))) F) :
    ∀ f q, q + f = sp k t.1 i → 0 < f → Gone k d t 482 (4 + 3 * (i + 1) + 2 * (pre k t.1 i + q)) (b12_482 t B i (pre k t.1 i + q) q) (steps (split12 (Led t) i) f (pre k t.1 i + q) ++ F) := by
  intro f
  induction f with
  | zero => intro q _ h0; omega
  | succ f ih =>
    intro q hq _
    have hp := pre_succ (k := k) t.1 i
    rw [steps_succ]
    refine t12_split h hB hb (by omega) rfl ?_
    by_cases hf : f = 0
    · subst hf; exact w12_turn1 h hB hb (by omega) (next.to (by omega) kp)
    · exact w12_turn0 h hB hb (by omega) ((ih (q + 1) (by omega) (by omega)).to (by omega) kp)

theorem tasks12 (h : Setup k d) : ∀ f i B, B = t.1.val + 148 * i → i + f = its k t.1 → 0 < f →
    Gone k d t 404 (4 + 3 * i + 2 * pre k t.1 i) (b12_404 t B i (pre k t.1 i)) (steps (task k t.1 (head12 k t.1 (Led t)) (split12 (Led t)) (fun _ => [])) f i) := by
  intro f
  induction f with
  | zero => intro i B _ _ h0; omega
  | succ f ih =>
    intro i B hB hi _
    have hc := h.cta t
    have hb : B < pairs k := by rw [hB]; exact (its_lt hc).1 (by omega)
    have hn := its_lt (k := k) (i := i + 1) hc
    have hp := pre_succ (k := k) t.1 i
    have tail : Gone k d t 396 (4 + 3 * (i + 1) + 2 * pre k t.1 (i + 1)) (b12_396 t B i (pre k t.1 (i + 1))) (steps (task k t.1 (head12 k t.1 (Led t)) (split12 (Led t)) (fun _ => [])) f (i + 1)) := by
      by_cases hf : f = 0
      · subst hf; exact w12_next1 h hB hb (by omega) (gone_exit h)
      · exact w12_next0 h hB hb (by omega) ((ih (i + 1) (B + 148) (by omega) (by omega) (by omega)).to rfl kp)
    rw [steps_task]
    refine t12_head h hB hb rfl ?_
    by_cases hs : sp k t.1 i = 0
    · rw [hs]; exact w12_has0 h hB hb hs (tail.to (by omega) kp)
    · exact w12_has1 h hB hb (by omega) ((splits12 h hB hb tail (sp k t.1 i) 0 (by omega) (by omega)).to (by omega) kp)

/-! ## Warp 14 -/

theorem t14_split (h : Setup k d) {B i j q : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hq : q < sp k t.1 i) (hm : m = 5 + 3 * (i + 1) + 5 * j) (cont : Gone k d t 789 (m + 5) (b14_789 t B i j q) F) :
    Gone k d t 714 m (b14_714 t B i j q) (split14 (Led t) i j ++ F) := by
  by_cases hE : Led t
  · exact w14_split1 h hE rfl (led_yes hE) hB hb hq hm (cont.sel kp)
  · exact w14_split0 h hE rfl (led_no hE) hB hb hq hm (cont.sel kp)
theorem t14_head (h : Setup k d) {B i j : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hm : m = 5 + 3 * i + 5 * pre k t.1 i) (cont : Gone k d t 707 (m + 3) (b14_707 t B i j) F) :
    Gone k d t 642 m (b14_642 t B i j) (head14 k t.1 (Led t) i ++ F) := by
  by_cases hE : Led t
  · exact w14_head1 h hE rfl (led_yes hE) hB hb hm (cont.sel kp)
  · exact w14_head0 h hE rfl (led_no hE) hB hb hm (cont.sel kp)

theorem splits14 (h : Setup k d) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (next : Gone k d t 634 (5 + 3 * (i + 1) + 5 * pre k t.1 (i + 1)) (b14_634 t B i (pre k t.1 (i + 1))) F) :
    ∀ f q, q + f = sp k t.1 i → 0 < f → Gone k d t 714 (5 + 3 * (i + 1) + 5 * (pre k t.1 i + q)) (b14_714 t B i (pre k t.1 i + q) q) (steps (split14 (Led t) i) f (pre k t.1 i + q) ++ F) := by
  intro f
  induction f with
  | zero => intro q _ h0; omega
  | succ f ih =>
    intro q hq _
    have hp := pre_succ (k := k) t.1 i
    rw [steps_succ]
    refine t14_split h hB hb (by omega) rfl ?_
    by_cases hf : f = 0
    · subst hf; exact w14_turn1 h hB hb (by omega) (next.to (by omega) kp)
    · exact w14_turn0 h hB hb (by omega) ((ih (q + 1) (by omega) (by omega)).to (by omega) kp)

theorem tasks14 (h : Setup k d) : ∀ f i B, B = t.1.val + 148 * i → i + f = its k t.1 → 0 < f →
    Gone k d t 642 (5 + 3 * i + 5 * pre k t.1 i) (b14_642 t B i (pre k t.1 i)) (steps (task k t.1 (head14 k t.1 (Led t)) (split14 (Led t)) (fun _ => [])) f i) := by
  intro f
  induction f with
  | zero => intro i B _ _ h0; omega
  | succ f ih =>
    intro i B hB hi _
    have hc := h.cta t
    have hb : B < pairs k := by rw [hB]; exact (its_lt hc).1 (by omega)
    have hn := its_lt (k := k) (i := i + 1) hc
    have hp := pre_succ (k := k) t.1 i
    have tail : Gone k d t 634 (5 + 3 * (i + 1) + 5 * pre k t.1 (i + 1)) (b14_634 t B i (pre k t.1 (i + 1))) (steps (task k t.1 (head14 k t.1 (Led t)) (split14 (Led t)) (fun _ => [])) f (i + 1)) := by
      by_cases hf : f = 0
      · subst hf; exact w14_next1 h hB hb (by omega) (gone_exit h)
      · exact w14_next0 h hB hb (by omega) ((ih (i + 1) (B + 148) (by omega) (by omega) (by omega)).to rfl kp)
    rw [steps_task]
    refine t14_head h hB hb rfl ?_
    by_cases hs : sp k t.1 i = 0
    · rw [hs]; exact w14_has0 h hB hb hs (tail.to (by omega) kp)
    · exact w14_has1 h hB hb (by omega) ((splits14 h hB hb tail (sp k t.1 i) 0 (by omega) (by omega)).to (by omega) kp)

/-! ## Warp 15 -/

theorem splits15 (h : Setup k d) {B i : Nat} (next : Gonv k d t 355 5 (b15_355 t B i (pre k t.1 (i + 1))) F) :
    ∀ f q, q + f = sp k t.1 i → 0 < f → Gonv k d t 241 5 (b15_241 t B i (pre k t.1 i + q) q) (steps (split15 i) f (pre k t.1 i + q) ++ F) := by
  intro f
  induction f with
  | zero => intro q _ h0; omega
  | succ f ih =>
    intro q hq _
    have hp := pre_succ (k := k) t.1 i
    rw [steps_succ]
    refine w15_split h rfl ?_
    by_cases hf : f = 0
    · subst hf; exact Gonv.sel (fun v => kp) (w15_turn1 (B := B) (i := i) (j := pre k t.1 i + q) h (by omega) (next.to rfl fun v => kp))
    · exact Gonv.sel (fun v => kp) (w15_turn0 (B := B) (i := i) (j := pre k t.1 i + q) h (by omega) ((ih (q + 1) (by omega) (by omega)).to rfl fun v => kp))

theorem tasks15 (h : Setup k d) : ∀ f i B, B = t.1.val + 148 * i → i + f = its k t.1 → 0 < f →
    Gonv k d t 182 5 (b15_182 t B i (pre k t.1 i)) (steps (task k t.1 (head15 k t.1) split15 (tail15 k t.1)) f i) := by
  intro f
  induction f with
  | zero => intro i B _ _ h0; omega
  | succ f ih =>
    intro i B hB hi _
    have hc := h.cta t
    have hb : B < pairs k := by rw [hB]; exact (its_lt hc).1 (by omega)
    have hn := its_lt (k := k) (i := i + 1) hc
    have hp := pre_succ (k := k) t.1 i
    have tail : Gonv k d t 355 5 (b15_355 t B i (pre k t.1 (i + 1))) (tail15 k t.1 i ++ steps (task k t.1 (head15 k t.1) split15 (tail15 k t.1)) f (i + 1)) := by
      by_cases hf : f = 0
      · subst hf; exact w15_next1 h hb rfl (by omega) ⟨_, fun _ _ => Go.exit (n := 0) h rfl rfl⟩
      · exact w15_next0 h hb rfl (by omega) ((ih (i + 1) (B + 148) (by omega) (by omega) (by omega)).to rfl fun v => kp)
    rw [steps_task]
    by_cases hs : sp k t.1 i = 0
    · refine w15_head0 h hB hb rfl hs ?_
      rw [hs]; exact tail.to rfl fun v => kp
    · exact w15_head1 h hB hb rfl (by omega) ((splits15 h tail (sp k t.1 i) 0 (by omega) (by omega)).to rfl fun v => kp)
end
end Lachesis.SparseScores.Pf.Trip
