import Kernels.SparseScores.Follow0

/-! # Every thread does what its trace says, whatever its reads return -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded}

theorem starts (h : Setup k d) (t : Thread k) : At (env k d t).start 0 0 [(0, t.1.val), (1, t.2.val), (2, ln t)] := by
  refine ⟨rfl, rfl, fun x v hx => ?_, trivial⟩
  rw [h.initial t]
  rcases x with _ | _ | _ | x
  · exact hx
  · exact hx
  · exact hx
  · have e : ((x + 1 + 1 + 1 == 0) = false) ∧ ((x + 1 + 1 + 1 == 1) = false) ∧ ((x + 1 + 1 + 1 == 2) = false) := ⟨by simp, by simp, by simp⟩
    simp [List.lookup_cons, e.1, e.2.1, e.2.2] at hx

theorem prog12 {c w l : Nat} {e : Prop} [Decidable e] (hw : w = 12) : prog k c w e l = start 12 e ++ steps (task k c (head12 k c e) (split12 e) (fun _ => [])) (its k c) 0 := by subst hw; exact List.append_nil _
theorem prog13 {c w l : Nat} {e : Prop} [Decidable e] (hw : w = 13) : prog k c w e l = start 13 e ++ steps (task k c (fun _ => []) (split13 e) (fun _ => [])) (its k c) 0 := by subst hw; exact List.append_nil _
theorem prog14 {c w l : Nat} {e : Prop} [Decidable e] (hw : w = 14) : prog k c w e l = start 14 e ++ steps (task k c (head14 k c e) (split14 e) (fun _ => [])) (its k c) 0 := by subst hw; exact List.append_nil _
theorem prog15 {c w l : Nat} {e : Prop} [Decidable e] (hw : w = 15) : prog k c w e l = start 15 e ++ steps (fun i => only e (task k c (head15 k c) split15 (tail15 k c) i)) (its k c) 0 := by subst hw; exact List.append_nil _

/-- **Every thread makes the records of its plan**, as long as what it hears is right. -/
theorem _root_.Lachesis.SparseScores.Pf.follows (h : Setup k d) (t : Thread k) : ∃ n, Sim k d t n (env k d t).start (plan t) := by
  have hc := h.cta t
  have hi := its_lt (k := k) (i := 0) hc
  have hwp := h.wp_lt t
  have p0 : pre k t.1 0 = 0 := rfl
  suffices key : Gone k d t 0 0 [(0, t.1.val), (1, t.2.val), (2, ln t)] (plan t) by
    obtain ⟨n, c⟩ := key; exact ⟨n, c _ (starts h t)⟩
  have hb : t.1.val < pairs k ∨ pairs k ≤ t.1.val := by omega
  rcases (by omega : wp t < 12 ∨ wp t = 12 ∨ wp t = 13 ∨ wp t = 14 ∨ wp t = 15) with hw | hw | hw | hw | hw
  · have e : plan t = start (wp t) (Led t) ++ (steps (task k t.1 (head0 k t.1) (split0 k t.1 (wp t) (ln t)) (tail0 k t.1)) (its k t.1) 0 ++ fin0 (wp t) (4 + 16 * pre k t.1 (its k t.1))) := by
      unfold plan prog job; simp only [hw, ↓reduceIte, List.append_assoc]
    rw [e]
    rcases hb with hb | hb
    · obtain ⟨n, c⟩ := tasks0 h rfl hw (fin_ok h hw) (its k t.1) 0 t.1.val (by omega) (by omega) (by omega)
      exact s0_1 h rfl hw rfl hb (Gone.to (b' := b0_827 t (wp t) t.1.val 0 (pre k t.1 0 % 2) (fun _ => 0) (fun _ => 0)) ⟨n, c _ _⟩ (by omega) kp)
    · rw [show its k t.1 = 0 by omega]
      exact s0_0 h rfl hw rfl hb ((fin_ok h hw).to (by omega) kp)
  · have e : plan t = start 12 (Led t) ++ steps (task k t.1 (head12 k t.1 (Led t)) (split12 (Led t)) (fun _ => [])) (its k t.1) 0 := by
      exact prog12 hw
    rw [e]
    rcases hb with hb | hb
    · exact s12_1 h hw rfl hb ((tasks12 h (its k t.1) 0 t.1.val (by omega) (by omega) (by omega)).to (by omega) kp)
    · rw [show its k t.1 = 0 by omega]; exact s12_0 h hw rfl hb (gone_exit h)
  · have e : plan t = start 13 (Led t) ++ steps (task k t.1 (fun _ => []) (split13 (Led t)) (fun _ => [])) (its k t.1) 0 := by
      exact prog13 hw
    rw [e]
    by_cases hE : Led t
    · rcases hb with hb | hb
      · exact s13e_1 h hE rfl (led_yes hE) hw rfl hb ((tasks13 h (its k t.1) 0 t.1.val (by omega) (by omega) (by omega)).to (by omega) kp)
      · rw [show its k t.1 = 0 by omega]; exact s13e_0 h hE rfl (led_yes hE) hw rfl hb (gone_exit h)
    · rcases hb with hb | hb
      · exact s13n_1 h hE rfl (led_no hE) hw rfl hb ((tasks13 h (its k t.1) 0 t.1.val (by omega) (by omega) (by omega)).to (by omega) kp)
      · rw [show its k t.1 = 0 by omega]; exact s13n_0 h hE rfl (led_no hE) hw rfl hb (gone_exit h)
  · have e : plan t = start 14 (Led t) ++ steps (task k t.1 (head14 k t.1 (Led t)) (split14 (Led t)) (fun _ => [])) (its k t.1) 0 := by
      exact prog14 hw
    rw [e]
    rcases hb with hb | hb
    · exact s14_1 h hw rfl hb ((tasks14 h (its k t.1) 0 t.1.val (by omega) (by omega) (by omega)).to (by omega) kp)
    · rw [show its k t.1 = 0 by omega]; exact s14_0 h hw rfl hb (gone_exit h)
  · have e : plan t = start 15 (Led t) ++ steps (fun i => only (Led t) (task k t.1 (head15 k t.1) split15 (tail15 k t.1) i)) (its k t.1) 0 := by
      exact prog15 hw
    rw [e]
    by_cases hE : Led t
    · have e2 : (fun i => only (Led t) (task k t.1 (head15 k t.1) split15 (tail15 k t.1) i)) = task k t.1 (head15 k t.1) split15 (tail15 k t.1) := funext fun i => ite_eq_left hE
      rw [e2]
      rcases hb with hb | hb
      · exact s15e_1 h rfl (led_yes hE) hw rfl hb ((tasks15 h (its k t.1) 0 t.1.val (by omega) (by omega) (by omega)).to (by omega) fun v => kp)
      · rw [show its k t.1 = 0 by omega]; exact s15e_0 h hE rfl (led_yes hE) hw rfl hb (gone_exit h)
    · have e2 : ∀ f g, steps (fun i => only (Led t) (task k t.1 (head15 k t.1) split15 (tail15 k t.1) i)) f g = [] := fun f => by
        induction f with
        | zero => intro g; rfl
        | succ f ih => intro g; change only (Led t) _ ++ _ = _; rw [ih, only, ite_eq_right hE]; rfl
      rw [e2]
      exact s15n h hE rfl (led_no hE) hw rfl (gone_exit h)
end
#print axioms Lachesis.SparseScores.Pf.follows
end Lachesis.SparseScores.Pf.Trip
