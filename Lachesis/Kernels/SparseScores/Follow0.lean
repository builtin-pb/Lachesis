import Kernels.SparseScores.FollowA

/-! # Warps 0 to 11 do what their traces say -/

namespace Lachesis.SparseScores.Pf.Trip
open Front Flow

section
variable {k : KLaunch} {d : KDecoded} {t : Thread k} {m M gg : Nat} {F : List Entry} {w B i P q j : Nat}

/-- A score, or none: the two ways through the lines that compare the key with the row's. -/
theorem scored {b : (Nat → Nat) → (Nat → Nat) → Regs} {pc x n K : Nat} (hB : B = t.1.val + 148 * i) (hK : keyOf k t.1 w (ln t) i j = K)
    (yes : first k (rowOf k B x) ≤ K ∧ K < last k (rowOf k B x) → Gonf k d t pc m b (⟨1, gg + n, M, .put (cellOf k t.1 w (ln t) i j x)⟩ :: F)) (no : ¬(first k (rowOf k B x) ≤ K ∧ K < last k (rowOf k B x)) → Gonf k d t pc m b F) :
    Gonf k d t pc m b (score k t.1 w gg n M (ln t) i j x ++ F) := by
  subst hB hK
  unfold score
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem key_is (hB : B = t.1.val + 148 * i) (hj : j = pre k t.1 i + q) : keyOf k t.1 w (ln t) i j = 32 * w + ln t + lo k B + 384 * q := by
  subst hB hj; unfold keyOf; omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- Two splits. -/
theorem pair0 (h : Setup k d) (hw : wp t = w) (hw12 : w < 12) (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hq : q + 1 < sp k t.1 i) (he : q % 2 = 0) (hj : j = pre k t.1 i + q) (hP : P = j % 2) (hm : m = 4 + 16 * j)
    (cont : Gonf k d t 1567 (m + 32) (b0_1567 t w B i P q) F) : Gonf k d t 1076 m (b0_1076 t w B i P q) (split0 k t.1 w (ln t) i j ++ (split0 k t.1 w (ln t) i (j + 1) ++ F)) := by
  have c0 : copyOf k t.1 i j = 0 := by unfold copyOf; simp only; rw [ite_eq_right (by omega)]; omega
  have c1 : copyOf k t.1 i (j + 1) = 1 := by unfold copyOf; simp only; rw [ite_eq_right (by omega)]; omega
  have k0 := key_is (k := k) (t := t) (w := w) hB hj
  have k1 := key_is (k := k) (t := t) (w := w) (j := j + 1) (q := q + 1) hB (by omega)
  have k1' : keyOf k t.1 w (ln t) i (j + 1) = 32 * w + ln t + lo k B + 384 * q + 384 := by omega
  have hq' : q < sp k t.1 i := by omega
  rw [split0_eq, split0_eq, c0, c1]
  let g0 := 128 * sj i j
  let g1 := 128 * sj i (j + 1)
  have s8 : Gonf k d t 1557 (m + 32) (b0_1557 t w B i P q) (score k t.1 w g1 22 (4 + 16 * (j + 1) + 16) (ln t) i (j + 1) 1 ++ F) :=
    scored hB k1' (fun hk => p1t_1 h hw hw12 hB hb hq (by omega) k1' hk (cont.sel fun _ _ => kp)) fun hk => p1t_0 h hw hw12 hB hb hq (M := m + 32) (gg := g1) rfl k1' hk (cont.sel fun _ _ => kp)
  have s7 := p1B h hw hw12 hB hb hq' (j := j) (gg := g1) (M := 4 + 16 * (j + 1)) (m := m + 24) (by omega) (s8.sel fun _ _ => kp)
  have s6 : Gonf k d t 1435 (m + 24) (b0_1435 t w B i P q) (score k t.1 w g1 10 (4 + 16 * (j + 1) + 8) (ln t) i (j + 1) 0 ++ _) :=
    scored hB k1' (fun hk => p1s_1 h hw hw12 hB hb hq (by omega) k1' hk (s7.sel fun _ _ => kp)) fun hk => p1s_0 h hw hw12 hB hb hq (M := m + 24) (gg := g1) rfl k1' hk (s7.sel fun _ _ => kp)
  have s5 := p1A h hw hw12 hB hb hq' (j := j + 1) (gg := g1) (M := 4 + 16 * (j + 1)) (m := m + 16) (P := P) (by omega) ⟨by omega, by omega⟩ (s6.sel fun _ _ => kp)
  have s4 : Gonf k d t 1313 (m + 16) (b0_1313 t w B i P q) (score k t.1 w g0 22 (4 + 16 * j + 16) (ln t) i j 1 ++ _) :=
    scored hB k0 (fun hk => p0t_1 h hw hw12 hB hb hq' (by omega) k0 hk (s5.sel fun _ _ => kp)) fun hk => p0t_0 h hw hw12 hB hb hq' (M := m + 16) (gg := g0) rfl k0 hk (s5.sel fun _ _ => kp)
  have s3 := p0B h hw hw12 hB hb hq' (j := j) (gg := g0) (M := 4 + 16 * j) (m := m + 8) (by omega) (s4.sel fun _ _ => kp)
  have s2 : Gonf k d t 1192 (m + 8) (b0_1192 t w B i P q) (score k t.1 w g0 10 (4 + 16 * j + 8) (ln t) i j 0 ++ _) :=
    scored hB k0 (fun hk => p0s_1 h hw hw12 hB hb hq' (by omega) k0 hk (s3.sel fun _ _ => kp)) fun hk => p0s_0 h hw hw12 hB hb hq' (M := m + 8) (gg := g0) rfl k0 hk (s3.sel fun _ _ => kp)
  exact p0A h hw hw12 hB hb hq' hm hP (s2.sel fun _ _ => kp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The last of an odd number of splits. -/
theorem last0 (h : Setup k d) (hw : wp t = w) (hw12 : w < 12) (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (hq : q + 1 = sp k t.1 i) (he : q % 2 = 0) (hj : j = pre k t.1 i + q) (hP : P = j % 2) (hm : m = 4 + 16 * j)
    (cont : Gonf k d t 1827 (m + 16) (b0_1827 t w B i (1 - P)) F) : Gonf k d t 1578 m (b0_1578 t w B i P q) (split0 k t.1 w (ln t) i j ++ F) := by
  have c0 : copyOf k t.1 i j = 2 := by unfold copyOf; simp only; rw [ite_eq_left (by omega)]
  have k0 := key_is (k := k) (t := t) (w := w) hB hj
  have hq' : q < sp k t.1 i := by omega
  rw [split0_eq, c0]
  let g0 := 128 * sj i j
  have s4 : Gonf k d t 1817 (m + 16) (b0_1817 t w B i (1 - P) q) (score k t.1 w g0 22 (4 + 16 * j + 16) (ln t) i j 1 ++ _) :=
    scored hB k0 (fun hk => p2t_1 h hw hw12 hB hb hq' (by omega) k0 hk (cont.sel fun _ _ => kp)) fun hk => p2t_0 h hw hw12 hB hb hq' (M := m + 16) (gg := g0) rfl k0 hk (cont.sel fun _ _ => kp)
  have s3 := p2B h hw hw12 hB hb hq' (j := j) (gg := g0) (M := 4 + 16 * j) (m := m + 8) (P := P) (by omega) (by omega) (s4.sel fun _ _ => kp)
  have s2 : Gonf k d t 1694 (m + 8) (b0_1694 t w B i P q) (score k t.1 w g0 10 (4 + 16 * j + 8) (ln t) i j 0 ++ _) :=
    scored hB k0 (fun hk => p2s_1 h hw hw12 hB hb hq' (by omega) k0 hk (s3.sel fun _ _ => kp)) fun hk => p2s_0 h hw hw12 hB hb hq' (M := m + 8) (gg := g0) rfl k0 hk (s3.sel fun _ _ => kp)
  exact p2A h hw hw12 hB hb hq' hm hP (s2.sel fun _ _ => kp)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- The splits of a task, two by two, from an even one on. -/
theorem splits0 (h : Setup k d) (hw : wp t = w) (hw12 : w < 12) (hB : B = t.1.val + 148 * i) (hb : B < pairs k) (next : Gonf k d t 1827 (4 + 16 * pre k t.1 (i + 1)) (b0_1827 t w B i (pre k t.1 (i + 1) % 2)) F) :
    ∀ f q, q + 2 * f + sp k t.1 i % 2 = sp k t.1 i → 0 < f → Gonf k d t 1076 (4 + 16 * (pre k t.1 i + q)) (b0_1076 t w B i ((pre k t.1 i + q) % 2) q) (steps (split0 k t.1 w (ln t) i) (2 * f + sp k t.1 i % 2) (pre k t.1 i + q) ++ F) := by
  intro f
  induction f with
  | zero => intro q _ h0; omega
  | succ f ih =>
    intro q hq _
    have hp := pre_succ (k := k) t.1 i
    have he : q % 2 = 0 := by omega
    rw [show 2 * (f + 1) + sp k t.1 i % 2 = (2 * f + sp k t.1 i % 2 + 1) + 1 by omega, steps_succ, steps_succ]
    refine pair0 h hw hw12 hB hb (by omega) he rfl rfl rfl ?_
    by_cases hf : f = 0
    · subst hf
      rcases Nat.mod_two_eq_zero_or_one (sp k t.1 i) with h2 | h2
      · rw [h2]; exact (p1_turn2 h hw hw12 hB hb he (by omega) ((next.to (by omega) fun _ _ => kp))).to rfl fun _ _ => kp
      · rw [h2]
        refine (p1_turn1 (P := (pre k t.1 i + q) % 2) h hw hw12 hB hb he (by omega) (Gonf.sel (fun _ _ => kp) (b' := b0_1578 t w B i ((pre k t.1 i + q) % 2) (q + 2)) ?_)).to rfl fun _ _ => kp
        change Gonf k d t 1578 _ _ (split0 k t.1 w (ln t) i (pre k t.1 i + q + 1 + 1) ++ [] ++ F)
        rw [List.append_nil]
        exact last0 h hw hw12 hB hb (q := q + 2) (j := pre k t.1 i + q + 1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (next.to (by omega) fun _ _ => kp)
    · refine (p1_turn0 (P := (pre k t.1 i + q) % 2) h hw hw12 hB hb he (by omega) ?_).to rfl fun _ _ => kp
      exact (ih (q + 2) (by omega) (by omega)).to (by omega) fun _ _ => kp

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem tasks0 (h : Setup k d) (hw : wp t = w) (hw12 : w < 12) (fin : Gone k d t 1838 (4 + 16 * pre k t.1 (its k t.1)) [(17, w)] F) : ∀ f i B, B = t.1.val + 148 * i → i + f = its k t.1 → 0 < f →
    Gonf k d t 827 (4 + 16 * pre k t.1 i) (b0_827 t w B i (pre k t.1 i % 2)) (steps (task k t.1 (head0 k t.1) (split0 k t.1 w (ln t)) (tail0 k t.1)) f i ++ F) := by
  intro f
  induction f with
  | zero => intro i B _ _ h0; omega
  | succ f ih =>
    intro i B hB hi _
    have hc := h.cta t
    have hb : B < pairs k := by rw [hB]; exact (its_lt hc).1 (by omega)
    have hn := its_lt (k := k) (i := i + 1) hc
    have hp := pre_succ (k := k) t.1 i
    have tail : Gonf k d t 1827 (4 + 16 * pre k t.1 (i + 1)) (b0_1827 t w B i (pre k t.1 (i + 1) % 2)) (tail0 k t.1 i ++ (steps (task k t.1 (head0 k t.1) (split0 k t.1 w (ln t)) (tail0 k t.1)) f (i + 1) ++ F)) := by
      by_cases hf : f = 0
      · subst hf
        obtain ⟨n, c⟩ := fin
        have e : i + 1 = its k t.1 := by omega
        rw [← e] at c
        exact w0_next1 h hw hw12 hB hb rfl (by omega) ⟨n, fun _ _ => c⟩
      · exact w0_next0 h hw hw12 hB hb rfl (by omega) ((ih (i + 1) (B + 148) (by omega) (by omega) (by omega)).to rfl fun _ _ => kp)
    rw [steps_task]
    simp only [List.append_assoc]
    refine w0_head h hw hw12 hB hb rfl (Gonf.sel (fun _ _ => kp) (b' := b0_1051 t w B i (pre k t.1 i % 2)) ?_)
    rcases (by omega : sp k t.1 i = 0 ∨ sp k t.1 i = 1 ∨ 1 < sp k t.1 i) with hs | hs | hs
    · rw [hs]; exact w0_has0 h hw hw12 hB hb (by omega) hs (tail.to (by omega) fun _ _ => kp)
    · rw [hs]
      refine w0_has1 h hw hw12 hB hb (by omega) hs (Gonf.sel (fun _ _ => kp) (b' := b0_1578 t w B i (pre k t.1 i % 2) 0) ?_)
      change Gonf k d t 1578 _ _ (split0 k t.1 w (ln t) i (pre k t.1 i) ++ [] ++ _)
      rw [List.append_nil]
      exact last0 h hw hw12 hB hb (q := 0) (j := pre k t.1 i) (by omega) (by omega) rfl rfl rfl (tail.to (by omega) fun _ _ => kp)
    · refine w0_has2 h hw hw12 hB hb (by omega) hs ?_
      have := splits0 h hw hw12 hB hb tail (sp k t.1 i / 2) 0 (by omega) (by omega)
      rw [show 2 * (sp k t.1 i / 2) + sp k t.1 i % 2 = sp k t.1 i by omega] at this
      exact this.to rfl fun _ _ => kp

theorem fin_ok (h : Setup k d) (hw12 : w < 12) : Gone k d t 1838 m [(17, w)] (fin0 w m) := by
  have e : fin0 w m = fin0 w m ++ [] := (List.append_nil _).symm
  rw [e]
  by_cases h0 : w = 0
  · subst h0; exact w0_fin1 h (gone_exit h)
  · exact w0_fin0 h hw12 h0 (gone_exit h)
end
end Lachesis.SparseScores.Pf.Trip
