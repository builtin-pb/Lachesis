import Kernels.FA4Causal.WalkStart
import Kernels.FA4Causal.Walk13
import Kernels.FA4Causal.Walk14
import Kernels.FA4Causal.Walk12
import Kernels.FA4Causal.Walk0
import Kernels.FA4Causal.Walk8

/-! # Every thread does what its trace says, whatever its reads return -/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {d : KDecoded} {q : Call} {t : Thread k} {W : World}

theorem follows (h : Setup k d q) (hW : W.Lawful k q t.1) : Sim k d q t (enough q + 400) (env k d t).start (prog k q t.1 W (wp t) (ln t)) := by
  have hw := h.wp_lt t
  unfold prog before
  rw [mets_append]
  simp only [List.append_assoc]
  refine walk_start h hW ?_
  generalize mets (start W (wp t) (ln t)) = m
  rcases show wp t < 8 ∨ (8 ≤ wp t ∧ wp t < 12) ∨ wp t = 12 ∨ wp t = 13 ∨ wp t = 14 ∨ wp t = 15 by omega with e | e | e | e | e | e
  · have := walk0 (m := m) h hW e
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step0 k q t.1 W (wp t) (ln t)) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_left e]
    rw [e1]; unfold fin entry
    simpa [e, show ¬13 < wp t by omega, show ¬wp t = 12 by omega, show ¬wp t = 13 by omega] using this
  · have := walk8 (m := m) h hW e
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step8 k q t.1 W (wp t) (ln t)) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_right (by omega), ite_eq_left e.2]
    rw [e1]; unfold fin entry
    simpa [show ¬wp t < 8 by omega, e.2, show ¬13 < wp t by omega, show ¬wp t = 12 by omega, show ¬wp t = 13 by omega, show ¬wp t = 0 by omega] using this
  · have := walk12 (m := m) h hW e
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step12 k q t.1 W (wp t) (ln t)) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
    rw [e1]; unfold fin entry; simpa [e] using this
  · have := walk13 (m := m) h hW e
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step13 k q t.1 W) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
    rw [e1]; unfold fin entry; simpa [e, mets] using this
  · have := walk14 (m := m) h hW e
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step14 k q t.1 W (wp t) (ln t)) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left e]
    rw [e1]; unfold fin entry; simpa [e, mets] using this
  · have := walk15 (m := m) h hW e
    have e1 : ∀ T j m, run (step k q t.1 W (wp t) (ln t)) T j m = run (step15 W) T j m := by
      intro T j m; congr 1; funext a b; unfold step; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e1]; unfold fin entry; simpa [e, mets] using this

end Lachesis.FA4Causal
