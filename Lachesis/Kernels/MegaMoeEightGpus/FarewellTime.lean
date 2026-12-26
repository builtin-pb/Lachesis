import Kernels.MegaMoeEightGpus.BarX
import Kernels.MegaMoeEightGpus.ToldB

/-! # What a barrier's wait has waited for

As `World.bar_cross`, but in time too, which the ranks' words ask for (`Ranks/Ways`): what is behind a meeting has waited for all that the threads before it had waited for, and for their own acquiring waits. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

variable {k : Job} {C : Calls} {W : World k C}
namespace World

theorem before_time {a b : W.E} (h : W.H.Before a b) : W.H.InTime a b := Relation.TransGen.mono (fun _ _ h => h.imp_right .inl) _ _ h

/-- An acquiring wait holds its thread's later events. -/
theorem wait_holds {q e : W.E} {t : Thread k} {i i' j j' : Nat} {y : Ev Loc} {l : List Loc} {sc : Scope} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j (.acc ⟨l, .read (.strong .acquire sc) (.wait c) v⟩)) (h : W.H.ev e = .own t (t, i') j' y) (hlt : i < i' ∨ i = i' ∧ j < j') : W.H.Enables q e :=
  .inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks, Op.mapR]), po hq h hlt, .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq, Op.mapR])⟩

/-- An acquiring wait that has returned. -/
def _root_.Lachesis.MegaMoeEightGpus.HasWaited (y : Ev Loc) : Prop := ∃ l sc c v, y = .acc ⟨l, .read (.strong .acquire sc) (.wait c) v⟩

/-- **Across a named barrier**: what comes before its thread's arrival at a phase comes before what is behind that phase, in time as well; and whoever is behind has waited for an acquiring wait before it. -/
theorem bar_ahead {b : Fin 16} {t u : Thread k} {e1 e2 : W.E} {i1 j1 i2 j2 : Nat} {y1 y2 : Ev Loc} (h1 : W.H.ev e1 = .own u (u, i1) j1 y1) (h2 : W.H.ev e2 = .own t (t, i2) j2 y2) (hc : u.1.val = t.1.val) (hu : wp u ∈ barW b) (ht : wp t ∈ barW b)
    (hn : W.pc u i1 ∉ barLs b) (hlt : cntL (barLs b) (W.st u) i1 < cntL (barLs b) (W.st t) i2) (c1 : W.H.tcgen05 e1 = false) (c2 : W.H.tcgen05 e2 = false) :
    W.H.Ahead e1 e2 ∧ (HasWaited y1 → W.H.Prior e1 e2) := by
  obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (show cntL (barLs b) (W.st t) i2 ≠ 0 by omega)
  obtain ⟨i', g1, u0, v0, a0, q, g2, g3, g4⟩ := bar_back h2 ht hn'
  obtain ⟨iu, v, a, f1, f2, f3, f4, f5, f6, f7⟩ := bar_heard g4 (show cntL (barLs b) (W.st u) i1 < n + 1 by omega) hc hu
  have hi : i1 < iu := by
    rcases Nat.lt_trichotomy i1 iu with h | h | h
    · exact h
    · subst h; exact absurd f3 hn
    · have := cntL_mono (L := barLs b) (st := W.st u) (show iu + 1 ≤ i1 from h)
      have f3 : (W.st u iu).pc ∈ barLs b := f3
      simp only [cntL, f3, ite_true] at this; omega
  have aq := before_time f6
  have qe := wait_holds g3 h2 (.inl g1)
  have rw_ : W.H.Writes a ∧ W.H.Reads a := ⟨by simp [Exec.Writes, Exec.acc?, f5, Op.writes, Op.mapR], by simp [Exec.Reads, Exec.acc?, f5, Op.reads, Op.mapR]⟩
  refine ⟨⟨bar_cross h1 h2 hc hu ht hn hlt c1 c2, fun v hv => ?_⟩, ?_⟩
  · exact ⟨q, .inr ((hv.po W.X.po_trans (po h1 f5 (.inl hi)) rw_).later.trans aq), .inl qe⟩
  · rintro ⟨l, sc, c, v, rfl⟩
    exact ⟨q, .inr (.head (.inl (wait_holds h1 f5 (.inl hi))) aq), .inl qe⟩
end World
end Lachesis.MegaMoeEightGpus
