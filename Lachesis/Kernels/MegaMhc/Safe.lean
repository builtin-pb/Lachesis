import Kernels.MegaMhc.Lines
import Kernels.MegaMhc.Unstopped

/-! # The stream runs to its end

No thread comes to a line that it cannot do (`Ways.can`), and none waits for good (`Ways.no_stop`). -/

namespace Lachesis.MegaMhc
open Front Flow Exec
variable {S : Launches}

/-- Where a thread is after what it issued, it has ended or its next line has a step. -/
theorem Run.steps_on (X : Run S) (u : Threads S) (z : State) (hz : Lachesis.Run (S.prog.env u) (S.prog.env u).start (X.all u) z) (hh : X.Here u (X.all u).length) : Exited (S.prog.env u) z ∨ ∃ r y, Valid (S.prog.env u) z r y := by
  classical
  obtain ⟨st, h0, h1, h2⟩ := tape_of (Run.run_issues hz)
  let sts := fun v => if h : v = u then st else X.guide.st v
  have hu : sts u = st := by simp [sts]
  let W := X.waysAt sts fun v => by
    by_cases h : v = u
    · subst h; rw [hu]; exact ⟨h0, h2 _ _⟩
    · simp only [sts, dite_eq_right h]; exact X.guide.tape v
  have hW : W.st u = st := hu
  subst h1
  rw [← hW]
  rcases Nat.lt_or_ge (W.st u (X.all u).length).pc (S.prog.env u).code.length with hl | hl
  swap
  · exact .inl (List.getElem?_eq_none hl)
  have hp := W.paid u _ le_rfl hh
  obtain ⟨j, x, o, hx, ho, he⟩ := W.find_at u le_rfl hl hp
  rw [he] at hp hl ⊢
  refine .inr ?_
  rcases (W.leg u hx (m := o) (by omega) hp).goes o (Nat.zero_le _) ho le_rfl (by omega) hl with ⟨it, hit, rfl, I⟩ | h
  · exact Ways.can hx hit I hl
  · exact h

/-- **The stream never hangs.** -/
theorem no_hang (h : Hosted S) : ¬S.prog.Hangs := fun hh => by
  obtain ⟨X, κ, st⟩ := _root_.Lachesis.MegaMhc.stopped_of h (fun X _ u z hz hh => X.steps_on u z hz hh) hh
  exact X.ways.no_stop X.tells st
end Lachesis.MegaMhc
