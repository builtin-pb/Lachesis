import Kernels.TopkMask.PostEvents
import Kernels.TopkMask.LaneGroups

/-! # Counter increments in one thread

A mark belongs either to a signal followed by a poll, or to the final
returning increment. Even for a prefix the same event cannot have
two phase numbers and two marks cannot occupy the same phase. -/

namespace Lachesis.TopkMask.History.Trace
open Front Exec
set_option Elab.async false
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t} {F : T.Finish}
  {i j u v m n : Nat} {e f : H.E}

def finishPhase (T : H.Trace t) := Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count

theorem small (T : H.Trace t) : 3*(T.finishPhase+1) ≤ 318 := by
  have := Radix.meetings_le (Sites.ordinary S.launches[t.1].ℓ (t.2.1.val/3)) T.seq.count
  have := T.rows_bound
  unfold finishPhase Sites.phase
  omega

theorem phase_pos (T : H.Trace t) (h : m < T.finishPhase) :
    ∃ i < T.seq.count, ∃ u < Sites.signals S.launches[t.1].ℓ (t.2.1.val/3) i,
      Sites.phase S.launches[t.1].ℓ (t.2.1.val/3) i + u = m :=
  Sites.prior _ _ h

theorem Post.same_phase (a : Post T i u) (b : Post T j v) (eq : a.index = b.index) :
    a.phase = b.phase := by
  rcases Nat.lt_trichotomy a.phase b.phase with h|h|h
  · have := a.earlier b h; omega
  · exact h
  · have := b.earlier a h; omega

inductive Stamp (F : T.Finish) : Nat → H.E → Prop where
  | row {i u : Nat} {e : H.E} (p : Post T i u) (event : p.Marked e) : Stamp F p.phase e
  | exit {e : H.E} (lead : t.2.2.val = 0)
      (event : H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+2)) 0 F.markEvent) :
      Stamp F T.finishPhase e

namespace Stamp

theorem leader (h : Stamp F m e) : t.2.2.val = 0 := by
  cases h with
  | row p _ => exact p.lead
  | exit lead _ => exact lead

theorem bound (h : Stamp F m e) : m ≤ T.finishPhase := by
  cases h with
  | row p _ => exact p.before_exit.le
  | exit => exact le_rfl

theorem mark (h : Stamp F m e) : H.X.fp e = counter (t.2.1.val/3) ∧
    ∃ ret, H.Mark (stateWord t 3080) e t ret := by
  cases h with
  | row p he =>
    unfold Post.Marked Post.markEvent at he
    exact ⟨state_fp he,_,_,_,_,he⟩
  | exit _ he =>
    unfold Finish.markEvent at he
    exact ⟨state_fp he,_,_,_,_,he⟩

theorem issuer (h : Stamp F m e) : H.X.thOf e = some t := by
  obtain ⟨_,_,_,_,_,he⟩ := h.mark
  rw [thOf,he]

theorem final (h : Stamp F T.finishPhase e) :
    H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+2)) 0 F.markEvent := by
  generalize eq : T.finishPhase = n at h
  cases h with
  | row p _ => exact (p.before_exit.ne eq.symm).elim
  | exit _ he => exact he

theorem same (h : Stamp F m e) (g : Stamp F n e) : m = n := by
  cases h with
  | row a ha =>
    unfold Post.Marked at ha
    cases g with
    | row b hb =>
      unfold Post.Marked at hb
      have pos := (Event.own.inj (ha.symm.trans hb)).2.1
      exact a.same_phase b (Nat.add_right_cancel (T.path.inc.injective (congrArg Prod.snd pos)))
    | exit _ hb =>
      rw [ha] at hb
      cases (Event.own.inj hb).2.2.2
  | exit _ ha =>
    cases g with
    | row b hb =>
      unfold Post.Marked at hb
      rw [ha] at hb
      cases (Event.own.inj hb).2.2.2
    | exit => rfl

theorem once (h : Stamp F m e) (g : Stamp F n f) (eq : m = n) : e = f := by
  cases h with
  | row a ha =>
    cases g with
    | row b hb =>
      have hi := (a.mark_at ha).1
      unfold Post.Marked at ha hb
      rw [←a.unique b eq] at hb
      exact H.one_event (T.get hi a.second) rfl ha hb
    | exit => exact (a.before_exit.ne eq).elim
  | exit lead ha =>
    cases g with
    | row b _ => exact (b.before_exit.ne eq.symm).elim
    | exit _ hb =>
      have hi := (T.exact_at (y := F.markEvent) ha (T.reset_get (F.mark_get lead)) rfl).1
      exact H.one_event (T.get hi (T.reset_get (F.mark_get lead))) rfl ha hb

theorem previous (h : Stamp F m e) (pos : m ≠ 0) :
    ∃ i u, ∃ p : Post T i u, p.phase = m-1 ∧ ∃ r, p.Polled r ∧ H.X.po r e := by
  obtain ⟨j,live,v,hv,eq⟩ := T.phase_pos (m := m-1) (by have := h.bound; omega)
  cases h with
  | @row i u e' a ha =>
    have le : j ≤ i := by
      by_contra! lt
      have step := Sites.phase_across a.valid lt
      unfold Post.phase at *
      omega
    have known : T.Knows (j+1) := fun b hb => a.known b (by omega)
    obtain ⟨p⟩ := known.post a.lead live hv
    have lt : p.index+3 < a.index := p.earlier a (by change p.phase < a.phase; rw [show p.phase = a.phase-1 from eq]; omega)
    exact ⟨_,_,p,eq,p.poll_before ha (a.mark_at ha).1 (by omega)⟩
  | exit lead he =>
    have seen := (T.exact_at (y := F.markEvent) he (T.reset_get (F.mark_get lead)) rfl).1
    have all := T.before_reset he seen
    have known : T.Knows (j+1) := fun b hb => all b (by omega)
    obtain ⟨p⟩ := known.post lead live hv
    have := p.precedes all
    exact ⟨_,_,p,eq,p.poll_before he seen (by omega)⟩

end Stamp
end Lachesis.TopkMask.History.Trace
#print axioms Lachesis.TopkMask.History.Trace.Stamp.previous
