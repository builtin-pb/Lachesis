import Kernels.TopkMask.SignalTime
import Kernels.TopkMask.Reached
import Kernels.TopkMask.LaneFlag
import Kernels.TopkMask.Terminal

/-! # The number of meetings before the reset

A covered meeting inside a row cannot pass the end of that row.
Only k's before the current event are used. A thread into the reset
has already read every k. From there it needs two or three meetings.
-/

namespace Lachesis.TopkMask
open Front Exec Lane
variable {S : Launches} {H : History S} {t u : S.Thread}
  {i j k n pc : Nat} {r : Record} {e : H.E} {x : Ev (Option Nat × Loc)}

namespace History.Trace

noncomputable def limitMeet (T : H.Trace t) :=
  Sites.base S.launches[t.1].ℓ (t.2.1.val/3) T.seq.count

theorem same_limit (T : H.Trace t) (U : H.Trace u)
    (hl : t.1 = u.1) (hg : t.2.1.val/3 = u.2.1.val/3) :
    T.limitMeet = U.limitMeet := by
  have len := T.same_rows U hl hg
  unfold limitMeet
  rw [len,hg]
  exact congrArg (fun j : Fin S.launches.length =>
    Sites.base S.launches[j].ℓ (u.2.1.val/3) U.seq.count) hl

variable (T : H.Trace t)

theorem reset_time (hj : T.seq.endPos + j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos (T.seq.endPos+j)) k x) :
    count (H.runs t) (T.path.pos (T.seq.endPos+j)) =
      T.limitMeet + weight (T.seq.done.take j) := by
  have lim := T.counters le_rfl fun a ha =>
    T.earlier_limit he hj ha (lt_of_lt_of_le (T.seq.k_lt ha)
      (Nat.le_add_right T.seq.endPos j))
  rw [T.counted hj he,T.exit_weight,lim.2]
  rfl

theorem meet_before_reset (hj : j < T.path.count)
    (he : H.X.ev e = .own t (t,T.path.pos j) k x)
    (hit : T.seq.full[j]? = some (pc,r)) (ex : exchanges r) :
    count (H.runs t) (T.path.pos j) < T.limitMeet ∨
      ∃ n, j = T.seq.endPos + n := by
  rcases T.seq.position hit with h|⟨_,_,_,h⟩|⟨a,ha,n,rfl,hn⟩|⟨n,hn,_⟩
  · obtain ⟨l,o,y,k,d,ho⟩ := ex
    have := Lane.mem_flat ho
    rcases Entry.first_mem t h with ⟨_,_,rfl⟩|⟨_,_,_,rfl⟩ <;>
      simp [paramRecord] at this
  · obtain ⟨l,o,y,k,d,ho⟩ := ex
    have := Lane.mem_flat ho
    rcases h with par|eq
    · obtain ⟨_,_,_,rfl⟩ := Entry.argument_mem t par
      simp [paramRecord] at this
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [kRecord] at this
  · left
    have lt := (List.getElem?_eq_some_iff.mp hn).1
    obtain ⟨lim,eq⟩ := T.work_time ha lt.le hj he
    have h := weight.take_mono (T.seq.atRow a).actions
      (show n+1 ≤ (T.seq.atRow a).actions.length from lt)
    dsimp only at h
    rw [weight.next hn,ite_eq_left ex,List.take_length,weight.turn (T.seq.turn ha),
        (T.value ha lim).2] at h
    rw [T.counted hj he,eq]
    unfold limitMeet
    apply lt_of_lt_of_le _ ((Sites.growing _ _).monotone (show a+1 ≤ T.seq.count from ha))
    have valid := T.seq.valid_at ha
    unfold assigned at valid
    rw [Sites.base,Sites.width,ite_eq_left valid]
    omega
  · exact .inr ⟨n,hn⟩

end History.Trace

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.History.Trace.meet_before_reset
