import Kernels.MoeDispatch.Meet.Early
import Kernels.MoeDispatch.Prepare.Trace
import Kernels.MoeDispatch.Expert.Trace
import Kernels.MoeDispatch.Sanitize.Trace
import Kernels.MoeDispatch.Stage.Trace

/-! # The four local launches

Preparation uses a single barrier. The other three have no meetings.
For a stalled execution the first refused meeting is already absent
from its executed events. For a complete execution we count the sites. -/

namespace Lachesis.Dispatch
open Front

namespace History
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def Ready (H : History S C) : Prop :=
  (∀ t, H.Present t) ∨ (∀ (t : S.Thread) (allow : Record → Prop)
    (P : H.Prefix t allow), P.Accepts)

theorem Ready.align (R : H.Ready) (P : H.Prefix t (fun _ => True)) {sites : Meet.Sites}
    (plans : ∀ u : S.Thread, u.1.val = t.1.val →
      ∀ Q : H.Prefix u (fun _ => True), Meet.Scheduled sites (fun _ => True) Q) : P.Aligned := by
  rcases R with present|accept
  · have eq := Meet.unrestricted present P (fun _ _ _ => id) plans trivial
    apply P.aligned checks_none _ P.agrees_none
    intro l x a hr
    exact ((List.getElem?_eq_some_iff.mp hr).1.ne eq).elim
  · exact P.aligned checks_none (accept _ _ P) P.agrees_none

theorem Ready.local_aligned (R : H.Ready) (P : H.Prefix t (fun _ => True))
    (hd : t.1.val/8%6 ≠ 1) (hc : t.1.val/8%6 ≠ 5) : P.Aligned := by
  apply R.align P (sites := fun _ _ _ => Site.prepareBarrier)
  intro u eq Q
  have stage : u.1.val/8%6 = 0 ∨ u.1.val/8%6 = 2 ∨ u.1.val/8%6 = 3 ∨ u.1.val/8%6 = 4 := by omega
  rcases stage with h|h|h|h
  · obtain ⟨p⟩ := Prepare.trace Q h
    apply Meet.complete p.walk
    intro j hj
    obtain rfl : j = 0 := by omega
    have pos := p.walk.path.record (k := Prepare.joinAt (entry u.1.val) u.2.2.val)
      (r := barrier (S := S) u 0 Site.prepareBarrier p.meeting)
      (by simp [Prepare.actions])
    exact ⟨_,pos.2.1,Meet.barrier_slot pos.2.2 rfl⟩
  · obtain ⟨p⟩ := Sanitize.trace Q h
    exact Meet.complete p.walk (by intro j hj; omega)
  · obtain ⟨p⟩ := Expert.trace Q h
    exact Meet.complete p.walk (by intro j hj; omega)
  · obtain ⟨p⟩ := Stage.trace Q h
    exact Meet.complete p.walk (by intro j hj; omega)

end History
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Ready.local_aligned
