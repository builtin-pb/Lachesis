import Kernels.MoeDispatch.Meet.Early
import Kernels.MoeDispatch.Prepare.Trace
import Kernels.MoeDispatch.Expert.Trace
import Kernels.MoeDispatch.Sanitize.Trace
import Kernels.MoeDispatch.Stage.Trace

/-! # The four local launches

Preparation always meets once. Staging meets once when copying.
For a stalled execution the first refused meeting is already absent
from its executed events. For a complete execution we count the sites. -/

namespace Lachesis.Dispatch
open Front

namespace History
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}

def Ready (H : History S C) : Prop :=
  (∀ t, H.Present t) ∨ (∀ (t : S.Thread) (allow : Record → Prop)
    (P : H.Prefix t allow), P.Accepts)

theorem Ready.align (R : H.Ready) {allow : S.Thread → Record → Prop}
    (check : ∀ u : S.Thread, Checks (fun r => Router.PairSupplied (S:=S) u.1 r → allow u r))
    (agrees : ∀ u : S.Thread, ∀ Q : H.Prefix u (allow u), Q.Agrees)
    (P : H.Prefix t (allow t)) {sites : Meet.Sites}
    (plans : ∀ u : S.Thread, u.1.val = t.1.val →
      ∀ Q : H.Prefix u (allow u), Meet.Scheduled sites (fun _ => True) Q) : P.Aligned := by
  classical
  refine P.aligned (check t) ?_ (agrees t P)
  rcases R with present|accept
  · let A := Function.update (fun u => Classical.choice (H.of_issued u (allow u))) t P
    have eq := Meet.full (sites:=sites) (cap:=fun _ => True) (allow:=allow) A present
      check (fun u => agrees u (A u)) t.1.val (fun _ _ _ => id)
      (fun u hu => plans u hu (A u)) _ t rfl rfl trivial
    rw [show A t = P from Function.update_self ..] at eq
    intro l x a hr
    exact ((List.getElem?_eq_some_iff.mp hr).1.ne eq).elim
  exact accept _ _ P

theorem Ready.local_aligned (R : H.Ready) (P : H.Prefix t (fun _ => True))
    (hd : t.1.val/8%6 ≠ 1) (hc : t.1.val/8%6 ≠ 5) : P.Aligned := by
  apply R.align (allow:=fun _ _ => True) (fun _ => checks_none.guard)
    (fun _ Q => Q.agrees_none) P (sites := fun _ _ _ =>
    if t.1.val/8%6 = 4 then Site.stageBarrier else Site.prepareBarrier)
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
    exact ⟨_,pos.2.1,Meet.barrier_slot pos.2.2 (by rw [← eq,h]; rfl)⟩
  · obtain ⟨p⟩ := Sanitize.trace Q h
    exact Meet.complete p.walk (by intro j hj; omega)
  · obtain ⟨p⟩ := Expert.trace Q h
    exact Meet.complete p.walk (by intro j hj; omega)
  · obtain ⟨p⟩ := Stage.trace Q h
    apply Meet.complete p.walk
    intro j hj
    split at hj
    · omega
    next nd =>
      obtain rfl : j = 0 := by omega
      have pos := p.walk.path.record
        (k := Stage.joinAt (entry u.1.val) u.2.1.val u.2.2.val (C.slots (u.1.val/48)) p.count)
        (r := barrier (S := S) u 0 Site.stageBarrier p.meeting)
        (by simp [Stage.actions,nd])
      exact ⟨_,pos.2.1,Meet.barrier_slot pos.2.2 (by rw [← eq,h]; rfl)⟩

end History
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Ready.local_aligned
