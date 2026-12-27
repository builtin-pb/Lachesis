import Kernels.MoeDispatch.Area.Combine
import Kernels.MoeDispatch.Area.Dispatch
import Kernels.MoeDispatch.Area.Local
import Kernels.MoeDispatch.Prepare.Access
import Kernels.MoeDispatch.Sanitize.Access
import Kernels.MoeDispatch.Expert.Access
import Kernels.MoeDispatch.Stage.Access

/-! # Case split of a writer across all six launches -/

namespace Lachesis.Dispatch.History
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} (R : H.Ready)
    {m b i k : Nat} {e : H.E}
include R

theorem Ready.plans {s : Nat} (hd : s ≠ 1) (hc : s ≠ 5) (t : S.Thread)
    (hk : t.1.val/8%6=s) : ∃ P : H.Prefix t (fun _ => True), P.Aligned := by
  obtain ⟨P⟩ := H.of_issued t (fun _ => True)
  exact ⟨P,R.local_aligned P (by omega) (by omega)⟩

theorem Ready.prepares : H.Covers 0 (Prepare.Access H) :=
  Prepare.covers H (R.plans (by decide) (by decide))

theorem Ready.sanitizes : H.Covers 2 (Sanitize.Access H) :=
  Sanitize.covers H (R.plans (by decide) (by decide))

theorem Ready.experts : H.Covers 3 (Expert.Access H) :=
  Expert.covers H (R.plans (by decide) (by decide))

theorem Ready.stages : H.Covers 4 (Stage.Access H) :=
  Stage.covers H (R.plans (by decide) (by decide))

namespace Sends
variable (D : H.Sends)

theorem store (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte m b)) :
    D.Store m b e (Area.atByte C.capacity m b) := by
  obtain ⟨t,i,k,g⟩ := H.byte_event ni hit
  have h := Nat.mod_lt (t.1.val/8) (by decide : 0 < 6)
  generalize h' : t.1.val/8%6=s at h
  interval_cases s
  · exact D.prepare_store wr hit h' (R.prepares h' g)
  · exact D.dispatch_store wr hit h' g
  · exact D.sanitize_store wr hit h' (R.sanitizes h' g)
  · exact D.expert_store wr hit h' (R.experts h' g)
  · exact D.stage_store wr hit h' (R.stages h' g)
  · exact D.combine_store R wr hit h' g

theorem by_area {z : Area} (tag : Area.atByte C.capacity m b=z)
    (wr : H.X.Writes e) (ni : ¬H.X.IsInit e) (hit : H.X.In e (byte m b)) : D.Store m b e z :=
  tag ▸ D.store R wr ni hit

end Sends
end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.Sends.store
