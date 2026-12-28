import Kernels.MoeDispatch.Exchange.Update
import Kernels.MoeDispatch.Exchange.Phase
import Kernels.MoeDispatch.Prepare.Barrier

/-! # The leader's phase store before every clearing lane -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {j r u i k : Nat} {e : H.E}

theorem Prepares.prior (plans : Prepares H)
    (hr : r < 8) (idx : t.1.val = launch j 0 r)
    {P : H.Prefix t (fun _ => True)} (pa : P.Aligned) (p : Prepare.Plan P r u)
    {x} (ev : H.X.ev e = .own t (t,i) k x) (lt : Prepare.joinAt (entry t.1.val) u < i)
    (te : H.X.tcgen05 e = false) :
    ∃ w, Tick H j r w ∧ H.X.BasePath w e := by
  let lead : S.Thread := ⟨t.1,t.2.1,⟨0,(H.admits t.1).launchable.2.1⟩⟩
  have zero : lead.2.1.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
    (H.prepare_dims t (by unfold launch at idx; omega)).1)
  obtain ⟨Q,qa,⟨q⟩⟩ := plans (t:=lead) hr idx rfl
  have barrier := Prepare.meeting_at p (lt.trans (pa.seen ev))
  have crossed := H.barIndex_lt t barrier lt
  obtain ⟨a,arr,_,path⟩ := H.prior_arrival (t:=lead) (r:=0) ev rfl rfl (by omega) te
  obtain ⟨n,_,at_,_,_,ha⟩ := H.bar_arrival t arr
  have le : Prepare.joinAt (entry lead.1.val) 0 ≤ n :=
    le_of_not_gt fun hn => Prepare.before q (qa.seen ha) hn at_
  have early : entry lead.1.val+17 < n := by
    simp [Prepare.joinAt,Site.prepareBarrier] at le ⊢
    omega
  obtain ⟨w,hw,po⟩ := previous qa ha early (prepare_word q)
  refine ⟨w,⟨lead,idx,zero,rfl,_,hw⟩,?_⟩
  exact (CausalPo.ordinary po (by simp [tcgen05,hw]) (by simp [tcgen05,ha])).base.trans path

theorem prepare_phase (cov : TickCoverage H)
    (plans : Prepares H) (hr : r < 8) (idx : t.1.val = launch j 0 r)
    {P : H.Prefix t (fun _ => True)} (pa : P.Aligned) (p : Prepare.Plan P r u)
    {v} (he : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val r 0 4,.read .weak .ret v⟩))
    (lt : Prepare.joinAt (entry t.1.val) u < i) :
    v = .num (tag C.before (2*j+1)) := by
  obtain ⟨w,hw,path⟩ := plans.prior hr idx pa p he lt (by simp [tcgen05,he])
  exact (plans.clock cov).prepare hr idx he ⟨w,⟨hr,hw⟩,path⟩

end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.prepare_phase
