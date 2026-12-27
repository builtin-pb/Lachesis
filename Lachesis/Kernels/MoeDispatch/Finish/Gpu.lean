import Kernels.MoeDispatch.Finish.Pass
import Kernels.MoeDispatch.Finish.Warp
import Kernels.MoeDispatch.Finish.Winner

/-! # The winning lane's GPU acquire reaches every count publisher -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Finish

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {e : H.E} {i j r k : Nat} {x : Ev Location}

theorem acquire_before (D : H.Sends) {hk : t.1.val/8%6 = 1} (hr : r < 8)
    (idx : t.1.val = Dispatch.launch j 1 r) (hu : t.2.2.val < 32)
    (yes : (D.plan t hk).last.bid.chosen)
    (he : H.X.ev e = .own t (t,i) k x)
    (after : passAt (D.plan t hk).triggerAt (C.rows j r) t.2.2.val < i)
    (plain : H.X.tcgen05 e = false := by simp [tcgen05, *]) :
    D.Winner j r t.2.1.val ∧ ∃ u : S.Thread, ∃ h gpu,
      (u.1.val = Dispatch.launch j 1 r ∧ u.2.1.val = t.2.1.val ∧ u.2.2.val = 0) ∧
      H.X.ev gpu = .own u (u,shuffleAt (D.plan u h).triggerAt (C.rows j r) 0+5) 0
        (.fence (.thread .acquire .gpu)) ∧ H.X.BasePath gpu e := by
  have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  have dim : C.rows (t.1.val/48) (t.1.val%8) = C.rows j r := by rw [call,rank]
  have earlier : shuffleAt (D.plan t hk).triggerAt (C.rows j r) t.2.2.val < i := by
    unfold passAt at after
    omega
  refine ⟨(D.won (hk:=hk) hr idx hu he earlier).mp yes,?_⟩
  rw [← dim] at after
  let p := D.plan t hk
  obtain ⟨w,wait,po⟩ := Exchange.previous (D.aligned t hk) he after (pass_wait p hk hu yes)
  obtain ⟨u,a,b,sm,y,o,ins,eq,cta,warp,rem,arr,off⟩ := H.lane_joined wait 0
  have h : u.1.val/8%6 = 1 := by rw [eq,hk]
  have lane : u.2.2.val = 0 := by change u.2.2.val%32 = 0 at rem; omega
  have small : u.2.2.val < 32 := by omega
  have loc :
      (S.prog.env t).meet full (Send.beforeDone (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val+1) =
      (S.prog.env u).meet full (Send.beforeDone (C.rows (u.1.val/48) (u.1.val%8)) u.2.2.val+1) := by
    simp [History.meet,eq,cta,warp,Send.beforeDone,Send.firstMeet,hu,small]
  let q := D.plan u h
  have arr' := arr
  rw [loc] at arr' off
  obtain ⟨wins,where_,rfl⟩ := pass_info q (D.aligned u h) small arr' off
  obtain ⟨g,hg,ga⟩ := pass_gpu q (D.aligned u h) lane wins arr' where_ (by simp [tcgen05,arr])
  have aw := H.warp_path eq cta arr wait
  have we := (CausalPo.ordinary po (by simp [tcgen05,wait]) plain).base
  refine ⟨u,h,g,⟨eq.trans idx,cta,lane⟩,?_,ga.trans (aw.trans we)⟩
  have n : C.rows (u.1.val/48) (u.1.val%8) = C.rows j r := by rw [eq,dim]
  rw [← n]
  exact hg

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.acquire_before
