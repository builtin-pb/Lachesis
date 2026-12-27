import Kernels.MoeDispatch.Finish.Clock
import Kernels.MoeDispatch.Finish.Winner

/-! # Reading the dispatch exchange events from a selected walk -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Finish Exchange

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {t u : S.Thread} {w e : H.E} {j s r : Nat}

theorem posts (K : Clock H) (hw : D.Sent j s r w) :
    ∃ t : S.Thread, ∃ q k, t.1.val = grid (2*j+0) s ∧
      H.X.ev w = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity (2*j+0) s) 4,
        .write (.strong (mode (2*j+0)) .sys) (tag C.before (2*j+0))⟩) := by
  obtain ⟨hs,hr,t,hk,idx,rfl,yes,hw⟩ := hw
  obtain rfl : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold Dispatch.launch at idx; omega
  let p := D.plan t hk
  have pa := D.aligned t hk
  have ev := hw.action pa (p.signal_word hr yes)
  rw [p.flag_value K pa hs idx (by omega) yes ev (by unfold p; omega),Nat.mod_eq_of_lt (tag_lt _ _)] at ev
  simp only [Nat.add_zero,dispatch,dispatch_offset,mode,show 2*(t.1.val/48)%2 = 0 by omega,ite_true]
  exact ⟨t,_,_,idx,ev⟩

theorem polls (K : Clock H) (he : D.Polled j s r e) :
    ∃ t : S.Thread, ∃ q k v, t.1.val = grid (2*j+0) r ∧
      H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r (offset C.capacity (2*j+0) s) 4,
        .read (.strong .relaxed .sys) (.wait (.cmp .ne 32 true (tag C.before (2*j+0)) true)) v⟩) := by
  obtain ⟨hs,hr,t,hk,idx,rfl,yes,he⟩ := he
  obtain rfl : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  obtain rfl : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  let p := D.plan t hk
  have pa := D.aligned t hk
  have ev := he.action pa (p.poll_word hs yes)
  rw [p.flag_value K pa hr idx (by omega) yes ev (by unfold p; omega)] at ev
  simp only [Nat.add_zero,dispatch,dispatch_offset]
  exact ⟨t,_,_,_,idx,ev⟩

theorem released (hw : D.Sent j s r w) : ∃ f, Released H f w := by
  obtain ⟨hs,hr,t,hk,idx,rfl,yes,y,ev⟩ := hw
  obtain rfl : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold Dispatch.launch at idx; omega
  let p := D.plan t hk
  obtain ⟨f,hf,po⟩ := previous (D.aligned t hk) ev (i:=postAt p.triggerAt
    (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val+4) (k:=0)
    (x:=.fence (.thread .release .sys)) (by unfold p; omega)
    (by rw [Send.Plan.triggerAt,release_at p.post.path (by omega) yes]; rfl)
  exact ⟨f,t,_,_,hf,po⟩

theorem winner_of_post {hk : t.1.val/8%6 = 1}
    (hs : s < 8) (idx : t.1.val = Dispatch.launch j 1 s)
    (hu : t.2.2.val < 8) (yes : (D.plan t hk).last.bid.chosen)
    (hw : AtStep H t (postAt (D.plan t hk).triggerAt (C.rows j s) t.2.2.val+13) 0 w) :
    D.Winner j s t.2.1.val := by
  obtain ⟨_,ev⟩ := hw
  exact (D.won (hk:=hk) hs idx (by omega) ev
    ((count_after _ _ _).trans ((post_after _ _ _).trans (Nat.lt_add_of_pos_right (by decide))))).mp yes

theorem Election.sent_once (E : D.Election) (hw : D.Sent j s r w)
    (he : D.Sent j s r e) : w = e := by
  obtain ⟨hs,hr,t,hk,idx,lane,yes,aw⟩ := hw
  obtain ⟨_,_,u,hu,id',lane',yes',ae⟩ := he
  have hj : j < C.count := by
    have := H.contract.bound t.1
    unfold Dispatch.launch at idx
    omega
  rw [← lane] at aw
  rw [← lane'] at ae
  have wx := winner_of_post (hk:=hk) hs idx (lane.trans_lt hr) yes aw
  have wy := winner_of_post (hk:=hu) hs id' (lane'.trans_lt hr) yes' ae
  obtain rfl := AllReduce.thread_ext (t:=t) (u:=u) (idx.trans id'.symm) (E.unique hj hs wx wy) (lane.trans lane'.symm)
  subst r
  obtain rfl : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold Dispatch.launch at idx; omega
  exact aw.once ae (D.aligned t hk) ((D.plan t hk).signal_word hr yes)

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.Election.sent_once
