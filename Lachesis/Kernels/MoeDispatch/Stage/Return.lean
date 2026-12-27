import Kernels.MoeDispatch.Stage.Value
import Kernels.MoeDispatch.Stage.Trace
import Kernels.MoeDispatch.Launch.Writer
import Kernels.MoeDispatch.Launch.Ticket
import Kernels.MoeDispatch.Exchange.Handoff

/-! # Producing each requested return byte

The announcement of combine implies an exit of every producer. In the
direct case the analytical vector number selects an expert thread. In
the staged case the same number selects a block, a lane and a pass.
-/

namespace Lachesis.Dispatch
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} {F : Flags H}
    {j q r s b a w : Nat} {n : Nat → Nat} {e : H.E}
    (U : Fences F) (K : Exchange.Clock H) (W : Expert.Private H)
    (plansE : ∀ t : S.Thread, t.1.val/8%6 = 3 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (plansT : ∀ t : S.Thread, t.1.val/8%6 = 4 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (counts : CountReads H j q n)

include U in
theorem Exchange.Fences.return_exit {u : S.Thread}
    (hq : q < 8) (hr : r < 8) (heard : Heard F (2*j+1) q r e)
    (owner : u.1.val = launch j 3 q ∨ u.1.val = launch j 4 q) :
    ∃ z k f, H.X.ev f = .own u z k .exit := by
  obtain ⟨_,_,poll,_⟩ := heard
  obtain ⟨a,ha,_⟩ := F.answer hq hr poll
  obtain ⟨f,t,_,_,ev,past,po⟩ := U.combine ha
  obtain ⟨v,_,_,at_,he⟩ := F.posts ha
  obtain rfl : t = v := by simpa [thOf,ev,he] using po_thread po
  rw [Exchange.combine] at at_
  unfold launch at at_ owner
  exact H.grid_exit (t := t) (by simp [thOf,ev]) past (by omega) (by omega)

include U K W plansE plansT counts in
theorem Stage.return_store (hj : j < C.count) (hq : q < 8) (hr : r < 8)
    (hs : s < n r) (ha : a < 896) (hw : w < 4) (hb : b < 4)
    (heard : Heard F (2*j+1) q r e) :
    let off := returnRow C j r s + 16*a + w*4 + b
    ∃ f, ¬H.X.IsInit f ∧ H.X.launchAt f = launch j (if C.direct j q then 3 else 4) q ∧
      puts H.X f q (At.contributions C.capacity+off) (C.data (localMem j q 4) off).val := by
  let v := 896*(r*C.slots j+s)+a
  have live := (ticket_row hr (hs.trans_le (counts.bound _ hr))).1
  have hv : v < 896*(8*C.slots j) := by unfold v; omega
  change ∃ f, ¬H.X.IsInit f ∧ H.X.launchAt f = _ ∧ puts _ f q _ _
  rw [show returnRow C j r s + 16*a + w*4 + b = 16*v + 4*w + b by unfold returnRow rowBytes v; omega]
  cases dir : C.direct j q with
  | true =>
    obtain ⟨t,idx,where_⟩ := H.contract.expert_lane hj hq hv
    have end_ := U.return_exit hq hr heard (.inl idx)
    have hk : t.1.val/8%6 = 3 := by unfold launch at idx; omega
    have ct : t.1.val/48 = j := by unfold launch at idx; omega
    have rt : t.1.val%8 = q := by unfold launch at idx; omega
    obtain ⟨P,pa⟩ := plansE t hk
    obtain ⟨p⟩ := Expert.trace P hk
    rw [ct,rt,dir,where_] at p
    obtain ⟨f,ev⟩ := p.sent pa end_ hw
    simp only [ite_true] at ev
    have val := p.origin hk pa ev hw (W.supplied (H.contract.bound t.1) (Nat.mod_lt _ (by decide))) b hb
    rw [ct,rt] at val
    refine ⟨f,not_init_own ev,(H.own_launch ev).trans idx,?_⟩
    rw [← val,← Nat.add_assoc,← Nat.add_assoc]
    exact History.put_word hq hb ev
  | false =>
    obtain ⟨t,idx,g,hg,where_⟩ := H.contract.stage_lane hj hq dir hv
    have end_ := U.return_exit hq hr heard (.inr idx)
    have hk : t.1.val/8%6 = 4 := by unfold launch at idx; omega
    have ct : t.1.val/48 = j := by unfold launch at idx; omega
    have rt : t.1.val%8 = q := by unfold launch at idx; omega
    have tid := (H.stage_dims t hk).2
    have row : t.2.1.val = r*C.slots j+s := by
      unfold rowBytes v at where_
      split at hg <;> omega
    obtain ⟨P,pa⟩ := plansT t hk
    obtain ⟨p⟩ := Stage.trace P hk
    rw [ct,rt,dir] at p
    have used := counts.copy K hq pa end_ hr idx p row hs
    obtain ⟨f,ev⟩ := p.sent pa end_ rfl used hg hw
    have val := p.origin W plansE hq idx dir pa used hg hw ev b hb
    rw [where_] at val ev
    refine ⟨f,not_init_own ev,(H.own_launch ev).trans idx,?_⟩
    rw [← val,← Nat.add_assoc,← Nat.add_assoc]
    exact History.put_word hq hb ev

end Lachesis.Dispatch
