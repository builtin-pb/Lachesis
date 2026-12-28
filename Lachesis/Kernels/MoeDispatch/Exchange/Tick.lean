import Kernels.MoeDispatch.Exchange.Clock

/-! # Each tick reads the previous one and adds two -/

namespace Lachesis.Dispatch.Exchange.Clock
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (K : Clock H)
  {i j r : Nat} {e w v : H.E}

include H in
private theorem start (hr : r < 8) : AllReduce.Starts S r 0 4 (2*C.before%2^32) := by
  intro b hb
  have init : S.init = C.init := by rw [H.contract.program]; rfl
  have base : (0+b)/4*4 = 0 := by omega
  have rem : (0+b)%4 = b := by omega
  rw [init,Calls.init,ite_eq_left hr,base,rem]
  simp [ready,Fin.ofNat,bits,pow_mul]

theorem advance (hr : r < 8) (hw : K.tick i r w) : H.X.wv w = .num (tag C.before (2*i+1)) := by
  induction i using Nat.strong_induction_on generalizing w with
  | ind i ih =>
    obtain ⟨t,e,p,k,q,m,v,x,idx,rd,wr,po⟩ := K.update hw
    have read : H.X.Reads e := by simp [Reads,acc?,rd,Op.reads]
    have nw : ¬H.X.Writes e := by simp [Writes,acc?,rd,Op.writes]
    have fp := H.heap_own rd (H.buffers_at t.1 hr).memory
    have et : H.X.thOf e = some t := by simp [thOf,rd]
    have later (j : Nat) (z : H.E) (le : i ≤ j) (hz : K.tick j r z) : H.X.Cause e z := by
      rcases le.eq_or_lt with rfl|lt
      · rw [K.once hz hw]
        exact H.ok.base_cause (CausalPo.ordinary po (by simp [tcgen05,rd]) (by simp [tcgen05,wr])).base
          (proxy_own rd) (proxy_own wr) (by rw [address_own rd,address_own wr]; rfl)
      obtain ⟨u,_,_,_,_,_,_,_,hu,_,wz,_⟩ := K.update hz
      obtain ⟨le,rank,prev⟩ := earlier hr lt idx hu
      exact H.stream_cause et (u := t) (t := u) (by simp [thOf,wz]) le rank prev
        (by simp [Plain,tcgen05,issueOf,wz]) (proxy_own wz)
    have value : H.X.rv e = .num ((2*C.before+2*i)%2^32) := by
      cases i with
      | zero =>
        refine AllReduce.globalBytes.read_init H.graph H.ok read fp (start (H:=H) hr) (Nat.mod_lt _ (by decide)) ?_
        intro l hl
        obtain ⟨z,rf⟩ := H.ok.wf.rf_total e l read (by rwa [In,fp])
        refine ⟨z,?_,rf⟩
        by_contra not_init
        obtain ⟨ws,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
        obtain ⟨j,hz⟩ := K.writes hr hl ws not_init hit
        exact H.ok.not_cause_rf rf (later j z (Nat.zero_le _) hz)
      | succ i =>
        have lt := Nat.lt_succ_self i
        have bound := H.contract.bound t.1
        obtain ⟨z,hz⟩ := K.finished (i := i) (by unfold launch at idx; omega) hr (by
          intro u hu
          obtain ⟨le,rank,prev⟩ := earlier hr lt hu idx
          exact H.stream_exit et le rank prev)
        obtain ⟨u,_,_,_,_,_,_,_,hu,_,wz,_⟩ := K.update hz
        obtain ⟨le,rank,prev⟩ := earlier hr lt hu idx
        have cause := H.stream_cause (a := z) (u := u) (by simp [thOf,wz]) et le rank prev
          (by simp [Plain,tcgen05,issueOf,rd]) (proxy_own rd)
        rw [K.received hr hz read fp (fun _ hit => K.full hr hz cause fp nw later hit read) (ih i lt hz)]
        unfold tag
        congr 1
    rw [rv,acc?,rd] at value
    change v = _ at value
    rw [wv,acc?,wr]
    change Val.num ((v.loaded 4 x+2)%2^32) = _
    rw [value,Val.loaded,tag]
    congr 1
    omega

end Lachesis.Dispatch.Exchange.Clock
#print axioms Lachesis.Dispatch.Exchange.Clock.advance
