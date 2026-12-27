import Kernels.DeepSeekRouter.Sync.PrivateStep
import Kernels.DeepSeekRouter.Producer.Permit
import Proofs.Kit.Facts

/-! # A source of the private read precedes it in the same issuing trace

One byte suffices, regardless of word alignment or whether the remaining
bytes came from this writer. Program order rules out a later write. No
producer instruction issues both an ordinary read and a local write. -/

namespace Lachesis.Router.History
open Front Exec

variable {gate : Gate} {S : Launches} {A B : Launched} (H : History gate S A B)
    {t u : S.Thread} {e f : H.E} {a : Access Location Empty .thread}
    {i j k n b : Nat} {name : String} {v : Val}

private theorem private_shape (ev : H.X.ev e = .own u (u,i) k (.acc a))
    (hit : H.X.In e (some t.1.val,.byte name (some (t.2.1.val,some t.2.2.val)) b)) :
    u = t ∧ H.X.proxy e = .generic ∧ H.X.address e = some 0 ∧
      ∀ {r}, (H.runs u)[i]? = some r → H.X.Writes e → PrivatePlace.NoRead r := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some t.1.val,.byte name (some (t.2.1.val,some t.2.2.val)) b) := inferInstance
  have raw : (some t.1.val,Loc.byte name (some (t.2.1.val,some t.2.2.val)) b) ∈ a.fp :=
    lone.mem.mp (by rwa [In,fp_own ev] at hit)
  obtain ⟨m,l,hk,h⟩ := H.own ev
  obtain rfl : i = m := (Prod.mk.inj hk).2
  obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨hw,hp,hno⟩ := (PrivatePlace.record H hr st (List.mem_of_getElem? hs) a
    (List.mem_of_getElem? hx)).local_byte raw
  obtain ⟨ho,ha⟩ := hw.owner (t:=t) raw
  refine ⟨ho,?_,?_,?_⟩
  · rw [proxy,ev]
    cases a with
    | mk ls op => cases op <;> first | rfl | exact (hp _ rfl).elim
  · rw [address,ev]
    exact ha
  · intro r' hr' wr
    cases hr.symm.trans hr'
    exact hno (by simpa [Writes,acc?,ev] using wr)

theorem local_owner (ev : H.X.ev e = .own u (u,i) k (.acc a))
    (hit : H.X.In e (some t.1.val,.byte name (some (t.2.1.val,some t.2.2.val)) b)) :
    u = t ∧ H.X.proxy e = .generic ∧ H.X.address e = some 0 := by
  obtain ⟨h,p,d,-⟩ := H.private_shape ev hit
  exact ⟨h,p,d⟩

theorem local_earlier (ev : H.X.ev e = .own u (u,i) k (.acc a))
    (rd : H.X.ev f = .own t (t,j) 0 (.acc ⟨Producer.localWord (S:=S) t n,.read .weak .ret v⟩))
    (rf : H.X.rf e (some t.1.val,.byte name (some (t.2.1.val,some t.2.2.val)) b) f) :
    i < j := by
  obtain ⟨wr,_,hit,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨eq,hp,ha,hn⟩ := H.private_shape (t:=t) ev hit
  subst u
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · exact h
  · obtain ⟨m,l,hk,h⟩ := H.own rd
    obtain rfl : i = m := (Prod.mk.inj hk).2
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hs
    exact (hn hr wr st (List.mem_of_getElem? hs) _ _ (List.mem_of_getElem? hx)).elim
  · apply (H.ok.not_cause_rf rf _).elim
    refine H.ok.po_acc_cause (H.po rd ev (.inl h)) rd ev (by rw [proxy,rd]) hp ?_
    rw [ha,address,rd]
    rfl

end Lachesis.Router.History

#print axioms Lachesis.Router.History.local_owner
#print axioms Lachesis.Router.History.local_earlier
