import Kernels.MoeDispatch.Exchange.Phase
import Kernels.MoeDispatch.Launch.Bank

/-! # Concurrent reads by stage

The updater reads prepare's odd tag. Other threads can instead take the
new even tag. The relaxed GPU operations prevent a mix of the two.
-/

namespace Lachesis.Dispatch.Exchange.Clock
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (K : Clock H)
  {r j : Nat} {e w : H.E} {t : S.Thread} {q k v}

theorem atomic (hr : r < 8) (idx : t.1.val = launch j 4 r)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read (.strong .relaxed .gpu) .ret v⟩))
    (hw : K.tick (2*j+1) r w) : H.X.AtomicWith w e := by
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,ev,_⟩ := K.update hw
  rw [stage_at] at hu
  rw [show updateWrite (2*j+1) = .strong .relaxed .gpu by rw [updateWrite,ite_eq_right (by omega)]] at ev
  have same := hu.trans idx.symm
  have sw : H.X.scope? w = some .gpu := by simp [scope?,acc?,ev,Op.scope?]
  have se : H.X.scope? e = some .gpu := by simp [scope?,acc?,he,Op.scope?]
  have device : H.X.deviceOf w = H.X.deviceOf e := by rw [H.own_device ev,H.own_device he,same]
  refine MorallyStrong.atomic ⟨.inr ⟨by simp [ScopeIncludes,sw,device],
    by simp [ScopeIncludes,se,device]⟩,(proxy_own ev).trans (proxy_own he).symm,fun _ _ => ⟨?_,.inl ?_⟩⟩
  · intro l
    rw [In,In,(K.post hr hw).2.2.1,H.heap_own he (H.buffers_at t.1 hr).memory]
  · rw [address_own ev,address_own he,same]
    rfl

include K

theorem stage (hr : r < 8) (idx : t.1.val = launch j 4 r)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read (.strong .relaxed .gpu) .ret v⟩)) :
    v = .num (tag C.before (2*j)) ∨ v = .num (tag C.before (2*j+1)) := by
  have et : H.X.thOf e = some t := by simp [thOf,he]
  have before := Nat.lt_succ_self (2*j)
  have here := idx.trans (stage_at j r).symm
  have bound := H.contract.bound t.1
  obtain ⟨w,hw⟩ := K.finished (i := 2*j) (by unfold launch at idx; omega) hr (by
    intro u hu
    obtain ⟨le,rank,prev⟩ := earlier hr before hu here
    exact H.stream_exit et le rank prev)
  obtain ⟨u,_,_,_,_,_,_,_,hu,_,ev,_⟩ := K.update hw
  obtain ⟨le,rank,prev⟩ := earlier hr before hu here
  have cause := H.stream_cause (a := w) (u := u) (by simp [thOf,ev]) et le rank prev
    (by simp [Plain,tcgen05,issueOf,he]) (proxy_own he)
  have read : H.X.Reads e := by simp [Reads,acc?,he,Op.reads]
  have nw : ¬H.X.Writes e := by simp [Writes,acc?,he,Op.writes]
  have fp := H.heap_own he (H.buffers_at t.1 hr).memory
  have value : H.X.rv e = v := by rw [rv,acc?,he]; rfl
  have cases {p l} (rf : H.X.rf p l e) : p = w ∨ K.tick (2*j+1) r p := by
    obtain ⟨i,lo,hp⟩ := K.lower hr hw cause fp nw rf
    rcases lo.eq_or_lt with eq|lt
    · subst i
      exact .inl (K.once hp hw)
    rcases (show 2*j+1 ≤ i from lt).eq_or_lt with eq|gt
    · subst i
      exact .inr hp
    exact (H.ok.not_cause_rf rf (K.subsequent hr hp he (by unfold launch at idx; omega) (by unfold launch at idx; omega)
      (earlier hr gt here rfl).1)).elim
  rw [←value]
  by_cases updated : ∃ z l, H.X.rf z l e ∧ K.tick (2*j+1) r z
  · obtain ⟨z,l,rf,hz⟩ := updated
    right
    refine K.received hr hz read fp (H.ok.readsFrom rf (K.atomic hr idx he hz) ?_).2 (K.advance hr hz)
    intro p _ hit
    rcases cases hit with rfl | hp
    · exact .inr (.inr (K.co hr hw hz before))
    exact .inr (.inl (K.atomic hr idx he hp))
  left
  refine K.received hr hw read fp ?_ (K.advance hr hw)
  intro l hl
  obtain ⟨p,rf⟩ := H.ok.wf.rf_total _ _ read hl
  have eq := (cases rf).resolve_right (fun hp => updated ⟨p,l,rf,hp⟩)
  rwa [←eq]

theorem stage_bank (hr : r < 8) (idx : t.1.val = launch j 4 r)
    (he : H.X.ev e = .own t q k (.acc ⟨heapBytes t.1.val r 0 4,.read (.strong .relaxed .gpu) .ret v⟩))
    (x : Nat) : bank (v.loaded 4 x) = (C.before+j)%2 := by
  rcases K.stage hr idx he with h|h
  · rw [h,Val.loaded,Nat.mod_eq_of_lt (tag_lt _ _),tag,
      show 2*C.before+2*j+1 = 2*(C.before+j)+1 by omega,bank_odd]
  · rw [h,Val.loaded,Nat.mod_eq_of_lt (tag_lt _ _),tag,
      show 2*C.before+(2*j+1)+1 = 2*(C.before+j)+2 by omega,bank_even]

end Lachesis.Dispatch.Exchange.Clock
#print axioms Lachesis.Dispatch.Exchange.Clock.stage_bank
