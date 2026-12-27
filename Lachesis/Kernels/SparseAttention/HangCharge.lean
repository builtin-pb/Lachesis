import Kernels.SparseAttention.HangAllocRecord

/-! # Recovering the unique issuing lane for every allocator instruction -/

namespace Lachesis.SparseAttention.History
open Front Warp Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {i : Nat} {r : Rec} {o : Offer} {ins : Offers}

private theorem at_grant (hr : (H.runs t)[i]? = some r) (past : H.Past t i)
    (hw : wp t = 2) (m : (H.st t i).meets = 2)
    (hx : MeetR r (.meet t.1 (wp t) full (H.st t i).meets) o ins)
    (contact : Contact r) : ln t = 0 ∧ Charge H t r := by
  obtain ⟨j,le,hc⟩ := H.reserve t hw hr hx past m.ge
  obtain ⟨l,x,_,_,_,cnt,hl,node,_⟩ := hc.seek le hr (meet_visible hx)
  have eq := node.2.2.2.1
  have offer : MeetR x.recd (.meet t.1 (wp t) full 2)
      ⟨118,Nat.pair 512 (adr 229648)⟩ x.told.ins := by
    rw [eq]; exact ⟨0,0,Tree.meetRecord_offer ..⟩
  obtain rfl := H.once hr hl hx offer (m.trans cnt.symm)
  obtain rfl := Option.some.inj (hr.symm.trans hl)
  rw [eq] at contact ⊢
  unfold Tree.meetRecord at contact ⊢
  split
  · rename_i ok
    rw [ite_eq_left ok] at contact
    by_cases zero : ln t = 0
    · exact ⟨zero,.grant hw x.told x.pick (node.2.2.2.2 zero).2⟩
    rcases contact with h|h
    · exact (h ⟨by simp [Tree.met,Tree.allocTail,zero],by simp⟩).elim
    · simp [Tree.met,Tree.allocTail,zero] at h

  · rename_i bad
    rw [ite_eq_right bad] at contact
    rcases contact with h|h
    · exact (h ⟨by simp,by simp⟩).elim
    · simp at h

theorem charge (hr : (H.runs t)[i]? = some r) (past : H.Past t i)
    (contact : Contact r) (takes_ : takes (line (H.st t i).pc).2 = true) :
    ln t = 0 ∧ Charge H t r := by
  obtain ⟨site,act⟩ := alloc_step hr contact takes_
  have mask : (line (H.st t i).pc).2.mask = some (.imm full) := by
    rcases site with h|h|h <;> rw [h] <;> rfl
  obtain ⟨a,ins,hx,s,z,y,u,v,hp,hm,step,arg,rel⟩ := act.meeting mask
  rcases allocator_at hr past hx site with ⟨hw,⟨m,eq⟩|⟨m,eq⟩⟩|⟨hw,eq,last⟩
  · exact at_grant hr past hw m hx contact
  · obtain ⟨pc,_⟩ := Offer.mk.inj eq
    rw [pc] at step
    have he := Progress.release H.setup (hp.trans pc) step
    rw [hm,m] at he
    obtain ⟨lead,shape⟩ := Progress.visible he rel contact
    exact ⟨lead,.release hw u shape⟩

  · obtain ⟨pc,ea⟩ := Offer.mk.inj eq
    rw [pc] at step arg
    rw [ea] at arg
    change Instr.step (env k d t) s u v (.dealloc (.reg 2492) (.reg 2493)) = some (y,z) at step
    have he := Progress.deallocate H.setup (hp.trans pc) step (arg rfl)
    rw [hm] at he
    obtain ⟨lead,shape⟩ := Progress.visible he rel contact
    exact ⟨lead,.free hw _ last u shape⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.charge
