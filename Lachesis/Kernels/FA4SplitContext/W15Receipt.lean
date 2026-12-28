import Kernels.FA4SplitContext.W15FreshRead
import Kernels.FA4SplitContext.CorrReceipt

/-! # What an untrusted mailbox can authorize -/

namespace Lachesis.FA4SplitContext.W15
open Front Exec
variable {c : Call} {S : Launches} {p f a : Launched} {u : S.Thread}
  {H : History c S p f a}

def Producers (H : History c S p f a) : Prop :=
  ∀ t : S.Thread, Chosen S f t.2.1.val t → ∃ seq turn, Producer H t seq turn

theorem guarded (G : Setup H) (D : MailOnly H) (R : Consumers H) (M : Producers H)
    (hu : u.1.val = 1) : Corr.Receipt H u := by
  intro i odd wait q e w v b k he hr ne at_ hw
  have heard : Hearing H u i odd q := ⟨wait,he⟩
  obtain ⟨ord,C⟩ := Cycle.tag_of_consumers R
  obtain ⟨a,ha⟩ := Cycle.release G hu (C u hu) heard
  obtain ⟨t,j,v',ht,tx,pick,_⟩ := mem_arrivals.mp ha
  have win : Chosen S f t.2.1.val t := ⟨ht,rfl,by rw [tx]; exact pick rfl⟩
  obtain ⟨seq,turn,P⟩ := M t win
  rw [← tx] at ha
  obtain ⟨_,_,ring⟩ := Cycle.ring G win C P ha
  obtain ⟨d,valid,tied⟩ := Cycle.packet D ring win P (C u hu) hu tx.symm heard
  have guard : d.request ≠ c.batch := by
    intro h
    exact ne ((tied 2 (by decide) e b hr).trans (congrArg Val.num h))
  have bounds := valid.2 guard
  refine ⟨d.val k,tied k (by omega) w v hw,?_⟩
  rcases at_ with rfl|rfl
  · exact bounds.1
  exact bounds.2

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.guarded
