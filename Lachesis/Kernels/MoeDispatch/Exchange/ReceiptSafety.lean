import Kernels.MoeDispatch.Exchange.Versions
import Proofs.Kit.Safety

/-! # The count words are race-free and their sources numerical -/

namespace Lachesis.Dispatch.Exchange.Receipts
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} (R : Receipts D F) {x s r b : Nat}

include R in
theorem safe (hr : r < 8) (hs : s < 8) (hb : b < 4) :
    ¬H.X.RaceAt (byte r (At.received x s+b)) ∧ H.X.FedAt (byte r (At.received x s+b)) := by
  constructor
  · rintro ⟨w,e,wr,mem,nw,ne,hw,he,hu,weak,we,ew,_⟩
    obtain ⟨a,h⟩ := R.version hr hs hb wr nw hw
    rcases mem with rd|wr'
    · obtain ⟨j,par,g⟩ := R.reads hr hs hb rd ne he
      rcases le_or_gt a (2*j+1) with le|gt
      · exact we (h.before_read R hr hs par g le).2
      exact ew (h.after_read R hr hs g gt)
    obtain ⟨c,g⟩ := R.version hr hs hb wr' ne he
    rcases lt_trichotomy a c with lt|eq|gt
    · exact we (h.earlier R hr hs g lt).2
    · exact ne_of_conflict wr nw hu weak (h.once R hr hs g eq)
    exact ew (g.earlier R hr hs h gt).2
  intro e w _ _ _ _ wr hit
  left
  by_cases init : H.X.IsInit w
  · obtain ⟨l,_,ev⟩ := init
    rw [In,fp,ev] at hit
    obtain rfl := List.mem_singleton.mp hit
    rw [wv,ev,H.graph.initial_value ev]
    simp only [Launches.prog,byte,show S.init = C.init by rw [H.contract.program]; rfl,Calls.init]
    exact ⟨_,rfl⟩
  rcases R.writes hr hs hb wr init hit with ⟨_,_,_,_,_,ev,_⟩|⟨_,_,copy⟩
  · rw [wv,acc?,ev]; exact ⟨_,rfl⟩
  obtain ⟨_,_,_,_,ev,_⟩ := copy.store R.clock hs hr
  rw [wv,acc?,ev]; exact ⟨_,rfl⟩

end Lachesis.Dispatch.Exchange.Receipts
#print axioms Lachesis.Dispatch.Exchange.Receipts.safe
