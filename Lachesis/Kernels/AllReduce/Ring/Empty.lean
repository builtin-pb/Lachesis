import Kernels.AllReduce.Ring.Drift
import Kernels.AllReduce.Ring.Final

/-! # At completion, the last call is the only one that can leave dirty prefixes -/

namespace Lachesis.AllReduce.History.Slots
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (B : H.Slots)

include B

theorem empty (graph : S.prog.Executes H.runs H.X)
    (done : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∀ r < 8, ∀ b < 3*C.size, (∃ e y, Last H.X e (byte r b) ∧ At H.X e (byte r b) y) ∧
      (b%4 = 0 → ¬Due C.after b → Ends H.X r b 4 (2^31)) := by
  apply Word.empty H.contract graph H.ok
  intro r hr b hb al
  refine ⟨B.word r b,rfl,B.good hr hb al,B.drift hr,?_,?_,?_⟩
  · intro i e write
    rcases write with hp|hc
    · obtain ⟨_,_,_,u,-⟩ := B.post hr hp
      exact (List.getElem?_eq_some_iff.mp u.active).1
    · exact B.clear_size hr hc
  · intro d
    exact B.wipe hr (List.length_pos_iff.mpr H.contract.calls.1) al
      (by rwa [C.prior_zero]) (fun t _ => done t)
  · intro i e hp
    obtain ⟨_,_,_,u,-⟩ := B.post hr hp
    have d := u.due
    refine ⟨fun lt => B.wipe hr lt al d (fun t _ => done t),?_⟩
    intro eq
    rwa [eq,C.prior_end H.contract.calls.1] at d

end Lachesis.AllReduce.History.Slots
