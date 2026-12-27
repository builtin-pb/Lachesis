import Kernels.AllReduce.Slot.NormApart
import Kernels.AllReduce.CountPush

/-! # Project the sum poll from a whole norm thread -/

namespace Lachesis.AllReduce.Norm.Plan
open Front

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {t : S.Thread} {n : Nat}

def slots (N : Norm.Plan (A.path t) (t.1.val/16) (t.1.val%8) n t.2.1.val t.2.2.val)
    (eq : N.first = A.first t) : A.NormPoll t := by
  have all := N.front.join N.back
  refine ⟨afterArrival t.2.2.val (entry t.1.val)+12,N.saveAt,N.tests,N.V,N.poll,?_,?_,?_,?_⟩
  · rw [←eq]
    exact N.result
  · unfold afterArrival
    split_ifs <;> omega
  · intro e q k exit
    obtain ⟨i,_,rfl,_⟩ := H.own exit
    have bound := (A.path t).seen (A.aligned t) exit
    have len := (A.path t).exit_at_end (A.aligned t) exit all
    unfold afterGrid gridAt afterWarp afterSync atSync at len
    split_ifs at len <;> omega
  · intro i hi other
    rcases (all.path.at_step (Nat.zero_le i) (hi.trans_le ((A.path t).upper all))).2 with sil|mem
    · rw [sil]; exact apartSlots.empty
    simp only [List.mem_append] at mem
    rcases mem with (((((((a|b)|c)|p)|d)|f)|g)|h)|u
    · unfold admission at a
      split at a <;> simp at a
      rw [a.2]
      simp [apartSlots]
    · exact off_load b
    · exact off_arrivals c
    · obtain ⟨lo,lt,_⟩ := N.poll.record p
      omega
    · exact off_save d
    · exact off_row f
    · exact off_warp g
    · exact off_out h
    · exact off_tail u

end Lachesis.AllReduce.Norm.Plan
#print axioms Lachesis.AllReduce.Norm.Plan.slots
