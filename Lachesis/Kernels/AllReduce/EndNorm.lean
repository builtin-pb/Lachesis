import Kernels.AllReduce.EndPush
import Kernels.AllReduce.Bar.Here
import Kernels.AllReduce.Norm.BarRecords
import Kernels.AllReduce.Meet.Norm

/-! # No stuck norm instruction

If this is a slot poll, the first block barrier has already executed in this lane, so the control read has its expected value. A failed shuffle would first record a rendezvous, unlike a line with no valid step. -/

namespace Lachesis.AllReduce.History.Control
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {n : Nat} (A : H.Control)
    (p : Norm.Plan (A.path t) (t.1.val/16) (t.1.val%8) n t.2.1.val t.2.2.val)

private theorem poll_step (ht : 8 ≤ t.1.val%16) (eq : p.first = A.first t)
    (present : H.Present t) (mem : ((A.path t).cut,⟨[[.fail]],[]⟩) ∈ p.tests) : False := by
  have lo := (p.poll.record mem).1
  have lt : entry t.1.val+48 < (A.path t).cut := by
    unfold Norm.afterArrival at lo
    split_ifs at lo <;> omega
  obtain ⟨_,at_⟩ := (A.path t).event lt p.count_record (CtaBar.count.arrival (S:=S) (t:=t))
  obtain ⟨_,ev⟩ := present at_
  have first := A.norm_values ht ev (by omega)
  have loc := Buffers.norm_locations ht first
  rw [←eq] at loc
  rcases p.result.actions loc _ _ mem with ⟨_,_,_,bad⟩|⟨_,_,_,_,_,bad⟩ <;> cases bad

theorem norm_step (ht : 8 ≤ t.1.val%16) (eq : p.first = A.first t)
    (present : H.Present t)
    (live : ¬Exited (S.prog.env t) ((A.path t).state (A.path t).cut))
    (err : (A.path t).recd (A.path t).cut = ⟨[[.fail]],[]⟩) : False := by
  have lt := (A.path t).before_end (p.front.join p.back) live
  have where_ := Meet.classify p rfl lt
  rw [err] at where_
  cases where_ with
  | plain h => exact Meet.other_success h (k:=0) ⟨0,rfl⟩
  | poll h => exact A.poll_step p ht eq present h
  | count _ bad | store _ _ bad | sync _ bad | fetch _ _ bad => cases bad
  | slide h =>
    obtain ⟨_,_,_,_,_,_,_,bad⟩ := h
    unfold Norm.exchange at bad
    split at bad <;> cases bad

end Lachesis.AllReduce.History.Control
