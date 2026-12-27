import Kernels.AllReduce.TransferWarp
import Kernels.AllReduce.Slot.Classify
import Kernels.AllReduce.CountNorm
import Kernels.AllReduce.TransferResult

/-! # From the two kernel walks to all tensor and dynamic shared-row events -/

namespace Lachesis.AllReduce
open Front

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {t : S.Thread} {n : ℕ}

namespace Norm.Plan
variable (N : Plan (A.path t) (t.1.val/16) (t.1.val%8) n t.2.1.val t.2.2.val)
    (first : N.first = A.first t) (grid : A.grid t = gridAt t.2.2.val N.saveAt)

include first grid in
def transfers : A.NormTransfers t where
  saveAt := N.saveAt
  V := N.V
  f := N.f
  g := N.g
  w := N.w
  P := N.P
  R := N.R
  a := N.a
  b := N.b
  first := N.notify
  lo := by
    have h := N.poll.le
    unfold afterArrival at h
    split_ifs at h <;> omega
  hi := by
    rw [grid,gridAt,Nat.add_sub_cancel]
    unfold afterWarp afterSync atSync
    split_ifs <;> omega
  start := by
    rw [← first]
    intro i rc h
    apply (N.front.path.record _).2.2
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
  save := by
    intro i rc h
    apply (N.front.path.record _).2.2
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inr h)))
  rows := by
    intro i rc h
    apply (N.front.path.record _).2.2
    simp only [List.mem_append]
    exact .inl (.inl (.inr h))
  wait := by
    apply (N.front.path.record _).2.2
    simp only [List.mem_append]
    exact .inl (.inr (by simp [warp]))
  out := by
    rw [grid,gridAt,Nat.add_sub_cancel]
    intro i rc h
    exact (N.front.path.record (List.mem_append_right _ h)).2.2

include first in
private theorem test (full : S.prog.Executes H.runs H.X) (hn : 8 ≤ t.1.val%16)
    {i : ℕ} (hi : i < (A.path t).cut) (mem : (i,(A.path t).recd i) ∈ N.tests) :
    apartTensors t ((A.path t).recd i) := by
  refine ⟨?_,by simp [(N.result.quiet _ _ mem).1]⟩
  intro stage hs a ha
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp ha
  obtain ⟨e,ev⟩ := full.own_event (t:=t) (i:=i) (k:=k) (j:=d) (x:=.acc a)
    (by rw [ownAt,(A.path t).agree _ hi]; simp only [Option.bind_some,hk,hd])
  have later : entry t.1.val + 20 < i := by
    have lo := (N.poll.record mem).1
    unfold afterArrival at lo
    split_ifs at lo <;> omega
  have loc := History.Buffers.norm_locations hn (A.norm_values hn ev later)
  rw [← first] at loc
  have off := apartTensors.action (N.result.actions loc _ _ mem) (t:=t)
    (fun _ _ _ _ => offTensors.heapBytes (a:=t.1.val%8) (by omega) (by omega))
  exact off.1 stage hs a ha

include first grid in
theorem other (full : S.prog.Executes H.runs H.X) (hn : 8 ≤ t.1.val%16)
    {i : ℕ} (hi : i < (A.path t).cut) (skip : ¬normTransfer t.1.val (A.grid t) N.saveAt i) :
    apartTensors t ((A.path t).recd i) := by
  have whole := N.front.join N.back
  rcases (whole.path.at_step (Nat.zero_le i) (hi.trans_le ((A.path t).upper whole))).2 with sil|mem
  · rw [sil]; exact apartTensors.empty
  simp only [List.mem_append] at mem
  rcases mem with (((((((a|b)|c)|p)|d)|f)|g)|h)|u
  · unfold admission at a
    split at a <;> simp at a
    rw [a.2]; simp [apartTensors]
  · exact apartTensors.start b skip
  · exact apartTensors.arrivals c
  · exact N.test first full hn hi p
  · exact apartTensors.save d skip
  · exact apartTensors.rows f skip
  · exact apartTensors.warp g
  · rw [show afterWarp t.2.2.val (N.saveAt+61) = A.grid t-66 by rw [grid,gridAt,Nat.add_sub_cancel]] at h
    exact apartTensors.out h skip
  · exact apartTensors.tail u

end Norm.Plan

namespace History.Buffers

def transfers (B : Buffers A) (full : S.prog.Executes H.runs H.X)
    (plan : NormPlans A.path)
    (first : ∀ t hn, (plan t hn).first = A.first t)
    (grid : ∀ t hn, A.grid t = Norm.gridAt t.2.2.val (plan t hn).saveAt) : Transfers B where
  full := full
  norm := fun t hn => (plan t hn).transfers (first t hn) (grid t hn)
  other := fun t hn _ hi skip => (plan t hn).other (first t hn) (grid t hn) full hn hi skip

end History.Buffers
end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.History.Buffers.transfers
