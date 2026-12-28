import Kernels.DeepSeekRouter.Sync.BarOrdinal
import Kernels.DeepSeekRouter.Observe

/-! # The scan and offset stores precede their publication barriers

For a reader, the position of its own barrier gives a strict lower
bound on the number of earlier CTA barriers. In the writer, recover
the corresponding slot from the ordinal alone. This works when the
writer is stopped inside the barrier. -/

namespace Lachesis.Router.Cluster.Survey
open Front Exec Meet Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {P : Start H t} {i m pc : Nat} {v : Told}
    (V : Survey P)

theorem vector_record :
    P.recd (vectorAt t A.ℓ V.d) = Dispatch.barrier (S:=S) t 10 1046 V.s.block :=
  (V.early.record (by simp [earlyEvents,Sheet.events,vectorEvents])).2.2

theorem total_record (lane : lastLane t) : P.recd (totalAt t A.ℓ V.d + 7) =
    ⟨[[.acc ⟨Region.scan.word (rank t) (warp t),.write .weak (V.s.scanned A.ℓ % 2^32)⟩]],[]⟩ := by
  have h : P.recd (totalAt t A.ℓ V.d + 7) = storeTotal t (V.s.scanned A.ℓ) :=
    (V.early.record (by simp [earlyEvents,Sheet.events,publishedTotal]; tauto)).2.2
  exact h

theorem after_vector (seen : i < P.cut) (late : vectorAt t A.ℓ V.d < i) :
    1 < H.barIndex t i := by
  have lt := late.trans seen
  have gate := (barrier_at (P:=P) lt).mpr ⟨_,_,_,V.vector_record⟩
  have h := H.barIndex_lt t gate late
  rw [(V.barOrdinal lt V.vector_record).1] at h
  exact h

private theorem number (seen : i < P.cut)
    (gate : P.recd i = Dispatch.barrier (S:=S) t m pc v) : (P.state i).meets = m := by
  obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance (P.next i (P.running i seen)) (meeting_bar gate)
  exact (same_place eq.symm).2.2

theorem before_vector (lane : lastLane t) (seen : i < P.cut)
    (gate : H.barAt t i) (ordinal : H.barIndex t i = 1) :
    totalAt t A.ℓ V.d + 7 < i := by
  obtain ⟨m,p,w,h⟩ := (barrier_at (P:=P) seen).mp gate
  rw [(V.barOrdinal seen h).1] at ordinal
  obtain rfl : m = 10 := by split_ifs at ordinal <;> omega
  obtain rfl := same_step V.vector.valid (number seen h) seen.le (meeting_bar h) V.vector.prior
  exact (timeline t A.ℓ V.d).2.2.2.2.2.1 lane

theorem offset_record (late : V.finish.j < P.cut) : P.recd (V.finish.j + 8) =
    ⟨[[.acc ⟨Region.offsets.word (rank t) (tid t),.write .weak (V.s.offset t A.ℓ % 2^32)⟩]],[]⟩ := by
  obtain ⟨_,_,path,_⟩ := V.finish.late late
  have h : P.recd (V.finish.j + 8) = saveOffset t (V.s.offset t A.ℓ) :=
    (path.record (by simp [Suffix.events])).2.2
  exact h

theorem ready_after (t : S.Thread) (j : Nat) : j + 8 < readyAt t j + 4 := by
  unfold readyAt afterCounters
  split_ifs <;> omega

theorem after_ready (seen : routingAt t V.finish.j + 18 < P.cut) :
    2 < H.barIndex t (routingAt t V.finish.j + 18) := by
  have ht := ready_after t V.finish.j
  have lt : readyAt t V.finish.j + 4 < routingAt t V.finish.j + 18 := by unfold routingAt; omega
  have hi := lt.trans seen
  obtain ⟨z,_,path,_⟩ := V.finish.late (by omega)
  have step : P.recd (readyAt t V.finish.j + 4) =
      Dispatch.barrier (S:=S) t (counterMeet t) 1585 z.block :=
    (path.record (by simp [Suffix.events,readyOffsets])).2.2
  have gate := (barrier_at (P:=P) hi).mpr ⟨_,_,_,step⟩
  have h := H.barIndex_lt t gate lt
  rw [(V.barOrdinal hi step).1] at h
  have := counter_ge t
  split_ifs at h <;> omega

theorem before_ready (seen : i < P.cut)
    (gate : H.barAt t i) (ordinal : H.barIndex t i = 2) : V.finish.j + 8 < i := by
  obtain ⟨m,p,w,h⟩ := (barrier_at (P:=P) seen).mp gate
  rw [(V.barOrdinal seen h).1] at ordinal
  obtain rfl : m = counterMeet t := by split_ifs at ordinal <;> omega
  have at_ := number seen h
  have meet := meeting_bar h
  have after : tileAt t A.ℓ V.d ≤ i := by
    by_contra! lt
    have lim := strict (P:=P) meet (fun _ _ h => (V.early.at_step (Nat.zero_le _) h).1) lt
    rw [at_,V.front.here.mt] at lim
    exact lim.not_ge (counter_ge t)
  have late : V.finish.j ≤ i :=
    le_of_not_gt (fun lt => no_meet (V.finish.writes i after seen lt) meet)
  obtain ⟨z,_,path,_⟩ := V.finish.late (late.trans_lt seen)
  have step : (readyAt t V.finish.j + 4,Dispatch.barrier (S:=S) t (counterMeet t) 1585 z.block) ∈
      z.events t A.ℓ V.d V.s V.finish.j := by simp [Suffix.events,readyOffsets]
  obtain ⟨lo,hi,bar⟩ := path.record step
  have live := (path.at_step lo hi).1
  obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance (P.next _ live) (meeting_bar bar)
  have num : (P.state (readyAt t V.finish.j + 4)).meets = counterMeet t := (same_place eq.symm).2.2
  by_contra! le
  have lt := le.trans_lt (ready_after t _)
  have lim := strict (P:=P) meet
    (fun _ a b => (path.at_step (late.trans a) (b.trans hi)).1) lt
  rw [at_,num] at lim
  exact lim.false

end Lachesis.Router.Cluster.Survey
