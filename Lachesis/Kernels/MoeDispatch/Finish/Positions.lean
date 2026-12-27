import Kernels.MoeDispatch.Finish.Access
import Kernels.MoeDispatch.Finish.Index

/-! # Exact stages of the last-block protocol

Keep these equations at the walk level. They apply to a cut before
the counter increment, a pending poll and an exiting thread alike. -/

namespace Lachesis.Dispatch.Finish
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {allow : Record → Prop} {P : H.Prefix t allow}
    {base j m n r u d k : Nat} {a : Data}
    (path : P.toTrack.Path d k (a.records (S:=S) t C base j r n u m))
include path

theorem done_at (lane : u = 0) (live : n ≠ 0) :
    P.recd (base+9) = Send.increment t.1.val r At.done .release a.bid.done := by
  apply fun h => (path.record h).2.2
  simp [Data.records,Data.body,lane,Bid.records,arrival,live]

theorem shuffle_at (hu : u < 32) :
    P.recd (shuffleAt base n u) = shuffle (S:=S) t m (vote n u a.bid.done) a.bid.offers :=
  (path.record (shuffle_mem a hu)).2.2

theorem acquire_gpu_at (lane : u = 0) (yes : a.bid.chosen) :
    P.recd (shuffleAt base n u+5) = ⟨[[.fence (.thread .acquire .gpu)]],[]⟩ := by
  apply fun h => (path.record h).2.2
  simp [Data.records,Data.body,lane,yes,handoff]

theorem pass_at (hu : u < 32) (yes : a.bid.chosen) :
    P.recd (passAt base n u) = pass (S:=S) t (m+1) a.warp :=
  (path.record (pass_mem a hu yes)).2.2

private theorem count_at (hu : u < 8) (yes : a.bid.chosen) {i : Nat} {rc : Record}
    (hi : (i,rc) ∈ a.count.records (S:=S) t.1 C (countAt base n u) r u) :
    P.recd i = rc := by
  apply fun h => (path.record h).2.2
  rw [Data.records,Data.body,ite_eq_left (show u < 32 by omega),ite_eq_left yes]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hi))))

theorem count_phase_at (hu : u < 8) (yes : a.bid.chosen) :
    P.recd (countAt base n u+4) = readVec (heapVec t.1.val r 0 4 1) .weak a.count.phase.told :=
  count_at path hu yes (by simp [Count.records,hu])

theorem sent_at (hu : u < 8) (yes : a.bid.chosen) :
    P.recd (countAt base n u+19) = readVec (heapVec t.1.val r (At.sent u) 4 1) .weak a.count.value.told :=
  count_at path hu yes (by simp [Count.records,hu])

theorem received_at (hu : u < 8) (yes : a.bid.chosen) :
    P.recd (countAt base n u+23) = writeVec
      (heapVec t.1.val u (At.received (bank (a.count.phase.get 0)) r) 4 1) .weak 4 [a.count.value.get 0] :=
  count_at path hu yes (by simp [Count.records,hu])

private theorem flag_at (hu : u < 32) (yes : a.bid.chosen) {i : Nat} {rc : Record}
    (hi : (i,rc) ∈ a.flag.records (S:=S) t.1 C (postAt base n u) r u) :
    P.recd i = rc := by
  apply fun h => (path.record h).2.2
  rw [Data.records,Data.body,ite_eq_left hu,ite_eq_left yes]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ hi)))

theorem flag_phase_at (hu : u < 32) (yes : a.bid.chosen) :
    P.recd (postAt base n u+3) = readVec (heapVec t.1.val r 0 4 1) .weak a.flag.phase.told :=
  flag_at path hu yes (by simp [Flag.records])

theorem release_at (hu : u < 32) (yes : a.bid.chosen) :
    P.recd (postAt base n u+4) = ⟨[[.fence (.thread .release .sys)]],[]⟩ :=
  flag_at path hu yes (by simp [Flag.records])

theorem signal_at (hu : u < 8) (yes : a.bid.chosen) :
    P.recd (postAt base n u+13) = writeVec (heapVec t.1.val u (At.dispatch r) 4 1)
      (.strong .relaxed .sys) 4 [a.flag.phase.get 0] :=
  flag_at path (by omega) yes (by simp [Flag.records,hu])

theorem spin_at (hu : u < 8) (yes : a.bid.chosen) :
    P.recd (postAt base n u+23) = spin (heapBytes t.1.val r (At.dispatch u) 4)
      (a.flag.phase.get 0) a.flag.spin :=
  flag_at path (by omega) yes (by simp [Flag.records,hu])

theorem acquire_at (hu : u < 32) (yes : a.bid.chosen) :
    P.recd (acquireAt (postAt base n u) u) = ⟨[[.fence (.thread .acquire .sys)]],[]⟩ :=
  flag_at path hu yes (by simp [Flag.records])

end Lachesis.Dispatch.Finish
#print axioms Lachesis.Dispatch.Finish.spin_at
