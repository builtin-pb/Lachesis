import Kernels.SparseAttention.BankRowsIn

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {x : Point} {j : Nat}

private theorem received (hw : wp t < 4) (hj : j < tiles k z.r) :
    wait (z.receive k j) (229464+8*((z.I+j)%3)) ((z.I+j)/3+1) ∈ row t z := by
  unfold Job.receive
  split
  · rename_i e
    have h : z.endTile k = z.I+j+1 := by unfold Job.endTile;omega
    simp [row,hw,h]
  · refine inConsumer (j := j+1) hw (by omega) ?_
    rw [show z.I+(j+1) = z.I+j+1 by omega]
    simp [beforeScale]

private theorem giveCredit {h v : Nat} (hw : Gatherer t)
    (hj : j < tiles k z.r) (hh : h < 2)
    (hv : v < (if skipped k z.r j (wp t-4) then 1 else 16)) :
    half (wp t-4) (z.I+j) h v ∈ row t z := by
  refine inCredit hw hj ?_
  have mem : half (wp t-4) (z.I+j) h v ∈ credit k (wp t-4) z.r j (z.I+j) h :=
    List.mem_map.mpr ⟨v,List.mem_range.mpr hv,rfl⟩
  rcases (show h = 0 ∨ h = 1 by omega) with rfl|rfl <;> simp [gather,mem]

private theorem free (hw : Gatherer t) :
    wait (time (z.I+2)+(if tiles k z.r = 2 then 10 else 100)) 229560 (z.p+1) ∈ row t z := by
  split
  · rename_i e
    apply inGather hw
    simp [electedGather,e,Job.endTile]
  · have := two_le_tiles k z.r
    exact inCredit (j := 2) hw (by omega) (by simp [gather])

set_option maxHeartbeats 1000000

theorem Pulse.located (h : Pulse t z x) : x ∈ row t z := by
  have lo := two_le_tiles k z.r
  cases h with
  | response r | ack r => exact inReply r (by simp [reply])
  | accept w l | issue w l | announce w l => exact inSchedule w l (by simp [scheduler])
  | maskFree w l lt | maskFull w l lt => exact inMask w l lt (by simp [Progress.mask])
  | rotaryFull w lt | rotaryFree w lt => exact inRotary w lt (by simp [rotary])
  | rotaryStart w => exact inRotary (j := 0) w (by omega) (by simp [rotary])
  | storeFree hw => exact free hw
  | qFree hw => exact inCredit (j := 1) hw (by omega) (by simp [gather])
  | mainFree hw lt => exact inCredit hw lt (by simp [gather])
  | box hw hj hh hv => exact giveCredit hw hj hh hv
  | finish hw => exact inGather hw (by simp [electedGather])
  | rope1 hw | rope2 hw | ropeAnn hw | ropeReady hw | ropeDone hw
  | qAnn hw | qReady hw | qDone hw => exact inQuery hw (by simp [query])
  | @qLoad u hw hu =>
    apply inQuery hw
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨u,List.mem_range.mpr hu,rfl⟩))
  | scoreFree hw hj | rotaryReady hw hj | rotaryDone hw hj | scoreFull hw hj =>
    exact inScore hw hj (by simp [score])
  | qStart hw => exact inScore (j := 0) hw (by omega) (by simp [score])
  | @mainAnn j h hw hj hh | @mainReady j h hw hj hh =>
    rcases (show h = 0 ∨ h = 1 by omega) with rfl|rfl <;>
      exact inScore hw hj (by simp [score])
  | pReady hw hj | pvDone hw hj => exact inProduct hw hj (by simp [product])
  | drain hw | finished hw => simp [row,hw]
  | scores hw hj | mask hw hj | scored hw hj | masked hw hj | pFull hw hj =>
    exact inConsumer hw hj (by simp [beforeScale,afterScale])
  | received hw hj => exact Progress.received hw hj

theorem Pulse.yes (h : Pulse t z x) : ∃ rank op, x = ⟨rank,.tick op⟩ := by
  cases h <;> exact ⟨_,_,rfl⟩

theorem Pulse.mem {d : KDecoded} {H : History k d}
    (h : Pulse t z x) (hz : z ∈ work k H.runs t.1) : x ∈ itinerary H t := by
  obtain ⟨rank,op,rfl⟩ := h.yes
  exact inRow.mpr ⟨z,hz,h.located⟩

end Lachesis.SparseAttention.Progress
