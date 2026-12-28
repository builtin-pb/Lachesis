import Kernels.SpeculativeTree.FinePhaseSlot

/-! # Scheduled offers in the two prefix trees -/

namespace Lachesis.SpeculativeTree.Fine
open Front
variable {S : Launches} {t : S.Thread} {p : Plan} {x : Batch} {c : Nat}
  {l : LaneScan} {w : WarpScan} {k : Nat}

theorem upSlot (hk : k < 5) :
    Slot (S:=S) t (scanned p x t c l w) (p.count+(3+5*k)) (9+k) (442+5*k)
      (some (up (laneInput x t c) k)) := by
  apply Slot.earlier
  apply Slot.earlier
  apply Slot.new _ (l.rise k)
  · exact LaneScan.mem.mpr (.inl ⟨k,hk,rfl,rfl⟩)
  · apply receive.checked (sites:=laneSites (laneInput x t c))
    interval_cases k <;> rfl
  · omega

theorem broadcastSlot :
    Slot (S:=S) t (scanned p x t c l w) (p.count+28) 14 467
      (some (up (laneInput x t c) 5)) := by
  apply Slot.earlier
  apply Slot.earlier
  apply Slot.new _ (l.idx)
  · exact LaneScan.mem.mpr (.inr (.inl ⟨rfl,rfl⟩))
  · apply receive.checked (sites:=laneSites (laneInput x t c))
    rfl
  · omega

theorem downSlot (hk : k < 5) :
    Slot (S:=S) t (scanned p x t c l w) (p.count+(32+5*k)) (15+k) (471+5*k)
      (some (down (laneInput x t c) k)) := by
  apply Slot.earlier
  apply Slot.earlier
  apply Slot.new _ (l.fall k)
  · exact LaneScan.mem.mpr (.inr (.inr (.inl ⟨k,hk,rfl,rfl⟩)))
  · apply receive.checked (sites:=laneSites (laneInput x t c))
    interval_cases k <;> rfl
  · omega

theorem laneBar :
    Slot (S:=S) t (scanned p x t c l w) (p.count+56) 20 495
      none := by
  apply Slot.earlier
  apply Slot.earlier
  apply Slot.new _ (l.sync)
  · exact LaneScan.mem.mpr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
  · apply receive.checked (sites:=laneSites (laneInput x t c))
    rfl
  · omega

theorem warpUpSlot (hu : t.2.2.val < 32) (hk : k < 5) :
    Slot (S:=S) t (scanned p x t c l w) (p.count+57+(16+3*k)) (21+k) (512+3*k)
      (some (up (warps x t.2.1.val c) k)) := by
  apply Slot.earlier
  apply Slot.new _ (w.rise k)
  · exact WarpScan.mem.mpr (.inl ⟨hu,.inr (.inl ⟨k,hk,rfl,rfl⟩)⟩)
  · apply receive.checked (sites:=warpSites (warps x t.2.1.val c))
    interval_cases k <;> rfl
  · unfold warpSteps; split <;> omega

theorem warpDownSlot (hu : t.2.2.val < 32) (hk : k < 5) :
    Slot (S:=S) t (scanned p x t c l w) (p.count+57+(32+4*k)) (26+k) (528+4*k)
      (some (down (warps x t.2.1.val c) k)) := by
  apply Slot.earlier
  apply Slot.new _ (w.fall k)
  · exact WarpScan.mem.mpr (.inl ⟨hu,.inr (.inr (.inl ⟨k,hk,rfl,rfl⟩))⟩)
  · apply receive.checked (sites:=warpSites (warps x t.2.1.val c))
    interval_cases k <;> rfl
  · unfold warpSteps; split <;> omega

theorem warpBar :
    Slot (S:=S) t (scanned p x t c l w) (p.count+57+(warpSteps t-1)) (warpMeets t-1) 549
      none := by
  apply Slot.earlier
  apply Slot.new _ (w.sync)
  · exact WarpScan.mem.mpr (.inr ⟨by rw [zero_add],rfl⟩)
  · apply receive.checked (sites:=warpSites (warps x t.2.1.val c))
    rfl
  · unfold warpSteps; split <;> omega

end Lachesis.SpeculativeTree.Fine
