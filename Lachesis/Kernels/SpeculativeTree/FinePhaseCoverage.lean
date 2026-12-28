import Kernels.SpeculativeTree.FinePhaseCover
import Kernels.SpeculativeTree.FinePhaseFrontSlots
import Kernels.SpeculativeTree.FinePhaseScanSlots
import Kernels.SpeculativeTree.FinePhaseEndSlots

/-! # An announced event for every meeting number in the walk -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {t : S.Thread} {x : Batch} {d : Trace}
  {m c : Nat}
set_option maxHeartbeats 600000

theorem warps_cases (t : S.Thread) :
    (t.2.2.val < 32 ∧ t.2.2.val/32 = 0 ∧ warpMeets t = 32) ∨
    (32 ≤ t.2.2.val ∧ t.2.2.val/32 ≠ 0 ∧ warpMeets t = 22) := by
  unfold warpMeets; split <;> omega

theorem Covered.ofSlot {i pc : Nat} {p : Plan} {f : Option (Nat → Nat)}
    (s : Slot (S:=S) t p i m pc f)
    (e : meetingPC x t.2.1.val (t.2.2.val/32) m = pc ∧ sends x t.2.1.val (t.2.2.val/32) m = f) :
    Covered x t p m := by
  simp only [Covered,e.1,e.2]
  exact ⟨i,s⟩

theorem early_coverage (hc : crossing x t.2.1.val = some c) (hl : 2 ≤ m) (hu : m < 9) :
    Covered x t (d.plan x t) m := by
  apply Covered.afterCoarse hc
  by_cases h : m < 7
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    have hk : k < 5 := by omega

    interval_cases k <;> simp [Covered,meetingPC,sends,hc] <;> exact ⟨_,subtotalSlot hk⟩
  rcases show m = 7 ∨ m = 8 by omega with rfl|rfl
  · simp [Covered,meetingPC,sends,hc]
    exact ⟨_,subtotalBar⟩
  · simp [Covered,meetingPC,sends,hc]
    exact ⟨_,totalBar⟩

theorem lane_coverage (hc : crossing x t.2.1.val = some c) (hl : 9 ≤ m) (hu : m < 21) :
    Covered x t (d.plan x t) m := by
  apply Covered.afterReduction hc
  by_cases h : m < 14
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
    have hk : k < 5 := by omega
    interval_cases k <;> simp [Covered,meetingPC,sends,hc] <;> exact ⟨_,upSlot hk⟩
  by_cases b : m = 14
  · subst m
    simp [Covered,meetingPC,sends,hc]
    exact ⟨_,broadcastSlot⟩
  by_cases v : m = 20
  · subst m
    simp [Covered,meetingPC,sends,hc]
    exact ⟨_,laneBar⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 15 ≤ m by omega)
  have hk : k < 5 := by omega
  interval_cases k <;> simp [Covered,meetingPC,sends,hc] <;> exact ⟨_,downSlot hk⟩

theorem warp_coverage (hc : crossing x t.2.1.val = some c) (hl : 21 ≤ m)
    (hu : m < warpMeets t) : Covered x t (d.plan x t) m := by
  apply Covered.afterReduction hc
  by_cases h : m = warpMeets t - 1
  · subst m
    apply Covered.ofSlot warpBar
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz]
  obtain ⟨lt,hw,hz⟩|⟨_,_,hz⟩ := warps_cases t
  · by_cases e : m < 26
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
      have hk : k < 5 := by omega
      interval_cases k <;> simp [Covered,meetingPC,sends,hc,hw] <;> exact ⟨_,warpUpSlot lt hk⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 26 ≤ m by omega)
    have hk : k < 5 := by omega
    interval_cases k <;> simp [Covered,meetingPC,sends,hc,hw] <;> exact ⟨_,warpDownSlot lt hk⟩
  · omega

theorem flag_coverage (hc : crossing x t.2.1.val = some c)
    (hl : warpMeets t ≤ m) (hu : m < warpMeets t+3) :
    Covered x t (d.plan x t) m := by
  rcases show m = warpMeets t ∨ m = warpMeets t+1 ∨ m = warpMeets t+2 by omega with rfl|rfl|rfl
  · apply Covered.ofSlot (Slot.fromMin hc flagBar.earlier)
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz]
  · apply Covered.ofSlot (Slot.fromMin hc edgeBar.earlier)
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz]
  · apply Covered.ofSlot (Slot.fromMin hc proposalBar)
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz]

theorem fallback_coverage (hc : crossing x t.2.1.val = some c)
    (hl : warpMeets t+3 ≤ m) (hu : m < lastMeet x t) :
    Covered x t (d.plan x t) m := by
  apply Covered.atFallback hc
  by_cases h : index x t.2.1.val = x.vocab
  · simp [lastMeet,hc,h] at hu
    rcases show m = warpMeets t+3 ∨ m = warpMeets t+4 ∨ m = warpMeets t+5 by omega with rfl|rfl|rfl
    · apply Covered.ofSlot (reduxSlot h)
      obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz,h]
    · apply Covered.ofSlot (candidateBar h)
      obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz,h]
    · apply Covered.ofSlot (maxBar h)
      obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz,h]
  · simp [lastMeet,hc,h] at hu
    obtain rfl : m = warpMeets t+3 := by omega
    apply Covered.ofSlot (hitBar h)
    obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;> simp [meetingPC,sends,hc,hw,hz,h]

theorem coverage (hd : d.Fits x t) (hm : m < lastMeet x t+1) :
    Covered x t (d.plan x t) m := by
  rcases lt_or_ge m 2 with lt|hl
  · interval_cases m
    · exact Covered.ofSlot (Slot.fromCoarse (copySlot hd.coarse)) (by simp [meetingPC,sends])
    · exact Covered.ofSlot (Slot.fromCoarse (publishSlot _)) (by simp [meetingPC,sends])
  by_cases last : m = lastMeet x t
  · subst m
    apply Covered.ofSlot exitBar
    cases hc : crossing x t.2.1.val with
    | none => simp [lastMeet,meetingPC,sends,hc]
    | some c =>
      by_cases h : index x t.2.1.val = x.vocab <;>
        obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;>
        simp [lastMeet,meetingPC,sends,hc,hw,hz,h]
  cases hc : crossing x t.2.1.val with
  | none => simp [lastMeet,hc] at last hm; omega
  | some c =>
    rcases lt_or_ge m 9 with h|h
    · exact early_coverage hc hl h
    rcases lt_or_ge m 21 with q|q
    · exact lane_coverage hc h q
    rcases lt_or_ge m (warpMeets t) with v|v
    · exact warp_coverage hc q v
    rcases lt_or_ge m (warpMeets t+3) with g|g
    · exact flag_coverage hc v g
    exact fallback_coverage hc g (by omega)

end Lachesis.SpeculativeTree.Fine
