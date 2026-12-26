import Kernels.TopkMask.RadixAccess

/-! # Identifying the meetings of an ordinary radix pass -/

namespace Lachesis.TopkMask.Radix
open Front
open Lane (Tagged)

variable {S : Launches} {t : S.Thread} {f : Nat → Nat} {i phase d m b : Nat} {xs : Actions}

theorem bar_line (hb : b < 25) : Lane.IsBar (barPC b) := by
  interval_cases b <;> rfl

theorem PassData.segment_tagged (x : PassData) (hb : b < 25) :
    Tagged t f (x.segment t i phase d b) := by
  apply Tagged.quiet
  intro pc r hr k j e ho he
  rcases (x.access hr ho hb).layout with ⟨_,_,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl⟩ <;>
    simp [Lane.Special] at he

theorem Pass.tagged (h : Pass t i phase d m xs) (sites : ∀ b < 25, f (m+b) = barPC b) :
    Tagged t f xs := by
  obtain ⟨x,rfl⟩ := h
  unfold PassData.actions
  apply Tagged.flatMap
  intro b hb
  have lt := List.mem_range.mp hb
  unfold PassData.block
  apply Tagged.append
  · exact x.segment_tagged lt
  · exact Tagged.bar (bar_line lt) (sites b lt)

end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.Pass.tagged
