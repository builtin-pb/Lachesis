import Kernels.FA4Backward.Main.ComputeDelay
import Kernels.FA4Backward.Main.ComputeSpill
import Kernels.FA4Backward.Main.FinalExcludeStats

/-! # Compute warp traffic between the two visits to barrier five

The action at PC 1614 is the initial sync. The subsequent polls and
arrivals are at distinct header words and all counted barriers inside
the loop use barrier three. Both halves of each vector read and each
swizzled dS spill are checked using their actual subaddresses. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Handle

variable {S : Launches} {t : S.Thread} {D : Setup S} {pc i o q : Nat}

theorem before_basic : ∀ a ∈ (before t).tail, Basic D t a :=
  cons_basic Basic.broadcast (one_basic Basic.broadcast)

theorem a1723_basic : ∀ a ∈ a1723 t i, Basic D t a := by
  unfold a1723 ctaWait Issuer.waitAt Issuer.after
  exact cons_basic (Basic.poll (by decide)) (cons_basic (Basic.poll (by decide))
    (one_basic Basic.fence))

theorem a1735_basic : ∀ a ∈ a1735 t, Basic D t a :=
  cons_basic Basic.tcLoad (one_basic Basic.tcLoad)

theorem a1769_basic : ∀ a ∈ a1769 D t i, Basic D t a := by
  unfold a1769 prior post96
  exact gate_basic (append_basic (cons_basic Basic.tcWait
    (cons_basic Basic.fence (cons_basic Basic.warpBarrier
      (cons_basic Basic.fence (one_basic Basic.fence)))))
    (picked_basic (one_basic (Basic.signal (by decide)))))

theorem joined_basic : Basic D t (.barrier t pc 3 256 true) :=
  Basic.bar (by decide)

theorem probActs_basic : ∀ a ∈ probActs t, Basic D t a := by
  unfold probActs
  refine append_basic (append_basic (append_basic Stats.actions_basic ?_)
    Stats.actions_basic) (one_basic Basic.tcStore)
  exact cons_basic Basic.tcWait (cons_basic Basic.fence
    (cons_basic joined_basic (cons_basic Basic.fence (one_basic Basic.tcStore))))

theorem a2358_basic : ∀ a ∈ a2358 t, Basic D t a :=
  cons_basic Basic.tcWait (cons_basic Basic.fence
    (cons_basic joined_basic (cons_basic Basic.fence (one_basic Basic.fence))))

theorem signalPair_basic (sep : q ∈ Init.offsets) :
    ∀ a ∈ signalPair D t pc q, Basic D t a :=
  picked_basic (one_basic (Basic.signal sep))

theorem releaseRow_basic (sep : q ∈ Init.offsets) :
    ∀ a ∈ releaseRow t q, Basic D t a :=
  gate_basic (one_basic (Basic.signal sep))

theorem a2375_basic : ∀ a ∈ a2375 t i, Basic D t a := by
  unfold a2375 ctaWait Issuer.waitAt Issuer.after
  exact cons_basic (Basic.poll (by decide)) (cons_basic (Basic.poll (by decide))
    (one_basic Basic.fence))

theorem a2392_basic : ∀ a ∈ a2392 t, Basic D t a :=
  cons_basic Basic.tcLoad (cons_basic Basic.tcWait
    (cons_basic Basic.fence (cons_basic joined_basic (one_basic Basic.fence))))

theorem a2500_basic : ∀ a ∈ a2500 t, Basic D t a :=
  one_basic Basic.tcStore

theorem reuse_basic : ∀ a ∈ reuse t i, Basic D t a := by
  unfold reuse Issuer.waitAt
  exact cons_basic (Basic.poll (by decide)) (one_basic Basic.fence)

theorem writes_basic (low : 1024 ≤ o) : ∀ a ∈ writes t o, Basic D t a := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact Basic.store4 (le_trans low (Nat.le_add_right _ _))

theorem a2505_basic : ∀ a ∈ a2505 t, Basic D t a :=
  gate_basic (writes_basic (by decide))

theorem a2544_basic : ∀ a ∈ a2544 t, Basic D t a :=
  cons_basic Basic.tcLoad (cons_basic Basic.tcWait
    (one_basic joined_basic))

theorem a2652_basic : ∀ a ∈ a2652 t, Basic D t a :=
  one_basic Basic.tcStore

theorem a2654_basic : ∀ a ∈ a2654 t, Basic D t a :=
  gate_basic (writes_basic (by decide))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.probActs_basic
#print axioms Lachesis.Backward.Main.Compute.writes_basic
