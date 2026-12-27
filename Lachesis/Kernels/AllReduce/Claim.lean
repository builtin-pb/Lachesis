import Kernels.AllReduce.Real
import Kernels.AllReduce.Safe
import Kernels.AllReduce.Exist

/-! # Edited FlashInfer kernels for the experts' all-reduce, residual addition and RMSNorm

This claim concerns the edited pair in `edits.patch` and `host-edits.patch`. It covers a stretch of fused calls on SGLang's experts' workspace, starting with that workspace idle on all eight ranks. Each call has 75–2,048 rows. Smaller calls use other texts with no barrier between ranks at the changeover. The attention workspace also receives the embedding's plain sum from another text every forward pass, with no such barrier. It is outside this claim.

For every admitted sequence in `Contract`, the sixteen launches per call are safe together and there exists a complete admitted run. `real_is` supplies an example.

**Model limits.** Freedom from hangs relies on D-FAIR, which treats all blocks of a launch as resident. Through 1,688 rows the potentially waiting push blocks fit within the register bound in `host.md`. Above 1,688 rows at least one rank exceeds that bound and progress can depend on block scheduling. The slot operations rely on D-VA for system-scope accesses through different addresses.
-/

namespace Lachesis.AllReduce
open Front

theorem claim : LaunchesClaim texts Hosted := by
  obtain ⟨ds,hd,ha,hc⟩ := real_is
  rw [texts_read] at hd
  cases hd
  refine ⟨_,texts_read,?_,⟨_,ha,hc⟩,?_⟩
  · intro d hm
    simp at hm
    rcases hm with rfl|rfl <;> exact ⟨rfl,rfl⟩
  · rintro S admits ⟨C,host⟩
    have hs := safe host admits
    exact ⟨hs,runs_of_safe host admits hs⟩

end Lachesis.AllReduce
#print axioms Lachesis.AllReduce.claim
