import Kernels.MoeDispatch.History
import Proofs.Kit.Flow.Rules

/-! # The common launch prologue and special registers -/

namespace Lachesis.Dispatch
open Front Flow

namespace History
variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread)

theorem env_tid : (S.prog.env t).tid = t.2.2.val := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem meet (m n : Nat) : (S.prog.env t).meet m n =
    (some t.1.val, .meet t.2.1.val (t.2.2.val / 32) m n) := by
  obtain ⟨κ, c, u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem bar (b : Fin 16) : (S.prog.env t).bar b = (some t.1.val, .bar t.2.1.val b) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

theorem initial (r : Nat) :
    (S.prog.env t).start.regs r = S.launches[t.1].d.sregs[r]?.map
      (S.launches[t.1].ℓ.sreg S.launches[t.1].d t.2) := by
  obtain ⟨κ,c,u⟩ := t
  simp only [Launches.prog]
  split <;> rfl

include H

theorem code : (S.prog.env t).code = S.launches[t.1].d.body ++
    if t.1.val < 8 then [] else [(none, .asyncWait .start), (none, .bra 0)] := by
  obtain ⟨κ,c,u⟩ := t
  have h := H.contract.immediate κ
  simp only [Launches.prog]
  split
  next e => rw [ite_eq_left (h.mp e), List.append_nil]; rfl
  next e => rw [ite_eq_right (mt h.mpr e)]; rfl

theorem start : (S.prog.env t).start.pc = if t.1.val < 8 then 0 else S.launches[t.1].d.body.length := by
  obtain ⟨κ,c,u⟩ := t
  have h := H.contract.immediate κ
  simp only [Launches.prog]
  split
  next e => rw [ite_eq_left (h.mp e)]; rfl
  next e => rw [ite_eq_right (mt h.mpr e)]; rfl

theorem window : (S.prog.env t).window = 0 := by
  obtain ⟨κ,c,u⟩ := t
  have hr : S.launches[κ].ℓ.clusters.rank c.val = 0 := by
    change Clusters.rank ⟨_, S.launches[κ].ℓ.cluster⟩ c.val = 0
    rw [H.contract.cluster κ]
    exact Clusters.rank_one _ _
  simp only [Launches.prog]
  split <;> change S.launches[κ].ℓ.clusters.rank c.val * PTX.ctaSharedWindow = 0 <;>
    rw [hr, Nat.zero_mul]

end History
end Lachesis.Dispatch
