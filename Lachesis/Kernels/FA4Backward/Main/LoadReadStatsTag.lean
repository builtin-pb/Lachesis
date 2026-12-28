import Kernels.FA4Backward.Main.LoadReadWidths

/-! # A single 512-byte arm with its preceding empty test -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 160000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i pc x n : Nat}

def statArm (D : Setup S) (t : S.Thread) (pc p x i : Nat) :=
  wait t (p+8) .cta x ::
    if i = 0 then expect D t pc p 512
    else fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t pc p 512

theorem label_stats (h : Active D t) (hw : warp t = 13) (z : Feed)
    (only : z.localWord = true) (hi : i < work D t)
    (phase : Phase.odd .parity x = (i%2 == 0))
    (here : n = z.pollAt true D t i) :
    Labeled D t n (statArm D t pc z.ready x i) := by
  have ne : z ≠ .kt := fun eq => by subst z; cases only
  have bytes : (parts z.ready i).sum = 512 := by cases z <;> first | rfl | cases only
  have scope : z.scope = .cta := by simp [Feed.scope,only]
  have nq : z ≠ .qt := fun eq => by subst z; cases only
  rw [statArm]
  refine Tagged.cons (.inr ?_) ?_
  · rw [← scope]
    exact label_wait h hw z hi.le ne phase here
  rw [← bytes]
  split <;> rename_i hz
  · apply label_arm h hw z hi (fun e => (ne e).elim)
    simp only [here,Feed.pollAt,Feed.sendAt,Feed.send,nq,ne_eq,not_false_eq_true,and_true,↓reduceIte,hz]
    omega
  refine Tagged.cons (.inl .fence) ?_
  apply label_arm h hw z hi (fun e => (ne e).elim)
  simp only [here,Feed.pollAt,Feed.sendAt,Feed.send,nq,ne_eq,not_false_eq_true,and_true,↓reduceIte,hz]
  omega

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_stats
