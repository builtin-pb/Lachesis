import Kernels.SparseAttention.GuideProducer
import Kernels.SparseAttention.GuideInput

/-! # The mask producers and the single request issuer -/

namespace Lachesis.SparseAttention.History.Ready
open Front CLC

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m p n r i I : Nat} {q : Tree}

private theorem masks (hr : r < rows k) (hl : ln t < 8) (hi : i+n ≤ tiles k r)
    (more : H.Ready t m p [] q) : H.Ready t m p [] (Tree.maskTiles t r q I i n) := by
  induction n generalizing I i with
  | zero => exact more
  | succ n ih =>
    have := H.setup.tiles_le hr
    rw [Tree.maskTiles]
    refine pairs H.started hr (by omega) ?_
    unfold Tree.emitMask
    refine wait (record (fun _ => ⟨by simp,rfl,rfl⟩) (arrive ?_))
    exact ih (by omega)

private theorem mask (hl : ln t < 8) :
    H.Ready t m 0 [] (Tree.maskRole t (tasks k H.runs t.1)) := by
  refine param (param (param (param (param ?_))))
  refine route (Tree.maskRows t) (fun _ => []) 0 rfl (fun _ _ _ => rfl) ?_
  intro r p I raw xs m hr task cont
  rw [Tree.maskRows]
  exact length H.started hr (masks hr hl (by omega) (reply H.started task cont))

private theorem request {c phase : Nat} (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.request c phase q) := by
  refine issued rfl ?_ (fun _ _ => trivial) more
  intro u v r e
  rw [e]
  exact ⟨_,rfl⟩

private theorem scheduler :
    H.Ready t m 0 [] (Tree.scheduler k t.1 t.1 0 (tasks k H.runs t.1)) := by
  refine route (fun r p _ => Tree.scheduler k t.1 r p) (fun _ => []) 0 rfl
    (fun _ _ _ => rfl) ?_
  intro r p I raw xs m hr task cont
  rw [Tree.scheduler,Tree.schedule]
  exact length H.started hr (wait (fence (request (arrive (reply H.started task cont)))))

theorem warpNine : H.Ready t m 0 [] (Tree.warpNine t (tasks k H.runs t.1)) := by
  unfold Tree.warpNine
  split
  · exact mask (by assumption)
  split
  · exact param scheduler
  · exact exit

end Lachesis.SparseAttention.History.Ready
