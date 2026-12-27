import Kernels.SparseAttention.GuideProducer
import Kernels.SparseAttention.GuideInput

/-! # Every gather warp makes the same two calls per scheduled row

The elected lane uses barrier completion when it skips a full
transfer. Neither branch changes the meeting count. -/

namespace Lachesis.SparseAttention.History

def gatherCalls : Nat → List Call
  | 0 => []
  | n+1 => .fixed 2174 0 :: .fixed 2405 0 :: gatherCalls n

namespace Ready
open Front CLC

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m p c r j s u i phase I : Nat} {q : Tree} {cs : List Call}

private theorem half (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.gHalf k c r j s u i phase q) := by
  unfold Tree.gHalf
  refine batch (fun g _ q rest => ?_) more
  refine batch (fun x _ q rest => ?_) rest
  exact record (fun _ => ⟨by simp [tileRec],rfl,rfl⟩) rest

private theorem pay (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.gPay k c r j s u phase q) := by
  unfold Tree.gPay
  split
  · exact record (fun _ => ⟨by simp,rfl,rfl⟩)
      (record (fun _ => ⟨by simp,rfl,rfl⟩) more)
  · exact half (half more)

private theorem gatherTile (hr : r < rows k) (hu : u < 4) (hj : j < tiles k r)
    (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.gTile k c r p I u j q) := by
  dsimp only [Tree.gTile,Tree.gRead,Tree.gFree]
  refine batch ?_ ?_
  · intro g hg q rest
    have := H.setup.tiles_le hr
    exact slots H.started hr (by unfold Box.first; omega) rest
  · split
    · exact wait (wait (pay more))
    split
    · exact wait (wait (pay more))
    · exact wait (pay more)

private theorem gatherIssue (hr : r < rows k) (hu : u < 4)
    (more : H.Ready t m p cs q) :
    H.Ready t m p cs (Tree.gIssue k c r p I u q) := by
  dsimp only [Tree.gIssue,Tree.gDone]
  refine batch (fun _ hj _ rest => gatherTile hr hu hj rest) ?_
  split
  · exact wait (arrive more)
  · exact arrive more

theorem gather (hw : wp t < 8) :
    H.Ready t m 0 (.fixed 2152 (wp t) :: gatherCalls (tasks k H.runs t.1).length)
      (Tree.g t (tasks k H.runs t.1)) := by
  rw [Tree.g,Tree.gStart,Nat.mod_eq_of_lt (show wp t < 2^32 by omega)]
  refine shfl (param (param (param (param (param ?_)))))
  refine route (Tree.gRows t (wp t-4)) gatherCalls 2 rfl (fun _ _ _ => rfl) ?_
  intro r p I raw xs m hr task cont
  rw [Tree.gRows,gatherCalls]
  refine length H.started hr (elect ?_)
  split
  · exact gatherIssue hr (by omega) (barWarp (reply H.started task cont))
  · exact barWarp (reply H.started task cont)

end Ready
end Lachesis.SparseAttention.History
