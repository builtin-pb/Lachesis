import Kernels.SparseAttention.GuideProducer
import Kernels.SparseAttention.GuideInput

/-! # The rotary copy lanes have no additional meetings -/

namespace Lachesis.SparseAttention.History.Ready
open Front CLC

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {m p c r l i I n : Nat} {q : Tree}

private theorem copies (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.rotaryCopies k c r l i q) := by
  unfold Tree.rotaryCopies
  refine batch (fun g _ q rest => ?_) more
  exact record (fun _ => ⟨by simp,rfl,rfl⟩) rest

private theorem tile (hr : r < rows k) (hl : l < 64) (hi : i < tiles k r)
    (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.rotaryTile k c r l p I i q) := by
  have done : H.Ready t m p [] (Tree.rotaryArrive c (I+i) l q) :=
    record (fun _ => ⟨by simp,rfl,rfl⟩) more
  unfold Tree.rotaryTile Tree.rotarySlots
  refine batch ?_ (wait ?_)
  · intro g hg q rest
    exact slots H.started hr (H.setup.index_lt (j := l/8+8*g) hr hi (by omega)) rest
  · split
    · exact wait (fence (copies done))
    · exact fence (copies done)

theorem rotary :
    H.Ready t m 0 [] (Tree.rotary t (tasks k H.runs t.1)) := by
  have hl : t.2.val - 320 < 64 := by have := H.setup.thread t; omega
  refine param (param (param (param (param (param (param ?_))))))
  refine route (Tree.rotaryRows k t.1 (t.2.val-320)) (fun _ => []) 0 rfl
    (fun _ _ _ => rfl) ?_
  intro r p I raw xs m hr task cont
  rw [Tree.rotaryRows]
  exact length H.started hr
    (batch (fun i hi _ rest => tile hr hl hi rest) (reply H.started task cont))

end Lachesis.SparseAttention.History.Ready
