import Kernels.FA4Backward.Main.ComputeValueForeign
import Kernels.FA4Backward.Main.ComputeValueKV
import Kernels.FA4Backward.Main.ComputeValueScore

/-! # Score carries

Route the equalities of projections through their constants to avoid
normalizing the two entire descriptor expressions in the kernel.

The rank is arbitrary: both issue events are in the same thread,
irrespective of which CTA owns their destination tensor cells. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Product
open Product.Issued (Consecutive Linked)

set_option maxHeartbeats 1600000
set_option maxRecDepth 2048

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : Nat → Nat} {j m : Nat}

theorem score_step (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (hm : m < work D t)
    {i k : Nat} (hi : i < 8) (hk : k < 8)
    (adj : Adjacent D t 0 (scoreAt m i) (scoreAt m k)) :
    (h.score all hj hm hi).Feeds (h.score all hj hm hk) :=
  h.feeds all order hj (score_at h.elect hm hi) (score_at h.elect hm hk)
    (ready_score h.active h.even (.inl rfl) (.inl rfl) (.inl rfl) hi)
    (ready_score h.active h.even (.inl rfl) (.inl rfl) (.inl rfl) hk)
    clean_score (Eq.trans (b:=256) rfl rfl) (Eq.trans (b:=0) rfl rfl) adj

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.score_step
