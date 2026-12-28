import Kernels.FA4Backward.Main.ComputeValueCarryFirst

/-! # Carries in the five product streams

The rank is arbitrary: both issue events are in the same thread,
irrespective of which CTA owns their destination tensor cells. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Product
open Product.Issued (Consecutive Linked)

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : Nat → Nat} {j m : Nat}

theorem gv_step (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (hm : m < work D t)
    {i k : Nat} (hi : i < 8) (hk : k < 8)
    (adj : Adjacent D t 256 (gvAt m i) (gvAt m k)) :
    (h.gv all hj hm hi).Feeds (h.gv all hj hm hk) :=
  h.feeds all order hj (gv_at h.elect hm hi) (gv_at h.elect hm hk)
    (ready_score h.active h.even (.inr rfl) (.inr rfl) (.inr rfl) hi)
    (ready_score h.active h.even (.inr rfl) (.inr rfl) (.inr rfl) hk)
    clean_score (Eq.trans (b:=256) rfl rfl) (Eq.trans (b:=256) rfl rfl) adj

theorem query_step (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (order : Foreign D H t pos) (hj : j < 2) (hm : m < work D t)
    {s q i k : Nat} (hs : s < 2) (hq : q < 2) (hi : i < 8) (hk : k < 8)
    (adj : Adjacent D t 64 (dqAt D t m s i) (dqAt D t m q k)) :
    (h.query all hj hm hs hi).Feeds (h.query all hj hm hq hk) :=
  h.feeds all order hj (dq_at h.elect hm hs hi) (dq_at h.elect hm hq hk)
    (ready_dq h.active h.even hs hi _) (ready_dq h.active h.even hq hk _)
    clean_dq (Eq.trans (b:=128) rfl rfl) (Eq.trans (b:=64) rfl rfl) adj

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.score_step
#print axioms Lachesis.Backward.Main.Issuer.Elected.gv_step
#print axioms Lachesis.Backward.Main.Issuer.Elected.query_step
