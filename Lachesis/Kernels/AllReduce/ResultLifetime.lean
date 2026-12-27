import Kernels.AllReduce.ResultAccess
import Kernels.AllReduce.OrderExit

/-! # Each unit's work is a copy or count increment, with no cancellation -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} {B : Buffers A}

theorem no_retry (H : History S C) : ¬H.X.RetryCancel := by
  rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,issued,_⟩
  exact H.no_request issued

theorem Transfers.no_outside (T : Transfers B) : ¬H.X.OutsideLifetime := by
  rintro ⟨_,_,remote|⟨_,i,r,_,issued⟩,_⟩
  · exact T.no_remote remote
  unfold asyncOp at issued
  split at issued
  · next t q k c ev =>
    cases issued
    exact H.no_request ev
  · cases issued

end Lachesis.AllReduce.History
