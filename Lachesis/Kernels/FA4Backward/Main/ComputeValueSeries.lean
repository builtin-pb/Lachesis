import Kernels.FA4Backward.Main.ComputeValueElected
import Kernels.FA4Backward.Main.ComputeValuePartial

/-! # Selecting the issued product at each stage

The indices of these functions are bounded by construction. A
bundle consists of eight chunks. Its stages run over the query
turns for dK and dV, and over the two key ranks for dQ. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread} {pos : Nat → Nat}
  {j m s i : Nat}

noncomputable def query (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hm : m < work D t) (hs : s < 2) (hi : i < 8) :
    Product.Issued D H j :=
  h.chunk all hj (dq_at h.elect hm hs hi) (Product.ready_dq h.active h.even hs hi _)

noncomputable def key (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) :
    Product.Issued D H j :=
  h.chunk all hj (dk_at h.elect hs hi) (Product.ready_kv h.active h.even (.inr rfl) (.inr rfl) hi _)

noncomputable def value (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) :
    Product.Issued D H j :=
  h.chunk all hj (dv_at h.elect hs hi) (Product.ready_kv h.active h.even (.inl rfl) (.inl rfl) hi _)

noncomputable def score (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) : Product.Issued D H j :=
  h.chunk all hj (score_at h.elect hs hi)
    (Product.ready_score h.active h.even (.inl rfl) (.inl rfl) (.inl rfl) hi)

noncomputable def gv (h : Elected D H t pos) (all : S.prog.Executes H.runs H.X)
    (hj : j < 2) (hs : s < work D t) (hi : i < 8) : Product.Issued D H j :=
  h.chunk all hj (gv_at h.elect hs hi)
    (Product.ready_score h.active h.even (.inr rfl) (.inr rfl) (.inr rfl) hi)

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.score
#print axioms Lachesis.Backward.Main.Issuer.Elected.gv
#print axioms Lachesis.Backward.Main.Issuer.Elected.key
#print axioms Lachesis.Backward.Main.Issuer.Elected.value
#print axioms Lachesis.Backward.Main.Issuer.Elected.query
