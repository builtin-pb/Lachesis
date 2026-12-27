import Kernels.SparseAttention.Visit
import Kernels.SparseAttention.CancelRoute
import Kernels.SparseAttention.Spec

/-! # Contributors to an mbarrier phase

Seat zero on a transaction word gives the byte count. The other
seats are the transfers, including one credit in place of the sixteen
transfers of a skipped gather half. The ordinal of a tile on a CTA
counts across row boundaries. -/

namespace Lachesis.SparseAttention
open Front

def AtTile (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas) (i r j : Nat) : Prop :=
  ∃ p I, Visit k c 0 0 (tasks k runs c) r p I ∧ j < tiles k r ∧ I+j = i

def GatherSeat (k : KLaunch) (r j seat : Nat) : Prop :=
  ∃ u < 4, ∃ v < (if skipped k r j u then 1 else 16), seat = 1+16*u+v

/-- For each aligned barrier word of the prologue, the number of
seats before any gather credits. -/
def baseSeats (o : Nat) : Nat :=
  if o = 229400 then 9 else if o = 229408 then 3 else
  if o = 229536 then 64 else if 229544 ≤ o ∧ o < 229568 then 128 else
  if o = 229568 then 4 else if 229576 ≤ o ∧ o < 229600 then 8 else
  if 229600 ≤ o ∧ o < 229624 then 128 else
  if o = 229624 then 2 else if o = 229632 then 330 else 1

def Required (k : KLaunch) (runs : Thread k → List Rec) (c : Fin k.nctas)
    (o phase seat : Nat) : Prop :=
  seat < baseSeats o ∨ 229488 ≤ o ∧ o < 229536 ∧
    ∃ r j, AtTile k runs c (3*phase+(o-229488)/16) r j ∧ GatherSeat k r j seat

end Lachesis.SparseAttention
