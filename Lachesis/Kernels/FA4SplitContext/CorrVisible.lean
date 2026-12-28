import Kernels.FA4SplitContext.CorrCertified

/-! # Visible correction records even on unfinished paths -/
namespace Lachesis.FA4SplitContext
open Front Flow Exec Prepare
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E} {i j n q k v : Nat}
  {fp : List Location} {es : List (Entry Location)} {st : State}

theorem Combine.Point.same_index {P : Combine.Path H t es st n}
    (h : Combine.Point P i k) (h' : Combine.Point P j k) : i=j := by
  exact le_antisymm (le_of_not_gt (fun gt => (lt_irrefl k) ((h'.order h).mp gt)))
    (le_of_not_gt (fun gt => (lt_irrefl k) ((h.order h').mp gt)))

namespace Corr.Fix

theorem Certified.busy (C : Certified H) (ht : t.1.val=1) (warp : t.2.2.val/128=2)
    (ev : H.X.ev w = .own t (t,q) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s = t.2.1.val := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with yes|no
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket yes
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    exact ⟨⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩,own⟩
  obtain ⟨_,_,_,_,_,hx,_,_,bad⟩ := (C.idle ht warp no).weak_store ev
  exact (bad (standby_free warp (List.mem_of_getElem? hx)).free).elim

end Corr.Fix
end Lachesis.FA4SplitContext
