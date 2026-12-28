import Kernels.FA4SplitContext.CorrCueOffers
import Kernels.FA4SplitContext.W15Results

/-! # The stop packet consumed after both transpose phases
The full wait immediately preceding the read supplies the required
W15 message in each of its four positions. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open W15 (OfferAt)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {j n : Nat} {z : State}
  {xs : List (Entry Location)} {P : Combine.Path H t xs z n}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H) (ht : t.1.val=1)
  (live : t.2.1.val<c.tickets c.batch)

def handoffOffers : List OfferAt := [(5292,fun _ => 0),(5306,fun _ => 2)]

include F D G ht live

private theorem pickup_offers
    (prev : xs[j]? = some (observe 5299 (shared t.2.1.val 2368 8) false)) :
    Covered P j [(5306,fun _ => 2)] (pickup (S.prog.env t) (shared t.2.1.val) c.batch) := by
  refine .wait (.nonmeeting rfl (fun _ => .plain ?_ ?_) (.arrive (.script closing_offers)))
  · rintro _ ⟨_,_,_,_,rfl⟩; simp
  rintro i r point hr ⟨x,y,v,w,rfl⟩ vis
  obtain ⟨lt,_,hw,⟨_,vq,rfl⟩,_⟩ := point.prior (Nat.lt_succ_self j) prev
  have get {s : Nat} (small : s<4) {e : H.E} {u : Val}
      (ev : H.X.ev e = .own t (t,i) 0
        (.acc ⟨shared t.2.1.val (2384+4*s) 4,.read .weak .ret u⟩)) :
      u = .num (W15.value c s) := by
    obtain ⟨q,hq⟩ := H.earlier ev (n:=1) (j:=0)
      (z:=.acc ⟨shared t.2.1.val 2368 8,.read (.strong .acquire .cta) (.wait (.parity false)) vq⟩)
      (.inl lt) (by rw [ownAt,hw]; rfl)
    exact W15.message F D G ht live small ev hq lt
  obtain ⟨_,ev0⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨_,ev1⟩ := vis (k:=0) (j:=1) rfl
  obtain ⟨_,ev2⟩ := vis (k:=0) (j:=2) rfl
  obtain ⟨_,ev3⟩ := vis (k:=0) (j:=3) rfl
  rw [get (s:=0) (by decide) ev0,get (s:=1) (by decide) ev1,
    get (s:=2) (by decide) ev2,get (s:=3) (by decide) ev3]
  rfl

theorem door_offers {winner : Fin 32}
    (wait : xs[j+2+(if winner = (S.prog.env t).lane then 1 else 0)]? =
      some (observe 5299 (shared t.2.1.val 2368 8) false)) :
    Covered P j handoffOffers (handoff (S.prog.env t) (shared t.2.1.val) winner c.batch) := by
  refine .wait (.exchange ?_)
  split
  next yes =>
    rw [if_pos yes] at wait
    exact .arrive (pickup_offers F D G ht live wait)
  next no =>
    rw [if_neg no] at wait
    exact pickup_offers F D G ht live wait

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.door_offers
