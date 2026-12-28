import Kernels.FA4SplitContext.CopyPayment

/-! # The signal and the writes refer to the same asynchronous issue

Their membership in a transfer is known separately. Only the first
event of that instruction can launch a copy, even if the instruction
also reports a failure. -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x u j k i d : Nat} {y : Entry Location}
open Soft.Link (Stage)
namespace Runner
variable {R : Runner H B t} {q w z : H.E} {v : Val} {a b s : Nat} {sel : Bool}

theorem opening (hk : k<2*Soft.size B) (hd : d<Index.parts k)
    (pt : R.Point i (payAt k (d+1))) {r : Record} (hr : (H.runs t)[i]?=some r) :
    r.own[0]?=some [.issue .bulkMb] := by
  have ne : B.b≠4294967295 := by
    have := R.lane.host
    have := H.contract.batch_le
    omega
  have bound : k/2 ≤ Partial.high c B.b B.s-1-Partial.low c B.b B.s := by
    unfold Soft.size at hk
    omega
  rw [payAt,Index.openAt,show 3+2*(d+1)=5+2*d by omega] at pt
  unfold Index.parts at hd
  split_ifs at pt hd
  · obtain ⟨_,hit⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h bound hd ne
    obtain ⟨_,_,rfl⟩ := pt.shape (R.get hit) hr
    rfl
  obtain ⟨_,_,_,hit⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h ne bound hd
  obtain ⟨_,_,_,⟨_,eq,_⟩,_⟩ := pt.shape (R.get hit) hr
  rw [eq];rfl

theorem Payment.issuer (paid : R.Payment k (d+1) q) (pt : R.Point i (payAt k (d+1)))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb)) :
    H.X.issueOf q=some z ∧ H.X.obj q := by
  have rep := paid.at_
  rw [if_neg (Nat.succ_ne_zero _)] at rep
  obtain ⟨j,y,_,p,issue,sig,_⟩ := rep
  obtain rfl := Combine.Point.same_index pt p
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have label {e} (occ : H.X.ev e=.own t (t,i) 0 (.issue .bulkMb)) :
      name e=.own t i 0 0 := by
    obtain ⟨_,n,eq,key,hit⟩ := Prog.own_name hn occ
    cases eq
    obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp hit
    rw [opening paid.bound paid.fit pt hr,Option.bind_some] at hit
    cases n with
    | zero => exact key
    | succ n => simp at hit
  obtain rfl : z=y := inj ((label ev).trans (label issue).symm)
  exact ⟨by rw [issueOf,sig],by rw [obj,acc?,sig];rfl⟩

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Payment.issuer
