import Kernels.SparseAttention.PeerTile
import Kernels.SparseAttention.SoftFinish
import Kernels.SparseAttention.OutputPlan

/-! # Only the sum store spends a peer slot after the final tile -/

namespace Lachesis.SparseAttention.Soft.Checks
open Front Lachesis.Flow

variable {k : KLaunch} {t : Thread k} {q : Tree} {p : Permit}
  {r i j s a x y z w : Nat} {f : Nat → Nat} {live : Bool}

private theorem host (tail : Checks t p q) :
    Checks t p (Tree.store 4 (wordsAt k a 4 1) [x] q) := by
  refine awayStore ?_ tail
  intro c o peer xs hx hit
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,eq⟩ := List.mem_map.mp hit
  unfold Box.hostAt at eq
  cases haveLoc : k.allocLoc 1 (a+u*4+v) with
  | none =>
    rw [haveLoc] at eq
    have := (Loc.byte.inj eq).2.2
    unfold PeerByte at peer
    omega
  | some l =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap haveLoc
    rw [haveLoc] at eq
    cases eq

private theorem stats (tail : Checks t p q) : Checks t p (Tree.softStats t r x z q) := by
  unfold Tree.softStats
  refine remember fun _ => read fun _ _ => ?_
  refine host ?_
  exact read fun _ _ => host tail

private theorem reciprocal {next : Bool → Nat → Tree}
    (tail : ∀ l a, Checks t p (next l a)) :
    Checks t p (Tree.softReciprocal t x y next) :=
  read fun _ _ => remember fun _ => meeting fun _ _ => tail _ _

theorem finish {next : Bool → Nat → Tree}
    (tail : ∀ l a, Checks t (available 0 230180) (next l a)) :
    Checks t (available 0 230176) (Tree.softFinish t r i x y z next) := by
  refine wait (spend (a := .scalar 230176) (z := available 0 230180)
    (fun _ hu => .scalar (.inr rfl) hu) le_rfl (by decide : ¬230180 ≤ 230176) ?_ ?_)
  · rintro (_|_) ok
    · exact ok
    · exact Nat.le_trans (by decide : 230176 ≤ 230180) ok
  refine meeting fun _ _ => read fun _ _ => remember fun _ => read fun _ _ => ?_
  by_cases hi : t.2.val < 64
  · rw [ite_eq_left hi]
    refine remember fun _ => ?_
    exact stats (reciprocal tail)
  · rw [ite_eq_right hi]
    exact reciprocal tail

private theorem chunk {v : Nat} {next : Told → Pick → Tree}
    (hw : wp t < 4) (hs : s < 3) (hj : j < 4) (hv : v < 8)
    (tail : ∀ u v, Checks t p (next u v)) :
    Checks t p (.ask (Output.chunk t.1 (Output.dest s t.2 j v) a f) next) := by
  refine .step (q := p) ?_ tail
  rintro m u pick _ ⟨y,_,rfl⟩ _
  refine .idle ?_
  rintro c o peer ⟨st,ys,val,e,h,hit⟩
  obtain rfl := (Option.some.inj e).symm
  have val := List.mem_singleton.mp h
  cases val
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp hit
  unfold wp at hw
  exact peer.output hs (by omega : t.2.val < 128) hj hv (List.mem_range.mp hx)
    (Loc.byte.inj eq).2.2

private theorem write (hw : wp t < 4) (hs : s < 3) (hj : j < 4) (tail : Checks t p q) :
    Checks t p (Tree.oWrite t s j a f q) :=
  loop (fun _ hv _ cont => chunk hw hs hj hv fun _ _ => cont) tail

private theorem send (tail : Checks t p q) : Checks t p (Tree.oSend t r s j q) := by
  unfold Tree.oSend
  split
  · refine meeting fun _ _ => ?_
    split
    · exact fixed (by simp [Wrote,storeRec]) tail
    · exact tail
  · exact tail

private theorem syncOut (tail : Checks t p q) : Checks t p (Tree.oBarrier t j q) := by
  refine fence ?_
  split
  · exact fence (meeting fun _ _ => tail)
  · exact meeting fun _ _ => tail

private theorem batch (hw : wp t < 4) (hs : s < 3) (hj : j < 4) (tail : Checks t p q) :
    Checks t p (Tree.oBatch t r s j live a q) := by
  unfold Tree.oBatch
  split
  · exact transfer fun _ _ => meeting fun _ _ => write hw hs hj (syncOut (send tail))
  · exact write hw hs hj (syncOut (send tail))

theorem output (hw : wp t < 4) (tail : Checks t p q) :
    Checks t p (Tree.output t r i live a q) := by
  refine wait (fence (fence (loop ?_ (fixed (by simp [Wrote]) tail))))
  exact fun _ hj _ cont => batch hw (by omega) hj cont

end Lachesis.SparseAttention.Soft.Checks
#print axioms Lachesis.SparseAttention.Soft.Checks.output
