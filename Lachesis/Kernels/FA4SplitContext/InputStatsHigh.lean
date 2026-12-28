import Kernels.FA4SplitContext.InputStatsOrigin
import Kernels.FA4SplitContext.InputStatsPoints
import Kernels.FA4SplitContext.SoftEarlier
import Kernels.FA4SplitContext.SoftRegion
import Kernels.FA4SplitContext.CorrCertified

/-! # All visible correction data reads lie at their script positions

The low reads are ordinary single words. The high reads are in the
distribution suffix. In both cases the current instruction may be
the last visible one in a prefix. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Exec Corr.Fix
open Corr.Fix.Output (atByte used)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {e : H.E} {i k x j : Nat}
  {y : Ev Location} {B : Block c} {z : State}

def Scalar (P : Combine.Path H t (B.itinerary H t) z B.fuel) (i x j : Nat) (e : H.E) :=
  j<2368 ∧ t.2.1.val=x ∧ ∃ u<2, ∃ n d, B.Word n d ∧
    Combine.Point P i (B.wordAt H t n u d) ∧ ∃ v, H.X.ev e=.own t (t,i) 0
      (.acc ⟨shared t.2.1.val (shift t.2.2.val u+1024*d) 4,.read .weak .ret v⟩)

def Gather (P : Combine.Path H t (B.itinerary H t) z B.fuel) (i j : Nat) :=
  2432≤j ∧ ∃ u<2, ∃ act m r,
      act ∈ B.distribution p.ℓ t.2.1.val t.2.2.val u (B.packed H t u) ∧
      Block.Here P i act ∧ (H.runs t)[i]?=some r ∧ act.shape m r

set_option maxHeartbeats 1500000 in
theorem route (F : Frame H) (K : Certified H) (yes : used j)
    (ev : H.X.ev e=.own t (t,i) k y) (rd : H.X.Reads e) (hit : H.X.In e (atByte x j)) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s=t.2.1.val ∧
      ∃ z, ∃ P : Combine.Path H t (B.itinerary H t) z B.fuel,
        Combine.Checked P (B.itinerary H t).length ∧ (Scalar P i x j e ∨ Gather P i j) := by
  obtain ⟨ht,hw,fp,v,rfl⟩ := read_info F yes ev rd hit
  obtain ⟨_,b,eq,own⟩ := H.own ev
  cases eq
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp he
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (atByte x j) := by unfold atByte; infer_instance
  rw [In,fp_own ev] at hit
  have raw : atByte x j ∈ fp := lone.mem.mp hit
  have mem : Seen r x j := ⟨_,_,List.mem_flatten.mpr
    ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩,raw⟩
  have nonempty : r≠⟨[],[]⟩ := by rintro rfl; simp at hs
  have live : t.2.1.val < c.tickets c.batch := by
    by_contra! ended
    obtain ⟨_,P,ok⟩ := K.idle ht hw ended
    obtain ⟨_,_,_,get,shape⟩ := Soft.Link.at_record ok ev hr nonempty
    exact idle hw _ (List.mem_of_getElem? get) shape yes mem
  obtain ⟨B,owner⟩ := Soft.live_block H live
  obtain ⟨z,P,ok⟩ := K.active ht hw B owner
  obtain ⟨d,a,pt,get,shape⟩ := Soft.Link.at_record ok ev hr nonempty
  refine ⟨B,owner,z,P,ok,?_⟩
  rcases Points.itinerary H B t hw get shape yes mem with
    ⟨u,hu,n,l,word,at_⟩|⟨hi,late,u,hu,inside⟩
  · rw [Nat.zero_add] at at_
    subst d
    cases Option.some.inj (get.symm.trans (B.word_get H t hu word))
    obtain ⟨_,rfl⟩ := shape
    have zero : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
      (show k<1 from (List.getElem?_eq_some_iff.mp hs).1))
    subst k
    cases hs
    have one := List.mem_singleton.mp (List.mem_of_getElem? hj)
    cases one
    obtain ⟨o,ho,eq⟩ := W15.shared_byte raw
    simp [atByte,Corr.Fix.shift] at eq
    have dl : l≤1 := by have := word.2.2; omega
    exact .inl ⟨by omega,by omega,u,hu,n,l,word,pt,_,ev⟩
  rw [Nat.zero_add] at late
  refine .inr ⟨hi,u,hu,a,_,r,inside,?_,hr,shape⟩
  rw [Block.itinerary,Block.separate,List.getElem?_append_right late] at get
  exact ⟨_,get,by rw [Nat.add_sub_of_le late]; exact pt⟩

theorem high (F : Frame H) (K : Certified H) (hi : 2432≤j)
    (ev : H.X.ev e=.own t (t,i) k y) (rd : H.X.Reads e) (hit : H.X.In e (atByte x j)) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s=t.2.1.val ∧
      ∃ z, ∃ P : Combine.Path H t (B.itinerary H t) z B.fuel,
        Combine.Checked P (B.itinerary H t).length ∧ ∃ u<2, ∃ act m r,
          act ∈ B.distribution p.ℓ t.2.1.val t.2.2.val u (B.packed H t u) ∧
          Block.Here P i act ∧ (H.runs t)[i]?=some r ∧ act.shape m r := by
  obtain ⟨B,owner,z,P,ok,kind⟩ := route F K ⟨by omega,.inr hi⟩ ev rd hit
  exact ⟨B,owner,z,P,ok,(kind.resolve_left (fun low => by have := low.1; omega)).2⟩

end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.high
