import Kernels.FA4SplitContext.CorrWordOffer

/-! # Handshake payloads are ordinary scalar records
The same 128-lane index identifies the sender's shared slot and the
receiver's load. The reference has no writes except in the last phase. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Soft (Transcript)
variable {S : Launches} {t s : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {D : Transcript} {i j k u d q v : Nat}

namespace Block
variable {r w : H.E}

theorem issued_word (P : Along 0 (Soft.trace p f s B D) (H.runs s)) (pres : H.Present s)
    (h : B.Word j d) :
    ∃ w v, H.X.ev w = .own s (s,P.pos (offerWordAt p f s B j d)) 0
        (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak v⟩) ∧
      v<2^32 ∧ B.wordClaim D j d v := by
  obtain ⟨pc,allow,expected,get,ok⟩ := offer_get (p:=p) (f:=f) (t:=s) (D:=D)
    (Soft.extent B H.contract).1 h
  obtain ⟨_,hr,⟨v,small,good,rfl⟩,reply⟩ := P.visit get
  have raw : ownAt H.runs s (P.pos (offerWordAt p f s B j d)) 0 0 =
      some (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak v⟩) := by
    rw [ownAt,hr]
    rfl
  obtain ⟨w,ev⟩ := pres raw
  refine ⟨w,v,ev,small,ok _ good (fun z eq => ?_)⟩
  cases reply z eq
  rfl

theorem accepted_word (Q : Along 0 (itinerary H B t) (H.runs t)) (pres : H.Present t)
    (hu : u<2) (h : B.Word j d) :
    ∃ r, H.X.ev r = .own t (t,Q.pos (wordAt H B t j u d)) 0
      (.acc ⟨shared t.2.1.val (shift t.2.2.val u + 1024*d) 4,
        .read .weak .ret (.num (wordValue H B t j u d))⟩) := by
  obtain ⟨_,hr,_,reply⟩ := Q.visit (word_get H B t hu h)
  cases reply
  exact pres (j:=0) (by rw [ownAt,hr]; rfl)

theorem same_word (same : t.2.1.val=s.2.1.val)
    (who : s.2.2.val = t.2.2.val%128 + 128*u) :
    shared t.2.1.val (shift t.2.2.val u + 1024*d) 4 = Soft.laneWord s (316+1024*d) := by
  rw [Soft.laneWord,Soft.number,shift,same,who]
  congr 1
  omega

theorem word_store (P : Along 0 (Soft.trace p f s B D) (H.runs s)) {fp : List Location}
    (ev : H.X.ev w = .own s (s,i) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ j d, B.Word j d ∧ fp = Soft.laneWord s (316+1024*d) ∧ k=0 ∧
      i=P.pos (offerWordAt p f s B j d) := by
  obtain ⟨_,_,eq,h⟩ := H.own ev
  cases eq
  obtain ⟨a,x,_,_,hx,rfl,sh,idx,bad⟩ := located P h
  have pos := (Soft.extent B H.contract).1
  rcases Soft.weak_at pos hx bad with ⟨j,lt,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨rfl,_,rfl,_⟩ := Soft.scalar_record sh idx
    refine ⟨j+1,0,⟨by omega,?_,.inl rfl⟩,rfl,rfl,?_⟩
    · rw [turns_size]
      omega
    rw [offerWordAt,if_neg (by omega)]
  · obtain ⟨rfl,_,rfl,_⟩ := Soft.scalar_record sh idx
    refine ⟨Soft.size B,0,⟨pos,?_,.inl rfl⟩,rfl,rfl,?_⟩
    · rw [turns_size]
      omega
    rw [offerWordAt,if_pos rfl]
    rfl
  · obtain ⟨rfl,_,rfl,_⟩ := Soft.scalar_record sh idx
    refine ⟨Soft.size B,1,⟨pos,?_,.inr ⟨?_,rfl⟩⟩,rfl,rfl,?_⟩
    · rw [turns_size]
      omega
    · rw [turns_size]
      omega
    rw [offerWordAt,if_pos rfl]

end Block
end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.word_store
