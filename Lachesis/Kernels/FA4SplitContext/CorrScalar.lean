import Kernels.FA4SplitContext.CorrWordEvents
import Kernels.FA4SplitContext.CorrWriterGraph

/-! # One softmax lane per shared scalar

The same word receives scales, then the final sum. A separate word
receives the reference. The address determines the lane and the word,
and the instruction record determines the event within a visit. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
open Soft (Transcript)
variable {S : Launches} {t s : S.Thread} {c : FA4SplitContext.Call}
  {p f a : Launched} {H : History c S p f a} {B : Block c}
  {D : Transcript} {i j d k v u : Nat} {l : Location} {w b : H.E} {fp : List Location}

private theorem scalar_place (C : Soft.Certified H) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ev : H.X.ev w = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩)) :
    ∃ h ≤ 1, fp = Soft.laneWord t (316+1024*h) := by
  obtain ⟨_,_,_,_,_,hx,shape,raw,bad⟩ := (C.active ht hw B owner).weak_store ev
  rcases Soft.weak_at (Soft.extent B H.contract).1 hx bad with
    ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨0,by decide,(Soft.scalar_record shape raw).2.2.1⟩
  · exact ⟨0,by decide,(Soft.scalar_record shape raw).2.2.1⟩
  exact ⟨1,by decide,(Soft.scalar_record shape raw).2.2.1⟩

theorem Block.scalar_owner (F : Frame H) (C : Soft.Certified H)
    (P : Along 0 (Soft.trace p f s B D) (H.runs s))
    (hs : s.1.val=1) (sw : s.2.2.val<256)
    (owner : c.owner B.b (256*B.m) B.h B.s=s.2.1.val) (hd : d ≤ 1)
    (at_ : l ∈ Soft.laneWord s (316+1024*d))
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l) :
    ∃ n v, B.Word n d ∧ H.X.ev w = .own s (s,P.pos (offerWordAt p f s B n d)) 0
      (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak v⟩) := by
  unfold Soft.laneWord Soft.number at at_
  obtain ⟨o,ho,rfl⟩ := W15.shared_byte at_
  rcases output_owner F (by unfold Output.used; omega) wr ni hit with
    ⟨t,q,k,fp,v,ht,cta,⟨_,hw⟩|⟨_,_⟩,ev⟩|⟨_,_⟩
  · obtain ⟨h,dh,rfl⟩ := scalar_place C ht hw (owner.trans cta.symm) ev
    rw [In,W15.shared_fp ev] at hit
    obtain ⟨i,hi,eq⟩ := W15.shared_byte hit
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq,true_and,and_true,Soft.number] at eq
    have same := AllReduce.thread_ext (ht.trans hs.symm) cta (by omega)
    subst t
    obtain ⟨n,d',hn,same,rfl,rfl⟩ := Block.word_store P ev
    have oe := congrArg List.head? same
    change some (some 1,Loc.byte "__dynamic_shmem__0" (some (s.2.1.val,none))
      (4*s.2.2.val+(316+1024*h))) =
      some (some 1,Loc.byte "__dynamic_shmem__0" (some (s.2.1.val,none))
      (4*s.2.2.val+(316+1024*d'))) at oe
    simp only [Option.some.injEq,Prod.mk.injEq,Loc.byte.injEq,true_and] at oe
    obtain rfl : d'=d := by omega
    rw [same] at ev
    exact ⟨n,v,hn,ev⟩
  · omega
  omega

theorem Block.scalar_unique (P : Along 0 (Soft.trace p f s B D) (H.runs s)) (hj : B.Word j d)
    (wr : H.X.ev w = .own s (s,P.pos (offerWordAt p f s B j d)) 0
      (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak v⟩))
    (wr' : H.X.ev b = .own s (s,P.pos (offerWordAt p f s B j d)) 0
      (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak u⟩)) : w=b := by
  obtain ⟨_,_,_,get,_⟩ := offer_get (p:=p) (f:=f) (t:=s) (D:=D)
    (Soft.extent B H.contract).1 hj
  obtain ⟨_,hr,⟨_,_,_,rfl⟩,_⟩ := P.visit get
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have only {e y} (ev : H.X.ev e = .own s (s,P.pos (offerWordAt p f s B j d)) 0 y) :
      name e = .own s (P.pos (offerWordAt p f s B j d)) 0 0 := by
    obtain ⟨_,k,eq,named,raw⟩ := Prog.own_name hn ev
    cases eq
    cases k with
    | zero => exact named
    | succ => simp [ownAt,hr] at raw
  exact inj ((only wr).trans (only wr').symm)

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.scalar_owner
