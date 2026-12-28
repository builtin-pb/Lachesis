import Kernels.FA4SplitContext.CorrCertified

/-! # Partial writes in prefixes respect the actual scheduler count -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Exec Prepare
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {w : H.E}
  {l : Location} {x : Buffer} {off b i h s : Nat}
  (C : Certified H) (G : Frame H) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w) (hit : H.X.In w l)

include C G wr ni hit

theorem Certified.target (hx : x ∈ [Buffer.part,.logs])
    (lt : off<c.bytes x) (at_ : AtByte f.ℓ (c.base x+off) l) :
    ∃ (B : Block c) (tid start n pc k : Nat), B.Target tid x start n pc k ∧ start ≤ off ∧ off < start+n := by
  obtain ⟨t,ht,warp,_,_,_,_,ev⟩ := origin G hx lt at_ wr ni hit
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with yes|no
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket yes
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    let B : Block c := ⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩
    have ok := C.active ht warp B own
    unfold Block.itinerary at ok
    obtain ⟨_,_,_,_,_,hx,shape,idx,wr⟩ := ok.weak_store ev
    obtain ⟨site,_⟩ := Block.store_position warp hx wr
    obtain ⟨loc,mem,rfl⟩ := at_
    obtain ⟨_,pad|⟨y,j,n,T,rfl⟩⟩ := site.effect shape idx
    · obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := pad
      rw [In,W15.shared_fp ev] at hit
      obtain ⟨_,_,impossible⟩ := W15.shared_byte hit
      contradiction
    have sz := T.room H.contract
    rw [In,fp_own ev,Ev.fp,H.heap_names (i:=1) (by simp [H.launches])
      (fun _ => bytesAt.heap (H.bytes y sz))] at hit
    have hl : loc ∈ arrayBytes c p.ℓ y j n := by simpa using hit
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hl
    have bound := List.mem_range.mp hd
    have addr : AtByte f.ℓ (c.base y+(j+d)) (none,arrayLoc c p.ℓ y (j+d)) := by
      refine ⟨_,?_,rfl⟩
      simpa only [KLaunch.allocLoc,H.contract.same.1] using H.array_loc y (j+d) (by omega)
    obtain ⟨rfl,rfl⟩ := AtByte.same H.contract lt (by omega) ⟨_,mem,rfl⟩ addr
    exact ⟨B,_,_,_,_,_,T,by omega,by omega⟩
  obtain ⟨_,_,_,_,_,hx,_,_,bad⟩ := (C.idle ht warp no).weak_store ev
  exact (bad (standby_free warp (List.mem_of_getElem? hx)).free).elim

theorem Certified.unused (hb : b<c.batch) (hi : i<c.nq b)
    (hh : h<16) (hs : s<c.splits) (unused : c.count b ≤ s) :
    (∀ j < 512, ¬AtByte f.ℓ (c.base .part + 4*c.vector (c.q b+i) h 0 s + j) l) ∧
    (∀ j < 4, ¬AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q b+i) h s + j) l) := by
  have K := H.contract
  constructor
  · intro j hj addr
    rw [Nat.add_assoc] at addr
    have room := Call.vector_bound (K.query_lt hb hi) hh (show 127 < 128 by decide) hs
    obtain ⟨B,_,_,_,_,_,T,lo,up⟩ := C.target G wr ni hit (x:=.part) (by simp)
      (by unfold Call.vector at room ⊢; omega) addr
    obtain ⟨d,hd,⟨_,left,right⟩|⟨bad,_⟩⟩ := T.used K
    · let o := 4*c.vector (c.q b+i) h 0 s+j - 4*c.vector (c.q B.b+d) B.h 0 B.s
      have live : AtByte f.ℓ (c.base .part+4*c.vector (c.q B.b+d) B.h 0 B.s+o) l := by
        convert addr using 1
        unfold o
        omega
      rw [← Nat.add_assoc] at addr
      exact K.part_unused (count:=c.count) B.hb hd B.hh (by unfold o; omega) B.hs live hb hi hh hj unused addr
    contradiction
  intro j hj addr
  rw [Nat.add_assoc] at addr
  have room := Call.logIndex_bound (K.query_lt hb hi) hh hs
  obtain ⟨B,_,_,_,_,_,T,lo,up⟩ := C.target G wr ni hit (x:=.logs) (by simp) (by omega) addr
  obtain ⟨d,hd,⟨bad,_⟩|⟨_,eq,len⟩⟩ := T.used K
  · contradiction
  have live : AtByte f.ℓ (c.base .logs + 4*c.logIndex (c.q B.b+d) B.h B.s + j) l := by
    convert addr using 1
    omega
  rw [← Nat.add_assoc] at addr
  exact K.log_unused (count:=c.count) B.hb hd B.hh hj B.hs live hb hi hh hj unused addr

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.unused
