import Kernels.FA4SplitContext.InputStatsStore
import Kernels.FA4SplitContext.InputStatsSignal
import Kernels.FA4SplitContext.InputOrdered

/-! # Recovering the contributing lane and comparing any overwriter

The named wait recovers a real arrival at the required visit. Its
script prefix already contains the scalar store. Any other writer
has the same lane and address, so it lies before the same arrival
or after a return covering the read. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Stats
open Front Flow Prepare Exec Soft.Link
open Corr.Fix (Block shift)
open Corr.Fix.Output (atByte)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {r : H.E}
  {i j u d n : Nat} {v : Val} {z : State}
  {Q : Combine.Path H t (B.itinerary H t) z B.fuel}

set_option maxHeartbeats 1900000 in
theorem pair (F : Frame H) (C : Soft.Certified H) (K : Corr.Fix.Certified H)
    (all : ∀ t, H.Present t) (lo : 316≤j) (hi : j<2368)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (ok : Combine.Checked Q (B.itinerary H t).length)
    (hu : u<2) (word : B.Word n d)
    (pt : Combine.Point Q i (B.wordAt H t n u d))
    (read : H.X.ev r=.own t (t,i) 0
      (.acc ⟨shared t.2.1.val (shift t.2.2.val u+1024*d) 4,.read .weak .ret v⟩))
    (hit : H.X.In r (atByte t.2.1.val j)) : KV.Delivered H (atByte t.2.1.val j) r := by
  have law := exchange_rules F C K t.2.1.val hu
  obtain ⟨s,k,e,a,hs,same,who,num,E,heard⟩ := gate_before law ht hw hu word pt read
  have sw : s.2.2.val<256 := by omega
  obtain ⟨z,P,good⟩ := C.active hs sw B (owner.trans same.symm)
  have pos := (Soft.extent B H.contract).1
  obtain ⟨_,gate⟩ := E.at_position (indexed_bar _) good (gates hs sw pos) num
  have raw : atByte t.2.1.val j ∈ Soft.laneWord s (316+1024*d) := by
    rw [In,W15.shared_fp read,Block.same_word same.symm who] at hit
    exact hit
  have first {b l y} (write : H.X.ev b=.own s (s,l) 0
      (.acc ⟨Soft.laneWord s (316+1024*d),.write .weak y⟩)) (lt : l<k) :
      H.X.Cause b r := by
    have left := CausalPo.ordinary (H.po write E.event (.inl lt))
      (by rw [tcgen05,write]) (by rw [tcgen05,E.event]; rfl)
    exact H.ok.base_cause (left.base.trans heard) (by rw [proxy,write]) (by rw [proxy,read])
      (by rw [Exec.address,write,Exec.address,read,Block.same_word same.symm who]; rfl)
  constructor
  · obtain ⟨_,_,_,get,_⟩ := Block.offer_get (p:=p) (f:=f) (t:=s)
      (D:=Soft.actual H s B) pos word
    obtain ⟨lt,rec,hr,shape,_⟩ := gate.prior (Block.offer_lt_gate word) get
    obtain ⟨y,_,_,rfl⟩ := shape
    obtain ⟨w,W⟩ := present_stage (k:=0) (fp:=Soft.laneWord s (316+1024*d))
      (op:=.write .weak y) (all s) hr rfl
    have wr : H.X.Writes w := by rw [Writes,acc?,W.event]; rfl
    refine ⟨w,wr,not_init_own W.event,?_,?_,first W.event lt⟩
    · rw [In,W15.shared_fp W.event]
      exact raw
    rintro rfl
    rw [Writes,acc?,read] at wr
    cases wr
  intro b wr ni atB
  obtain ⟨s',l,d',y,hs',sw',dd,raw',Y⟩ := writer F C lo hi wr ni atB
  obtain ⟨rfl,rfl⟩ := unique hs sw (Block.word_le pos word).2 raw hs' sw' dd raw'
  obtain ⟨m,other,place⟩ := visit good Y
  rcases lt_or_ge n m with later|earlier
  · have back := back_before law ht hw hu word pt read ok hs same who other later place Y.event
    exact .inr (H.ok.base_cause back (by rw [proxy,read]) (by rw [proxy,Y.event])
      (by rw [Exec.address,read,Exec.address,Y.event,Block.same_word same.symm who]; rfl))
  apply Or.inl
  apply first Y.event
  apply (place.order gate).mpr
  rcases Nat.eq_or_lt_of_le earlier with rfl|lt
  · exact Block.offer_lt_gate word
  exact (Block.offer_sorted pos other word lt).trans (Block.offer_lt_gate word)

end Lachesis.FA4SplitContext.Tile.Input.Stats
#print axioms Lachesis.FA4SplitContext.Tile.Input.Stats.pair
