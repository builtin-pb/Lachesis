import Kernels.FA4SplitContext.CorrOverlayComplete
import Kernels.FA4SplitContext.CorrOverlayRead

/-! # All Q reads precede every overlapping ordinary store

The output lanes and the issuer may stand at different cuts. A visible
store already proves that its final wait and the unique commit ran.
The issuing lane places each Q read before that commit. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Exec Prepare Tile
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s t : S.Thread} {e j w : H.E} {k stage m o : Nat}
  {v : Val}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
  (C : Certified H)

include F D G R C

theorem read_first
    (hs : s.1.val=1) (warp : s.2.2.val/32=12)
    (issued : H.X.ev j = .own s (s,k) 0 (.issue (.mma (64*stage) (128,64) false)))
    (unit : H.X.ev e = .unit j ⟨Matrix.qBytes s.2.1.val stage m,.read .weak (.feed .src) v⟩)
    (wr : H.X.Writes w) (ordinary : H.X.IsThread w)
    (overlap : H.X.Overlap e w) :
    H.X.Cause e w := by
  obtain ⟨l,read,hit⟩ := overlap
  rw [In,fp_unit unit] at read
  simp only [Matrix.qBytes,Matrix.operand,List.map_flatMap,List.map_map] at read
  obtain ⟨row,_,read⟩ := List.mem_flatMap.mp read
  obtain ⟨col,_,read⟩ := List.mem_flatMap.mp read
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp read
  let o := Matrix.atByte (Matrix.queries stage) 128 row (16*m+col) d
  change H.X.In w (Output.atByte s.2.1.val o) at hit
  have lo : 3072≤o := by unfold o Matrix.atByte Matrix.queries; omega
  obtain ⟨_,_,_,_,ev⟩ := ordinary
  rcases output_owner F (j:=o) (x:=s.2.1.val) (by unfold Output.used; omega)
    wr (not_init_own ev) hit with ⟨t,q,b,ls,n,ht,same,role,store⟩|⟨_,_,_,h⟩
  · have group : t.2.2.val/128=2 := role.resolve_left (by rintro ⟨bad,_⟩; omega) |>.2
    obtain ⟨B,owner⟩ := C.busy ht group store
    have live : t.2.1.val<c.tickets c.batch := by
      rw [← owner]
      exact (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
    obtain ⟨_,_,_,hn,_⟩ := H.graph
    have active := C.active ht group B owner
    unfold Block.itinerary at active
    obtain ⟨_,P,ok⟩ := active
    obtain ⟨u,hu,g,hg,d,hd,i,hi,_,_,get,pc,_,pos,_,rfl,rfl⟩ :=
      cell_place group ok hn store hit
    have guard := protect pos hu hg hd get pc store
    have waited : ∃ r, H.X.fp r = shared t.2.1.val (160+8*u) 8 ∧ H.X.Reads r ∧ H.X.obj r := by
      obtain ⟨r,_,_,_,_,wait,_⟩ := guard
      exact ⟨r,W15.shared_fp wait,by rw [Exec.Reads,acc?,wait]; rfl,by rw [obj,acc?,wait]; rfl⟩
    obtain ⟨_,_,last⟩ := occupied F D G R live hu waited
    obtain ⟨_,_,_,_,checked⟩ := active_matrix F D G R hs warp (by rwa [← same])
    have before : ∀ y, Posted H t.2.1.val u y → H.X.po j y := by
      intro y posted
      rw [same] at posted
      obtain ⟨s',k',r,x,hr,notEmpty,issue'⟩ := H.issuer unit
      cases issued.symm.trans issue'
      exact posted.early hu checked hs warp issued hr notEmpty
    rw [← same] at unit
    exact before_read last ht hs same.symm issued unit before store guard
  cases ev.symm.trans h

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.read_first
