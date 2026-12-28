import Kernels.FA4SplitContext.InputDataWrites
import Kernels.FA4SplitContext.InputStats
import Kernels.FA4SplitContext.InputHigh

/-! # A data read belongs to its own CTA
The reader is either a correction lane or an input to one of the
matrix products. The transpose loads use the same CTA even for the
speculative rows whose destination stores are predicated off. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Payload
open Front Flow Exec Corr.Fix
open Output (atByte used)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {d : H.E}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (K : Certified H) (hj : used j)

include F D G R U K hj in
theorem reader (rd : H.X.Reads d) (nw : ¬H.X.Writes d) (hit : H.X.In d (atByte x j)) :
    H.X.Data d ∧ H.X.originCta d=H.X.home (atByte x j) := by
  cases ev : H.X.ev d with
  | init => exact (rd.not_init ⟨_,_,ev⟩).elim
  | unit z b =>
    obtain ⟨t,ht,who⟩ := from_shared ev hit
    obtain ⟨hw,hx,i,tag,dims,ws,issue⟩ := mma F D G R U ht ev who hit nw
    obtain ⟨B,⟨A⟩⟩ := Matrix.Reader.available F D G R ht hw issue ev
    obtain ⟨_,_,_,_,_,⟨v,op⟩,_⟩ := A.plane U ht rfl hw issue ev hit
    obtain ⟨fp,a⟩ := b
    change a=_ at op
    subst a
    exact ⟨.unit_read ev,unit_origin ht hx.symm ev issue⟩
  | own t q k y =>
    obtain ⟨i,_,rfl,_⟩ := H.own ev
    obtain ⟨ht,_,fp,v,rfl⟩ := Stats.read_info F hj ev rd hit
    refine ⟨.read ev,Bottom.origin ht ?_ ev⟩
    obtain ⟨B,_,z,P,ok,site⟩ := Stats.route F K hj ev rd hit
    rcases site with scalar|⟨_,s,hs,act,m,r,mem,here,hr,shape⟩
    · exact scalar.2.1
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := Transpose.pickup hr shape mem ev
    rw [In,W15.shared_fp ev] at hit
    obtain ⟨_,_,eq⟩ := W15.shared_byte hit
    simp [atByte] at eq
    exact eq.1.symm

end Lachesis.FA4SplitContext.Tile.Input.Payload
#print axioms Lachesis.FA4SplitContext.Tile.Input.Payload.reader
