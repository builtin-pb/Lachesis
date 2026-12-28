import Kernels.FA4SplitContext.KVRegion

/-! # A byte of a K or V buffer determines a slot and a strip -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Corr.Fix
open Corr.Fix.Output (atByte)
open Loader
variable {o : Nat} {l : Dispatch.Location}

theorem writer (R : Runner H B t) (C : Certified H) (U : H.Units)
    (lo : 134144≤o) (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (atByte t.2.1.val o)) :
    ∃ j i, Fill R j i w ∧ slice j i≤o ∧ o<slice j i+8192 := by
  obtain ⟨z,b,unit⟩ := high_writer R.lane.frame C lo wr ni hit
  suffices ∃ j i, Fill R j i w by
    obtain ⟨j,i,h⟩ := this
    obtain ⟨_,eq,lg,hg⟩ := (h.area U).inside _ hit
    simp [atByte] at eq
    exact ⟨j,i,h,by omega,by omega⟩
  rcases R.writer U (by omega) unit hit wr with
    ⟨a,ha,b,hb,strip⟩|⟨j,hj,d,hd,strip⟩|⟨j,hj,d,hd,strip⟩
  · obtain ⟨_,eq,_,up⟩ := (strip.query_area U ha hb).inside _ hit
    simp [atByte] at eq
    unfold query at up
    omega
  · exact ⟨_,_,key hj hd strip⟩
  exact ⟨_,_,val hj hd strip⟩

theorem Fill.location (a : Fill R k d w) (U : H.Units)
    (hit : H.X.In w l) :
    ∃ o, l=atByte t.2.1.val o ∧ slice k d≤o ∧ o<slice k d+8192 :=
  (a.area U).inside _ hit

theorem Fill.same (a : Fill R k d w) (b : Fill R j i e) (U : H.Units)
    (ov : H.X.Overlap w e) : k%4=j%4 ∧ d=i := by
  obtain ⟨_,x,y⟩ := ov
  obtain ⟨_,rfl,lo,hi⟩ := a.location U x
  obtain ⟨_,eq,lo',hi'⟩ := b.location U y
  simp [atByte] at eq
  have h := a.fit
  have g := b.fit
  unfold slice at *
  unfold Index.parts at h g
  split_ifs at h g <;> omega

theorem fill_order (law : Exchange R M) (U : H.Units)
    (a : Fill R k d w) (b : Fill R j i e)
    (lt : k<j) (ov : H.X.Overlap w e) (ne : w≠e) : H.X.Cause w e := by
  have base := before_refill law a b lt (a.same b U ov).1
  have left := a.area U
  have right := b.area U
  obtain ⟨l,ha,hb⟩ := ov
  exact .inl (base.one_proxy ne (left.proxy.trans right.proxy.symm)
    (.inr (left.cta.trans right.cta.symm))
    ((left.address ⟨l,ha⟩).trans (right.address ⟨l,hb⟩).symm))

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.fill_order
