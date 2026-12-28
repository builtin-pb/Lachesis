import Kernels.FA4SplitContext.InputPayment
import Kernels.FA4SplitContext.QueryPresent
import Kernels.FA4SplitContext.QueryLatest

/-! # Each input read has been written and is ordered against all other writers -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
open Loader
open Corr.Fix (Certified)
open Corr.Fix.Output (atByte)
variable {x o : Nat} {l : Dispatch.Location} {z : H.E} {v : Val}

structure Delivered (H : History c S p f a) (l : Dispatch.Location) (q : H.E) : Prop where
  prior : ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w l ∧ w≠q ∧ H.X.Cause w q
  order : ∀ {w}, H.X.Writes w → ¬H.X.IsInit w → H.X.In w l → H.X.Cause w q ∨ H.X.Cause q w

theorem copy_order (R : Runner H B t) (U : H.Units) (C : Certified H)
    (take : Use M k q) (rd : Matrix.Fetch H u.2.1.val (Matrix.buffer (k%4)) 24576 q)
    (hi : o<Matrix.buffer (k%4)+8192*Index.parts k) (hit : H.X.In q (atByte x o)) :
    Delivered H (atByte x o) q := by
  rw [M.owner.symm.trans R.owner] at rd
  obtain ⟨_,eq,low,up⟩ := rd.inside _ hit
  simp only [atByte,Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq,true_and,and_true] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have law := exchange R M U
  constructor
  · obtain ⟨d,w,fill,wr,there,ni⟩ := present R U take low hi
    have last := latest law U C fill take rd wr ⟨_,there⟩
    exact ⟨w,wr,ni,there,last.different,last.ordered⟩
  intro w wr ni there
  obtain ⟨j,d,fill,lo,hi⟩ := writer R C U (by unfold Matrix.buffer at low;omega) wr ni there
  have slot : j%4=k%4 := by
    have hd := fill.fit
    unfold Index.parts at hd
    unfold slice at lo hi
    unfold Matrix.buffer at low up
    split at hd <;> omega
  have ne : w≠q := by rintro rfl; exact rd.plain wr
  rcases le_or_gt j k with le|lt
  · exact .inl (delivery law U fill take le slot rd ⟨_,there⟩ ne)
  exact .inr (reuse_order law U fill take lt slot.symm rd ⟨_,there⟩ ne.symm)

theorem query_order (R : Runner H B t) (M : Reader H B u) (U : H.Units) (C : Certified H)
    (hs : s<2) (hj : j<Soft.size B) (hk : k<12)
    (pt : Combine.Point M.path i (Matrix.Leader.base c p u B.b+Matrix.Index.q s j k))
    (ev : H.X.ev z=.own u (u,i) 0 (.issue (.mma (64*s) (128,64) false)))
    (unit : H.X.ev q=.unit z ⟨Matrix.qBytes u.2.1.val s k,.read .weak (.feed .src) v⟩)
    (hit : H.X.In q l) : Delivered H l q := by
  constructor
  · obtain ⟨d,hd,w,strip,wr,there,ni⟩ := query_present R M U hs hj hk pt ev unit hit
    have last := query_latest C U hs hd hj hk pt ev unit strip wr ⟨_,there⟩
    exact ⟨w,wr,ni,there,last.different,last.ordered⟩
  intro w wr ni there
  obtain ⟨o,rfl,lo,hi⟩ := (Matrix.query_fetch ev hk unit).inside _ hit
  rw [M.owner.symm.trans R.owner] at there
  unfold Matrix.queries at lo hi
  rcases query_writer R U (by omega) (by omega) wr ni there with ordinary|⟨s',hs',d,hd,h,l,u'⟩
  · rw [R.owner.symm.trans M.owner] at there
    exact .inr (Corr.Fix.Overlay.read_first M.frame M.domains M.setup M.receipt C
      M.lane.1 M.lane.2.2 ev unit wr ordinary ⟨_,hit,there⟩)
  unfold query at l u'
  obtain rfl : s=s' := by omega
  exact .inl (query_latest C U hs hd hj hk pt ev unit h wr ⟨_,there⟩).ordered

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.copy_order
#print axioms Lachesis.FA4SplitContext.Tile.KV.query_order
