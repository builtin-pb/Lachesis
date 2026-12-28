import Kernels.FA4SplitContext.KVRegion
import Kernels.FA4SplitContext.MatrixQueryFill
import Kernels.FA4SplitContext.MatrixWindow

/-! # A Q byte's only possible earlier writer is its own loader strip -/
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
variable {z : H.E} {v : Val}

theorem query_writer (R : Runner H B t) (U : H.Units)
    (lo : 3072≤o) (hi : o<134144)
    (wr : H.X.Writes w) (ni : ¬H.X.IsInit w)
    (hit : H.X.In w (atByte t.2.1.val o)) :
    H.X.IsThread w ∨ ∃ s<2, ∃ d<3, R.StripWrite (Index.query s+(5+2*d)) w ∧
      query s d≤o ∧ o<query s d+16384 := by
  rcases output_owner R.lane.frame (x:=t.2.1.val) (j:=o) (by unfold Output.used;omega)
      wr ni hit with ⟨_,_,_,_,_,_,_,_,ev⟩|⟨_,_,_,unit⟩
  · exact .inl ⟨_,_,_,_,ev⟩
  rcases R.writer U (by omega) unit hit wr with
    ⟨a,ha,b,hb,h⟩|⟨j,hj,d,hd,h⟩|⟨j,hj,d,hd,h⟩
  · obtain ⟨_,eq,low,up⟩ := (h.query_area U ha hb).inside _ hit
    simp [atByte] at eq
    exact .inr ⟨a,ha,b,hb,h,by omega,by omega⟩
  · obtain ⟨_,eq,low,_⟩ := (h.key_area U hj hd).inside _ hit
    simp [atByte] at eq
    unfold slice at low
    omega
  obtain ⟨_,eq,low,_⟩ := (h.value_area U hj hd).inside _ hit
  simp [atByte] at eq
  unfold slice at low
  omega

theorem query_latest (C : Certified H) (U : H.Units)
    (hs : s<2) (hd : d<3) (hj : j<Soft.size B) (hk : k<12)
    (pt : Combine.Point M.path i (Matrix.Leader.base c p u B.b+Matrix.Index.q s j k))
    (ev : H.X.ev z=.own u (u,i) 0 (.issue (.mma (64*s) (128,64) false)))
    (unit : H.X.ev q=.unit z ⟨Matrix.qBytes u.2.1.val s k,.read .weak (.feed .src) v⟩)
    (h : R.StripWrite (Index.query s+(5+2*d)) w)
    (wr : H.X.Writes w) (touch : ∃ l, H.X.In w l) : Latest H w q := by
  have rd := Matrix.query_fetch ev hk unit
  have ne : w≠q := fun eq => rd.plain (eq ▸ wr)
  have edge : H.X.IssueEdge z q := by rw [IssueEdge,obj,acc?,issueOf,unit];exact ⟨rfl,rfl⟩
  have A := h.query_area U hs hd
  have fills := h.query U hs hd
  have same := R.owner.symm.trans M.owner
  rw [same] at fills
  have base := M.query_before hs hj pt ev edge fills
  refine ⟨ne,.inl (base.one_proxy ne (A.proxy.trans rd.proxy.symm)
    (.inr (by rw [A.cta,rd.cta,same])) ((A.address touch).trans rd.address.symm)),?_⟩
  intro e l rf hit
  by_cases ni : H.X.IsInit e
  · exact .inl ni
  obtain ⟨we,_,he,hq⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨o,rfl,lo,hi⟩ := A.inside _ hit
  unfold query at lo hi
  rcases query_writer R U (by omega) (by omega) we ni he with ordinary|⟨s',hs',d',hd',h',lo',hi'⟩
  · have later := Overlay.read_first M.frame M.domains M.setup M.receipt C M.lane.1 M.lane.2.2
      ev unit we ordinary ⟨_,hq,he⟩
    exact (H.ok.cohCause _ _ (.inl ⟨_,rf⟩) later).elim
  unfold query at lo' hi'
  obtain rfl : s=s' := by omega
  obtain rfl : d=d' := by omega
  exact .inr (.inl (A.unique h' ⟨_,hit,he⟩).symm)

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.query_latest
