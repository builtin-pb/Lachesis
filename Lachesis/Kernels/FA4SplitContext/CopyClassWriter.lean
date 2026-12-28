import Kernels.FA4SplitContext.CopyClassSender
import Kernels.FA4SplitContext.CopyClassPayload

/-! # Data written by an asynchronous copy in the live CTA
Every such event belongs to a query, key or value strip in the body.
In particular an arbitrary writer here cannot be an arrival. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Prepare Exec Corr.Fix
open Dispatch (Location)
open Partial (high low)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {z e : H.E} {o : Nat} {b : Access Location H.E .unit}

set_option maxHeartbeats 1100000 in
theorem writer (R : Runner H B t) (U : H.Units) (hi : 2432≤o)
    (unit : H.X.ev e=.unit z b) (hit : H.X.In e (Output.atByte t.2.1.val o))
    (wr : H.X.Writes e) :
    (∃ u<2, ∃ d<3, R.StripWrite (Index.query u+(5+2*d)) e) ∨
    (∃ j<Soft.size B, ∃ d<3, R.StripWrite (Index.key j+(5+2*d)) e) ∨
    (∃ j<Soft.size B, ∃ d<2, R.StripWrite (Index.value j+(5+2*d)) e) := by
  obtain ⟨s,i,y,mk,same⟩ := Overlay.Query.from_unit R.lane.frame unit wr hit (.inr hi)
  obtain ⟨_,_,r,_,hr,busy,issue⟩ := H.issuer unit
  cases issue.symm.trans mk.ev
  have equal := R.selected mk.ht (same hi) mk.warp mk.ev hr (.inl busy)
  subst s
  obtain ⟨l,pt,place⟩ := R.find mk.ev hr (.inl busy)
  cases place with
  | @k_open j hj =>
    obtain ⟨_,get⟩ := Index.k_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (R.get get) hr
    exact (busy rfl).elim
  | @k_copy j d hj hd =>
    obtain ⟨_,get⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (rounds hj) hd R.ordinary
    exact .inr (.inl ⟨j,hj,d,hd,payload U pt hr mk.ev unit wr hi hit
      (packet pt hr get) (by unfold fullOff;omega)⟩)
  | @q_copy u d hu hd =>
    obtain ⟨_,get⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (low c B.b B.s) (high c B.b B.s) B.b hu hd
    exact .inl ⟨u,hu,d,hd,payload U pt hr mk.ev unit wr hi hit (packet pt hr get) (by omega)⟩
  | @v_open j hj =>
    obtain ⟨_,get⟩ := Index.v_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (rounds hj)
    obtain ⟨_,rfl⟩ := pt.shape (R.get get) hr
    exact (busy rfl).elim
  | @v_copy j d hj hd =>
    obtain ⟨_,lo,upper,get⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (rounds hj) hd
    exact .inr (.inr ⟨j,hj,d,hd,payload U pt hr mk.ev unit wr hi hit
      (mapped U pt hr mk.ev lo upper get) (by unfold fullOff;omega)⟩)

/-- In a finished run the selected issue has the same index as the
corresponding posting, without a separate bound on the script. -/
theorem StripWrite.position {R : Runner H B t} {j : Nat} (h : R.StripWrite j e)
    (ex : ∃ q k w, H.X.ev w=.own t q k .exit) :
    ∃ z fp, H.X.ev z=.own t (t,R.pos j) 0 (.issue .bulkMb) ∧
      ((∃ d, H.X.ev e=.unit z ⟨fp,.copy d⟩) ∨ H.X.ev e=.unit z ⟨fp,.write .weak 0⟩) := by
  obtain ⟨i,z,fp,pt,issue,action⟩ := h
  obtain ⟨r,hr,mem⟩ := W15.Check.occurs issue
  have ne : r≠⟨[],[]⟩ := by rintro rfl;simp at mem
  obtain ⟨l,_,pt',get,_⟩ := Combine.at_point R.path (R.ok.seen issue) hr ne
  have := pt'.order pt
  have := (List.getElem?_eq_some_iff.mp get).1
  rw [R.position ex pt (by omega)] at issue
  exact ⟨z,fp,issue,action⟩

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.writer
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite.position
