import Kernels.FA4SplitContext.KVLocation
import Kernels.FA4SplitContext.MatrixWindow

/-! # The coherence choice for a matrix read of K or V
The last payment precedes the use. Earlier generations precede that
payment's data and subsequent writes cannot supply this read. -/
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

theorem delivery (law : Exchange R M) (U : H.Units)
    (a : Fill R k d w) (take : Use M j q) (le : k≤j) (slot : k%4=j%4)
    (rd : Matrix.Fetch H t.2.1.val (Matrix.buffer (j%4)) 24576 q)
    (touch : ∃ l, H.X.In w l) (ne : w≠q) : H.X.Cause w q := by
  have A := a.area U
  exact .inl ((before_use law a take le slot).one_proxy ne (A.proxy.trans rd.proxy.symm)
    (.inr (A.cta.trans rd.cta.symm)) ((A.address touch).trans rd.address.symm))

theorem reuse_order (law : Exchange R M) (U : H.Units)
    (a : Fill R k d w) (take : Use M j q) (lt : j<k) (slot : j%4=k%4)
    (rd : Matrix.Fetch H t.2.1.val (Matrix.buffer (j%4)) 24576 q)
    (touch : ∃ l, H.X.In w l) (ne : q≠w) : H.X.Cause q w := by
  have A := a.area U
  exact .inl ((before_fill law take a lt slot).one_proxy ne (rd.proxy.trans A.proxy.symm)
    (.inr (rd.cta.trans A.cta.symm)) (rd.address.trans (A.address touch).symm))

theorem latest (law : Exchange R M) (U : H.Units) (C : Certified H)
    (a : Fill R k d w) (take : Use M k q)
    (rd : Matrix.Fetch H t.2.1.val (Matrix.buffer (k%4)) 24576 q)
    (wr : H.X.Writes w) (touch : ∃ l, H.X.In w l) : Latest H w q := by
  have ne : w≠q := fun eq => rd.plain (eq ▸ wr)
  refine ⟨ne,delivery law U a take le_rfl rfl rd touch ne,?_⟩
  intro e l rf hit
  by_cases ni : H.X.IsInit e
  · exact .inl ni
  right
  obtain ⟨we,_,he,_⟩ := H.ok.wf.rf_wf _ _ _ rf
  obtain ⟨o,rfl,lo,hi⟩ := a.location U hit
  obtain ⟨j,i,b,_,_⟩ := writer R C U (by unfold slice at lo;omega) we ni he
  have ov : H.X.Overlap e w := ⟨_,he,hit⟩
  obtain ⟨slot,rfl⟩ := b.same a U ov
  rcases lt_trichotomy j k with lt|rfl|lt
  · by_cases h : e=w
    · exact .inl h
    exact .inr (fill_order law U b a lt ov h)
  · exact .inl ((b.area U).unique a.at_ ov)
  exact (H.ok.cohCause _ _ (.inl ⟨_,rf⟩)
    (reuse_order law U b take lt slot.symm rd ⟨_,he⟩ (fun eq => rd.plain (eq.symm ▸ we)))).elim

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.latest
