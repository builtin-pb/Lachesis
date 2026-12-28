import Kernels.FA4SplitContext.MatrixQueryRead
import Kernels.FA4SplitContext.CopyClassInfo
import Kernels.FA4SplitContext.CopyTransfers

/-! # Q words for real transfer events

A visible strip identifies the word by its instruction position. For a
complete loader, the recorded transaction supplies the same facts
directly. Both apply to copied bytes and the zero-filled tail. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Exec Prepare Classical
open Dispatch (Location Record)
open Corr.Fix (Block)
open Partial (low high)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {R : Runner H B t}
  {i u d n col row h off : Nat} {e z : H.E}
  {b : Access Location H.E .unit}

private theorem reported {src dst tail : List Location}
    (R : Runner H B t) (U : H.Units) (hu : u<2)
    (ev : H.X.ev z=.own t (t,i) 0 (.issue .bulkMb))
    (unit : H.X.ev e=.unit z b) (obj : H.X.obj e=false)
    (moved : Strip.Moved H z src dst (shared t.2.1.val (8*u) 8) tail 16384) :
    Matrix.Query.Fill H t.2.1.val u e := by
  obtain ⟨_,_,_,_,_,_,_,sig,_⟩ := moved.events
  obtain ⟨C,word,seen⟩ := Corr.Fix.Overlay.Query.covers R.lane U R.ok hu sig
  exact Matrix.Query.from_signal word seen ev unit obj sig

theorem Posting.query
    (post : R.Posting i z .q n col row h off (8*u))
    (U : H.Units) (hu : u<2)
    (unit : H.X.ev e=.unit z b) (obj : H.X.obj e=false) :
    Matrix.Query.Fill H t.2.1.val u e :=
  reported R U hu post.1 unit obj post.2

theorem StripWrite.query
    (strip : R.StripWrite (Index.query u+(5+2*d)) e)
    (U : H.Units) (hu : u<2) (hd : d<3) :
    Matrix.Query.Fill H t.2.1.val u e := by
  obtain ⟨i,z,fp,pt,ev,kind⟩ := strip
  obtain ⟨b,unit,plain⟩ : ∃ b, H.X.ev e=.unit z b ∧ H.X.obj e=false := by
    rcases kind with ⟨d,unit⟩|unit <;> exact ⟨_,unit,by rw [obj,acc?,unit] <;> rfl⟩
  obtain ⟨_,_,_,_,hr,_,iss⟩ := H.issuer unit
  cases iss.symm.trans ev
  obtain ⟨_,at_⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
    (low c B.b B.s) (high c B.b B.s) B.b hu hd
  obtain ⟨_,_,rfl⟩ := pt.shape (R.get at_) hr
  exact reported R U hu ev unit plain (Strip.moved U hr ev)

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Posting.query
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.StripWrite.query
