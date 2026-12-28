import Kernels.FA4SplitContext.CopyRunner
import Kernels.FA4SplitContext.MatrixCopy

/-! # Connecting each copy position to its unit of data and signal events -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x u j k i d : Nat} {y : Entry Location}
open Strip (Moved direct indirect)
open Partial (high low)
variable {pc n col row h off sig : Nat} {x' : Buffer}

namespace Runner
variable (R : Runner H B t)

/-- The event on the selected lane together with the transfer it starts. -/
def Posting (R : Runner H B t) (i : Nat) (z : H.E) (x : Buffer)
    (n col row h off sig : Nat) :=
  H.X.ev z = .own t (t,R.pos i) 0 (.issue .bulkMb) ∧
  Moved H z (Strip.sources c p.ℓ x n col row h) (Strip.written t.2.1.val x n row off)
    (shared t.2.1.val sig 8) (Strip.zeroed t.2.1.val x n row off) (128*Strip.rows x)

variable (U : H.Units) (ex : ∃ q k e, H.X.ev e=.own t q k .exit)

include R ex in
theorem event (get : (body c p f t B)[i]?=some y) :
    Combine.Point R.path (R.pos i) (base c p f t B.b+i) ∧
    ∃ r m, (H.runs t)[R.pos i]?=some r ∧ y.shape m r ∧ H.Visible t (R.pos i) r := by
  have h := R.get get
  have lt : base c p f t B.b+i < R.path.done.length := by
    rw [R.ended ex]
    exact (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨r,hr,_,shape,_⟩ := Combine.ran R.path lt h
  obtain ⟨_,_,_,ev⟩ := ex
  exact ⟨.inl ⟨lt,rfl⟩,r,_,hr,shape,History.Present.visible H (H.exit_last ev).1 hr⟩

include R U ex
theorem straight (hit : (body c p f t B)[i]?=some
    (direct pc c p.ℓ t.2.1.val x' n col row h off sig)) :
    ∃ z, R.Posting i z x' n col row h off sig := by
  obtain ⟨_,r,m,hr,⟨v,w,rfl⟩,vis⟩ := R.event ex hit
  obtain ⟨z,issue⟩ := vis (k:=0) (j:=0) (x:=.issue .bulkMb) rfl
  exact ⟨z,issue,Strip.moved U hr issue⟩

theorem through_map (lower : 1191 ≤ pc) (upper : pc<1303)
    (hit : (body c p f t B)[i]?=some
      (indirect pc c p.ℓ f.ℓ t.2.1.val (c.k (B.b+1)) col row h off sig)) :
    ∃ z, R.Posting i z .v (c.k (B.b+1)) col row h off sig := by
  obtain ⟨pt,r,m,hr,⟨v,rest,_,⟨tail,own,_⟩,_⟩,vis⟩ := R.event ex hit
  obtain ⟨z,issue⟩ := vis (k:=0) (j:=0) (x:=.issue .bulkMb) (by rw [own];rfl)
  obtain ⟨_,_,_,_,_,rfl⟩ := indirect_record R.lane U R.ok pt (R.get hit) lower upper hr issue
  exact ⟨z,issue,Strip.moved_indirect U hr issue⟩

end Runner
end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.through_map
