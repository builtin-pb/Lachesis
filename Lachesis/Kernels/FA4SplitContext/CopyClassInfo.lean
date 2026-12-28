import Kernels.FA4SplitContext.CopyRunner
import Kernels.FA4SplitContext.SoftOrigin
import Kernels.FA4SplitContext.CorrVisible

/-! # A loader instruction and its observable effects
A point can be the visible frontier of a prefix. The key or value index
counts transfers, so the hardware slot is its remainder modulo four. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Prepare Exec
open Dispatch (Location)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {R : Runner H B t} {i j k tx : Nat} {d e : H.E}

abbrev Point (R : Runner H B t) (i j : Nat) :=
  Combine.Point R.path i (base c p f t B.b+j)

def Credit (R : Runner H B t) (j k tx : Nat) (e : H.E) :=
  ∃ i v, R.Point i j ∧ Soft.Link.Stage H t i 0 (shared t.2.1.val (fullOff k) 8)
    (.rmw (.strong (.relaxed,.release) .cta) (.mb 1 tx) (some .ret) v) e

def Report (R : Runner H B t) (j k : Nat) (e : H.E) :=
  ∃ i z v, R.Point i j ∧ H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) ∧
    H.X.ev e=.unit z (.signal (shared t.2.1.val (fullOff k) 8) (.mb 0 (-8192)) v) ∧
    ∀ name : H.E → Name S.Thread Location,
      (∀ a, S.prog.evAt H.runs (name a) = some ((H.X.ev a).mapE name)) →
      name e=.unit t i 0 (2+k%2)

def StripWrite (R : Runner H B t) (j : Nat) (e : H.E) :=
  ∃ i z fp, R.Point i j ∧ H.X.ev z=.own t (t,i) 0 (.issue .bulkMb) ∧
    ((∃ d, H.X.ev e=.unit z ⟨fp,.copy d⟩) ∨ H.X.ev e=.unit z ⟨fp,.write .weak 0⟩)

theorem Credit.unique (a : R.Credit j k tx e) (b : R.Credit j k tx d) : e=d := by
  obtain ⟨_,_,pt,s⟩ := a
  obtain ⟨_,_,pos,u⟩ := b
  obtain rfl := Combine.Point.same_index pt pos
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact inj ((s.name hn).trans (u.name hn).symm)

theorem Report.unique (a : R.Report j k e) (b : R.Report j k d) : e=d := by
  obtain ⟨_,_,_,pt,_,_,tag⟩ := a
  obtain ⟨_,_,_,pos,_,_,named⟩ := b
  obtain rfl := Combine.Point.same_index pt pos
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  exact inj ((tag name hn).trans (named name hn).symm)

theorem position (R : Runner H B t) (exit : ∃ q s e, H.X.ev e=.own t q s .exit)
    (pt : R.Point i j) (hit : base c p f t B.b+j < (active c p f t B.b).length) : i=R.pos j := by
  rcases pt with ⟨_,eq⟩|⟨eq,_⟩
  · exact eq
  rw [R.ended exit] at eq
  omega

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Credit.unique
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.Report.unique
