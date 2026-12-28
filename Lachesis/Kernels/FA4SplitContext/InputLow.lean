import Kernels.FA4SplitContext.InputLowArea
import Kernels.FA4SplitContext.InputLowBarriers

/-! # Safety of the low shared array at every issued prefix

Barrier actions use the same object after its unique initialization.
Warp 12's ordinary handle access has a unique publisher, ordered by
the first gate. No event reaches a gap in these two sets of bytes. -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat} {w d : H.E}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
include F D G R U

theorem low_order (hi : j<316)
    (wr : H.X.Writes w) (nw : ¬H.X.IsInit w) (hit : H.X.In w (atByte x j))
    (mem : H.X.IsMemOp d) (nd : ¬H.X.IsInit d) (atD : H.X.In d (atByte x j)) :
    w=d ∨ H.X.AtomicWith w d ∨ H.X.Cause w d ∨ H.X.Cause d w := by
  cases zone : Bottom.keep (1024+j) with
  | true => exact Bottom.barrier_order F D G R hi zone wr nw hit mem nd atD
  | false =>
    have only := Bottom.store F D G R U hi zone wr nw hit
    rcases Bottom.area F D G R U hi zone mem nd atD with other|⟨_,e,we,ne,here,_,pre⟩
    · exact .inl (only.unique other)
    obtain rfl := only.unique (Bottom.store F D G R U hi zone we ne here)
    exact .inr (.inr (.inl pre))

theorem low_feed (hi : j<316) (rd : H.X.Reads d)
    (plain : H.X.obj d=false) (atD : H.X.In d (atByte x j)) :
    ∃ w, H.X.Writes w ∧ ¬H.X.IsInit w ∧ H.X.In w (atByte x j) ∧ w≠d ∧ H.X.Cause w d := by
  by_cases small : j<272
  · have obj := (Corr.Fix.Overlay.read_kind F D G R small rd atD).1
    cases plain.symm.trans obj
  have zone : Bottom.keep (1024+j) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun yes => small (Bottom.occupied (x:=x) hi yes).1
  rcases Bottom.area F D G R U hi zone (.inl rd) rd.not_init atD with w|read
  · exact (w.written.2 rd).elim
  exact read.2

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.low_order
#print axioms Lachesis.FA4SplitContext.Tile.Input.low_feed
