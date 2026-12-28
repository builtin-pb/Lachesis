import Kernels.FA4Backward.Main.LoadReadBefore

/-! # Read-from on the MMA operand

The protocol carries the particular tile write to the paired issue.
Earlier or later fills are ruled out separately. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {a : Tile.Plane} {y : Told}
    {q f m r : H.E} {i j k n d h rows z : Nat}
    {v w : Val} {bit : Bool} {op : AsyncOp}
    {g : Nat → Nat → Nat → Nat}

theorem FromTile.of_protocol (ht : Active D t)
    (cta : block u = block t+h)
    (all : S.prog.Executes H.runs H.X)
    (atSite : (H.runs u)[n]? = some
      (Tile.record D u (a.load D u i j) (a.start j) a.barrier y))
    (issue : H.X.ev m = .own t (t,z) 0 (.issue op))
    (tc : op.tcgen05 = true)
    (read : H.X.ev r = .unit m ⟨sharedFp t h rows g,.read .weak (.feed .src) w⟩)
    (seen : ∀ o x, H.X.ev o = .own u (u,n) 0 (.issue .bulkMb) →
      H.X.issueOf x = some o → H.X.Writes x → H.X.obj x = false → H.X.BaseCause x m)
    (other : ∀ o x, H.X.ev o = .own u (u,n) 0 (.issue .bulkMb) →
      H.X.issueOf x = some o → H.X.Writes x → H.X.obj x = false →
      ∀ l, H.X.In x l → H.X.In r l →
        ∀ z, H.X.Writes z → H.X.In z l → ¬H.X.IsInit z → H.X.issueOf z ≠ some o →
          H.X.Cause z x ∨ H.X.Cause r z) :
    FromTile D H u a i j r := by
  refine of_order all atSite (by simp [Writes,acc?,read,Op.writes]) ?_
  intro o s x own sig origin wr obj l left right
  refine ⟨?_,other _ _ own origin wr obj l left right⟩
  exact published ht cta all atSite own origin wr obj (seen o x own origin wr obj)
    issue tc read left right

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.FromTile.of_protocol
