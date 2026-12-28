import Kernels.FA4Backward.Main.LoadReadDelivery
import Kernels.FA4Backward.Main.LoadReadLeases
import Kernels.FA4Backward.Main.LoadReadSender

/-! # Selection of the exact TMA instruction for one operand -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 460000
set_option maxRecDepth 12288

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h : Nat} {z : Feed} {b : Bool} {x y q f : H.E}
  {a : Tile.Plane} {v : Val} {op : AsyncOp} {p : Nat → Nat}

open Issuer
variable {g : Nat → Nat → Nat → Nat} {rows : Nat}

theorem Lease.read (access : Lease D t a i k)
    (path : Evidence D H pos)
    (who : Selected D t) (census : TileWriters D H pos)
    (hu : Active D u) (rank : block u = block t+h) (hh : h < 2)
    (role : warp u = 13) (elect : lane u = leader D u)
    (hi : i < work D t) (hj : j < 2)
    (issue : H.X.ev f = .own t (t,pos t (site D t k)) 0 (.issue op))
    (tracked : op.committed = true) (kind : op.asyncProxy = true)
    (tc : op.tcgen05 = true)
    (read : H.X.ev x = .unit f ⟨sharedFp t h rows g,.read .weak (.feed .src) v⟩) :
    FromTile D H u a (firstTile D t+i) j x := by
  have first : firstTile D u = firstTile D t := by
    rw [firstTile,firstTile,(peer_indices D who.even rank hh).2.2.2]
  have hw : i < work D u := by rwa [work,first]
  have valid : (Feed.channel a).Valid false (work D t) (Feed.tileNo a i) := by
    refine ⟨?_,?_⟩
    · change Feed.tileNo a i < work D t
      cases a <;> simp [Feed.tileNo] <;> omega
    cases a <;> simp [Feed.channel,Feed.tileNo]
  obtain ⟨q,ask,through⟩ := path.operand who rank hh valid issue tc access.ready
  have ticket := Feed.plane_ticket hu role elect hw hj a
  dsimp only at ticket
  obtain ⟨_,eff⟩ := ticket.reached path ask (Nat.lt_succ_self _)
  obtain ⟨_,_,hr,form⟩ := eff.shaped path hu (Feed.tile_get elect role hw hj a)
  obtain ⟨y,rfl⟩ := form.1
  rw [← first]
  refine FromTile.of_protocol who.active rank path.runs hr issue tc read ?_ ?_
  · intro o r own origin write obj
    exact through i j r ⟨hu,role,elect,hw,hj,⟨y,o,hr,own,origin⟩,obj,write⟩ (Nat.lt_succ_self _)
  intro o r own origin write obj l left right z wr seen live other
  have w : Writer D H pos u a i j r := ⟨hu,role,elect,hw,hj,⟨y,o,hr,own,origin⟩,obj,write⟩
  exact w.past path who census rank hh access issue tracked
    ⟨(obj_unit read).trans rfl,by rw [issueOf,read]⟩
    (mma_page who.active rank issue kind read right)
    (by simp [Writes,acc?,read,Op.writes]) own left seen wr live other

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Lease.read
