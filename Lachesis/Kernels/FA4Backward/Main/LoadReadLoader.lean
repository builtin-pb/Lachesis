import Kernels.FA4Backward.Main.LoadReadAvoid

/-! # Events of a warp-13 copy at shared bytes -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 520000
set_option maxRecDepth 13000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {m i j k n h c p : Nat} {z : Feed} {b : Bool}
  {x y q f : H.E} {a : Tile.Plane} {v : Val} {r : Record}


def statBase (z : Feed) : Nat := if z = .log then 214016 else 214528
def statBuffer (z : Feed) := if z = .log then Buffer.log₂ else Buffer.dot

structure StatFill (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (z : Feed) (i : Nat) (x : H.E) : Prop where
  ticket : z.Ticket true D t (block t) i 1
  kind : z = .log ∨ z = .dot
  instruction : ∃ o w, (H.runs t)[pos t (z.sendAt true D t i 1)]? =
      some (record D t (statBuffer z) (firstTile D t+i) (statBase z) z.ready w) ∧
    H.X.ev o = .own t (t,pos t (z.sendAt true D t i 1)) 0 (.issue .bulkMb) ∧
    H.X.issueOf x = some o
  numeric : H.X.obj x = false
  writes : H.X.Writes x

theorem Label.data {a : Act}
    (label : Label D t j a) (all : S.prog.Executes H.runs H.X)
    (hp : 1024 ≤ p)
    (hr : (H.runs t)[pos t j]? = some r) (form : shape t a m r)
    (here : AtIssue H t (pos t j) x) (hit : H.X.In x (some 1,sm c p)) :
    (∃ f i k, Writer D H pos t f i k x) ∨ ∃ z i, StatFill D H pos t z i x := by
  cases label with
  | @arm z i tick =>
    obtain ⟨w,rfl⟩ := form.1
    exact (not_arm hp (show z.ready ≤ 352 by cases z <;> decide) hr here hit).elim
  | @vote z i tick peer =>
    obtain ⟨w,rfl⟩ := form.1
    exact (not_arm hp (show z.ready ≤ 352 by cases z <;> decide) hr here hit).elim
  | @probe z i h hw ok =>
    obtain ⟨w,rfl⟩ := form.1
    exact (not_poll hp (show z.ready ≤ 352 by cases z <;> decide) hr here hit).elim
  | @release z i tick stat =>
    obtain ⟨w,rfl⟩ := form.1
    exact (not_arm hp (show z.ready+8 ≤ 352 by cases z <;> decide) hr here hit).elim
  | @report z i ticks tile =>
    obtain ⟨w,rfl⟩ := form.1
    exact (not_report hp (show z.ready+8 ≤ 352 by cases z <;> decide) hr here hit).elim
  | @poll z b i h hw ok =>
    obtain ⟨w,rfl⟩ := form.1
    have low : z.offset (!b) ≤ 352 := by cases b <;> cases z <;> decide
    exact (not_poll hp low hr here hit).elim
  | @lse i tick =>
    obtain ⟨w,rfl⟩ := form.1
    unfold record at hr
    obtain ⟨o,own,unit,wr,num⟩ := arrival_body all hr linear_source hp (by decide) here hit
    exact .inr ⟨.log,i,tick,.inl rfl,⟨o,w,hr,own,unit⟩,num,wr⟩
  | @dot i tick =>
    obtain ⟨w,rfl⟩ := form.1
    unfold record at hr
    obtain ⟨o,own,unit,wr,num⟩ := arrival_body all hr linear_source hp (by decide) here hit
    exact .inr ⟨.dot,i,tick,.inr rfl,⟨o,w,hr,own,unit⟩,num,wr⟩
  | @plane i k f h hw el hi hk =>
    obtain ⟨w,rfl⟩ := form.1
    unfold Tile.record at hr
    obtain ⟨o,own,unit,wr,num⟩ := arrival_body all hr (tile_source_ne_sm hp) hp (by cases f <;> decide) here hit
    exact .inl ⟨f,i,k,h,hw,el,hi,hk,⟨w,o,hr,own,unit⟩,num,wr⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Label.data
