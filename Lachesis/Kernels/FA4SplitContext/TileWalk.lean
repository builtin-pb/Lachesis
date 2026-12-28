import Kernels.FA4SplitContext.Text
import Kernels.FA4SplitContext.TileEnd
import Proofs.Kit.Flow.Rules
import Proofs.Exist.Launches

/-! # The last ticket of W15

The counter returns a number j and the candidate ticket is x = j + grid.
This walk covers both tests that could send W15 back for another ticket.
It also fixes all four words transferred to the other warps by F847.
-/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow

variable {L Q T : Type} {e : Env Nat L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m W : Nat} {r : Regs} {q : Q}
  (code : OfText e forward.line 5309 W)
  {c : Call} {p f a : Launched} (H : Host c p f a)
  {start x : Nat} (hs : start < c.batch) (last : c.tickets c.batch ≤ x) (size : x+1 ≤ 296)

include code H hs last size

set_option maxRecDepth 8192 in
/-- F701–705. All suffix scan lanes agree on the final end. The branch
to the ballot is skipped. -/
theorem no_ballot
    (scan : r.lookup 526 = some (up 16 (up 8 (up 4 (up 2 (up 1 (c.contribution start))))) 31))
    (heads : r.lookup 338 = some 16)
    (base : r.lookup 424 = some (c.tickets start))
    (target : r.lookup 474 = some x)
    (next : Go e Ok P K n 607 m
      ((531,c.tickets c.batch)::(530,x+1)::(529,0)::(528,c.tickets c.batch)::r) q) :
    Go e Ok P K (n+5) 602 m r q := by
  obtain ⟨end',jump,plus,_⟩ := H.terminal hs last size
  refine Go.alu code rfl rfl ?_ rfl rfl end' ?_
  · simp [vals,opd,scan,heads,base]
  refine Go.alu code rfl rfl ?_ rfl rfl jump ?_
  · simp [vals,opd,List.lookup_cons,target]
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl ?_ rfl rfl plus ?_
  · simp [vals,opd,List.lookup_cons,target]
  exact Go.alu code rfl rfl rfl rfl rfl rfl next

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- F708–712, F770–779 and F831–833. Advance once, skip the entire
second scan, and reach the wait with message [0,0,B,0]. -/
theorem terminal {d : Nat}
    (batch : r.lookup 532 = some c.batch)
    (offset : r.lookup 369 = some start)
    (plus : r.lookup 530 = some (x+1))
    (target : r.lookup 474 = some x)
    (batch' : r.lookup 311 = some c.batch)
    (count : r.lookup 497 = some d)
    (next : Go e Ok P K n 727 m
      ((635,0)::(634,0)::(633,AluOp.apply (.shl 32) [d,16])::(589,0)::(588,0)::(587,0)::
       (586,0)::(585,1)::(531,x+1)::(584,0)::(528,x+1)::(369,c.batch)::(534,1)::
       (533,start+31)::r) q) :
    Go e Ok P K (n+17) 608 m r q := by
  obtain ⟨_,_,_,adv,jump,cap,once,beyond,_⟩ := H.terminal hs last size
  refine Go.alu code rfl rfl ?_ rfl rfl adv ?_
  · simp [vals,opd,offset]
  refine Go.alu code rfl rfl ?_ rfl rfl jump ?_
  · simp [vals,opd,List.lookup_cons,batch]
  refine Go.alu code rfl rfl ?_ rfl rfl cap ?_
  · simp [vals,opd,List.lookup_cons,batch]
  refine Go.alu code rfl rfl ?_ rfl rfl (a_mov (x := x+1)) ?_
  · simp [vals,opd,List.lookup_cons,plus]
  refine Go.taken code rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu code rfl rfl ?_ rfl rfl once ?_
  · simp [vals,opd,List.lookup_cons,target]
  refine Go.alu code rfl rfl rfl rfl rfl (a_mov (x := x+1)) ?_
  refine Go.past code rfl rfl rfl rfl ?_
  refine Go.alu code rfl rfl ?_ rfl rfl beyond ?_
  · simp [vals,opd,List.lookup_cons,batch']
  refine Go.alu (w := 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w := 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w := 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (w := 0) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken code rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (ns := [d,16]) code rfl rfl ?_ rfl rfl rfl ?_
  · simp [vals,opd,List.lookup_cons,count]
  refine Go.alu (w := 0) code rfl rfl rfl rfl rfl (by rw [a_sel,if_pos rfl]) ?_
  exact Go.alu code rfl rfl rfl rfl rfl rfl next

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.terminal
