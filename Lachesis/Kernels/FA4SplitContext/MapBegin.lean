import Kernels.FA4SplitContext.MapFront

/-! # Loop entrance for an active W14

There are two independent clocks. The work slot, Q and its acknowledgement
rotate once per ticket. K and V advance the four-stage ring twice per
key block. On entry the cached descriptor belongs to the previous request
or the unsigned sentinel if there was no previous request.
-/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

def startTile (c : FA4SplitContext.Call) (tid x b pair h s prev i j : Nat) (flag : Nat := 0) : Regs :=
  [(728,b),(787,pair),(788,h),(836,2^16*c.count b+s),
   (837,j%4),(838,(i+1)%2),(840,producer j),
   (841,20480),(842,36864),(843,1048),(844,1032),
   (845,53248),(846,69632),(847,86016),(848,4096),
   (849,prev),(850,i%2),(851,c.batch),(852,8192),(853,512),(854,i%2),(855,flag)] ++
   workspaceRegs c tid x

variable {L : Type} {e : Env Nat L} {n m x b : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

include text H G in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem open_tile
    (next : Walk e n 980 m (startTile c (448+e.lane.val) x b ((x-c.tickets b)%c.pairs b)
      ((x-c.tickets b)/c.pairs b/c.count b) ((x-c.tickets b)/c.pairs b%c.count b)
      4294967295 0 0) tail) :
    Walk e (n+18) 962 m (admitted c e.lane x b) (read 973 (A 17) c.batch :: tail) := by
  refine Go.alu (pc:=962) (w:=20480) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=963) (w:=36864) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=964) (w:=1048) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=965) (w:=1032) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=966) (w:=53248) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=967) (w:=69632) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=968) (w:=86016) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=969) (w:=4096) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=970) (w:=4294967295) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=971) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=972) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine get (pc:=973) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by have := H.batch_le; omega) ?_
  refine Go.alu (pc:=974) (w:=8192) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=975) (w:=512) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=976) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=977) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=978) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=979) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
