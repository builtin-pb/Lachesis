import Kernels.FA4SplitContext.TileWalk
import Kernels.FA4SplitContext.TileLayout
import Kernels.FA4SplitContext.TileExchange
import Kernels.FA4SplitContext.PrepareRead

/-! # Reconstructing the end from a suffix

The second scan starts at the selected request, inclusive. Its local
sum is added to the retained first ticket, yielding the global end in
every lane, whether or not that lane supplied a nonzero summand.
-/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

def rounds {L} (e : Env Reg L) (pc step : Nat) (v : Nat → Nat) : List (Entry L) :=
  [exchange e pc v,
   exchange e (pc+step) (up 1 v),
   exchange e (pc+step*2) (up 2 (up 1 v)),
   exchange e (pc+step*3) (up 4 (up 2 (up 1 v))),
   exchange e (pc+step*4) (up 8 (up 4 (up 2 (up 1 v)))),
   exchange e (pc+step*5) (up 16 (up 8 (up 4 (up 2 (up 1 v)))))]

def scanned (v : Nat → Nat) := up 16 (up 8 (up 4 (up 2 (up 1 v))))

def common (c : FA4SplitContext.Call) (l : Nat) : Regs :=
  [(313,l),(311,c.batch),(33,c.base .cuQ),(34,c.base .counts),(35,c.base .counter),
   (37,1024),(130,3392),(137,3400),(43,15)]

def suffix (c : FA4SplitContext.Call) (l b x : Nat) : Regs :=
  [(369,b),(424,c.tickets b),(474,x),(338,16),(466,1),(469,0)] ++ common c l

def message (c : FA4SplitContext.Call) : Regs :=
  [(587,0),(588,0),(369,c.batch),(635,0),(466,1),(469,0),(311,c.batch),
   (37,1024),(130,3392),(137,3400),(43,15)]

def pairs (c : FA4SplitContext.Call) (start i : Nat) :=
  if start+i < c.batch then c.pairs (start+i) else 0

def counts (c : FA4SplitContext.Call) (start i : Nat) :=
  if start+i < c.batch then c.count (start+i) else 0

theorem product {c : FA4SplitContext.Call} {p f a : Launched} {start i : Nat}
    (H : Host c p f a) (hs : start ≤ c.batch) (hi : i < 32) :
    AluOp.apply (.mulLo 32) [counts c start i,pairs c start i] = c.contribution start i := by
  have value : counts c start i * pairs c start i = c.contribution start i := by
    unfold counts pairs Call.contribution
    by_cases live : start+i < c.batch
    · rw [ite_eq_left live,ite_eq_left live,ite_eq_left ⟨by have := H.batch_le; omega,live⟩]
    · simp [live]
  have := (H.scan_bounds hs hi).1
  rw [a_mul,value,Nat.mod_eq_of_lt (by omega)]

variable {L : Type} {e : Env Nat L} {n m : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched} {b x : Nat}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)
  (G : Layout e c M A) (hb : b < c.batch)
  (last : c.tickets c.batch ≤ x) (size : x+1 ≤ 296)

include text H G hb last size

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
theorem send_end {d : Nat}
    (next : Walk e n 727 m (message c) tail) :
    Walk e (n+23) 602 m
      ((526,scanned (c.contribution b) 31)::(497,d)::suffix c e.lane b x)
      (read 607 (A 17) c.batch :: tail) := by
  refine no_ballot text H hb last size rfl rfl rfl rfl ?_
  refine get (pc:=607) text rfl rfl rfl (G.args 17 (by simp)) (by have := H.batch_le; omega) ?_
  refine terminal (d:=d) text H hb last size rfl rfl rfl rfl rfl rfl ?_
  exact Go.sel (b':=message c) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ next

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem second_scan
    (next : Walk e n 727 (m+6) (message c) tail) :
    Walk e (n+45) 580 m
      ((486,pairs c b e.lane)::(497,counts c b e.lane)::suffix c e.lane b x)
      (rounds e 586 3 (c.contribution b) ++ read 607 (A 17) c.batch :: tail) := by
  have l := e.lane.isLt
  obtain ⟨h0,h1,h2,h4,h8,h16⟩ := H.scan_bounds hb.le l
  let v := c.contribution b
  refine Go.alu (pc:=580) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=581) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=582) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=583) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=584) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=585) text rfl rfl rfl rfl rfl (product H hb.le l) ?_
  refine left (pc:=586) text v rfl rfl rfl (h0.trans_lt (by decide)) (by decide) ?_
  refine Go.alu (pc:=587) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=588) text rfl rfl rfl rfl rfl (add_first l (h1.trans_lt (by decide))) ?_
  refine left (pc:=589) text (up 1 v) rfl rfl rfl (h1.trans_lt (by decide)) (by decide) ?_
  refine Go.alu (pc:=590) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=591) text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 2) (by decide) (h2.trans_lt (by decide))) ?_
  refine left (pc:=592) text (up 2 (up 1 v)) rfl rfl rfl (h2.trans_lt (by decide)) (by decide) ?_
  refine Go.alu (pc:=593) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=594) text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 4) (by decide) (h4.trans_lt (by decide))) ?_
  refine left (pc:=595) text (up 4 (up 2 (up 1 v))) rfl rfl rfl (h4.trans_lt (by decide)) (by decide) ?_
  refine Go.alu (pc:=596) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=597) text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 8) (by decide) (h8.trans_lt (by decide))) ?_
  refine left (pc:=598) text (up 8 (up 4 (up 2 (up 1 v)))) rfl rfl rfl (h8.trans_lt (by decide)) (by decide) ?_
  refine Go.alu (pc:=599) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=600) text rfl rfl rfl rfl rfl (add_left l (by decide : 0 < 16) (by decide) (h16.trans_lt (by decide))) ?_
  refine gather (pc:=601) (j:=31) text (scanned v) rfl rfl rfl rfl
    (h16.trans_lt (by decide)) (by decide) ?_
  refine Go.sel (b':=(526,scanned v 31)::(497,counts c b e.lane)::suffix c e.lane b x)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  exact send_end text H G hb last size next

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.second_scan
