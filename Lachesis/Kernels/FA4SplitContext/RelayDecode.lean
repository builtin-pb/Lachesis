import Kernels.FA4SplitContext.RelayChoice
import Kernels.FA4SplitContext.TileMeet

/-! # Warp 13 consumes the stop packet of each live CTA -/

namespace Lachesis.FA4SplitContext.Tile.Relay
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Nat L} {n m x b : Nat} {tail : List (Entry L)}
  {B : Nat → Nat → List L} {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)

include text in
set_option maxRecDepth 8192 in
theorem finish : Walk e (n+7) 2163 m idleRegs [leave] := by
  refine Go.alu (pc:=2163) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=2164) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=3318) (w:=12) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=3319) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=3320) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact exit text

def stop (B : Nat → Nat → List L) (batch : Nat) :=
  [observe 358 (B 2368 8) false,read 359 (B 2392 4) batch,release 362 (B 2376 8),leave]

def receipt (batch : Nat) : Regs := [(146,batch),(37,1024),(130,3392),(137,3400),(43,13)]

include text H in
set_option maxRecDepth 8192 in
theorem read_stop (box : Mail e B) :
    Walk e (n+16) 357 m (receipt c.batch) (stop B c.batch) := by
  refine Go.alu (pc:=357) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine wait (pc:=358) (v:=0) text rfl rfl rfl box.full rfl ?_
  refine get (pc:=359) (v:=c.batch) text rfl rfl rfl box.batch
    (H.batch_le.trans_lt (by decide)) ?_
  refine Go.alu (pc:=360) (w:=0) text rfl rfl rfl rfl rfl (by rw [a_lts,ind_zero (lt_irrefl _)]) ?_
  refine Go.alu (pc:=361) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine arrive (pc:=362) text rfl rfl rfl box.empty rfl rfl (by decide) fun y => ?_
  refine Go.alu (pc:=363) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=364) text rfl rfl rfl rfl ?_
  refine Go.jump (pc:=365) text rfl rfl ?_
  exact Go.sel (b':=idleRegs) ⟨rfl,trivial⟩ (finish text)

include text H in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
theorem divide (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Walk e n 357 m (receipt c.batch) tail) :
    Walk e (n+27) 330 m (selected c e.lane x b) tail := by
  let r := x - c.tickets b
  let z := r / c.pairs b
  let h := z / c.count b
  let s := z % c.count b
  have bound := hi.trans_le (H.tickets_le hb)
  have B := H.batch_le
  have hr : r < 2^31 := by unfold r; omega
  have hz : z < 2^31 := (Nat.div_le_self r _).trans_lt hr
  obtain ⟨mp,mm⟩ := H.pairs_bounds hb
  have mm := mm.trans_lt (by decide : 4 < 2^31)
  obtain ⟨dp,ds⟩ := H.count_bounds b
  have dm := (ds.trans H.splits_bounds.2).trans_lt (by decide : 9 < 2^31)
  obtain ⟨_,hh,ss,_⟩ := H.ticket_owner hb lo hi
  refine Go.alu (pc:=330) (w:=r) text rfl rfl rfl rfl rfl (a_sub_nat lo (by omega)) ?_
  refine Go.any (pc:=331) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives (sdiv32 hr mp mm).1) fun u0 hu0 => ?_
  refine Go.any (pc:=332) (ns:=[u0,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u1 hu1 => ?_
  refine Go.any (pc:=333) (ns:=[r,u1]) text rfl rfl rfl rfl (gives rfl) fun u2 hu2 => ?_
  refine Go.any (pc:=334) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u3 hu3 => ?_
  refine Go.any (pc:=335) (ns:=[u3,0]) text rfl rfl rfl rfl (gives rfl) fun u4 hu4 => ?_
  refine Go.any (pc:=336) (ns:=[u4,u2]) text rfl rfl rfl rfl (gives rfl) fun u5 hu5 => ?_
  refine Go.any (pc:=337) (ns:=[4294967295,0,u5]) text rfl rfl rfl rfl (gives rfl) fun u6 hu6 => ?_
  refine Go.any (pc:=338) (ns:=[u0,u6]) text rfl rfl rfl rfl (gives rfl) fun u7 hu7 => ?_
  rw [gives_apply (sdiv32 hr mp mm).1] at hu0
  rw [gives_apply] at hu1 hu2 hu3 hu4 hu5 hu6 hu7 <;> try rfl
  have index : u7 = z := (floor32 hr mp mm
    hu0 hu1 hu2 hu3 hu4 (.inl hu5) hu6 hu7).1
  rw [index]
  refine Go.any (pc:=339) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives (sdiv32 hz dp dm).1) fun v0 hv0 => ?_
  refine Go.any (pc:=340) (ns:=[v0,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v1 hv1 => ?_
  refine Go.any (pc:=341) (ns:=[z,v1]) text rfl rfl rfl rfl (gives rfl) fun v2 hv2 => ?_
  refine Go.any (pc:=342) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v3 hv3 => ?_
  refine Go.any (pc:=343) (ns:=[v3,0]) text rfl rfl rfl rfl (gives rfl) fun v4 hv4 => ?_
  refine Go.any (pc:=344) (ns:=[v2,v4]) text rfl rfl rfl rfl (gives rfl) fun v5 hv5 => ?_
  refine Go.any (pc:=345) (ns:=[4294967295,0,v5]) text rfl rfl rfl rfl (gives rfl) fun v6 hv6 => ?_
  refine Go.any (pc:=346) (ns:=[v0,v6]) text rfl rfl rfl rfl (gives rfl) fun v7 hv7 => ?_
  rw [gives_apply (sdiv32 hz dp dm).1] at hv0
  rw [gives_apply] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 <;> try rfl
  have headEq : v7 = h := (floor32 hz dp dm
    hv0 hv1 hv2 hv3 hv4 (.inr hv5) hv6 hv7).1
  rw [headEq]
  refine Go.any (pc:=347) (ns:=[h,c.count b]) text rfl rfl rfl rfl (gives rfl) fun y mul => ?_
  refine Go.any (pc:=348) (ns:=[z,y]) text rfl rfl rfl rfl (gives rfl) fun w sub => ?_
  rw [gives_apply] at mul sub <;> try rfl
  have splitEq : w = s := rem32 hz (show h = z/c.count b from rfl) mul sub
  rw [splitEq]
  refine Go.any (pc:=349) (ns:=[h,s]) text rfl rfl rfl rfl (gives rfl) fun w0 t0 => ?_
  refine Go.any (pc:=350) (ns:=[h,16]) text rfl rfl rfl rfl (gives rfl) fun w1 t1 => ?_
  refine Go.any (pc:=351) (ns:=[w0,4294967295]) text rfl rfl rfl rfl (gives rfl) fun w2 t2 => ?_
  refine Go.any (pc:=352) (ns:=[s,c.splits]) text rfl rfl rfl rfl (gives rfl) fun w3 t3 => ?_
  refine Go.any (pc:=353) (ns:=[w1,w3]) text rfl rfl rfl rfl (gives rfl) fun w4 t4 => ?_
  refine Go.any (pc:=354) (ns:=[w4,w2]) text rfl rfl rfl rfl (gives rfl) fun w5 t5 => ?_
  rw [gives_apply] at t0 t1 t2 t3 t4 t5 <;> try rfl
  have accepted : w5 = 1 := accepted32 hh (ss.trans_le ds) H.splits_bounds.2 t0 t1 t2 t3 t4 t5
  rw [accepted]
  refine Go.alu (pc:=355) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=356) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Relay
#print axioms Lachesis.FA4SplitContext.Tile.Relay.divide
