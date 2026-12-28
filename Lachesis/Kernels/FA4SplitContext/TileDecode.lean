import Kernels.FA4SplitContext.TileAtomic
import Kernels.FA4SplitContext.TileChoice

/-! # From the selected request to the unique increment

The quotient/remainder inversion and the signed acceptance tests are
performed at F604–630. The increment is behind the test, so a proof of
the physical grid bound alone does not establish its execution. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Nat L} {n m x j b : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

include text H in
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
theorem divide (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Walk e n 544 m (asked c e.lane b) tail) :
    Walk e (n+33) 511 m (selected c e.lane x b) tail := by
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
  refine Go.alu (pc:=511) (w:=r) text rfl rfl rfl rfl rfl (a_sub_nat lo (by omega)) ?_
  refine Go.any (pc:=512) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives (sdiv32 hr mp mm).1) fun u0 hu0 => ?_
  refine Go.any (pc:=513) (ns:=[u0,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u1 hu1 => ?_
  refine Go.any (pc:=514) (ns:=[r,u1]) text rfl rfl rfl rfl (gives rfl) fun u2 hu2 => ?_
  refine Go.any (pc:=515) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u3 hu3 => ?_
  refine Go.any (pc:=516) (ns:=[u3,0]) text rfl rfl rfl rfl (gives rfl) fun u4 hu4 => ?_
  refine Go.any (pc:=517) (ns:=[u4,u2]) text rfl rfl rfl rfl (gives rfl) fun u5 hu5 => ?_
  refine Go.any (pc:=518) (ns:=[4294967295,0,u5]) text rfl rfl rfl rfl (gives rfl) fun u6 hu6 => ?_
  refine Go.any (pc:=519) (ns:=[u0,u6]) text rfl rfl rfl rfl (gives rfl) fun u7 hu7 => ?_
  rw [gives_apply (sdiv32 hr mp mm).1] at hu0
  rw [gives_apply] at hu1 hu2 hu3 hu4 hu5 hu6 hu7 <;> try rfl
  have index : u7 = z := (floor32 hr mp mm
    hu0 hu1 hu2 hu3 hu4 (.inl hu5) hu6 hu7).1
  rw [index]
  refine Go.any (pc:=520) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives (sdiv32 hz dp dm).1) fun v0 hv0 => ?_
  refine Go.any (pc:=521) (ns:=[v0,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v1 hv1 => ?_
  refine Go.any (pc:=522) (ns:=[z,v1]) text rfl rfl rfl rfl (gives rfl) fun v2 hv2 => ?_
  refine Go.any (pc:=523) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v3 hv3 => ?_
  refine Go.any (pc:=524) (ns:=[v3,0]) text rfl rfl rfl rfl (gives rfl) fun v4 hv4 => ?_
  refine Go.any (pc:=525) (ns:=[v2,v4]) text rfl rfl rfl rfl (gives rfl) fun v5 hv5 => ?_
  refine Go.any (pc:=526) (ns:=[4294967295,0,v5]) text rfl rfl rfl rfl (gives rfl) fun v6 hv6 => ?_
  refine Go.any (pc:=527) (ns:=[v0,v6]) text rfl rfl rfl rfl (gives rfl) fun v7 hv7 => ?_
  rw [gives_apply (sdiv32 hz dp dm).1] at hv0
  rw [gives_apply] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 <;> try rfl
  have headEq : v7 = h := (floor32 hz dp dm
    hv0 hv1 hv2 hv3 hv4 (.inr hv5) hv6 hv7).1
  rw [headEq]
  refine Go.any (pc:=528) (ns:=[h,c.count b]) text rfl rfl rfl rfl (gives rfl) fun y mul => ?_
  refine Go.any (pc:=529) (ns:=[z,y]) text rfl rfl rfl rfl (gives rfl) fun w sub => ?_
  rw [gives_apply] at mul sub <;> try rfl
  have splitEq : w = s := rem32 hz (show h = z/c.count b from rfl) mul sub
  rw [splitEq]
  refine Go.any (pc:=530) (ns:=[h,s]) text rfl rfl rfl rfl (gives rfl) fun w0 t0 => ?_
  refine Go.any (pc:=531) (ns:=[h,16]) text rfl rfl rfl rfl (gives rfl) fun w1 t1 => ?_
  refine Go.any (pc:=532) (ns:=[w0,4294967295]) text rfl rfl rfl rfl (gives rfl) fun w2 t2 => ?_
  refine Go.any (pc:=533) (ns:=[s,c.splits]) text rfl rfl rfl rfl (gives rfl) fun w3 t3 => ?_
  refine Go.any (pc:=534) (ns:=[w1,w3]) text rfl rfl rfl rfl (gives rfl) fun w4 t4 => ?_
  refine Go.any (pc:=535) (ns:=[w4,w2]) text rfl rfl rfl rfl (gives rfl) fun w5 t5 => ?_
  rw [gives_apply] at t0 t1 t2 t3 t4 t5 <;> try rfl
  have accepted : w5 = 1 := accepted32 hh (ss.trans_le ds) H.splits_bounds.2 t0 t1 t2 t3 t4 t5
  rw [accepted]
  refine Go.alu (pc:=536) (w:=b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc:=537) (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=538) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=539) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=540) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=541) (w:=c.grid) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=542) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=543) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

def visits (e : Env Reg L) (c : FA4SplitContext.Call) (M : Buffer → Nat → List L)
    (A : Nat → List L) (b j : Nat) :=
  initScan e c M A ++ (choices e c A b ++ responses e c M A b j)

include text H G in
theorem active (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (hj : j < c.tickets c.batch)
    (next : Walk e n 727 (m+8 + (if b = 0 then 0 else 1) + 10) (message c) tail) :
    Walk e (n+193) 370 m (first c e.lane x) (visits e c M A b j ++ tail) := by
  rw [visits,List.append_assoc,List.append_assoc]
  refine initial_scan text H G ?_
  refine select text H G hb lo hi ?_
  refine divide text H hb lo hi ?_
  exact ask text H G hb hj next

include text H G in
theorem inactive (hx : x < c.grid) (ended : c.tickets c.batch ≤ x)
    (next : Walk e n 742 (m+7) idleRegs tail) :
    Walk e (n+77) 370 m (first c e.lane x) (initScan e c M A ++ tail) :=
  initial_scan text H G (idle text H hx ended next)

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.active
#print axioms Lachesis.FA4SplitContext.Tile.inactive
