import Kernels.FA4SplitContext.SoftChoice

/-! # Dividing the initial ticket index and packing the split and actual count -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile

def assigned (c : FA4SplitContext.Call) (tid b s : Nat) : Regs :=
  [(1729,b),(1829,2^16*c.count b+s),(1831,1024+8*stage tid)] ++ resident c tid

variable {L : Type} {e : Env Nat L} {n m x tid b : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)

include text H in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
theorem divide (hw : tid < 256) (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Walk e n 2352 m
      (assigned c tid b ((x-c.tickets b)/c.pairs b%c.count b)) tail) :
    Walk e (n+35) 2317 m (selected c tid x b) tail := by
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
  refine Go.alu (pc:=2317) (w:=r) text rfl rfl rfl rfl rfl (a_sub_nat lo (by omega)) ?_
  refine Go.any (pc:=2318) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives (sdiv32 hr mp mm).1) fun u0 hu0 => ?_
  refine Go.any (pc:=2319) (ns:=[u0,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u1 hu1 => ?_
  refine Go.any (pc:=2320) (ns:=[r,u1]) text rfl rfl rfl rfl (gives rfl) fun u2 hu2 => ?_
  refine Go.any (pc:=2321) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u3 hu3 => ?_
  refine Go.any (pc:=2322) (ns:=[u3,0]) text rfl rfl rfl rfl (gives rfl) fun u4 hu4 => ?_
  refine Go.any (pc:=2323) (ns:=[u4,u2]) text rfl rfl rfl rfl (gives rfl) fun u5 hu5 => ?_
  refine Go.any (pc:=2324) (ns:=[4294967295,0,u5]) text rfl rfl rfl rfl (gives rfl) fun u6 hu6 => ?_
  refine Go.any (pc:=2325) (ns:=[u0,u6]) text rfl rfl rfl rfl (gives rfl) fun u7 hu7 => ?_
  rw [gives_apply (sdiv32 hr mp mm).1] at hu0
  rw [gives_apply] at hu1 hu2 hu3 hu4 hu5 hu6 hu7 <;> try rfl
  have index : u7 = z := (floor32 hr mp mm
    hu0 hu1 hu2 hu3 hu4 (.inl hu5) hu6 hu7).1
  rw [index]
  refine Go.any (pc:=2326) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives (sdiv32 hz dp dm).1) fun v0 hv0 => ?_
  refine Go.any (pc:=2327) (ns:=[v0,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v1 hv1 => ?_
  refine Go.any (pc:=2328) (ns:=[z,v1]) text rfl rfl rfl rfl (gives rfl) fun v2 hv2 => ?_
  refine Go.any (pc:=2329) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v3 hv3 => ?_
  refine Go.any (pc:=2330) (ns:=[v3,0]) text rfl rfl rfl rfl (gives rfl) fun v4 hv4 => ?_
  refine Go.any (pc:=2331) (ns:=[v2,v4]) text rfl rfl rfl rfl (gives rfl) fun v5 hv5 => ?_
  refine Go.any (pc:=2332) (ns:=[4294967295,0,v5]) text rfl rfl rfl rfl (gives rfl) fun v6 hv6 => ?_
  refine Go.any (pc:=2333) (ns:=[v0,v6]) text rfl rfl rfl rfl (gives rfl) fun v7 hv7 => ?_
  rw [gives_apply (sdiv32 hz dp dm).1] at hv0
  rw [gives_apply] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 <;> try rfl
  have headEq : v7 = h := (floor32 hz dp dm
    hv0 hv1 hv2 hv3 hv4 (.inr hv5) hv6 hv7).1
  rw [headEq]
  refine Go.any (pc:=2334) (ns:=[h,c.count b]) text rfl rfl rfl rfl (gives rfl) fun y mul => ?_
  refine Go.any (pc:=2335) (ns:=[z,y]) text rfl rfl rfl rfl (gives rfl) fun w sub => ?_
  rw [gives_apply] at mul sub <;> try rfl
  have splitEq : w = s := rem32 hz (show h = z/c.count b from rfl) mul sub
  rw [splitEq]
  refine Go.any (pc:=2336) (ns:=[h,s]) text rfl rfl rfl rfl (gives rfl) fun w0 t0 => ?_
  refine Go.any (pc:=2337) (ns:=[h,16]) text rfl rfl rfl rfl (gives rfl) fun w1 t1 => ?_
  refine Go.any (pc:=2338) (ns:=[w0,4294967295]) text rfl rfl rfl rfl (gives rfl) fun w2 t2 => ?_
  refine Go.any (pc:=2339) (ns:=[s,c.splits]) text rfl rfl rfl rfl (gives rfl) fun w3 t3 => ?_
  refine Go.any (pc:=2340) (ns:=[w1,w3]) text rfl rfl rfl rfl (gives rfl) fun w4 t4 => ?_
  refine Go.any (pc:=2341) (ns:=[w4,w2]) text rfl rfl rfl rfl (gives rfl) fun w5 t5 => ?_
  rw [gives_apply] at t0 t1 t2 t3 t4 t5 <;> try rfl
  have accepted : w5 = 1 := accepted32 hh (ss.trans_le ds) H.splits_bounds.2 t0 t1 t2 t3 t4 t5
  rw [accepted]
  refine Go.alu (pc:=2342) (w:=b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc:=2343) (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.any (pc:=2344) (ns:=[c.count b,16]) text rfl rfl rfl rfl (gives rfl) fun a e1 => ?_
  refine Go.any (pc:=2345) (ns:=[a,0,1]) text rfl rfl rfl rfl (gives rfl) fun u e2 => ?_
  refine Go.any (pc:=2346) (ns:=[u,s]) text rfl rfl rfl rfl (gives rfl) fun d e3 => ?_
  rw [gives_apply] at e1 e2 e3 <;> try rfl
  have packed := pack_split (ds.trans H.splits_bounds.2) ss e1 e2 e3
  rw [packed.1]
  refine Go.alu (pc:=2347) (w:=8*stage tid) text rfl rfl rfl rfl rfl (bank_offset hw) ?_
  refine Go.alu (pc:=2348) (w:=1024+8*stage tid) text rfl rfl rfl rfl rfl
    (by have := inside hw; rw [a_add]; omega) ?_
  refine Go.alu (pc:=2349) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=2350) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=2351) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Soft
