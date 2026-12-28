import Kernels.FA4SplitContext.CorrChoose

/-! # Inverting the ticket into a request, query pair, head and split -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile

def assigned (c : FA4SplitContext.Call) (tid x b q h s : Nat) : Regs :=
  [(3101,q),(3102,h),(3044,b),(3146,2^16*c.count b+s),(2983,c.batch)] ++
    dispatched c tid x (tid/32)

variable {L : Type} {e : Env Nat L} {n m x tid b : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)

include text H in
set_option maxHeartbeats 3500000 in
set_option maxRecDepth 16384 in
theorem divide (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Walk e n 3505 m
      (assigned c tid x b ((x-c.tickets b)%c.pairs b)
        ((x-c.tickets b)/c.pairs b/c.count b) ((x-c.tickets b)/c.pairs b%c.count b)) tail) :
    Walk e (n+34) 3471 m (selected c tid x b) tail := by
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
  refine Go.alu (pc:=3471) (w:=r) text rfl rfl rfl rfl rfl (a_sub_nat lo (by omega)) ?_
  refine Go.any (pc:=3472) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives (sdiv32 hr mp mm).1) fun u0 hu0 => ?_
  refine Go.any (pc:=3473) (ns:=[u0,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u1 hu1 => ?_
  refine Go.any (pc:=3474) (ns:=[r,u1]) text rfl rfl rfl rfl (gives rfl) fun u2 hu2 => ?_
  refine Go.any (pc:=3475) (ns:=[r,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun u3 hu3 => ?_
  refine Go.any (pc:=3476) (ns:=[u3,0]) text rfl rfl rfl rfl (gives rfl) fun u4 hu4 => ?_
  refine Go.any (pc:=3477) (ns:=[u4,u2]) text rfl rfl rfl rfl (gives rfl) fun u5 hu5 => ?_
  refine Go.any (pc:=3478) (ns:=[4294967295,0,u5]) text rfl rfl rfl rfl (gives rfl) fun u6 hu6 => ?_
  refine Go.any (pc:=3479) (ns:=[u0,u6]) text rfl rfl rfl rfl (gives rfl) fun u7 hu7 => ?_
  rw [gives_apply (sdiv32 hr mp mm).1] at hu0
  rw [gives_apply] at hu1 hu2 hu3 hu4 hu5 hu6 hu7 <;> try rfl
  have index : u7 = z := (floor32 hr mp mm
    hu0 hu1 hu2 hu3 hu4 (.inl hu5) hu6 hu7).1
  rw [index]
  refine Go.any (pc:=3480) (ns:=[z,c.pairs b]) text rfl rfl rfl rfl (gives rfl) fun y0 mul0 => ?_
  refine Go.any (pc:=3481) (ns:=[r,y0]) text rfl rfl rfl rfl (gives rfl) fun q sub0 => ?_
  rw [gives_apply] at mul0 sub0 <;> try rfl
  have qEq : q = r % c.pairs b := rem32 hr (show z = r/c.pairs b from rfl) mul0 sub0
  rw [qEq]
  refine Go.any (pc:=3482) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives (sdiv32 hz dp dm).1) fun v0 hv0 => ?_
  refine Go.any (pc:=3483) (ns:=[v0,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v1 hv1 => ?_
  refine Go.any (pc:=3484) (ns:=[z,v1]) text rfl rfl rfl rfl (gives rfl) fun v2 hv2 => ?_
  refine Go.any (pc:=3485) (ns:=[z,c.count b]) text rfl rfl rfl rfl (gives rfl) fun v3 hv3 => ?_
  refine Go.any (pc:=3486) (ns:=[v3,0]) text rfl rfl rfl rfl (gives rfl) fun v4 hv4 => ?_
  refine Go.any (pc:=3487) (ns:=[v2,v4]) text rfl rfl rfl rfl (gives rfl) fun v5 hv5 => ?_
  refine Go.any (pc:=3488) (ns:=[4294967295,0,v5]) text rfl rfl rfl rfl (gives rfl) fun v6 hv6 => ?_
  refine Go.any (pc:=3489) (ns:=[v0,v6]) text rfl rfl rfl rfl (gives rfl) fun v7 hv7 => ?_
  rw [gives_apply (sdiv32 hz dp dm).1] at hv0
  rw [gives_apply] at hv1 hv2 hv3 hv4 hv5 hv6 hv7 <;> try rfl
  have headEq : v7 = h := (floor32 hz dp dm
    hv0 hv1 hv2 hv3 hv4 (.inr hv5) hv6 hv7).1
  rw [headEq]
  refine Go.any (pc:=3490) (ns:=[h,c.count b]) text rfl rfl rfl rfl (gives rfl) fun y mul => ?_
  refine Go.any (pc:=3491) (ns:=[z,y]) text rfl rfl rfl rfl (gives rfl) fun w sub => ?_
  rw [gives_apply] at mul sub <;> try rfl
  have splitEq : w = s := rem32 hz (show h = z/c.count b from rfl) mul sub
  rw [splitEq]
  refine Go.any (pc:=3492) (ns:=[h,s]) text rfl rfl rfl rfl (gives rfl) fun w0 t0 => ?_
  refine Go.any (pc:=3493) (ns:=[h,16]) text rfl rfl rfl rfl (gives rfl) fun w1 t1 => ?_
  refine Go.any (pc:=3494) (ns:=[w0,4294967295]) text rfl rfl rfl rfl (gives rfl) fun w2 t2 => ?_
  refine Go.any (pc:=3495) (ns:=[s,c.splits]) text rfl rfl rfl rfl (gives rfl) fun w3 t3 => ?_
  refine Go.any (pc:=3496) (ns:=[w1,w3]) text rfl rfl rfl rfl (gives rfl) fun w4 t4 => ?_
  refine Go.any (pc:=3497) (ns:=[w4,w2]) text rfl rfl rfl rfl (gives rfl) fun w5 t5 => ?_
  rw [gives_apply] at t0 t1 t2 t3 t4 t5 <;> try rfl
  have accepted : w5 = 1 := accepted32 hh (ss.trans_le ds) H.splits_bounds.2 t0 t1 t2 t3 t4 t5
  rw [accepted]
  refine Go.alu (pc:=3498) (w:=b) text rfl rfl rfl rfl rfl
    ((a_add ..).trans (Nat.mod_eq_of_lt (by omega))) ?_
  refine Go.alu (pc:=3499) (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.any (pc:=3500) (ns:=[c.count b,16]) text rfl rfl rfl rfl (gives rfl) fun a e1 => ?_
  refine Go.any (pc:=3501) (ns:=[a,0,1]) text rfl rfl rfl rfl (gives rfl) fun u e2 => ?_
  refine Go.any (pc:=3502) (ns:=[u,s]) text rfl rfl rfl rfl (gives rfl) fun d e3 => ?_
  rw [gives_apply] at e1 e2 e3 <;> try rfl
  have packed := pack_split (ds.trans H.splits_bounds.2) ss e1 e2 e3
  rw [packed.1]
  refine Go.alu (pc:=3503) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=3504) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr.Fix

#print axioms Lachesis.FA4SplitContext.Corr.Fix.divide
