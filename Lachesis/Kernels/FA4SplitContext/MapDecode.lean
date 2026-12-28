import Kernels.FA4SplitContext.MapChoice

/-! # An active loader recovers its row pair, head and packed actual count -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Reg L} {n m x b : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)
  (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))

def coords (c : FA4SplitContext.Call) (l x b : Nat) : Regs :=
  let r := x - c.tickets b
  let z := r / c.pairs b
  (789,z%c.count b)::(788,z/c.count b)::(787,r%c.pairs b)::selected c l x b

include text H hb lo hi in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
theorem unpack
    (next : Walk e n 946 m (coords c e.lane x b) tail) :
    Walk e (n+22) 924 m (selected c e.lane x b) tail := by
  let r := x - c.tickets b
  let z := r / c.pairs b
  have bound := hi.trans_le (H.tickets_le hb)
  have rem : r < 2^31 := by unfold r; omega
  have rz : z < 2^31 := (Nat.div_le_self _ _).trans_lt rem
  obtain ⟨pm,mp⟩ := H.pairs_bounds hb
  obtain ⟨pd,dd⟩ := H.count_bounds b
  have md := dd.trans H.splits_bounds.2
  have mlt : c.pairs b < 2^31 := by omega
  have dlt : c.count b < 2^31 := by omega
  refine Go.alu (pc:=924) (w:=c.tickets b) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (pc:=925) (w:=r) text rfl rfl rfl rfl rfl (a_sub_nat lo (by omega)) ?_
  refine Go.alu (pc:=926) text rfl rfl rfl rfl (sdiv32 rem pm mlt).1 rfl ?_
  refine Go.alu (pc:=927) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=928) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=929) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=930) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=931) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=932) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=933) (w:=z) text rfl rfl rfl rfl rfl
    (floor32 rem pm mlt rfl rfl rfl rfl rfl (.inl rfl) rfl rfl).1 ?_
  refine Go.alu (pc:=934) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=935) (w:=r%c.pairs b) text rfl rfl rfl rfl rfl
    (rem32 (m:=c.pairs b) rem rfl rfl rfl) ?_
  refine Go.alu (pc:=936) text rfl rfl rfl rfl (sdiv32 rz pd dlt).1 rfl ?_
  refine Go.alu (pc:=937) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=938) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=939) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=940) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=941) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=942) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=943) (w:=z/c.count b) text rfl rfl rfl rfl rfl
    (floor32 rz pd dlt rfl rfl rfl rfl rfl (.inr rfl) rfl rfl).1 ?_
  refine Go.alu (pc:=944) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=945) (w:=z%c.count b) text rfl rfl rfl rfl rfl
    (rem32 (m:=c.count b) rz rfl rfl rfl) ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

def admitted (c : FA4SplitContext.Call) (l x b : Nat) : Regs :=
  let r := x - c.tickets b
  let z := r / c.pairs b
  [(837,0),(838,1),(840,1),(836,2^16*c.count b + z%c.count b),
    (787,r%c.pairs b),(788,z/c.count b),(728,b)] ++ workspaceRegs c (448+l) x

include text H hb lo hi in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem accept
    (next : Walk e n 962 m (admitted c e.lane x b) tail) :
    Walk e (n+38) 924 m (selected c e.lane x b) tail := by
  refine unpack text H hb lo hi ?_
  let z := (x-c.tickets b)/c.pairs b
  obtain ⟨_,hh,hs,_⟩ := H.ticket_owner hb lo hi
  have hd := (H.count_bounds b).2.trans H.splits_bounds.2
  have cap := hs.trans_le (H.count_bounds b).2
  have bs := hb.trans_le H.batch_le
  refine Go.alu (pc:=946) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=947) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=948) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=949) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=950) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=951) (w:=1) text rfl rfl rfl rfl rfl
    (accepted32 hh cap H.splits_bounds.2 rfl rfl rfl rfl rfl rfl) ?_
  refine Go.alu (pc:=952) (w:=b) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
  refine Go.alu (pc:=953) (w:=b) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=954) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=955) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=956) (w:=2^16*c.count b+z%c.count b) text rfl rfl rfl rfl rfl
    (pack_split hd hs rfl rfl rfl).1 ?_
  refine Go.alu (pc:=957) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=958) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=959) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=960) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=961) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms accept
end Lachesis.FA4SplitContext.Tile.Loader
