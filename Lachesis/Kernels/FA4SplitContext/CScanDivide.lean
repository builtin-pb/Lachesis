import Kernels.FA4SplitContext.CScanChoice

/-! # C172–190. The selected request passes the column test

The corrected signed quotient is zero. Its multiply-back and
remainder recover the displacement within this request.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

def chosen (c : FA4SplitContext.Call) (tid b start : Nat) :=
  (71,b)::(118,start)::(119,0)::(25,1024)::(27,tid)::frame c

variable {L : Type} {e : Env Reg L} {m n tid x b : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e combine.line 567 0) (H : Host c p f a)

include text H in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem divide (hb : b < c.batch) (lo : 2*c.q b ≤ x) (hi : x < 2*c.q (b+1))
    (next : Walk e n 146 m (chosen c tid b (8*(x-2*c.q b))) tail) :
    Walk e (n+18) 128 m (selected c tid x e.lane b) tail := by
  let r := x-2*c.q b
  let d := 2*c.nq b
  have bound : c.q (b+1) ≤ 1024 := (H.prefix_mono hb le_rfl).1.trans H.queries_le
  have B := H.batch_le
  have hr : r < 2^31 := by unfold r; omega
  obtain ⟨pos,cap⟩ := H.nq_bounds hb
  have hd : 0 < d := by unfold d; omega
  have hm : d < 2^31 := by unfold d; omega
  have zero : r/d = 0 := (Combine.block_span H hb lo hi).2.1
  refine Go.alu (pc:=128) (w:=2*c.q b) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=129) (w:=r) text rfl rfl rfl rfl rfl (a_sub_nat lo (by omega)) ?_
  refine Go.any (pc:=130) (ns:=[r,d]) text rfl rfl rfl rfl
    (Tile.gives (sdiv32 hr hd hm).1) fun u0 hu0 => ?_
  refine Go.any (pc:=131) (ns:=[u0,d]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u1 hu1 => ?_
  refine Go.any (pc:=132) (ns:=[r,u1]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u2 hu2 => ?_
  refine Go.any (pc:=133) (ns:=[r,d]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u3 hu3 => ?_
  refine Go.any (pc:=134) (ns:=[u3,0]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u4 hu4 => ?_
  refine Go.any (pc:=135) (ns:=[u4,u2]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u5 hu5 => ?_
  refine Go.any (pc:=136) (ns:=[4294967295,0,u5]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u6 hu6 => ?_
  refine Go.any (pc:=137) (ns:=[u0,u6]) text rfl rfl rfl rfl
    (Tile.gives rfl) fun u7 hu7 => ?_
  rw [gives_apply (sdiv32 hr hd hm).1] at hu0
  rw [gives_apply] at hu1 hu2 hu3 hu4 hu5 hu6 hu7 <;> try rfl
  have index : u7 = 0 :=
    (floor32 hr hd hm hu0 hu1 hu2 hu3 hu4 (.inl hu5) hu6 hu7).1.trans zero
  rw [index]
  refine Go.alu (pc:=138) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_mul,Nat.zero_mul]; rfl) ?_
  refine Go.alu (pc:=139) (w:=r) text rfl rfl rfl rfl rfl
    (by rw [a_sub_nat (Nat.zero_le _) (by omega),Nat.sub_zero]) ?_
  refine Go.alu (pc:=140) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=141) (w:=b) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=142) (w:=b) text rfl rfl rfl rfl rfl
    (by rw [a_sel,if_neg (by decide)]) ?_
  refine Go.alu (pc:=143) (w:=8*r) text rfl rfl rfl rfl rfl
    (by rw [a_shl (P:=8) rfl,Nat.mod_eq_of_lt (by unfold r; omega),Nat.mul_comm]) ?_
  refine Go.alu (pc:=144) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=145) text rfl rfl rfl rfl ?_
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.divide
