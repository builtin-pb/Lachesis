import Kernels.FA4SplitContext.PrepareShuffle
import Kernels.FA4SplitContext.PrepareLengths

/-! # The decoded butterfly P121–130, from the masked product to the atomic operand -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L : Type} {env : Env Reg L} {m n : Nat}
  {c : FA4SplitContext.Call} {p f a : Launched} {l r num : Nat} {tail : List (Entry L)}

def rounds (env : Env Reg L) (c : FA4SplitContext.Call) : List (Entry L) :=
  [exchange env 75 (c.subtotal 0), exchange env 77 (c.subtotal 1), exchange env 79 (c.subtotal 2),
   exchange env 81 (c.subtotal 3), exchange env 83 (c.subtotal 4)]

def reduced (c : FA4SplitContext.Call) (l r num w : Nat) : Regs :=
  (88,w)::(66,num)::(8,148)::(9,c.splits)::(20,1024)::(26,l)::stores c l r

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem sums (H : Host c p f a) (text : OfText env scheduler.line 117 0)
    (lane : env.lane.val = l)
    (next : Walk env n 85 (m+5) (reduced c l r num c.work) tail) :
    Walk env (n+10) 75 m (beforeSums c l r num (c.subtotal 0 l)) (rounds env c ++ tail) := by
  have hl : l < 32 := lane ▸ env.lane.isLt
  have offer (k : Nat) : c.subtotal k l % 2^32 = c.subtotal k env.lane := by
    rw [lane,Nat.mod_eq_of_lt (Call.subtotal_small H _ _)]
  have add (k : Nat) (hk : k < 5) :
      AluOp.apply (.add 32) [c.subtotal k l,c.subtotal k (l ^^^ 2^k)] = c.subtotal (k+1) l ∧
      AluOp.apply (.add 32) [c.subtotal k (l ^^^ 2^k),c.subtotal k l] = c.subtotal (k+1) l := by
    have eq := Call.butterfly H hk hl
    dsimp only at eq
    rwa [Nat.mod_eq_of_lt (Call.subtotal_small H _ _)] at eq
  have src0 := Call.partner (k:=0) (by decide) hl
  refine shuffle (pc:=75) (j:=l ^^^ 2^0) (inRange:=true) text (c.subtotal 0) rfl rfl rfl
    (offer 0) (by rw [lane]; exact src0.1) src0.2 ?_
  refine Go.alu (pc:=76) (ns:=[c.subtotal 0 (l ^^^ 2^0),c.subtotal 0 l]) (w:=c.subtotal 1 l)
    text rfl rfl rfl rfl rfl (add 0 (by decide)).2 ?_
  have src1 := Call.partner (k:=1) (by decide) hl
  refine shuffle (pc:=77) (j:=l ^^^ 2^1) (inRange:=true) text (c.subtotal 1) rfl rfl rfl
    (offer 1) (by rw [lane]; exact src1.1) src1.2 ?_
  refine Go.alu (pc:=78) (ns:=[c.subtotal 1 l,c.subtotal 1 (l ^^^ 2^1)]) (w:=c.subtotal 2 l)
    text rfl rfl rfl rfl rfl (add 1 (by decide)).1 ?_
  have src2 := Call.partner (k:=2) (by decide) hl
  refine shuffle (pc:=79) (j:=l ^^^ 2^2) (inRange:=true) text (c.subtotal 2) rfl rfl rfl
    (offer 2) (by rw [lane]; exact src2.1) src2.2 ?_
  refine Go.alu (pc:=80) (ns:=[c.subtotal 2 l,c.subtotal 2 (l ^^^ 2^2)]) (w:=c.subtotal 3 l)
    text rfl rfl rfl rfl rfl (add 2 (by decide)).1 ?_
  have src3 := Call.partner (k:=3) (by decide) hl
  refine shuffle (pc:=81) (j:=l ^^^ 2^3) (inRange:=true) text (c.subtotal 3) rfl rfl rfl
    (offer 3) (by rw [lane]; exact src3.1) src3.2 ?_
  refine Go.alu (pc:=82) (ns:=[c.subtotal 3 l,c.subtotal 3 (l ^^^ 2^3)]) (w:=c.subtotal 4 l)
    text rfl rfl rfl rfl rfl (add 3 (by decide)).1 ?_
  have src4 := Call.partner (k:=4) (by decide) hl
  refine shuffle (pc:=83) (j:=l ^^^ 2^4) (inRange:=true) text (c.subtotal 4) rfl rfl rfl
    (offer 4) (by rw [lane]; exact src4.1) src4.2 ?_
  refine Go.alu (pc:=84) (ns:=[c.subtotal 4 l,c.subtotal 4 (l ^^^ 2^4)]) (w:=c.subtotal 5 l)
    text rfl rfl rfl rfl rfl (add 4 (by decide)).1 ?_
  refine Go.sel (b':=reduced c l r num (c.subtotal 5 l))
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  rw [Call.subtotal_done H hl]
  exact next

end Lachesis.FA4SplitContext.Prepare
