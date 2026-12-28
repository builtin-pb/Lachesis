import Kernels.FA4SplitContext.PArithmetic
import Kernels.FA4SplitContext.Text
import Proofs.Kit.AluTotal

/-! # Decoded prepare, from the shared sum to the count

Carry arbitrary load replies through the silent instructions. This lets the
proof of the addresses of the stores precede the proof that the loads see
the right values. A live lane with the two right inputs gets precisely the
count whose pieces are proved nonempty in Partition. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow

variable {L Q T : Type} {env : Env Reg L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m : Nat} {q : Q}
  {c : FA4SplitContext.Call} {p f a : Launched}

/-- The registers needed at the predicate and the two stores. -/
def stores (c : FA4SplitContext.Call) (b r : Nat) : Regs :=
  [(42,ind (b < c.batch)), (31,b), (50,r), (17,c.base .blocks), (18,c.base .counts)]

private theorem gives {o : AluOp} {ns : List Nat} (ok : o.supports AluOp.bounded) :
    ∃ v, o.gives ns v := o.exists_result ok ns

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
theorem count (H : Host c p f a) (text : OfText env scheduler.line 117 0)
    (b r num w : Nat) (next : ∀ d, (b < c.batch → w = c.work → num = c.n b → d = c.count b) →
      Go env Ok P K n 109 m ((71,d)::stores c b r) q) :
    Go env Ok P K (n+19) 90 m
      ((8,148)::(91,w)::(66,num)::(9,c.splits)::stores c b r) q := by
  refine Go.any (pc:=90) (ns:=[148]) text rfl rfl rfl rfl (gives rfl) fun r53 e137 => ?_
  refine Go.any (pc:=91) (ns:=[r53,0x3c000000,0x3a83126f]) text rfl rfl rfl rfl (gives rfl) fun r54 e138 => ?_
  refine Go.any (pc:=92) (ns:=[r54,0x3f8ccccd]) text rfl rfl rfl rfl (gives rfl) fun p12 e139 => ?_
  refine Go.any (pc:=93) (ns:=[0x3f8ccccd,r54,p12]) text rfl rfl rfl rfl (gives rfl) fun r55 e140 => ?_
  refine Go.any (pc:=94) (ns:=[w]) text rfl rfl rfl rfl (gives rfl) fun r56 e141 => ?_
  refine Go.any (pc:=95) (ns:=[r55,r56]) text rfl rfl rfl rfl (gives rfl) fun r57 e142 => ?_
  refine Go.any (pc:=96) (ns:=[r57,0x41800000]) text rfl rfl rfl rfl (gives rfl) fun r58 e143 => ?_
  refine Go.any (pc:=97) (ns:=[r58,r53]) text rfl rfl rfl rfl (gives rfl) fun r59 e144 => ?_
  refine Go.any (pc:=98) (ns:=[r59]) text rfl rfl rfl rfl (gives rfl) fun r60 e145 => ?_
  refine Go.any (pc:=99) (ns:=[r60,1]) text rfl rfl rfl rfl (gives rfl) fun r61 e146 => ?_
  refine Go.any (pc:=100) (ns:=[num,r61]) text rfl rfl rfl rfl (gives rfl) fun r62 e147 => ?_
  refine Go.any (pc:=101) (ns:=[r61,r62]) text rfl rfl rfl rfl (gives rfl) fun r63 e148 => ?_
  refine Go.any (pc:=102) (ns:=[num,r63]) text rfl rfl rfl rfl (gives rfl) fun p13 e149 => ?_
  refine Go.any (pc:=103) (ns:=[num,4294967295]) text rfl rfl rfl rfl (gives rfl) fun p14 e150 => ?_
  refine Go.any (pc:=104) (ns:=[p14,p13]) text rfl rfl rfl rfl (gives rfl) fun p15 e151 => ?_
  refine Go.any (pc:=105) (ns:=[1,0,p15]) text rfl rfl rfl rfl (gives rfl) fun r64 e152 => ?_
  refine Go.any (pc:=106) (ns:=[r62,r64]) text rfl rfl rfl rfl (gives rfl) fun r65 e153 => ?_
  refine Go.any (pc:=107) (ns:=[r65,c.splits]) text rfl rfl rfl rfl (gives rfl) fun r66 e154 => ?_
  refine Go.any (pc:=108) (ns:=[r66,1]) text rfl rfl rfl rfl (gives rfl) fun r69 e155 => ?_
  refine Go.sel (b':=(71,r69)::stores c b r) ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (next r69 ?_)
  rintro hb rfl rfl
  have h := Call.quota_of_gives H.work_bounds.1 H.work_bounds.2 e137 e138 e139 e140 e141
    e142 e143 e144 e145 e146
  rw [h] at e147 e148
  exact H.count_of_gives hb e147 e148 e149 e150 e151 e152 e153 e154 e155

end Lachesis.FA4SplitContext.Prepare
