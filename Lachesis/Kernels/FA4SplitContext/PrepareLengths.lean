import Kernels.FA4SplitContext.PrepareCount
import Kernels.FA4SplitContext.PrepareReduction
import Kernels.FA4Causal.Tile

/-! # The packed lengths, decoded P83–120

The predicate for both stores depends only on the lane and batch size.
Each live lane needs two pairs of adjacent prefix words. Keep ownership
independent of the words read, including on a stopped prefix. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front Flow
open FA4Causal (quot cvt_field)

variable {L Q T : Type} {env : Env Reg L} {Ok : State → StepOut L → Prop}
  {P : Plan L Q T} {K : State → Prop} {n m : Nat} {q : Q}
  {c : FA4SplitContext.Call} {p f a : Launched}

def common (c : FA4SplitContext.Call) (b : Nat) : Regs :=
  [(3,1), (8,148), (9,c.splits), (17,c.base .blocks), (18,c.base .counts),
    (20,1024), (26,b), (31,b)]

def keyInput (c : FA4SplitContext.Call) (p : Launched) (b : Nat) : Regs :=
  [(4,0), (13,(p.ℓ.arg 10).field 8 1), (14,(p.ℓ.arg 10).field 9 1),
    (15,(p.ℓ.arg 10).field 4 4)] ++ common c b

def queryInput (c : FA4SplitContext.Call) (p : Launched) (b : Nat) : Regs :=
  [(6,c.base .cuK), (7,c.batch), (10,(p.ℓ.arg 8).field 8 1), (11,(p.ℓ.arg 8).field 9 1),
    (12,(p.ℓ.arg 8).field 4 4)] ++ keyInput c p b

def forK (c : FA4SplitContext.Call) (p : Launched) (b r : Nat) : Regs :=
  (50,r)::(42,ind (b < c.batch))::keyInput c p b

private theorem intGives {o : AluOp} {ns : List Nat} (h : o.unspec ns = none) :
    ∃ v, o.gives ns v := ⟨_, (gives_apply h).mpr rfl⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem query (H : Host c p f a) (text : OfText env scheduler.line 117 0)
    {b : Nat} (lane : b < 32) (x y : Nat)
    (next : ∀ r, (b < c.batch → x = c.q b → y = c.q (b+1) → r = c.m b) →
      Go env Ok P K n 50 m ((6,c.base .cuK)::(36,ind (c.batch < b))::forK c p b r) q) :
    Go env Ok P K (n+12) 38 m
      ((33,x)::(37,y)::(36,ind (c.batch < b))::queryInput c p b) q := by
  have hb := H.batch_le
  have active : (b ≠ 31 ∧ b < c.batch) ↔ b < c.batch := by omega
  refine Go.any (pc:=38) (ns:=[y,x]) text rfl rfl rfl rfl (intGives rfl) fun r20 e83 => ?_
  refine Go.alu (pc:=39) (ns:=[b,c.batch]) (w:=ind (b < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts, toInt_small (by omega), toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (pc:=40) (ns:=[b,31]) (w:=ind (b ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne, Nat.mod_eq_of_lt (show b < 2^32 by omega)]; rfl) ?_
  refine Go.alu (pc:=41) (ns:=[ind (b ≠ 31),ind (b < c.batch)]) (w:=ind (b < c.batch))
    text rfl rfl rfl rfl rfl (by rw [ind_and]; simp only [active]) ?_
  refine Go.any (pc:=42) (ns:=[r20,127]) text rfl rfl rfl rfl (intGives rfl) fun r21 e87 => ?_
  refine Go.any (pc:=43) (ns:=[(p.ℓ.arg 8).field 8 1]) text rfl rfl rfl rfl (intGives rfl) fun r22 e88 => ?_
  refine Go.any (pc:=44) (ns:=[(p.ℓ.arg 8).field 9 1]) text rfl rfl rfl rfl (intGives rfl) fun r23 e89 => ?_
  refine Go.any (pc:=45) (ns:=[r21,(p.ℓ.arg 8).field 4 4]) text rfl rfl rfl rfl (intGives rfl) fun r24 e90 => ?_
  refine Go.any (pc:=46) (ns:=[r21,r24]) text rfl rfl rfl rfl (intGives rfl) fun r25 e91 => ?_
  refine Go.any (pc:=47) (ns:=[r25,r22]) text rfl rfl rfl rfl (intGives rfl) fun r26 e92 => ?_
  refine Go.any (pc:=48) (ns:=[r26,r24]) text rfl rfl rfl rfl (intGives rfl) fun r27 e93 => ?_
  refine Go.any (pc:=49) (ns:=[r27,r23]) text rfl rfl rfl rfl (intGives rfl) fun r6 e94 => ?_
  refine Go.sel (b':=(6,c.base .cuK)::(36,ind (c.batch < b))::forK c p b r6)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ (next _ ?_)
  rintro hl rfl rfl
  have lt := (H.lengths.2.2 b hl).1
  have last : c.q (b+1) ≤ 1024 := (H.prefix_mono hl le_rfl).1.trans H.queries_le
  obtain ⟨_,_,_,_,_,_,div,_⟩ := H.schedulerArgs
  rw [gives_apply] at e83 e87 e88 e89 e90 e91 e92 e93 e94 <;> try rfl
  rw [a_sub_nat lt.le (by omega)] at e83
  rw [a_add, e83, Nat.mod_eq_of_lt (by omega)] at e87
  rw [quot div (by omega : r21 < 2^31) (cvt_field e88) (cvt_field e89) (.inl e90) e91 e92 e93 e94, e87]
  rfl

def beforeSums (c : FA4SplitContext.Call) (b r num z : Nat) : Regs :=
  (73,z)::(66,num)::(8,148)::(9,c.splits)::(20,1024)::(26,b)::stores c b r

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem keys (H : Host c p f a) (text : OfText env scheduler.line 117 0)
    (b r x y : Nat)
    (next : ∀ num z, (b < c.batch → x = c.k b → y = c.k (b+1) → num = c.n b) →
      ((b < c.batch → r = c.m b) → (b < c.batch → x = c.k b ∧ y = c.k (b+1)) →
        z = c.subtotal 0 b) → Go env Ok P K n 75 m (beforeSums c b r num z) q) :
    Go env Ok P K (n+19) 56 m ((51,x)::(54,y)::forK c p b r) q := by
  refine Go.any (pc:=56) (ns:=[0,x]) text rfl rfl rfl rfl (intGives rfl) fun r29 e102 => ?_
  refine Go.any (pc:=57) (ns:=[r29,y]) text rfl rfl rfl rfl (intGives rfl) fun r30 e103 => ?_
  refine Go.any (pc:=58) (ns:=[r30,63]) text rfl rfl rfl rfl (intGives rfl) fun r31 e104 => ?_
  refine Go.any (pc:=59) (ns:=[(p.ℓ.arg 10).field 8 1]) text rfl rfl rfl rfl (intGives rfl) fun r32 e105 => ?_
  refine Go.any (pc:=60) (ns:=[(p.ℓ.arg 10).field 9 1]) text rfl rfl rfl rfl (intGives rfl) fun r33 e106 => ?_
  refine Go.any (pc:=61) (ns:=[r31,(p.ℓ.arg 10).field 4 4]) text rfl rfl rfl rfl (intGives rfl) fun r34 e107 => ?_
  refine Go.any (pc:=62) (ns:=[r31,r34]) text rfl rfl rfl rfl (intGives rfl) fun r35 e108 => ?_
  refine Go.any (pc:=63) (ns:=[r35,r32]) text rfl rfl rfl rfl (intGives rfl) fun r36 e109 => ?_
  refine Go.any (pc:=64) (ns:=[r36,r34]) text rfl rfl rfl rfl (intGives rfl) fun r37 e110 => ?_
  refine Go.any (pc:=65) (ns:=[r37,r33]) text rfl rfl rfl rfl (intGives rfl) fun r38 e111 => ?_
  let num := AluOp.apply .selp [r38,0,ind (b < c.batch)]
  let mtiles := AluOp.apply .selp [r,0,ind (b < c.batch)]
  let z := AluOp.apply (.mulLo 32) [num,mtiles]
  refine Go.alu (pc:=66) (ns:=[r38,0,ind (b < c.batch)]) (w:=num) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=67) (ns:=[1]) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=68) (ns:=[1,1]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=69) (ns:=[c.splits,1]) (w:=0) text rfl rfl rfl rfl rfl ?_ ?_
  · obtain ⟨lo,hi⟩ := H.splits_bounds
    rw [a_eq,ind_zero (by omega)]
  refine Go.alu (pc:=70) (ns:=[0,0]) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=71) (ns:=[1]) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=72) (w:=0) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=73) (ns:=[r,0,ind (b < c.batch)]) (w:=mtiles) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=74) (ns:=[num,mtiles]) (w:=z) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.sel (b':=beforeSums c b r num z) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ ?_
  have raw : b < c.batch → x = c.k b → y = c.k (b+1) → r38 = c.n b := by
    rintro hl rfl rfl
    have lt := (H.lengths.2.2 b hl).2
    have last : c.k (b+1) ≤ 65536 := (H.prefix_mono hl le_rfl).2.trans H.selection.2.2.2.2
    obtain ⟨_,_,_,_,_,_,_,div,_⟩ := H.schedulerArgs
    rw [gives_apply] at e102 e103 e104 e105 e106 e107 e108 e109 e110 e111 <;> try rfl
    have diff : r30 = c.k (b+1) - c.k b := by
      rw [e103,a_add,e102,a_sub]
      unfold ofInt
      omega
    rw [a_add,diff,Nat.mod_eq_of_lt (by omega)] at e104
    rw [quot div (by omega : r31 < 2^31) (cvt_field e105) (cvt_field e106) (.inl e107) e108 e109 e110 e111, e104]
    rfl
  refine next num z ?_ ?_
  · intro hl hx hy
    exact (a_sel_ind _ _).trans ((if_pos hl).trans (raw hl hx hy))
  · intro hr he
    exact Call.first_product H hr fun hl => raw hl (he hl).1 (he hl).2

end Lachesis.FA4SplitContext.Prepare
