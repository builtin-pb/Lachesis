import Kernels.FA4SplitContext.TileBank
import Kernels.FA4SplitContext.TileSuffix
import Kernels.FA4SplitContext.TileArith
import Kernels.FA4SplitContext.PreparePrefix

/-! # Input scans of the forward warps

Initial request selection and the terminal W15 scan share the same
arithmetic and endpoint convention. The last prefix is read but does
not index a split count. -/

namespace Lachesis.FA4SplitContext.Tile
open Front Lachesis.Flow Prepare

variable {L : Type} {e : Env Nat L} {n m : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched} {b x : Nat}
  (text : OfText e forward.line 5309 0) (H : Host c p f a)
  (G : Layout e c M A) (hb : b ≤ c.batch)

inductive Scan where
  | scheduler
  | suffix
  | loader
  | correction (tid : Nat)
  | relay
  | soft (tid : Nat)
  deriving DecidableEq

def Scan.pc : Scan → Nat
  | .scheduler => 376
  | .suffix => 554
  | .loader => 780
  | .correction _ => 3332
  | .relay => 194
  | .soft _ => 2180

def Scan.laneReg : Scan → Nat
  | .scheduler => 313
  | .suffix => 476
  | .loader => 672
  | .correction _ => 2988
  | .relay => 148
  | .soft _ => 1673

def Scan.source (r : Scan) := r.laneReg + if r = .suffix then 4 else 5

def frame (r : Scan) (c : FA4SplitContext.Call) (l b x : Nat) : Regs :=
  match r with
  | .scheduler => (312,x)::(3,c.grid)::common c l
  | .suffix => suffix c l b x
  | .loader => (672,l)::(671,c.batch)::workspaceRegs c (448+l) x
  | .correction tid => (2988,l)::(2987,x)::(2983,c.batch)::dispatched c tid x (tid/32)
  | .relay => (148,l)::(147,x)::(146,c.batch)::dispatched c (416+l) x 13
  | .soft tid =>
    [(1673,l),(1672,x),(1671,2^16*(32*(tid/32%4))+(64*(tid/128)+32)),
      (1670,2^16*(32*(tid/32%4))+(64*(tid/128)+0)),(1666,tid/128),
      (1664,c.batch),(39,tid)] ++ dispatched c tid x (tid/32)

def endpoints (c : FA4SplitContext.Call) (b i : Nat) := supplied c c.q (b+i)

def requestCount (M : Buffer → Nat → List L) (init : Scan) (c : FA4SplitContext.Call) (i : Nat) :=
  if i < c.batch then [read (init.pc+25) (M .counts i) (c.count i)] else []

def loads (e : Env Reg L) (M : Buffer → Nat → List L) (init : Scan)
    (c : FA4SplitContext.Call) (b : Nat) :=
  let i := b + e.lane
  fetch c i (init.pc+5) (M .cuQ i) c.q ++
    exchange e (init.pc+6) (endpoints c b) :: requestCount M init c i

def operands (init : Scan) (c : FA4SplitContext.Call) (l b x : Nat) : Regs :=
  ((init.source+6),pairs c b l)::((init.source+17),counts c b l)::
    frame init c l b x

def beforeDown (init : Scan) (c : FA4SplitContext.Call) (l b x : Nat) : Regs :=
  (init.source,endpoints c b l)::
    ((init.source-2),ind (b+l < c.batch))::
    (init.laneReg,b+l)::frame init c l b x

private theorem down : ∀ i < 32,
    shflSrc .down i 1 31 = (neighbor i,decide (i+1 < 32)) ∧ neighbor i < 32 := by decide +kernel

theorem gives {o : AluOp} {ns : List Nat} (h : o.unspec ns = none) :
    ∃ v, o.gives ns v := ⟨_, (gives_apply h).mpr rfl⟩

include H in
private theorem small (i : Nat) : endpoints c b i < 2^32 := by
  unfold endpoints supplied
  split
  next h => exact ((H.prefix_mono h le_rfl).1.trans H.queries_le).trans_lt (by decide)
  next => decide

include text H G hb

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem lane_inputs (init : Scan) (zero : init ≠ .suffix → b = 0)
    (next : Walk e n (init.pc+26) (m+1) (operands init c e.lane b x) tail) :
    Walk e (n+20) (init.pc+6) m (beforeDown init c e.lane b x)
      (exchange e (init.pc+6) (endpoints c b) :: (requestCount M init c (b+e.lane) ++ tail)) := by
  let i := b + e.lane
  have limit := e.lane.isLt
  have B := H.batch_le
  have index : i < 2^31 := by unfold i; omega
  by_cases live : i < c.batch
  · have sub : AluOp.apply (.sub 32) [endpoints c b (neighbor e.lane),endpoints c b e.lane] = c.nq i := by
      have near : neighbor e.lane = e.lane.val+1 := by
        dsimp [i] at live
        exact ite_eq_left (by omega)
      have top : c.q (i+1) ≤ 1024 := (H.prefix_mono live le_rfl).1.trans H.queries_le
      unfold endpoints supplied
      rw [near,← Nat.add_assoc,ite_eq_left (show b+e.lane.val+1 ≤ c.batch from live),ite_eq_left live.le]
      exact a_sub_nat (H.lengths.2.2 i live).1.le (by change c.q (i+1) < _; omega)
    have len : c.nq i < 2^31 := (H.nq_bounds live).2.trans_lt (by decide)
    have count : c.count i < 2^32 := ((H.count_bounds i).2.trans H.splits_bounds.2).trans_lt (by decide)
    have loc := G.data .counts (by simp) i (by change 4*i+4 ≤ 4*c.batch; omega)
    have lo : pairs c b e.lane = c.pairs i := ite_eq_left live
    have d : counts c b e.lane = c.count i := ite_eq_left live
    unfold requestCount
    rw [ite_eq_left live,List.singleton_append]
    unfold operands at next
    rw [lo,d] at next
    cases init
    all_goals
      refine shuffle (j:=neighbor e.lane) (inRange:=decide (e.lane.val+1 < 32)) text (endpoints c b)
        rfl rfl rfl (Nat.mod_eq_of_lt (small H _)) (down _ limit).1 (down _ limit).2 ?_
      refine Go.alu text rfl rfl rfl rfl rfl sub ?_
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl (by rw [ind_not,ind_zero (by exact not_not.mpr live)]) ?_
      refine Go.past text rfl rfl rfl rfl ?_
      refine Go.any (ns:=[c.nq i,31]) text rfl rfl rfl rfl (gives rfl) fun u0 h0 => ?_
      refine Go.any (ns:=[u0,24]) text rfl rfl rfl rfl (gives rfl) fun u1 h1 => ?_
      refine Go.any (ns:=[c.nq i,u1]) text rfl rfl rfl rfl (gives rfl) fun u2 h2 => ?_
      refine Go.any (ns:=[u2,8]) text rfl rfl rfl rfl (gives rfl) fun u3 h3 => ?_
      refine Go.any (ns:=[u2,4294967040]) text rfl rfl rfl rfl (gives rfl) fun u4 h4 => ?_
      refine Go.any (ns:=[c.nq i,u4]) text rfl rfl rfl rfl (gives rfl) fun u5 h5 => ?_
      refine Go.any (ns:=[c.nq i,4294967295]) text rfl rfl rfl rfl (gives rfl) fun u6 h6 => ?_
      refine Go.any (ns:=[u6,u5]) text rfl rfl rfl rfl (gives rfl) fun u7 h7 => ?_
      refine Go.any (ns:=[1,0,u7]) text rfl rfl rfl rfl (gives rfl) fun u8 h8 => ?_
      refine Go.any (ns:=[u3,u8]) text rfl rfl rfl rfl (gives rfl) fun u9 h9 => ?_
      have eq : u9 = c.pairs i := ceil256 len ((gives_apply rfl).mp h0) ((gives_apply rfl).mp h1)
        ((gives_apply rfl).mp h2) ((gives_apply rfl).mp h3) ((gives_apply rfl).mp h4)
        ((gives_apply rfl).mp h5) ((gives_apply rfl).mp h6) ((gives_apply rfl).mp h7)
        ((gives_apply rfl).mp h8) ((gives_apply rfl).mp h9)
      subst u9
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
      refine Go.past text rfl rfl rfl rfl ?_
      refine Go.alu (w:=4*i) text rfl rfl rfl rfl rfl
        ((mulWide32 _ index (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
      refine Go.alu (w:=c.base .counts + 4*i) text rfl rfl rfl rfl rfl
        ((a_add ..).trans (Nat.mod_eq_of_lt loc.2)) ?_
      refine get text rfl rfl (disp rfl loc.2) loc.1 count ?_
      refine Go.sel ?_ next
      repeat' first | exact True.intro | refine And.intro rfl ?_
    all_goals
      simp only [beforeDown,zero (by simp),Nat.zero_add]
      repeat' first | exact True.intro | refine And.intro rfl ?_
  · have lo : pairs c b e.lane = 0 := ite_eq_right live
    have d : counts c b e.lane = 0 := ite_eq_right live
    unfold requestCount
    rw [ite_eq_right live,List.nil_append]
    unfold operands at next
    rw [lo,d] at next
    cases init
    all_goals
      refine shuffle (j:=neighbor e.lane) (inRange:=decide (e.lane.val+1 < 32)) text (endpoints c b)
        rfl rfl rfl (Nat.mod_eq_of_lt (small H _)) (down _ limit).1 (down _ limit).2 ?_
      refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu (w:=1) text rfl rfl rfl rfl rfl (by rw [ind_not,ind_one live]) ?_
      refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
      refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
      refine Go.sel ?_ (Go.mono next (by omega))
      repeat' first | exact True.intro | refine And.intro rfl ?_
    all_goals
      simp only [beforeDown,zero (by simp),Nat.zero_add]
      repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxHeartbeats 5200000 in
set_option maxRecDepth 16384 in
theorem inputs (init : Scan) (zero : init ≠ .suffix → b = 0)
    (next : Walk e n (init.pc+26) (m+1) (operands init c e.lane b x) tail) :
    Walk e (n+26) init.pc m
      (((init.source-2),ind (b+e.lane.val < c.batch))::
       (init.laneReg,b+e.lane.val)::frame init c e.lane b x)
      (loads e M init c b ++ tail) := by
  have later := lane_inputs text H G hb init zero next
  let i := b + e.lane
  have B := H.batch_le
  have limit := e.lane.isLt
  have index : i < 2^31 := by unfold i; omega
  have cmp : AluOp.apply (.setp .gt 32 true) [i,c.batch] = ind (c.batch < i) := by
    rw [a_gts,toInt_small index,toInt_small (by omega)]
    simp only [Int.ofNat_lt]
  simp only [loads,fetch,List.append_assoc,List.cons_append]
  unfold beforeDown endpoints supplied at later
  by_cases live : i ≤ c.batch
  · have loc := G.data .cuQ (by simp) i (by change 4*i+4 ≤ 4*(c.batch+1); omega)
    have fit : c.q i < 2^32 := ((H.prefix_mono live le_rfl).1.trans H.queries_le).trans_lt (by decide)
    rw [ite_eq_left live,List.singleton_append]
    rw [ite_eq_left live] at later
    cases init
    all_goals
      refine Go.alu text rfl rfl rfl rfl rfl cmp ?_
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
      refine Go.past (w:=ind (c.batch < i)) text rfl rfl rfl (ind_zero (by omega)) ?_
      refine Go.alu (w:=4*i) text rfl rfl rfl rfl rfl
        ((mulWide32 _ index (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
      refine Go.alu (w:=c.base .cuQ + 4*i) text rfl rfl rfl rfl rfl
        ((a_add ..).trans (Nat.mod_eq_of_lt loc.2)) ?_
      refine get text rfl rfl (disp rfl loc.2) loc.1 fit ?_
      refine Go.sel ?_ later
      repeat' first | exact True.intro | refine And.intro rfl ?_
    all_goals
      rw [zero (by simp),Nat.zero_add]
      repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right live,List.nil_append]
    rw [ite_eq_right live] at later
    cases init
    all_goals
      refine Go.alu text rfl rfl rfl rfl rfl cmp ?_
      refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
      refine Go.taken (w:=ind (c.batch < i)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
      refine Go.sel ?_ (Go.mono later (by omega))
      repeat' first | exact True.intro | refine And.intro rfl ?_
    all_goals
      rw [zero (by simp),Nat.zero_add]
      repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.inputs
