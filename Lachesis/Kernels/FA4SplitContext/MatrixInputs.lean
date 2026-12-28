import Kernels.FA4SplitContext.MatrixBank
import Kernels.FA4SplitContext.TileInitial

/-! # W12 loads adjacent Q prefixes and the actual count -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare

def entry (c : FA4SplitContext.Call) (l x : Nat) : Regs :=
  [(1,x),(2,l),(29,c.base .cuK),(33,c.base .cuQ),(34,c.base .counts)] ++ common

def held (c : FA4SplitContext.Call) (l x : Nat) : Regs :=
  [(1168,c.batch),(1170,0),(1190,0x8100490)] ++ qRegs 1 ++ entry c l x

def posted (c : FA4SplitContext.Call) (l x : Nat) : Regs :=
  [(1192,x),(1193,l),(1196,ind (l < c.batch)),(1198,supplied c c.q l)] ++ held c l x

def sources (c : FA4SplitContext.Call) (l x : Nat) : Regs :=
  [(1204,pairs c 0 l),(1215,counts c 0 l),(1192,x),(1193,l)] ++ held c l x

variable {L : Type} {e : Env Reg L} {n m x : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Tile.Layout e c M A)

def countRead (M : Buffer → Nat → List L) (c : FA4SplitContext.Call) (l : Nat) :=
  if l < c.batch then [read 1425 (M .counts l) (c.count l)] else []

def inputs (e : Env Reg L) (M : Buffer → Nat → List L) (c : FA4SplitContext.Call) :=
  fetch c e.lane 1405 (M .cuQ e.lane) c.q ++
    exchange e 1406 (supplied c c.q) :: countRead M c e.lane

include text H G

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
private theorem request
    (next : Walk e n 1426 (m+1) (sources c e.lane x) tail) :
    Walk e (n+20) 1406 m (posted c e.lane x)
      (exchange e 1406 (supplied c c.q) :: (countRead M c e.lane ++ tail)) := by
  let i := e.lane.val
  have size := e.lane.isLt
  have down := Prepare.down i size
  refine shuffle (j:=neighbor e.lane) (inRange:=decide (i+1 < 32)) text (supplied c c.q)
    rfl rfl rfl (Nat.mod_eq_of_lt (Prepare.small H i).1) down.1 down.2 ?_
  unfold sources pairs counts at next
  simp only [Nat.zero_add] at next
  unfold countRead
  by_cases live : i < c.batch
  · obtain ⟨left,right⟩ := Prepare.nearby H live c.q
    have sub : AluOp.apply (.sub 32) [supplied c c.q (neighbor i),supplied c c.q i] = c.nq i := by
      rw [left,right]
      exact a_sub_nat (H.lengths.2.2 i live).1.le
        (((H.prefix_mono live le_rfl).1.trans H.queries_le).trans_lt (by decide))
    have len : c.nq i < 2^31 := (H.nq_bounds live).2.trans_lt (by decide)
    have count := ((H.count_bounds i).2.trans H.splits_bounds.2).trans_lt (by decide : 9 < 2^32)
    have loc := G.data .counts (by simp) i (by change 4*i+4 ≤ 4*c.batch; omega)
    rw [ite_eq_left live,List.singleton_append]
    simp only [show e.lane.val = i from rfl,ite_eq_left live] at next
    refine Go.alu text rfl rfl rfl rfl rfl sub ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl (by rw [ind_not,ind_zero (not_not.mpr live)]) ?_
    refine Go.past text rfl rfl rfl rfl ?_
    iterate 9 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=c.pairs i) text rfl rfl rfl rfl rfl
      (ceil256 len rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past text rfl rfl rfl rfl ?_
    refine Go.alu (w:=4*i) text rfl rfl rfl rfl rfl
      ((mulWide32 _ (by omega : i < 2^31) (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (w:=c.base .counts + 4*i) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt loc.2)) ?_
    refine get text rfl rfl (disp rfl loc.2) loc.1 count ?_
    refine Go.sel ?_ next
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right live,List.nil_append]
    simp only [show e.lane.val = i from rfl,ite_eq_right live] at next
    refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.alu (w:=1) text rfl rfl rfl rfl rfl (by rw [ind_not,ind_one live]) ?_
    refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
    refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
    refine Go.taken text rfl rfl rfl (by decide : 1 ≠ 0) ?_
    refine Go.sel ?_ (Go.mono next (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
theorem input_walk
    (next : Walk e n 1426 (m+1) (sources c e.lane x) tail) :
    Walk e (n+31) 1395 m (held c e.lane x) (inputs e M c ++ tail) := by
  have later := request text H G next
  have l := e.lane.isLt
  have B := H.batch_le
  have active : (e.lane.val ≠ 31 ∧ e.lane.val < c.batch) ↔ e.lane.val < c.batch := by omega
  simp only [inputs,fetch,List.append_assoc,List.cons_append]
  refine Go.alu text rfl rfl rfl rfl rfl (a_mov x) ?_
  refine Go.alu text rfl rfl rfl rfl rfl (a_mov e.lane) ?_
  refine Go.alu (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [a_lts,toInt_small (by omega),toInt_small (by omega)]; simp only [Int.ofNat_lt]) ?_
  refine Go.alu (w:=ind (e.lane.val ≠ 31)) text rfl rfl rfl rfl rfl
    (by rw [a_ne,Nat.mod_eq_of_lt (show e.lane.val < 2^32 by omega)]; rfl) ?_
  refine Go.alu (w:=ind (e.lane.val < c.batch)) text rfl rfl rfl rfl rfl
    (by rw [ind_and]; simp only [active]) ?_
  refine Go.alu text rfl rfl rfl rfl rfl (Prepare.gt H l) ?_
  refine Go.alu (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold posted supplied at later
  by_cases live : e.lane.val ≤ c.batch
  · have loc := G.data .cuQ (by simp) e.lane (by change _ ≤ 4*(c.batch+1); omega)
    have fit := ((H.prefix_mono live le_rfl).1.trans H.queries_le).trans_lt (by decide : 1024 < 2^32)
    rw [ite_eq_left live,List.singleton_append]
    rw [ite_eq_left live] at later
    refine Go.past (w:=ind (c.batch < e.lane.val)) text rfl rfl rfl (ind_zero (by omega)) ?_
    refine Go.alu (w:=4*e.lane.val) text rfl rfl rfl rfl rfl
      ((mulWide32 _ (by omega : e.lane.val < 2^31) (by decide : 4 < 2^31)).trans (Nat.mul_comm _ _)) ?_
    refine Go.alu (w:=c.base .cuQ + 4*e.lane.val) text rfl rfl rfl rfl rfl
      ((a_add ..).trans (Nat.mod_eq_of_lt loc.2)) ?_
    refine get text rfl rfl (disp rfl loc.2) loc.1 fit ?_
    refine Go.sel ?_ later
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right live,List.nil_append]
    rw [ite_eq_right live] at later
    refine Go.taken (w:=ind (c.batch < e.lane.val)) text rfl rfl rfl (ind_ne.mpr (by omega)) ?_
    refine Go.sel ?_ (Go.mono later (by omega))
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.input_walk
