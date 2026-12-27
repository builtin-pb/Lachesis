import Kernels.GatedDelta.Tasks
import Kernels.GatedDelta.Meet

/-! # The cumulative-length computation of the six roles

The output warp also takes both counts from its lane 0. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}
  {s n m : Nat} {b : Regs} {q : Tree}

private theorem count (x p : Nat) (hx : x < 2^31) (hp : p = 6 ∨ p = 7) :
    let a := AluOp.apply (.shr 32 true) [x,31]
    let u := AluOp.apply (.shr 32 false) [a,32-p]
    let s := AluOp.apply (.add 32) [x,u]
    let r := AluOp.apply (.shr 32 true) [s,p]
    let l := AluOp.apply (.and 32) [s,(2^(32-p)-1)*2^p]
    let t := AluOp.apply (.setp .ne 32 false) [x,l]
    let b := AluOp.apply (.setp .gt 32 true) [x,4294967295]
    let c := AluOp.apply (.and 1) [b,t]
    let i := AluOp.apply .selp [1,0,c]
    AluOp.apply (.add 32) [r,i] = (x + (2^p-1))/2^p :=
  (ceil_count hx hp rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option pp.maxSteps 300 in
theorem Walk.bounds (h : Setup k d) (r : Role) (hr : r ≠ .output) (hs : s < B k)
    (low : b.all (fun z => z.1 < r.boundReg) = true)
    (hcu : b.lookup 66 = some (Arr.cu.addr k)) (hseq : b.lookup r.seqReg = some s)
    (cont : Walk (env k d t) n (r.boundPc+15) m (r.boundValues k s ++ b) q) :
    Walk (env k d t) (n+15) r.boundPc m b (Tree.bounds k s q) := by
  have ht := h.ofText t
  have hn : rows k s < 2^31 := lt_of_le_of_lt (h.rows_le hs)
    (lt_of_le_of_lt h.total_le (by decide))
  have high : AluOp.apply (.shr 32 true) [rows k s,31] = 0 := by
    rw [sar_nat hn (by decide), Nat.div_eq_of_lt hn]
  have pos : AluOp.apply (.setp .gt 32 true) [rows k s,4294967295] = 1 := by
    rw [a_gts,signed_nat hn, show toInt 32 4294967295 = -1 from rfl, ind_one (by omega)]
  have hp := h.cuDisps hs
  have v0 : vals 0 b [.reg r.seqReg,.imm 4] = some [s,4] := by simp [vals,opd,hseq]
  have v1 : vals 0 ((r.boundReg,4*s)::b) [.reg 66,.reg r.boundReg] =
      some [Arr.cu.addr k,4*s] := by
    have ne : (66 == r.boundReg) = false := by cases r <;> rfl
    simp [vals,opd,List.lookup_cons,ne,hcu]
  cases r
  case output => exact (hr rfl).elim
  all_goals
    refine Go.alu ht rfl rfl v0 rfl rfl (h.cuOffset hs) ?_
    refine Go.alu ht rfl rfl v1 rfl rfl (h.cuPlus hs) ?_
    refine Walk.fixed h (xs := fun _ => start k s) rfl rfl ?_ (h.cuBytes t hs.le) ?_
    · exact congrArg some hp.1
    refine Walk.fixed h (xs := fun _ => start k (s+1)) rfl rfl ?_ (h.cuBytes t hs) ?_
    · exact congrArg some hp.2
    refine Go.alu ht rfl rfl rfl rfl rfl (h.rowCount hs) ?_
    iterate 10 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
    refine Walk.select 15 _ cont low rfl rfl ?_
    refine And.intro ?_ (And.intro (congrArg some pos)
      (And.intro (congrArg some high) ⟨rfl,rfl,rfl,rfl,trivial⟩))
  case state => exact congrArg some (count _ 6 hn (Or.inl rfl))
  all_goals exact congrArg some (count _ 7 hn (Or.inr rfl))

/-- The output warp's registers after its counts: loaded, then lane 0's. -/
def outBounds (k : KLaunch) (s : Nat) : Regs :=
  [(7375,(rows k s+127)/128), (7372,1), (7366,0), (7365,rows k s),
    (7363,start k (s+1)), (7361,start k s), (7357,4*s)]

def Tree.outBounds (t : Thread k) (s : Nat) (q : Tree) : Tree :=
  Tree.bounds k s (Tree.shfl t 6484 (start k s) (start k s)
    (Tree.shfl t 6485 (start k (s+1)) (start k (s+1)) q))

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
set_option pp.maxSteps 300 in
theorem Walk.outBounds (h : Setup k d) (hs : s < B k)
    (low : b.all (fun z => z.1 < 7357) = true)
    (hcu : b.lookup 66 = some (Arr.cu.addr k)) (hseq : b.lookup 7351 = some s)
    (cont : Walk (env k d t) n 6497 (m+2) (GatedDelta.outBounds k s ++ b) q) :
    Walk (env k d t) (n+17) 6480 m b (Tree.outBounds t s q) := by
  have ht := h.ofText t
  have small {i} (hi : i ≤ B k) : start k i % 2^32 = start k i :=
    Nat.mod_eq_of_lt (lt_of_le_of_lt (h.start_le hi) (lt_of_le_of_lt h.total_le (by decide)))
  have hn : rows k s < 2^31 := lt_of_le_of_lt (h.rows_le hs)
    (lt_of_le_of_lt h.total_le (by decide))
  have high : AluOp.apply (.shr 32 true) [rows k s,31] = 0 := by
    rw [sar_nat hn (by decide), Nat.div_eq_of_lt hn]
  have pos : AluOp.apply (.setp .gt 32 true) [rows k s,4294967295] = 1 := by
    rw [a_gts,signed_nat hn, show toInt 32 4294967295 = -1 from rfl, ind_one (by omega)]
  have hp := h.cuDisps hs
  have v0 : vals 0 b [.reg 7351,.imm 4] = some [s,4] := by simp [vals,opd,hseq]
  have v1 : vals 0 ((7357,4*s)::b) [.reg 66,.reg 7357] = some [Arr.cu.addr k,4*s] := by
    simp [vals,opd,List.lookup_cons,hcu]
  refine Go.alu ht rfl rfl v0 rfl rfl (h.cuOffset hs) ?_
  refine Go.alu ht rfl rfl v1 rfl rfl (h.cuPlus hs) ?_
  refine Walk.fixed h (xs := fun _ => start k s) rfl rfl ?_ (h.cuBytes t hs.le) ?_
  · exact congrArg some hp.1
  refine Walk.fixed h (xs := fun _ => start k (s+1)) rfl rfl ?_ (h.cuBytes t hs) ?_
  · exact congrArg some hp.2
  have e0 := Walk.shfl h (t := t) (n := n+12) (pc := 6484) (m := m) (v := start k s) (y := start k s)
    (b := (7360,start k (s+1))::(7359,start k s)::(7358,Arr.cu.addr k+4*s)::(7357,4*s)::b)
    (q := Tree.shfl t 6485 (start k (s+1)) (start k (s+1)) q) rfl rfl rfl
  have e1 := Walk.shfl h (t := t) (n := n+11) (pc := 6485) (m := m+1) (v := start k (s+1)) (y := start k (s+1))
    (b := (7362,1)::(7361,start k s)::(7360,start k (s+1))::(7359,start k s)::
      (7358,Arr.cu.addr k+4*s)::(7357,4*s)::b) (q := q) rfl rfl rfl
  rw [small hs.le] at e0
  rw [small hs] at e1
  refine e0 (e1 ?_)
  refine Go.alu ht rfl rfl rfl rfl rfl (h.rowCount hs) ?_
  iterate 10 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
  refine Walk.select 19 _ cont low rfl rfl ?_
  exact ⟨congrArg some (count _ 7 hn (Or.inr rfl)),congrArg some pos,congrArg some high,
    rfl,rfl,rfl,rfl,trivial⟩

end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Walk.bounds
#print axioms Lachesis.GatedDelta.Walk.outBounds
