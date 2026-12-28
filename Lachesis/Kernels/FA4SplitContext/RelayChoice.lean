import Kernels.FA4SplitContext.RelayScan
import Kernels.FA4SplitContext.TileChoice

/-! # Warp 13 tests whether the CTA has a ticket -/

namespace Lachesis.FA4SplitContext.Tile.Relay
open Front Lachesis.Flow Prepare

def idleRegs : Regs := [(43,13)]

def selected (c : FA4SplitContext.Call) (l x b : Nat) : Regs :=
  [(277,c.tickets b),(273,c.pairs b),(275,c.count b),(272,c.splits),(147,x),(173,16),
   (146,c.batch),(37,1024),(130,3392),(137,3400),(43,13)]

def prior {L} (e : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) :=
  if b = 0 then [] else [exchange e 324 (scanned (c.contribution 0))]

def choices {L} (e : Env Reg L) (c : FA4SplitContext.Call) (A : Nat → List L) (b : Nat) :=
  exchange e 318 (fun i => ind (i < b)) :: (prior e c b ++
    [read 326 (A 18) c.splits,exchange e 327 (pairs c 0),exchange e 328 (counts c 0)])

variable {L : Type} {e : Env Nat L} {n m x b : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

include text H in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem idle (hx : x < c.grid) (ended : c.tickets c.batch ≤ x)
    (next : Walk e n 2163 m idleRegs tail) :
    Walk e (n+20) 243 m (endsAt c e.lane x .relay) tail := by
  have limit := c.grid_le
  obtain ⟨_,no,inc,adv,jump,cap,once,beyond,_⟩ := H.terminal H.selection.1 ended (by omega)
  refine Go.alu (pc:=243) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=244) text rfl rfl rfl rfl rfl no ?_
  refine Go.alu (pc:=245) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=246) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=247) text rfl rfl rfl rfl rfl inc ?_
  refine Go.alu (pc:=248) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=249) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=250) text rfl rfl rfl rfl rfl adv ?_
  refine Go.alu (pc:=251) text rfl rfl rfl rfl rfl jump ?_
  refine Go.alu (pc:=252) text rfl rfl rfl rfl rfl cap ?_
  refine Go.alu (pc:=253) text rfl rfl rfl rfl rfl (a_mov (x+1)) ?_
  refine Go.taken (pc:=254) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=308) text rfl rfl rfl rfl rfl once ?_
  refine Go.alu (pc:=309) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=310) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=311) text rfl rfl rfl rfl rfl beyond ?_
  refine Go.alu (pc:=312) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=313) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=355) (w:=1) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=356) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  exact Go.sel (b':=idleRegs) ⟨rfl,trivial⟩ next

private def before (c : FA4SplitContext.Call) (l x b : Nat) : Regs :=
  [(268,c.tickets b),(266,b),(262,0)] ++ endsAt c l x .relay

include text H G in
set_option maxHeartbeats 1100000 in
set_option maxRecDepth 16384 in
private theorem gatherRequest (hb : b < c.batch)
    (next : Walk e n 330 (m+2) (selected c e.lane x b) tail) :
    Walk e (n+4) 326 m (before c e.lane x b)
      (read 326 (A 18) c.splits :: exchange e 327 (pairs c 0) :: exchange e 328 (counts c 0) :: tail) := by
  have l := e.lane.isLt
  have B := H.batch_le
  have fit := H.tickets_le hb.le
  have mp : pairs c 0 e.lane < 2^32 := by
    unfold pairs
    split
    next h => exact (H.pairs_bounds h).2.trans_lt (by decide)
    next => decide
  have mc : counts c 0 e.lane < 2^32 := by
    unfold counts
    split
    next h => exact ((H.count_bounds _).2.trans H.splits_bounds.2).trans_lt (by decide)
    next => decide
  refine get (pc:=326) (v:=c.splits) text rfl rfl rfl (G.args 18 (by simp))
    (H.splits_bounds.2.trans_lt (by decide)) ?_
  refine gather (pc:=327) (j:=b) text (pairs c 0) rfl rfl rfl rfl mp (by omega) ?_
  refine gather (pc:=328) (j:=b) text (counts c 0) rfl rfl rfl rfl mc (by omega) ?_
  refine Go.alu (pc:=329) (w:=c.tickets b) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]) ?_
  rw [show pairs c 0 b = c.pairs b by simp [pairs,hb],show counts c 0 b = c.count b by simp [counts,hb]]
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text H G in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
private theorem useBallot (hb : b < c.batch)
    (next : Walk e n 330 (m + (if b = 0 then 0 else 1) + 2) (selected c e.lane x b) tail) :
    Walk e (n+11) 319 m
      ((265,2^b-1)::(262,0)::endsAt c e.lane x .relay)
      (prior e c b ++ read 326 (A 18) c.splits :: exchange e 327 (pairs c 0) :: exchange e 328 (counts c 0) :: tail) := by
  have B := H.batch_le
  obtain ⟨pop,eq⟩ := bits (hb.trans_le B)
  refine Go.alu (pc:=319) text rfl rfl rfl rfl rfl pop ?_
  refine Go.alu (pc:=320) text rfl rfl rfl rfl rfl eq ?_
  refine Go.alu (pc:=321) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold prior
  by_cases zero : b = 0
  · rw [ite_eq_left zero,List.nil_append]
    rw [ite_eq_left zero] at next
    refine Go.taken (pc:=322) (w:=ind (b=0)) text rfl rfl rfl (ind_ne.mpr zero) ?_
    refine Go.sel ?_ (Go.mono (gatherRequest text H G hb next) (by omega))
    subst b
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right zero,List.singleton_append]
    rw [ite_eq_right zero] at next
    have l := e.lane.isLt
    have small := (H.scan_end (Nat.zero_le _) l).2
    have base : scanned (c.contribution 0) (b-1) * 16 = c.tickets b := by
      rw [end_value H (by omega), Nat.sub_add_cancel (by omega), min_eq_left hb.le]
    refine Go.past (pc:=322) (w:=ind (b=0)) text rfl rfl rfl (ind_zero zero) ?_
    refine Go.alu (pc:=323) (w:=b-1) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
    refine gather (pc:=324) (j:=b-1) text (scanned (c.contribution 0)) rfl rfl rfl rfl
      (small.trans_lt (by decide)) (by omega) ?_
    refine Go.alu (pc:=325) (w:=c.tickets b) text rfl rfl rfl rfl rfl
      (by rw [a_mul,base,Nat.mod_eq_of_lt ((H.tickets_le hb.le).trans_lt (by decide))]) ?_
    refine Go.sel ?_ (gatherRequest text H G hb next)
    repeat' first | exact True.intro | refine And.intro rfl ?_

include text H G in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 16384 in
theorem select (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Walk e n 330 (m+1 + (if b = 0 then 0 else 1) + 2) (selected c e.lane x b) tail) :
    Walk e (n+23) 243 m (endsAt c e.lane x .relay) (choices e c A b ++ tail) := by
  have b0 := H.selection.1
  have B := H.batch_le
  have live := hi.trans_le (c.tickets_mono hb)
  have small := H.tickets_le le_rfl
  let y := c.tickets (min (e.lane.val+1) c.batch)
  have ys : y ≤ 148 := H.tickets_le (min_le_right _ _)
  have old : AluOp.apply (.setp .le 32 true) [y,x] = ind (e.lane.val < b) := by
    have eq : y ≤ x ↔ e.lane.val < b := Call.in_ticket hb lo hi _
    simp only [setp_s32 (hx:=show y < 2^31 by omega) (hy:=show x < 2^31 by omega),
      Cmp.test,decide_eq_true_eq]
    unfold ind
    split <;> split <;> omega
  simp only [choices,List.cons_append,List.append_assoc,List.nil_append]
  refine Go.alu (pc:=243) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=244) (w:=1) text rfl rfl rfl rfl rfl
    (by rw [a_gts,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)]) ?_
  refine Go.alu (pc:=245) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=246) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=311) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]) ?_
  refine Go.alu (pc:=312) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=313) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=314) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=315) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_sub_nat le_rfl (by omega),Nat.sub_self]) ?_
  refine Go.alu (pc:=316) (w:=y) text rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.add_zero,end_value H e.lane.isLt,Nat.mod_eq_of_lt (ys.trans_lt (by decide))]) ?_
  refine Go.alu (pc:=317) text rfl rfl rfl rfl rfl old ?_
  refine ballot (pc:=318) text (hb.le.trans B) rfl rfl rfl ?_
  refine Go.sel ?_ (useBallot text H G hb next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Relay

#print axioms Lachesis.FA4SplitContext.Tile.Relay.select
#print axioms Lachesis.FA4SplitContext.Tile.Relay.idle
