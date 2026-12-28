import Kernels.FA4SplitContext.MapScan
import Kernels.FA4SplitContext.TileChoice

/-! # The loader ballot and the three reloaded scalars at F1071–73 -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare

def selected (c : FA4SplitContext.Call) (l x b : Nat) : Regs :=
  [(798,c.tickets b),(796,b),(806,c.pairs b),(694,c.count b),(803,c.splits),
   (804,c.batch),(805,16),(792,0),(728,0)] ++ workspaceRegs c (448+l) x

def prior {L} (e : Env Reg L) (c : FA4SplitContext.Call) (A : Nat → List L) (b : Nat) :=
  if b = 0 then [] else [read 915 (A 16) 16,exchange e 917 (scanned (c.contribution 0))]

def choices {L} (e : Env Reg L) (c : FA4SplitContext.Call) (A : Nat → List L) (b : Nat) :=
  read 898 (A 17) c.batch :: read 905 (A 16) 16 ::
    exchange e 910 (fun i => ind (i < b)) :: (prior e c A b ++
    [read 919 (A 18) c.splits,read 920 (A 17) c.batch,read 921 (A 16) 16,
      exchange e 922 (pairs c 0),exchange e 923 (counts c 0)])

variable {L : Type} {e : Env Nat L} {n m x b : Nat} {tail : List (Entry L)}
  {M : Buffer → Nat → List L} {A : Nat → List L}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e forward.line 5309 0) (H : Host c p f a) (G : Layout e c M A)

private def before (c : FA4SplitContext.Call) (l x b : Nat) : Regs :=
  [(798,c.tickets b),(796,b),(792,0),(728,0)] ++ endsAt c l x .loader

include text H G in
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 16384 in
private theorem gatherRequest (hb : b < c.batch)
    (next : Walk e n 924 (m+2) (selected c e.lane x b) tail) :
    Walk e (n+5) 919 m (before c e.lane x b)
      (read 919 (A 18) c.splits :: read 920 (A 17) c.batch :: read 921 (A 16) 16 :: exchange e 922 (pairs c 0) :: exchange e 923 (counts c 0) :: tail) := by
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
  refine get (pc:=919) (v:=c.splits) text rfl rfl rfl (G.args 18 (by simp))
    (H.splits_bounds.2.trans_lt (by decide)) ?_
  refine get (pc:=920) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine get (pc:=921) (v:=16) text rfl rfl rfl (G.args 16 (by simp)) (by decide) ?_
  refine gather (pc:=922) (j:=b) text (pairs c 0) rfl rfl rfl rfl mp (by omega) ?_
  refine gather (pc:=923) (j:=b) text (counts c 0) rfl rfl rfl rfl mc (by omega) ?_
  rw [show pairs c 0 b = c.pairs b by simp [pairs,hb],show counts c 0 b = c.count b by simp [counts,hb]]
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

include text H G in
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
private theorem useBallot (hb : b < c.batch)
    (next : Walk e n 924 (m + (if b = 0 then 0 else 1) + 2) (selected c e.lane x b) tail) :
    Walk e (n+13) 911 m
      ((795,2^b-1)::(792,0)::(728,0)::endsAt c e.lane x .loader)
      (prior e c A b ++ read 919 (A 18) c.splits :: read 920 (A 17) c.batch :: read 921 (A 16) 16 :: exchange e 922 (pairs c 0) :: exchange e 923 (counts c 0) :: tail) := by
  have B := H.batch_le
  obtain ⟨pop,eq⟩ := bits (hb.trans_le B)
  refine Go.alu (pc:=911) text rfl rfl rfl rfl rfl pop ?_
  refine Go.alu (pc:=912) text rfl rfl rfl rfl rfl eq ?_
  refine Go.alu (pc:=913) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold prior
  by_cases zero : b = 0
  · rw [ite_eq_left zero,List.nil_append]
    rw [ite_eq_left zero] at next
    refine Go.taken (pc:=914) (w:=ind (b=0)) text rfl rfl rfl (ind_ne.mpr zero) ?_
    refine Go.sel ?_ (Go.mono (gatherRequest text H G hb next) (by omega))
    subst b
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right zero,List.cons_append,List.singleton_append]
    rw [ite_eq_right zero] at next
    have l := e.lane.isLt
    have small := (H.scan_end (Nat.zero_le _) l).2
    have base : scanned (c.contribution 0) (b-1) * 16 = c.tickets b := by
      rw [end_value H (by omega), Nat.sub_add_cancel (by omega), min_eq_left hb.le]
    refine Go.past (pc:=914) (w:=ind (b=0)) text rfl rfl rfl (ind_zero zero) ?_
    refine get (pc:=915) (v:=16) text rfl rfl rfl (G.args 16 (by simp)) (by decide) ?_
    refine Go.alu (pc:=916) (w:=b-1) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
    refine gather (pc:=917) (j:=b-1) text (scanned (c.contribution 0)) rfl rfl rfl rfl
      (small.trans_lt (by decide)) (by omega) ?_
    refine Go.alu (pc:=918) (w:=c.tickets b) text rfl rfl rfl rfl rfl
      (by rw [a_mul,base,Nat.mod_eq_of_lt ((H.tickets_le hb.le).trans_lt (by decide))]) ?_
    refine Go.sel ?_ (gatherRequest text H G hb next)
    repeat' first | exact True.intro | refine And.intro rfl ?_

include text H G in
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 16384 in
theorem select (hb : b < c.batch) (lo : c.tickets b ≤ x) (hi : x < c.tickets (b+1))
    (next : Walk e n 924 (m+1 + (if b = 0 then 0 else 1) + 2) (selected c e.lane x b) tail) :
    Walk e (n+30) 829 m (endsAt c e.lane x .loader) (choices e c A b ++ tail) := by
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
  refine Go.alu (pc:=829) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=830) (w:=1) text rfl rfl rfl rfl rfl
    (by rw [a_gts,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)]) ?_
  refine Go.alu (pc:=831) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.taken (pc:=832) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine get (pc:=898) (v:=c.batch) text rfl rfl rfl (G.args 17 (by simp)) (by omega) ?_
  refine Go.alu (pc:=899) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]) ?_
  refine Go.alu (pc:=900) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=901) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=902) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=903) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=904) text rfl rfl rfl rfl ?_
  refine get (pc:=905) (v:=16) text rfl rfl rfl (G.args 16 (by simp)) (by decide) ?_
  refine Go.alu (pc:=906) text rfl rfl rfl rfl rfl (total_value H) ?_
  refine Go.alu (pc:=907) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_sub_nat le_rfl (by omega),Nat.sub_self]) ?_
  refine Go.alu (pc:=908) (w:=y) text rfl rfl rfl rfl rfl
    (by rw [a_mad,Nat.add_zero,end_value H e.lane.isLt,Nat.mod_eq_of_lt (ys.trans_lt (by decide))]) ?_
  refine Go.alu (pc:=909) text rfl rfl rfl rfl rfl old ?_
  refine ballot (pc:=910) text (hb.le.trans B) rfl rfl rfl ?_
  refine Go.sel ?_ (useBallot text H G hb next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

#print axioms select
end Lachesis.FA4SplitContext.Tile.Loader
