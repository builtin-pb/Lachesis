import Kernels.FA4SplitContext.CScanRounds
import Kernels.FA4SplitContext.TileChoice

/-! # C98–171. Recovering the request and its start from the scan

P21 is true exactly for the lanes before b. Hence the ballot has b
one bits, including the empty mask when the request is the first one.
-/

namespace Lachesis.FA4SplitContext.CScan
open Front Lachesis.Flow Prepare

def selected (c : FA4SplitContext.Call) (tid x l b : Nat) :=
  (129,2*c.nq b)::(126,2*c.q b)::(124,b)::(120,0)::(71,0)::base c tid x l

def prior {L} (e : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) :=
  if b = 0 then [] else [exchange e 126 (Combine.endAt c)]

def choices {L} (e : Env Reg L) (c : FA4SplitContext.Call) (b : Nat) :=
  exchange e 120 (fun i => ind (i < b)) :: (prior e c b ++ [exchange e 127 (Combine.contribution c)])

variable {L : Type} {e : Env Reg L} {m n tid x b : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched}
  (text : OfText e combine.line 567 0) (H : Host c p f a)

include H in
private theorem predicate {l : Nat}
    (hb : b < c.batch) (lo : 2*c.q b ≤ x) (hi : x < 2*c.q (b+1)) :
    AluOp.apply (.setp .le 32 true) [Combine.endAt c l,x] = ind (l < b) := by
  have maxq : c.q (b+1) ≤ 1024 := (H.prefix_mono hb le_rfl).1.trans H.queries_le
  have eq : Combine.endAt c l ≤ x ↔ l < b := by
    unfold Combine.endAt
    by_cases lt : l < b
    · rw [min_eq_left (show l+1 ≤ c.batch by omega)]
      have := (H.prefix_mono (show l+1 ≤ b from lt) hb.le).1
      omega
    · have := (H.prefix_mono (show b+1 ≤ min (l+1) c.batch by omega) (min_le_right _ _)).1
      omega
  simp only [setp_s32 (hx:=bound H l) (hy:=show x < 2^31 by omega),
    Cmp.test,decide_eq_true_eq]
  unfold ind
  split <;> split <;> omega

include text H

set_option maxHeartbeats 900000 in
set_option maxRecDepth 16384 in
private theorem take_size (hb : b < c.batch)
    (next : Walk e n 128 (m+1) (selected c tid x e.lane b) tail) :
    Walk e (n+1) 127 m
      ((126,2*c.q b)::(124,b)::(120,0)::(71,0)::unitFrame c tid x e.lane)
      (exchange e 127 (Combine.contribution c) :: tail) := by
  have B := H.batch_le
  refine Tile.gather (pc:=127) (j:=b) text (Combine.contribution c) rfl rfl rfl rfl
    (scan_bounds H e.lane.isLt).1 (by omega) ?_
  rw [show Combine.contribution c b = 2*c.nq b from if_pos hb]
  refine Go.sel ?_ next
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 16384 in
private theorem take_base (hb : b < c.batch)
    (next : Walk e n 128 (m + (if b = 0 then 0 else 1) + 1) (selected c tid x e.lane b) tail) :
    Walk e (n+7) 121 m
      ((123,2^b-1)::(120,0)::(71,0)::scanned c tid x e.lane)
      (prior e c b ++ exchange e 127 (Combine.contribution c) :: tail) := by
  have B := H.batch_le
  obtain ⟨pop,eq⟩ := Tile.bits (hb.trans_le B)
  refine Go.alu (pc:=121) text rfl rfl rfl rfl rfl pop ?_
  refine Go.alu (pc:=122) text rfl rfl rfl rfl rfl eq ?_
  refine Go.alu (pc:=123) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  unfold prior
  by_cases zero : b = 0
  · rw [ite_eq_left zero,List.nil_append]
    rw [ite_eq_left zero] at next
    refine Go.taken (pc:=124) (w:=ind (b=0)) text rfl rfl rfl (ind_ne.mpr zero) ?_
    refine Go.sel ?_ (Go.mono (take_size text H hb next) (by omega))
    subst b
    simp only [unitFrame,base,H.lengths.1,Nat.mul_zero]
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [ite_eq_right zero,List.singleton_append]
    rw [ite_eq_right zero] at next
    have val : Combine.endAt c (b-1) = 2*c.q b := by
      rw [Combine.endAt,Nat.sub_add_cancel (by omega),min_eq_left hb.le]
    refine Go.past (pc:=124) (w:=ind (b=0)) text rfl rfl rfl (ind_zero zero) ?_
    refine Go.alu (pc:=125) (w:=b-1) text rfl rfl rfl rfl rfl (by rw [a_add]; omega) ?_
    refine Tile.gather (pc:=126) (j:=b-1) text (Combine.endAt c) rfl rfl rfl rfl
      ((bound H _).trans (by decide)) (by omega) ?_
    rw [val]
    refine Go.sel ?_ (take_size text H hb next)
    repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 16384 in
theorem select (hb : b < c.batch) (lo : 2*c.q b ≤ x) (hi : x < 2*c.q (b+1))
    (next : Walk e n 128 (m+1 + (if b = 0 then 0 else 1) + 1) (selected c tid x e.lane b) tail) :
    Walk e (n+20) 59 m (scanned c tid x e.lane) (choices e c b ++ tail) := by
  have B := H.batch_le
  have live : c.q (b+1) ≤ c.queries := (H.prefix_mono hb le_rfl).1
  have qu := H.queries_le
  have small := bound H e.lane
  simp only [choices,List.cons_append,List.append_assoc,List.nil_append]
  refine Go.alu (pc:=59) (w:=1) text rfl rfl rfl rfl rfl
    (by rw [a_gts,toInt_small (by omega),toInt_small (by omega),ind_one (by omega)]) ?_
  refine Go.alu (pc:=60) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=61) text rfl rfl rfl rfl rfl (a_mov (2*c.queries)) ?_
  refine Go.taken (pc:=62) text rfl rfl rfl (by decide : 1 ≠ 0) ?_
  refine Go.alu (pc:=112) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_ges,toInt_small (by omega),toInt_small (by omega),ind_zero (by omega)]) ?_
  refine Go.alu (pc:=113) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=114) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu (pc:=115) (w:=0) text rfl rfl rfl rfl rfl rfl ?_
  refine Go.past (pc:=116) text rfl rfl rfl rfl ?_
  refine Go.alu (pc:=117) (w:=0) text rfl rfl rfl rfl rfl
    (by rw [a_sub_nat le_rfl (by omega),Nat.sub_self]) ?_
  refine Go.alu (pc:=118) (w:=Combine.endAt c e.lane) text rfl rfl rfl rfl rfl
    (by rw [a_add,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]) ?_
  refine Go.alu (pc:=119) text rfl rfl rfl rfl rfl (predicate H hb lo hi) ?_
  refine Tile.ballot (pc:=120) text (hb.le.trans B) rfl rfl rfl ?_
  refine Go.sel ?_ (take_base text H hb next)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.CScan

#print axioms Lachesis.FA4SplitContext.CScan.select
