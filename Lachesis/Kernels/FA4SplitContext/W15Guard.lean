import Kernels.FA4SplitContext.W15Elect
import Kernels.FA4SplitContext.W15Arg
import Kernels.FA4SplitContext.CorrSign

/-! # The guarded vector store

Before the mailbox loop is understood, head and split can be arbitrary
division results. The guard compares them as signed words, rejects the
sign bit of either and selects the sentinel on rejection. -/

namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
open Corr (or32 nonneg signed_or packed_low both)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n m : Nat}
  (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15) (E : Election H)
include ht warp E

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem guarded :
    Proof H t n 0 m 716 ((605,16)::(604,c.batch)::(603,c.splits)::cycle n) := by
  refine pick (x:=587) (by decide +kernel) (fun v => ?_)
  refine pick (x:=588) (by decide +kernel) (fun h => ?_)
  refine pick (x:=589) (by decide +kernel) (fun s => ?_)
  refine pick (x:=369) (by decide +kernel) (fun b => ?_)
  refine pick (x:=497) (by decide +kernel) (fun k => ?_)
  refine pick (x:=596) (by decide +kernel) (fun d => ?_)
  let hp := toInt 32 h < toInt 32 16
  let sp := toInt 32 s < toInt 32 c.splits
  let active := (hp ∧ sp) ∧ nonneg h s
  refine alu (v:=or32 h s) ht rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=ind hp) ht rfl rfl rfl rfl rfl (a_lts ..) ?_
  refine alu (v:=ind (nonneg h s)) ht rfl rfl rfl rfl rfl (signed_or ..) ?_
  refine alu (v:=ind sp) ht rfl rfl rfl rfl rfl (a_lts ..) ?_
  refine alu (v:=ind (hp ∧ sp)) ht rfl rfl rfl rfl rfl ind_and ?_
  refine alu (v:=ind active) ht rfl rfl rfl rfl rfl ind_and ?_
  refine alu (v:=(d+b)%2^32) ht rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=if active then (d+b)%2^32 else c.batch) ht rfl rfl rfl rfl rfl
    (a_sel_ind ..) ?_
  refine alu (v:=k*65536%2^32) ht rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine alu (v:=if active then k*65536%2^32 else 0) ht rfl rfl rfl rfl rfl
    (a_sel_ind ..) ?_
  refine alu (v:=or32 (if active then k*65536%2^32 else 0) s)
    ht rfl rfl rfl rfl rfl rfl ?_
  refine select ?_ (send ht warp E (v:=v) (h:=h)
    (b:=if active then (d+b)%2^32 else c.batch)
    (s:=or32 (if active then k*65536%2^32 else 0) s) (good ?_))
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  intro neq
  have yes : active := by
    by_contra no
    rw [if_neg no] at neq
    exact neq (Nat.mod_eq_of_lt (H.contract.batch_le.trans_lt (by decide)))
  rw [if_pos yes,packed_low]
  have fit := H.contract.splits_bounds.2
  obtain ⟨hx,sx⟩ := both yes.2
  constructor
  · have hl := yes.1.1
    unfold hp toInt at hl
    split at hl <;> split at hl <;> omega
  have hl := yes.1.2
  unfold sp toInt at hl
  split at hl <;> split at hl <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1300000 in
theorem zero :
    Proof H t n 0 m 724 ((589,0)::(588,0)::(587,0)::(586,0)::cycle n) := by
  refine pick (x:=369) (by decide +kernel) (fun b => ?_)
  refine pick (x:=497) (by decide +kernel) (fun k => ?_)
  refine alu ht (v:=k*65536%2^32) rfl rfl rfl rfl rfl (a_shl rfl) ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine select ?_ (send ht warp E (v:=0) (h:=0) (b:=b) (s:=0)
    (good (fun _ => ⟨by decide,by have := H.contract.splits_bounds.1; omega⟩)))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.W15.Check

#print axioms Lachesis.FA4SplitContext.W15.Check.guarded
