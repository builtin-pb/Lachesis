import Kernels.FA4SplitContext.CorrWarm
import Kernels.FA4SplitContext.CorrSign

/-! # F4196–4216 admit only a valid head and split to the first visit -/

namespace Lachesis.FA4SplitContext.Corr
open Front Flow

def fixed (c : FA4SplitContext.Call) (tid : Nat) : Regs :=
  [(0,tid),(17,2048*c.queries),(18,128),(19,2048),(20,c.queries),
   (22,c.base .part),(23,16*c.queries),(24,c.queries),(25,c.queries),(27,c.base .logs),
   (28,c.base .cuQ),(29,c.base .cuK),(37,1024),(2983,c.batch)]

structure Job (c : FA4SplitContext.Call) where
  m : Nat
  h : Nat
  b : Nat
  packed : Nat
  head : h % 2^32 < 16
  split : packed % 65536 < c.splits

def entry (c : FA4SplitContext.Call) (tid : Nat) (j : Job c) (par : Nat) : Regs :=
  (3152,par)::(3101,j.m)::(3102,j.h)::(3044,j.b)::(3146,j.packed)::fixed c tid

def Visits {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} (H : History c S p f a) (t : S.Thread) (n : Nat) :=
  ∀ (j : Job c) (par : Nat), Proof H t n 3512 (entry c t.2.2.val j par)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht

def before (c : FA4SplitContext.Call) (tid m h b s k d : Nat) : Regs :=
  (3101,m)::(3102,h)::(3044,b)::(3103,s)::(3010,k)::(3109,d)::
    (3013,16)::(3115,c.splits)::fixed c tid

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem guarded (next : Visits H t n) (m h b s k d : Nat) :
    Proof H t n 3492 (before c t.2.2.val m h b s k d) := by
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
  refine alu (v:=or32 (if active then k*65536%2^32 else 0) s) ht rfl rfl rfl rfl rfl rfl ?_
  refine alu (v:=ind (¬active)) ht rfl rfl rfl rfl rfl ind_not ?_
  refine branch (v:=ind (¬active)) ht rfl rfl rfl (fun _ => halt ht) ?_
  intro htrue
  rw [ind_eq,not_not] at htrue
  have hh : h%2^32 < 16 := by
    obtain ⟨hx,_⟩ := both htrue.2
    have hl := htrue.1.1
    unfold hp toInt at hl
    split at hl <;> split at hl <;> omega
  have hs : s%2^32 < c.splits := by
    obtain ⟨_,hx⟩ := both htrue.2
    have hl := htrue.1.2
    have := H.contract.splits_bounds.2
    unfold sp toInt at hl
    split at hl <;> split at hl <;> omega
  let j : Job c := ⟨m,h,(d+b)%2^32,or32 (k*65536%2^32) s,hh,by
    rw [packed_low]
    have := H.contract.splits_bounds.2
    omega⟩
  rw [if_pos htrue,if_pos htrue]
  refine sel (b':=(3101,j.m)::(3102,j.h)::(3044,j.b)::(3146,j.packed)::fixed c t.2.2.val) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine skip ht (j:=3509)
    (ds:=[3101,3102,3044,3146,0,17,18,19,20,22,23,24,25,27,28,29,37,2983]) rfl (by decide +kernel) ?_
  refine alu (v:=0) ht rfl rfl rfl rfl rfl rfl ?_
  exact skip ht (ds:=[3152,3101,3102,3044,3146,0,17,18,19,20,22,23,24,25,27,28,29,37,2983])
    rfl (by decide +kernel) (next j 0)

end Lachesis.FA4SplitContext.Corr
