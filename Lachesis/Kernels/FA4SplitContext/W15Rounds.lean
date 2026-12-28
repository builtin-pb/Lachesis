import Kernels.FA4SplitContext.W15Guard
import Kernels.FA4SplitContext.W15Protocol

/-! # One scheduler scan and its final reply -/
namespace Lachesis.FA4SplitContext.W15.Check
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n m : Nat}
  (ht : t.1.val = 1) (warp : t.2.2.val/32 = 15) (E : Election H)
include ht warp E

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem scan : Proof H t n 0 m 544 (cycle n) := by
  refine skip ht (j:=670) (ds:=[466,469,130,137,37,43]) rfl (by decide +kernel) ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine fork ht rfl rfl (zero ht warp E) ?_
  refine select (b':=cycle n) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine skip ht (j:=689) (ds:=[466,469,130,137,37,43]) rfl (by decide +kernel) ?_
  refine arg ht (idx:=18) (v:=c.splits) rfl (.inr (.inr ⟨rfl,rfl⟩)) rfl ?_
  refine arg ht (idx:=17) (v:=c.batch) rfl (.inr (.inl ⟨rfl,rfl⟩)) rfl ?_
  refine arg ht (idx:=16) (v:=16) rfl (.inl ⟨rfl,rfl⟩) rfl ?_
  exact skip ht (ds:=[605,604,603,466,469,130,137,37,43]) rfl (by decide +kernel)
    (guarded ht warp E)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1700000 in
theorem decide_work : Proof H t 0 0 m 370 fixed := by
  refine skip ht (j:=538) (ds:=[130,137,37,43]) rfl (by decide +kernel) ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine skip ht (j:=540) (ds:=[466,130,137,37,43]) rfl (by decide +kernel) ?_
  refine fork ht rfl rfl (done ht) ?_
  refine skip ht (j:=542) (ds:=[466,130,137,37,43]) rfl (by decide +kernel) ?_
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine select ?_ (scan ht warp E)
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem dispatch : Proof H t 0 0 m 158 [(43,15),(37,1024)] := by
  refine alu ht (v:=3392) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine skip ht (j:=162) (ds:=[131,130,43,37]) rfl (by decide +kernel) ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=3400) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine select (b':=fixed) ?_ ?_
  · repeat' first | exact True.intro | refine And.intro rfl ?_
  refine skip ht (j:=181) (ds:=[130,137,37,43]) rfl (by decide +kernel) ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=0) rfl rfl rfl (by simp) (fun _ => ?_)
  refine alu ht (v:=0) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=0) rfl rfl rfl (by simp) (fun _ => ?_)
  refine select ?_ (decide_work ht warp E)
  repeat' first | exact True.intro | refine And.intro rfl ?_

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2100000 in
theorem seed : Proof H t 0 0 m 31 [(43,15),(37,1024)] := by
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  refine alu ht rfl rfl rfl rfl rfl rfl ?_
  refine branch ht (v:=1) rfl rfl rfl (fun _ => ?_) (by omega)
  refine select ?_ (dispatch ht warp E)
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.W15.Check

namespace Lachesis.FA4SplitContext.W15
open Front
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

theorem classified (F : Frame H) (E : Election H) : AllChecked H :=
  fun _ ht hw _ _ _ _ _ => Check.inspect F ht hw (fun _ => Check.seed ht hw E)

end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.classified
