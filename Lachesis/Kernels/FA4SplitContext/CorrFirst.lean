import Kernels.FA4SplitContext.CorrGuard

/-! # Entering the correction loop with intact bounds, or returning -/
namespace Lachesis.FA4SplitContext.Corr
open Front Flow

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {n : Nat} (ht : t.1.val = 1)
include ht

private theorem rejected : Proof H t n 3500 [(3100,0)] := by
  refine skip ht (j:=3503) (ds:=[3100]) rfl (by decide +kernel) ?_
  refine alu ht (v:=1) rfl rfl rfl rfl rfl rfl ?_
  exact branch ht (v:=1) rfl rfl rfl (fun _ => halt ht) (by intro h; contradiction)

private def ds := [0,1,2,17,18,19,20,22,23,24,25,27,28,29,33,34,37]

set_option maxHeartbeats 2700000 in
set_option maxRecDepth 24576 in
theorem first (next : Visits H t n) : Proof H t n 3321 (start c t.2.2.val t.2.1.val) := by
  suffices warm : Warm H t n 3321 (start c t.2.2.val t.2.1.val) by
    intro s at_ kn
    refine warm at_ kn ?_
    intro d hd
    rw [at_,show need 3321 = [1,2,33,34] by rfl] at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact ⟨t.2.1.val,kn rfl⟩
    · exact ⟨t.2.2.val%32,kn rfl⟩
    · exact ⟨c.base .cuQ,kn rfl⟩
    exact ⟨c.base .counts,kn rfl⟩
  refine arg ht (idx:=17) (v:=c.batch) (by decide) (.inr (.inl ⟨rfl,rfl⟩)) rfl ?_
  refine scan ht (j:=3358) (ds:=2983::ds) (by decide) (by decide) rfl (by decide +kernel) ?_
  refine arg ht (idx:=16) (v:=16) (by decide) (.inl ⟨rfl,rfl⟩) rfl ?_
  refine scan ht (j:=3450) (ds:=3013::2983::ds) (by decide) (by decide) rfl (by decide +kernel) ?_
  refine write ht (v:=0) (by decide) rfl rfl rfl rfl rfl rfl ?_
  refine scan ht (j:=3454) (ds:=3100::3013::2983::ds)
    (by decide) (by decide) rfl (by decide +kernel) ?_
  refine test ht (by decide) rfl rfl (sel (b':=[(3100,0)]) ⟨rfl,trivial⟩ (rejected ht)) ?_
  refine scan ht (j:=3467) (ds:=3100::3013::2983::ds)
    (by decide) (by decide) rfl (by decide +kernel) ?_
  refine arg ht (idx:=18) (v:=c.splits) (by decide) (.inr (.inr ⟨rfl,rfl⟩)) rfl ?_
  refine scan ht (j:=3492) (ds:=3115::3100::3013::2983::ds)
    (by decide) (by decide) rfl (by decide +kernel) ?_
  refine pick (x:=3109) (by decide +kernel) fun d => ?_
  refine pick (x:=3010) (by decide +kernel) fun k => ?_
  refine pick (x:=3103) (by decide +kernel) fun s => ?_
  refine pick (x:=3044) (by decide +kernel) fun b => ?_
  refine pick (x:=3102) (by decide +kernel) fun h => ?_
  refine pick (x:=3101) (by decide +kernel) fun m => ?_
  refine saved (sel ?_ (guarded ht next m h b s k d))
  repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Corr

#print axioms Lachesis.FA4SplitContext.Corr.first
