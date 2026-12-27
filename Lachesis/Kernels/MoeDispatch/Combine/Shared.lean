import Kernels.MoeDispatch.Launch.Address
import Kernels.AllReduce.Shared

/-! # The compacted rows of a combine CTA

The first warp leaves the number of pointers and that many addresses in
two disjoint shared arrays. The second barrier hands both to the CTA. -/

namespace Lachesis.Dispatch
open Front
open AllReduce (sharedVec)

namespace Combine
def sourcesName : String :=
  "_ZZN12tensorrt_llm3_v17kernels8moe_comm18vectorized_combineILi8E13__nv_bfloat16S4_EEvPT0_iiRKNS2_21CombineKernelPointersEE7sources"
def countName : String :=
  "_ZZN12tensorrt_llm3_v17kernels8moe_comm18vectorized_combineILi8E13__nv_bfloat16S4_EEvPT0_iiRKNS2_21CombineKernelPointersEE12source_count"

theorem layout : (combineText.program.vars 0).vars.filter (·.space == .shared) =
    [⟨sourcesName,.shared,1024,64,8,[]⟩, ⟨countName,.shared,1088,4,4,[]⟩] := by decide +kernel

theorem apart : countName ≠ sourcesName := by decide +kernel
end Combine

namespace History
open Combine

variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread) (hc : t.1.val/8%6 = 5)
include H hc

private theorem combine_shared {p k : Nat} (hp : p < PTX.ctaSharedWindow) :
    (S.prog.env t).locate (.sp .shared) k p =
      ((combineText.program.vars 0).locate t.2.1 t.2.2 .shared k p).map
        (fun l => (some t.1.val,l)) := by
  have hr : S.launches[t.1].ℓ.clusters.rank t.2.1 = 0 := by
    change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ t.2.1.val = 0
    rw [H.contract.cluster]
    exact Clusters.rank_one _ _
  have hd : S.launches[t.1].d = combineText.program := by rw [H.contract.call,hc]; rfl
  have dyn : S.launches[t.1].ℓ.dyn = 0 := by rw [H.contract.call,hc]; rfl
  simp only [locate, hd, dyn, KLaunch.locate, Vars.locateIn, hr,
    Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, ↓reduceIte]

private theorem source_byte {k o : Nat} (he : o < 64) (hal : o % k = 0) (hk : 8 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1024+o) =
      some (some t.1.val, .byte sourcesName (some (t.2.1.val,none)) o) := by
  rw [H.combine_shared t hc (p:=1024+o) (by unfold PTX.ctaSharedWindow; omega),Vars.locate,layout]
  have h₁ : 1024+o < 1088 := by omega
  simp [hal,hk,h₁]

theorem source_vec {a : Nat} (ha : a < 8) :
    (S.prog.env t).elems (.sp .shared) 8 1 (1024+8*a) =
      some (sharedVec t.1.val t.2.1.val sourcesName (8*a) 8 1) := by
  have loc := H.source_byte t hc (by omega : 8*a < 64) (by omega : 8*a%8 = 0) rfl
  simp only [Env.elems,Nat.mul_one,loc,Option.isSome_some,guard,↓reduceIte,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rw [Nat.add_assoc 1024,Nat.add_assoc 1024]
  exact H.source_byte t hc (by omega) (Nat.mod_one _) rfl

private theorem count_byte {k o : Nat} (he : o < 4) (hal : o % k = 0) (hk : 4 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1088+o) =
      some (some t.1.val,.byte countName (some (t.2.1.val, none)) o) := by
  rw [H.combine_shared t hc (p:=1088+o) (by unfold PTX.ctaSharedWindow; omega),Vars.locate,layout]
  have h₁ : ¬1088+o < 1088 := by omega
  have h₂ : 1088+o < 1092 := by omega
  simp [hal,hk,h₁,h₂]

theorem count_vec :
    (S.prog.env t).elems (.sp .shared) 4 1 1088 =
      some (sharedVec t.1.val t.2.1.val countName 0 4 1) := by
  have loc := H.count_byte t hc (by decide : 0 < 4) (by decide : 0%4 = 0) rfl
  simp only [Env.elems,Nat.mul_one,Nat.add_zero] at loc ⊢
  simp only [loc,Option.isSome_some,guard,↓reduceIte,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rw [Nat.add_assoc 1088]
  simpa only [Nat.zero_add] using
    H.count_byte t hc (by omega : i*4+j < 4) (Nat.mod_one _) rfl

end History
end Lachesis.Dispatch
