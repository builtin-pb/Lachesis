import Kernels.MoeDispatch.Launch.Address
import Kernels.AllReduce.Shared

/-! # Dispatch shared memory

Each of the first eight lanes stores two words in dynamic shared
memory, then four pointers in the static destination array. -/

namespace Lachesis.Dispatch
open Front
open AllReduce (sharedVec)

namespace Send
def destName : String :=
  "_ZZN12tensorrt_llm3_v17kernels8moe_comm20moeA2ADispatchKernelILi8ELb0ELb0ELb0EEEvPKiNS2_22DispatchKernelPointersEiiiiiiiE12destinations"
def scratchName : String :=
  "_ZN12tensorrt_llm3_v17kernels8moe_comm4smemE"

theorem layout : (kernelText.program.vars 64).vars.filter (·.space == .shared) =
    [⟨destName,.shared,1024,256,8,[]⟩, ⟨scratchName,.shared,1280,64,16,[]⟩] := by decide +kernel

theorem apart : scratchName ≠ destName := by decide +kernel
end Send

namespace History
open Send

variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread) (hc : t.1.val/8%6 = 1)
include H hc

private theorem send_shared {p k : Nat} (hp : p < PTX.ctaSharedWindow) :
    (S.prog.env t).locate (.sp .shared) k p =
      ((kernelText.program.vars 64).locate t.2.1 t.2.2 .shared k p).map
        (fun l => (some t.1.val,l)) := by
  have hr : S.launches[t.1].ℓ.clusters.rank t.2.1 = 0 := by
    change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ t.2.1.val = 0
    rw [H.contract.cluster]
    exact Clusters.rank_one _ _
  have hd : S.launches[t.1].d = kernelText.program := by rw [H.contract.call,hc]; rfl
  have dyn : S.launches[t.1].ℓ.dyn = 64 := by rw [H.contract.call,hc]; rfl
  simp only [locate, hd, dyn, KLaunch.locate, Vars.locateIn, hr,
    Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, ↓reduceIte]

private theorem dest_byte {k o : Nat} (he : o < 256) (hal : o % k = 0) (hk : 8 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1024+o) =
      some (some t.1.val, .byte destName (some (t.2.1.val,none)) o) := by
  rw [H.send_shared t hc (p:=1024+o) (by unfold PTX.ctaSharedWindow; omega),Vars.locate,layout]
  have h₁ : 1024+o < 1280 := by omega
  simp [hal,hk,h₁]

theorem dest_vec {o : Nat} (ha : o < 256) (al : o % 8 = 0) :
    (S.prog.env t).elems (.sp .shared) 8 1 (1024+o) =
      some (sharedVec t.1.val t.2.1.val destName o 8 1) := by
  have loc := H.dest_byte t hc ha al rfl
  simp only [Env.elems,Nat.mul_one,loc,Option.isSome_some,guard,↓reduceIte,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rw [Nat.add_assoc 1024,Nat.add_assoc 1024]
  exact H.dest_byte t hc (by omega) (Nat.mod_one _) rfl

private theorem scratch_byte {k o : Nat} (he : o < 64) (hal : o % k = 0) (hk : 16 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1280+o) =
      some (some t.1.val,.byte scratchName (some (t.2.1.val, none)) o) := by
  rw [H.send_shared t hc (p:=1280+o) (by unfold PTX.ctaSharedWindow; omega),Vars.locate,layout]
  have h₁ : ¬1280+o < 1280 := by omega
  have h₂ : 1280+o < 1344 := by omega
  simp [hal,hk,h₁,h₂]

theorem scratch_vec {o : Nat} (ha : o < 64) (al : o % 4 = 0) :
    (S.prog.env t).elems (.sp .shared) 4 1 (1280+o) =
      some (sharedVec t.1.val t.2.1.val scratchName o 4 1) := by
  have loc := H.scratch_byte t hc ha al rfl
  simp only [Env.elems,Nat.mul_one,loc,Option.isSome_some,guard,↓reduceIte,
    Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rw [Nat.add_assoc 1280,Nat.add_assoc 1280]
  exact H.scratch_byte t hc (by omega) (Nat.mod_one _) rfl

end History
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.dest_vec
