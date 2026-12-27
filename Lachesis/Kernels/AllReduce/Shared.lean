import Kernels.AllReduce.Address

/-! # The norm's shared arrays

Only the full-warp path is taken. Its first 28 warp sums occupy four bytes each in the second static array. The dynamic array has three full rows, for the received sum and the two asynchronous copies. -/

namespace Lachesis.AllReduce
open Front

def warpName : String := "_ZZN10flashinfer22trtllm_mnnvl_allreduce5utils18blockReduceSumFullIfEET_S3_E4smem"
def rowName : String := "_ZN10flashinfer22trtllm_mnnvl_allreduce4smemE"
private def partialName : String := "_ZZN10flashinfer22trtllm_mnnvl_allreduce5utils21blockReduceSumPartialIfLb1EEET_S3_E4smem"

def sharedBytes (κ c : Nat) (v : String) (o k : Nat) : List (Option Nat × Loc) :=
  (List.range k).map fun j => (some κ,.byte v (some (c, none)) (o+j))

def sharedVec (κ c : Nat) (v : String) (o k u : Nat) : List (List (Option Nat × Loc)) :=
  (List.range u).map fun i => sharedBytes κ c v (o+i*k) k

private theorem layout : (normText.program.vars 43008).vars.filter (·.space == .shared) =
    [⟨partialName,.shared,1024,128,4,[]⟩, ⟨warpName,.shared,1152,128,4,[]⟩,
     ⟨rowName,.shared,1280,43008,16,[]⟩] := by decide +kernel

theorem names_apart : warpName ≠ rowName := by decide +kernel

namespace History
variable {S : Launches} {C : Calls} (H : History S C) (t : S.Thread) (hn : 8 ≤ t.1.val % 16)
include H hn

private theorem shared_at {p k : Nat} (hp : p < PTX.ctaSharedWindow) :
    (S.prog.env t).locate (.sp .shared) k p =
      ((normText.program.vars 43008).locate t.2.1 t.2.2 .shared k p).map
        (fun l => (some t.1.val,l)) := by
  obtain ⟨hd, _, _, _, dyn⟩ := H.contract.norming t.1 hn
  have hr : S.launches[t.1].ℓ.clusters.rank t.2.1 = 0 := by
    change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ t.2.1.val = 0
    rw [(H.contract.call t.1).cluster]
    exact Clusters.rank_one _ _
  simp only [locate, hd, dyn, KLaunch.locate, Vars.locateIn, hr,
    Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp, ↓reduceIte]

private theorem row_byte {k o : Nat} (he : o < 43008) (hal : o % k = 0) (hk : 16 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1280+o) =
      some (some t.1.val, .byte rowName (some (t.2.1.val, none)) o) := by
  rw [H.shared_at t hn (p := 1280+o) (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout]
  have h₁ : ¬1280+o < 1152 := by omega
  have h₂ : ¬1280+o < 1280 := by omega
  have h₃ : 1280+o < 44288 := by omega
  simp [hal, hk, h₁, h₂, h₃]

private theorem warp_byte {k o : Nat} (he : o < 128) (hal : o % k = 0) (hk : 4 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1152+o) =
      some (some t.1.val, .byte warpName (some (t.2.1.val, none)) o) := by
  rw [H.shared_at t hn (p := 1152+o) (by unfold PTX.ctaSharedWindow; omega), Vars.locate, layout]
  have h₁ : ¬1152+o < 1152 := by omega
  have h₂ : 1152+o < 1280 := by omega
  simp [hal, hk, h₁, h₂]

theorem warp_vec {o : Nat} (he : o+4 ≤ 128) (hal : o % 4 = 0) :
    (S.prog.env t).elems (.sp .shared) 4 1 (1152+o) =
      some (sharedVec t.1.val t.2.1.val warpName o 4 1) := by
  simp only [Env.elems, Nat.mul_one, H.warp_byte t hn (by omega : o < 128) hal rfl,
    Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rw [Nat.add_assoc 1152, Nat.add_assoc 1152]
  exact H.warp_byte t hn (by omega) (Nat.mod_one _) rfl

theorem row_vec {o : Nat} (he : o+16 ≤ 43008) (hal : o % 16 = 0) :
    (S.prog.env t).elems (.sp .shared) 4 4 (1280+o) =
      some (sharedVec t.1.val t.2.1.val rowName o 4 4) := by
  have loc := H.row_byte t hn (by omega : o < 43008) hal rfl
  simp only [Env.elems, show (4:Nat) * 4 = 16 from rfl, loc, Option.isSome_some, guard,
    ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hj
  have := List.mem_range.mp hi
  rw [Nat.add_assoc 1280, Nat.add_assoc 1280]
  exact H.row_byte t hn (by omega) (Nat.mod_one _) rfl

theorem row_bytes {o : Nat} (he : o+16 ≤ 43008) (hal : o % 16 = 0) :
    (S.prog.env t).bytes (.sp .shared) 16 16 (1280+o) =
      some (sharedBytes t.1.val t.2.1.val rowName o 16) := by
  simp only [Env.bytes, H.row_byte t hn (by omega : o < 43008) hal rfl, Option.isSome_some, guard,
    ↓reduceIte, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
  refine mapM_some fun i hi => ?_
  rw [Nat.add_assoc]
  exact H.row_byte t hn (by have := List.mem_range.mp hi; omega) (Nat.mod_one _) rfl

end History
end Lachesis.AllReduce
