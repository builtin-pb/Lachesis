import Kernels.SpeculativeTree.ChunkEvents

/-! # The 32 warp words in the dynamic shared array -/
namespace Lachesis.SpeculativeTree.Chunk
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    (H : History S programs n calls) {t : S.Thread} (ht : t.1.val%3 = 1)

private theorem layout : (chunkText.program.vars 2080).vars.filter (·.space == .shared) =
    [⟨name,.shared,1024,2080,16,[]⟩] := by decide +kernel

include H ht

private theorem shared_byte {k o : Nat} (he : o < 2080) (hal : o % k = 0) (hk : 16 % k = 0) :
    (S.prog.env t).locate (.sp .shared) k (1024+o) =
      some (some t.1.val,.byte name (some (t.2.1.val,none)) o) := by
  have hp : 1024+o < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
  have rank : S.launches[t.1].ℓ.clusters.rank t.2.1 = 0 := by
    change Clusters.rank ⟨_, S.launches[t.1.val].ℓ.cluster⟩ t.2.1.val = 0
    rw [(H.stream.at_index t.1.isLt).2.2.2.2.1]
    exact Clusters.rank_one _ _
  simp only [History.locate,H.chunk_program ht,(H.chunk_shape ht).2.2.1,KLaunch.locate,
    Vars.locateIn,rank,Nat.div_eq_of_lt hp,Nat.mod_eq_of_lt hp,↓reduceIte]
  simp [Vars.locate,layout,hk,hal,show 1024+o < 3104 by omega]

theorem shared_vec {u o : Nat} (hp : 0 < 4*u) (he : o+4*u ≤ 2080)
    (hal : o % (4*u) = 0) (hk : 16 % (4*u) = 0) :
    (S.prog.env t).elems (.sp .shared) 4 u (1024+o) =
      some (AllReduce.sharedVec t.1.val t.2.1.val name o 4 u) := by
  simp only [Env.elems,shared_byte H ht (by omega : o < 2080) hal hk,Option.isSome_some,
    guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  rw [Nat.add_assoc 1024,Nat.add_assoc 1024]
  exact shared_byte H ht (by omega) (Nat.mod_one _) rfl

theorem shared_load {g : Nat} (hg : g < 9) :
    (S.prog.env t).elems (.sp .shared) 4 (width g) (1024+(32+4*firstWord g)) =
      some (AllReduce.sharedVec t.1.val t.2.1.val name (32+4*firstWord g) 4 (width g)) := by
  apply shared_vec H ht <;> interval_cases g <;> decide

theorem shared_store :
    (S.prog.env t).elems (.sp .shared) 4 1 (1024+(32+4*(t.2.2.val/32))) =
      some [smem t (t.2.2.val/32)] := by
  have h := (H.thread_lt t).2.1 ht
  exact shared_vec H ht (o:=32+4*(t.2.2.val/32)) (u:=1) (by decide) (by omega)
    (by omega) rfl

end Lachesis.SpeculativeTree.Chunk
