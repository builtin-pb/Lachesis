import Kernels.FA4SplitContext.PrepareMemory

/-! # The three dynamic shared-memory layouts

Each program declares exactly the same external byte array and runs
with singleton clusters. Only its active extent depends on the launch. -/

namespace Lachesis.FA4SplitContext.History
open Front

variable {c : Call} {S : Launches} {p f a : Launched} (H : History c S p f a)

private def ext (n : Nat) : Var := ⟨"__dynamic_shmem__0",.shared,1024,n,1024,[]⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem declared (d : KDecoded) (hd : d ∈ programs) (n : Nat) :
    (d.vars n).vars.filter (·.space == .shared) = [ext n] := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl <;> rfl

include H

theorem shared_locate (t : S.Thread) {off al : Nat} (hal : 1024 % al = 0)
    (ho : off % al = 0) (he : off < S.launches[t.1].ℓ.dyn) :
    (S.prog.env t).locate (.sp .shared) al (1024 + off) =
      some (some t.1.val,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) off) := by
  have vars := declared S.launches[t.1].d (H.accepts.2.1 _ (List.getElem_mem t.1.isLt)).1 S.launches[t.1].ℓ.dyn
  have mem : ext S.launches[t.1].ℓ.dyn ∈
      (S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).vars.filter (·.space == .shared) := by
    rw [vars]
    exact .head _
  have top := (H.admits t.1).shared _ (List.mem_filter.mp mem).1 rfl
  change 1024 + S.launches[t.1].ℓ.dyn ≤ 2^18 at top
  have small : 1024 + off < PTX.ctaSharedWindow := by change 1024 + off < 2^24; omega
  have rank : S.launches[t.1].ℓ.clusters.rank t.2.1.val = 0 := by
    change Clusters.rank ⟨_, S.launches[t.1].ℓ.cluster⟩ _ = 0
    rw [(H.contract.device _ (H.member t.1)).2.2.2.2.2]
    exact Clusters.rank_one _ _
  rw [locate]
  simp only [KLaunch.locate,Vars.locateIn,Nat.div_eq_of_lt small,Nat.mod_eq_of_lt small,
    rank,↓reduceIte,Vars.locate,vars]
  simp [ext,he,hal,ho]
  exact he

theorem shared_bytes (t : S.Thread) {off al n : Nat} (hal : 1024 % al = 0)
    (ho : off % al = 0) (hpos : 0 < n) (he : off + n ≤ S.launches[t.1].ℓ.dyn) :
    (S.prog.env t).bytes (.sp .shared) al n (1024 + off) =
      some ((List.range n).map fun i =>
        (some t.1.val,Loc.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) (off+i))) := by
  simp only [Env.bytes,H.shared_locate t hal ho (by omega),
    Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  apply mapM_some
  intro i hi
  rw [Nat.add_assoc]
  exact H.shared_locate t (Nat.mod_one _) (Nat.mod_one _) (by have := List.mem_range.mp hi; omega)

end Lachesis.FA4SplitContext.History
