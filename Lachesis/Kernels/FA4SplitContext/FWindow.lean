import Kernels.FA4SplitContext.TileRegion

/-! # Inverting the shared window

Both the cluster and the CTA forms designate the current CTA. In a
singleton cluster the rank check rules out all high aliases.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1)

private def dyn (n : Nat) : Var := ⟨"__dynamic_shmem__0",.shared,1024,n,1024,[]⟩

include H ht
set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
theorem window {w : Win} {n al : Nat} {l : Option Nat × Loc}
    (hw : w = .sp .shared ∨ w = .cluster)
    (loc : (S.prog.env t).locate w al n = some l) :
    ∃ j, n = 1024+j ∧ l = (some 1,.byte "__dynamic_shmem__0" (some (t.2.1.val,none)) j) := by
  have vars : ((S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).vars.filter
      (·.space == .shared)) = [dyn S.launches[t.1].ℓ.dyn] := by
    rw [second H ht,kernel H]
    rfl
  rw [History.locate] at loc
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp loc
  have low : n / PTX.ctaSharedWindow = 0 ∧
      (S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).locate t.2.1.val t.2.2.val
        .shared al (n % PTX.ctaSharedWindow) = some l := by
    rcases hw with rfl|rfl <;>
      simp only [KLaunch.locate,Vars.locateIn,KLaunch.clusters,(geometry H ht).2.2,
        Clusters.rank_one,PTX.vol] at hl <;> split at hl
    · exact ⟨by assumption,hl⟩
    · contradiction
    · rename_i h
      have eq : n / PTX.ctaSharedWindow = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      rw [eq,Clusters.cta_one] at hl
      exact ⟨eq,hl⟩
    · contradiction
  obtain ⟨small,here⟩ := low
  have e : n % PTX.ctaSharedWindow = n := by
    have := Nat.mod_add_div n PTX.ctaSharedWindow
    simpa [small] using this
  rw [e,Vars.locate,vars] at here
  obtain ⟨v,hv,he⟩ := List.exists_of_findSome?_eq_some here
  obtain rfl := List.mem_singleton.mp hv
  split at he
  · rename_i h
    have le : 1024 ≤ n := Nat.ble_eq.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
    cases he
    exact ⟨n-1024,by omega,by rw [← ht]; rfl⟩
  contradiction

end Lachesis.FA4SplitContext.Tile
