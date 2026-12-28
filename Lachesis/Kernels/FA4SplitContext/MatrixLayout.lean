import Kernels.FA4SplitContext.FBarClear
import Kernels.FA4SplitContext.TileMeet
import Kernels.FA4SplitContext.TileSync
import Proofs.Kit.Matrix.Operands
import Proofs.Kit.Rename

/-! # W12's physical addresses in a singleton cluster -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare
open Dispatch (Location)

def cells (x col n : Nat) := (rectangle x col 128 n).map (some 1,·)

structure Device (e : Env Reg Location) (x : Nat) : Prop where
  single : e.pair = none
  arch : e.arch = Env.b300
  loc : ∀ j < 232448, e.locate (.sp .shared) 1 (1024+j) =
    some (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) j)
  tile : ∀ a n, a+n ≤ 512 → e.span a 128 n = some (cells x a n)
  wait : ∀ j, j%8 = 0 → j+8 ≤ 232448 →
    e.mbar (.sp .shared) (1024+j) = some (shared x j 8)
  commit : ∀ j, j%8 = 0 → j+8 ≤ 232448 →
    e.mbar .cluster (1024+j) = some (shared x j 8)

theorem device {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    (H : History c S p f a) (ht : t.1.val = 1) : Device (S.prog.env t) t.2.1.val := by
  have same (j k : Nat) : (S.prog.env t).locate .cluster k j =
      (S.prog.env t).locate (.sp .shared) k j := by
    rw [History.locate,History.locate]
    simp only [KLaunch.locate,Vars.locateIn,KLaunch.clusters,(geometry H ht).2.2,
      Clusters.rank_one,PTX.vol]
    by_cases l : j / PTX.ctaSharedWindow = 0
    · rw [l,Clusters.cta_one]
      rfl
    have b : ¬ j / PTX.ctaSharedWindow < 1 := Nat.not_lt.mpr (Nat.pos_of_ne_zero l)
    rw [if_neg b,if_neg l]
  refine ⟨(plain H ht).1,?_,?_,?_,?_,?_⟩
  · have eq : (S.prog.env t).arch = S.launches[t.1].ℓ.arch := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    rw [eq,second H ht]
    exact (H.contract.device f (by simp)).2.2.1
  · intro j hj
    have loc := H.shared_locate t (Nat.mod_one _) (Nat.mod_one j)
      (by rw [second H ht,H.contract.forward.2.2]; exact hj)
    rw [ht] at loc
    exact loc
  · intro a n h
    have eq : (Launches.late S.launches[t.1] ((Launches.own S.launches[t.1]).env t.2)).span a 128 n =
        some (rectangle t.2.1.val a 128 n) := by
      rw [Launches.late]
      split <;> exact locate_span S.launches[t.1].ℓ S.launches[t.1].d t.2.1.val t.2.2.val le_rfl h
    rw [Launches.env_own,Rename.span,eq]
    simp only [Option.map_some,ht,cells]
  · intro j al fit
    exact array H ht (k:=8) rfl al (by decide) fit
  · intro j al fit
    have eq : (S.prog.env t).locate .cluster = (S.prog.env t).locate (.sp .shared) :=
      funext fun k => funext fun m => same m k
    unfold Env.mbar Env.bytes
    rw [eq]
    exact array H ht (k:=8) rfl al (by decide) fit

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.device
