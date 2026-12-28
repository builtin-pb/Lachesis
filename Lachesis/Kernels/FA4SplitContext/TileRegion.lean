import Kernels.FA4SplitContext.TileEntry
import Kernels.FA4SplitContext.PrepareShared
import Proofs.Kit.Launch

/-! # The two barriers and four-word reply at offset 2384 -/

namespace Lachesis.FA4SplitContext.Tile
open Front

def shared (x off n : Nat) :=
  (List.range n).map fun j =>
    (some 1,Loc.byte "__dynamic_shmem__0" (some (x,none)) (off+j))

structure Mail {L : Type} (e : Env Reg L) (B : Nat → Nat → List L) : Prop where
  full : e.mbar (.sp .shared) 3392 = some (B 2368 8)
  empty : e.mbar (.sp .shared) 3400 = some (B 2376 8)
  words : e.elems (.sp .shared) 4 4 3408 =
    some [B 2384 4,B 2388 4,B 2392 4,B 2396 4]
  batch : e.bytes (.sp .shared) 4 4 3416 = some (B 2392 4)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  (H : History c S p f a) (ht : t.1.val = 1)

include H ht

theorem chosen : (S.prog.env t).elected full =
    some (Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val / 32) full)) := by
  have sz : S.launches[t.1].ℓ.nthreads = 512 := by
    rw [KLaunch.nthreads,(geometry H ht).2.1]
    rfl
  have lim := (limits H ht).2
  have h := KLaunch.env_elected S.launches[t.1].ℓ S.launches[t.1].d t.2.1.val
    (t := t.2.2.val) (by omega)
  have eq : (S.prog.env t).elected full =
      some (Fin.ofNat 32 (S.launches[t.1].ℓ.leader t.2.1.val (t.2.2.val / 32) full)) := by
    rw [Launches.env_own,Launches.late]
    split <;> exact h
  exact eq.trans (congrArg (fun g : Launched =>
    some (Fin.ofNat 32 (g.ℓ.leader t.2.1.val (t.2.2.val / 32) full))) (second H ht))

theorem array {off k n : Nat} (aligned : 1024 % k = 0) (start : off % k = 0)
    (pos : 0 < n) (size : off+n ≤ 232448) :
    (S.prog.env t).bytes (.sp .shared) k n (1024+off) = some (shared t.2.1.val off n) := by
  have bytes := H.shared_bytes t aligned start pos (by rw [second H ht,H.contract.forward.2.2]; exact size)
  rw [ht] at bytes
  exact bytes

theorem elements {off n k : Nat} (aligned : 1024 % (k*n) = 0) (start : off % (k*n) = 0)
    (pos : 0 < k*n) (size : off+k*n ≤ 232448) :
    (S.prog.env t).elems (.sp .shared) k n (1024+off) =
      some ((List.range n).map fun i => shared t.2.1.val (off+i*k) k) := by
  have bound : S.launches[t.1].ℓ.dyn = 232448 := by rw [second H ht,H.contract.forward.2.2]
  have loc := H.shared_locate t aligned start (by omega)
  simp only [Env.elems,loc,Option.isSome_some,guard,↓reduceIte,Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
  apply mapM_some
  intro i hi
  apply mapM_some
  intro j hj
  have le := Nat.mul_le_mul_right k (show i+1 ≤ n from List.mem_range.mp hi)
  rw [Nat.succ_mul,Nat.mul_comm n] at le
  rw [Nat.add_assoc 1024, Nat.add_assoc 1024]
  have item := H.shared_locate t (Nat.mod_one _) (Nat.mod_one (off+i*k+j))
    (by have := List.mem_range.mp hj; omega)
  rw [ht] at item
  exact item

theorem mail : Mail (S.prog.env t) (shared t.2.1.val) :=
  ⟨array H ht (off:=2368) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide),
   array H ht (off:=2376) (k:=8) (n:=8) (by decide) (by decide) (by decide) (by decide),
   elements H ht (off:=2384) (k:=4) (n:=4) (by decide) (by decide) (by decide) (by decide),
   array H ht (off:=2392) (k:=4) (n:=4) (by decide) (by decide) (by decide) (by decide)⟩

end Lachesis.FA4SplitContext.Tile

#print axioms Lachesis.FA4SplitContext.Tile.mail
