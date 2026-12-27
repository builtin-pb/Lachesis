import Kernels.SparseAttention.BoxGather
import Kernels.SparseAttention.Arithmetic

/-! # K4209–4245, the signed min/max test for skipping

The maximum has sixteen inputs. The minimum is seeded with pool, so
testing its result for equality with pool is a lower-bound check on all
sixteen inputs. Mixed negative and large positive indices do not skip.
-/

namespace Lachesis.SparseAttention.Gather
open Front Flow

private abbrev lo (x y : Nat) := AluOp.apply (.min 32 true) [x,y]
private abbrev hi (x y : Nat) := AluOp.apply (.max 32 true) [x,y]
private abbrev four (op : Nat → Nat → Nat) (v : Nat → Nat) :=
  op (op (v 0) (v 1)) (op (v 2) (v 3))

private theorem signed_mod (x : Nat) : toInt 32 (x%2^32) = toInt 32 x := by simp [toInt]

private theorem lo_le (x y : Nat) : toInt 32 (lo x y) ≤ toInt 32 x := by
  simp only [lo,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
  split <;> rw [signed_mod]
  omega

private theorem lo_iff (p : Int) (x y : Nat) :
    p ≤ toInt 32 (lo x y) ↔ p ≤ toInt 32 x ∧ p ≤ toInt 32 y := by
  simp only [lo,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
  split <;> rw [signed_mod] <;> omega

private theorem hi_iff (x y : Nat) :
    toInt 32 (hi x y) < 0 ↔ toInt 32 x < 0 ∧ toInt 32 y < 0 := by
  simp only [hi,AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,decide_eq_true_eq]
  split <;> rw [signed_mod] <;> omega

private theorem hit {x p : Nat} (hp : p < 2^31) (h : toInt 32 x ≤ p) :
    x%2^32 = p%2^32 ↔ (p : Int) ≤ toInt 32 x := by
  unfold toInt at *
  split at h <;> split <;> omega

private theorem low {k : KLaunch} (r j u g v : Nat) :
    toInt 32 (Box.source k r j u g v) < 0 ↔ 2^31 ≤ Box.source k r j u g v := by
  have h : Box.source k r j u g v < 2^32 := Box.word_lt k _
  unfold toInt
  rw [Nat.mod_eq_of_lt h]
  split <;> omega

private theorem high {k : KLaunch} (r j u g v : Nat) :
    (pool k : Int) ≤ toInt 32 (Box.source k r j u g v) ↔
      pool k ≤ Box.source k r j u g v ∧ Box.source k r j u g v < 2^31 := by
  have h : Box.source k r j u g v < 2^32 := Box.word_lt k _
  unfold toInt
  rw [Nat.mod_eq_of_lt h]
  split <;> omega

theorem verdict {k : KLaunch} {d : KDecoded} {j : Nat} (h : Setup k d) (r u : Nat) (hj : j < 32) :
    let v := Box.source k r j u
    let mn := lo (lo (lo (lo (pool k) (four lo (v 0))) (four lo (v 1))) (four lo (v 2))) (four lo (v 3))
    let mx := hi (hi (hi (four hi (v 0)) (four hi (v 1))) (four hi (v 2))) (four hi (v 3))
    ((mn % 2^32 = pool k % 2^32 ∨ toInt 32 mx < toInt 32 0) ∧ 2%2^32 < j%2^32) ↔
      skipped k r j u = true := by
  dsimp only
  have hp : pool k < 2^31 := by have := h.pool_lt; omega
  have hmin (a b c d : Nat) :
      toInt 32 (lo (lo (lo (lo (pool k) a) b) c) d) ≤ pool k := by
    rw [← signed32 hp]
    exact (lo_le _ _).trans ((lo_le _ _).trans ((lo_le _ _).trans (lo_le _ _)))
  have eq (i : Nat) :
      slot k r (64*j+4*u+16*(i/4)+i%4) = Box.source k r j u (i/4) (i%4) := by
    unfold Box.source Box.first
    rw [Nat.add_assoc (64*j) (4*u)]
  rw [hit hp (hmin _ _ _ _),show toInt 32 0 = 0 from rfl, Nat.mod_eq_of_lt (by omega : j < 2^32)]
  simp only [four,lo_iff,hi_iff,signed32 hp,le_refl,true_and,high,low,skipped,
    show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,
    List.all_cons,List.all_nil,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,eq,
    and_true,and_assoc]
  rw [and_comm,or_comm]
  rfl

end Lachesis.SparseAttention.Gather
