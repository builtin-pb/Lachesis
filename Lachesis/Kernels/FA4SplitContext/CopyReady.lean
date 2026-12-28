import Kernels.FA4SplitContext.Partition
import Kernels.FA4SplitContext.CopyShape

/-! # Alignment and ranks for a well-placed tensor copy -/
namespace Lachesis.FA4SplitContext.Tile.Strip
open Front
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {x : Buffer} {n col row h off : Nat}

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht in
theorem rank (small : off < 232448) : (S.prog.env t).rank (1024+off) = some 0 := by
  have ok : (S.prog.env t).mapa (1024+off) 0 = some (1024+off) := by
    have ma : (S.prog.env t).mapa = mapaOf (PTX.vol S.launches[t.1].ℓ.cluster) := by
      rw [Launches.env_own,Launches.late]
      split <;> rfl
    rw [ma]
    have e : (1024+off) / PTX.ctaSharedWindow = 0 := by change _ / 2 ^ 24 = _; omega
    have e' : (1024+off) % PTX.ctaSharedWindow = 1024+off := by change _ % 2 ^ 24 = _; omega
    rw [(geometry H ht).2.2,mapaOf,e,e',ite_eq_left (by decide)]
    simp
  unfold Env.rank
  rw [show List.range 32 = 0 :: (List.range 32).tail from rfl,List.find?_cons,ok]
  simp

theorem aligned (host : Host c p f a) (kind : x = .q ∨ x = .k ∨ x = .v) :
    c.base x % 16 = 0 := by
  have a := (host.arrays x).1
  rcases kind with rfl|rfl|rfl <;> exact Nat.mod_eq_zero_of_dvd a

theorem room (host : Host c p f a) (kind : x = .q ∨ x = .k ∨ x = .v) : 16 ≤ c.bytes x := by
  have h := host.selection.1
  have q := (host.lengths.2.2 0 h).1
  have k := (host.lengths.2.2 0 h).2
  have hi := host.prefix_mono h le_rfl
  change c.q 1 ≤ c.queries ∧ c.k 1 ≤ c.keys at hi
  have qpos : 1 ≤ c.queries := (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt q)).trans hi.1
  have kpos : 1 ≤ c.keys := (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt k)).trans hi.2
  rcases kind with rfl|rfl|rfl
  · exact le_trans (by decide : 16 ≤ 6144*1) (Nat.mul_le_mul_left _ qpos)
  · exact le_trans (by decide : 16 ≤ 6144*1) (Nat.mul_le_mul_left _ kpos)
  · exact le_trans (by decide : 16 ≤ 8192*1-256) (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ kpos) _)

variable (R : Region c x n col row h off)
include R H ht

theorem atBase : ((S.prog.env t).locate (.sp .global) (c.view x n).align (c.view x n).base).isSome := by
  have a := (H.array_bytes x t (.inr rfl) (off:=0) (by decide : 0 < 16)
    (aligned H.contract R.kind) (room H.contract R.kind)).1
  change ((S.prog.env t).locate (.sp .global) 16 (c.base x)).isSome
  unfold Env.bytes at a
  simp only [Nat.add_zero] at a
  cases eq : (S.prog.env t).locate (.sp .global) 16 (c.base x) with
  | none => simp [eq] at a
  | some => rfl

theorem atShared : ((S.prog.env t).locate (.sp .shared) 128 (1024+off)).isSome := by
  have lo := R.block
  have top := R.fit
  have len : 64 ≤ rows x := by unfold rows; split <;> decide
  have loc := H.shared_locate t (off:=off) (by decide : 1024%128 = 0) (by omega)
    (by rw [second H ht,H.contract.forward.2.2]; omega)
  rw [loc]; rfl

end Lachesis.FA4SplitContext.Tile.Strip
