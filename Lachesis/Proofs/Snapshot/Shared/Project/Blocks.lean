import Proofs.Snapshot.Shared.Project.MatrixInputs
import Proofs.Snapshot.Shared.Project.Grant

/-! # Addressing the two halves of a shared matrix -/
namespace Lachesis.Project
open Front Exist.Cluster

variable {ℓ : KLaunch} {d : KDecoded} {u t : Nat} {ss : List (Side Loc)}

/-- The same side of a paired instruction always addresses the same
rank. The member need not be the issuer's own CTA. -/
theorem pairedSides (tiles : ℓ.clusters.Tiles) (size : PTX.vol ℓ.cluster ≤ 32)
    (pair : d.paired) (sites : (ℓ.env d u t).sides = some ss) :
    ss.length = 2 ∧ ∀ c ∈ ss, ∃ j < 2, ∀ a,
      c.sh a = ((ℓ.env d u t).mapa a (route true (ℓ.clusters.rank u) j)).map (.cluster, ·) := by
  simp only [Env.sides,paired_env pair,windowRank tiles size,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.some.injEq] at sites
  subst ss
  refine ⟨rfl,?_⟩
  intro c mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  exact ⟨j,by simp at hj; omega,fun _ => rfl⟩

/-- Swizzling preserves 128-byte blocks and positions inside a
16-byte atom. A byte of a contained element stays in its block. -/
theorem swizzledBlock (a mask j : Nat) (small : mask < 128) (aligned : mask%16 = 0)
    (inside : a%16 + j < 16) : ((a ^^^ mask) + j) / 128 = a / 128 := by
  have block : (a ^^^ mask) / 2^7 = a / 2^7 := by
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt small,Nat.xor_zero]
  have atom : (a ^^^ mask) % 2^4 = a % 2^4 := by
    rw [Nat.xor_mod_two_pow,aligned,Nat.xor_zero]
  omega

/-- A K-major row at full stride stays in the row that supplied it.
The initial displacement may select any group of columns in that row. -/
theorem row128 (a lead base e r k j : Nat) (width : e = 1 ∨ e = 2 ∨ e = 4)
    (start : a % 16 = 0) (col : a%128 + e*k < 128) (byte : j < e) :
    ((Desc.address ⟨a,lead,1024,base,128⟩ false e r k) + j) / 128 = a / 128 + r := by
  let L := a + 1024 * (r/8) + 128 * (r%8) + e*k
  simp only [Desc.address,Bool.false_eq_true,↓reduceIte,show ¬(128 : Nat) = 0 by decide,
    show (128 : Nat)/16 = 8 by decide]
  change ((L ^^^ (16*((L/128+8-base)%8))) + j) / 128 = _
  rw [swizzledBlock L _ j (by omega) (by omega)]
  · unfold L
    omega
  unfold L
  rcases width with rfl|rfl|rfl <;> omega

end Lachesis.Project
