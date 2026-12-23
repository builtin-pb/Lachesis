import Proofs.Snapshot.Fp4Gemm.Space
import Proofs.Snapshot.Fp4Gemm.Calls

/-! # Where an element of the output is computed

Every tile below `count` is some cluster's in one of its turns, so element `(i,j)` is lane `i % 128`'s of the CTA that takes its
half tile, in the strip `V` whose copy covers column `j` (`seat`). That no other strip or CTA writes it is `element_one`. -/
namespace Lachesis.Fp4.Elements
open Front

variable {ℓ : KLaunch} {i j : Nat}

/-- The strip that covers a column is its own inverse. -/
theorem strip_strip {n k : Nat} (hk : k < 8) : strip n k < 8 ∧ strip n (strip n k) = k := by
  unfold strip; split <;> omega

/-- **The seat of element `(i,j)`**: thread `t`, whose lane is the element's row, and the strip `V` of all turns, in which `t`'s
cluster works on the element's tile and the strip's first element is `(i - i % 128, j - j % 32)`. -/
structure Seat (t : Thread ℓ) (V i j : Nat) : Prop where
  inside : V < 8 * turns ℓ (pair t)
  lane : t.2.val = i % 128
  rows : 2 * (tileOf ℓ (pair t) (V/8) % high ℓ) + rank t = i / 128
  cols : tileOf ℓ (pair t) (V/8) / high ℓ % wide ℓ = j / 256
  strip : strip (V/8) (V%8) = j % 256 / 32

/-- **Every element has its seat.** -/
theorem seat (h : Host ℓ) (hi : i < M ℓ) (hj : j < N ℓ) : ∃ t : Thread ℓ, ∃ V, Seat t V i j := by
  have row : i / 256 < high ℓ := by unfold high tiles; omega
  have col : j / 256 < wide ℓ := by unfold wide tiles; omega
  obtain ⟨most,pos,g⟩ := h.grid
  have some' : 0 < crowd ℓ := by
    have a : 0 < high ℓ := by omega
    have b : 0 < wide ℓ := by omega
    have := Nat.mul_pos a b
    rw [crowd,g]; exact lt_min this pos
  obtain ⟨d,hd⟩ : ∃ d, d = i / 256 + high ℓ * (j / 256) := ⟨_,rfl⟩
  have less : d < count ℓ := by
    have := Nat.mul_le_mul_left (high ℓ) (show j / 256 + 1 ≤ wide ℓ from col)
    rw [Nat.mul_succ] at this; unfold count; omega
  have modulo : d % high ℓ = i / 256 := by rw [hd,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt row]
  have quotient : d / high ℓ % wide ℓ = j / 256 := by
    rw [hd,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt row,Nat.zero_add,Nat.mod_eq_of_lt col]
  have near : d % crowd ℓ < crowd ℓ := Nat.mod_lt _ some'
  let t : Thread ℓ := (⟨2 * (d % crowd ℓ) + i / 128 % 2,by rw [h.ctas]; omega⟩,⟨i % 128,by rw [h.threads]; omega⟩)
  have mine : pair t = d % crowd ℓ := by change (2 * (d % crowd ℓ) + i / 128 % 2) / 2 = _; omega
  have side : rank t = i / 128 % 2 := by change (2 * (d % crowd ℓ) + i / 128 % 2) % 2 = _; omega
  obtain ⟨small,twice⟩ := strip_strip (n := d / crowd ℓ) (k := j % 256 / 32) (by omega)
  refine ⟨t,8 * (d / crowd ℓ) + strip (d / crowd ℓ) (j % 256 / 32),?_⟩
  have turn : (8 * (d / crowd ℓ) + strip (d / crowd ℓ) (j % 256 / 32)) / 8 = d / crowd ℓ := by omega
  have at_ : (8 * (d / crowd ℓ) + strip (d / crowd ℓ) (j % 256 / 32)) % 8 = strip (d / crowd ℓ) (j % 256 / 32) := by omega
  have tile : tileOf ℓ (pair t) (d / crowd ℓ) = d := by unfold tileOf; rw [mine]; exact Nat.mod_add_div' _ _
  have := (Role.turn_iff (ℓ := ℓ) (i := d / crowd ℓ) (h.pair_lt t)).mpr (by rw [tile]; exact less)
  constructor
  · omega
  · rfl
  · rw [turn,tile,modulo,side]; omega
  · rw [turn,tile,quotient]
  · rw [turn,at_,twice]

end Lachesis.Fp4.Elements
