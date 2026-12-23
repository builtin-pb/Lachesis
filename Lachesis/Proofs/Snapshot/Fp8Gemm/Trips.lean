import Proofs.Snapshot.Fp8Gemm.Contract

/-! # The loader and paired MMA trip counts

At lines 716–720 and 1430–1434, the roles round the same parameter up by 127
and divide the signed result by 128. The loader caps its first pass at eight
using an unsigned minimum, then tests for a second pass using a signed
comparison. The MMA role uses a signed maximum with one.

The results below compute the limits and validate the increment and branch
instructions at every iteration. Using these counts on a run also requires
connecting the registers to their instructions, proving the roles enter the
loops, and accounting for any stops inside an iteration.
-/

namespace Lachesis.Gemm
open Front

/-- The 32-bit result in both %r26 and %r51, given %r3. -/
def quotient (k : Nat) : Nat :=
  let a := AluOp.apply (.add 32) [k, 127]
  let sign := AluOp.apply (.shr 32 true) [a, 31]
  let bias := AluOp.apply (.shr 32 false) [sign, 25]
  let b := AluOp.apply (.add 32) [a, bias]
  AluOp.apply (.shr 32 true) [b, 7]

private theorem sign32 (x : Nat) :
    AluOp.apply (.shr 32 true) [x, 31] = if x % 2 ^ 32 < 2 ^ 31 then 0 else 2 ^ 32 - 1 := by
  change ofInt 32 (toInt 32 x / 2147483648) = _
  unfold ofInt toInt
  split_ifs <;> omega

theorem quotient_eq {k : Nat} (lt : k + 127 < 2 ^ 31) :
    quotient k = (k + 127) / 128 := by
  have pad : AluOp.apply (.add 32) [k, 127] = k + 127 :=
    Nat.mod_eq_of_lt (by omega : k + 127 < 2 ^ 32)
  unfold quotient
  dsimp only
  rw [pad, sign32, Nat.mod_eq_of_lt (by omega : k + 127 < 2 ^ 32), ite_eq_left lt]
  change ofInt 32 (toInt 32 ((k + 127 + 0) % 2 ^ 32) / 128) = _
  unfold ofInt toInt
  split <;> omega

/-- Per assignment, before counting the four MMA instructions per visit. -/
structure Trips where
  first : Nat
  rest : Nat
  mma : Nat

/-- %r27, %r33 gated by %p155, and %r54 (721, 735, 872–874, 1438). -/
def trips (k : Nat) : Trips :=
  let q := quotient k
  let first := AluOp.apply (.min 32 false) [q, 8]
  let skip := AluOp.apply (.setp .le 32 true) [q, first]
  let rest := if skip = 0 then AluOp.apply (.sub 32) [q, first] else 0
  ⟨first, rest, AluOp.apply (.max 32 true) [q, 1]⟩

private theorem positive_trips {k q : Nat} (eq : quotient k = q) (pos : 0 < q) (lt : q < 2 ^ 31) :
    trips k = ⟨min q 8, q - min q 8, q⟩ := by
  have first : AluOp.apply (.min 32 false) [q, 8] = min q 8 := by
    simp [AluOp.apply, Cmp.on, Cmp.test]
    split <;> omega
  have mma : AluOp.apply (.max 32 true) [q, 1] = q := by
    simp [AluOp.apply, Cmp.on, Cmp.test, toInt]
    split_ifs <;> omega
  unfold trips
  dsimp only
  rw [eq, first, mma]
  congr 1
  simp [AluOp.apply, Cmp.on, Cmp.test, toInt, ofInt]
  split_ifs <;> omega

variable {ℓ : KLaunch} {d : KDecoded} {a b c : Nat}

/-- The input tensor alone suffices to bound the loop count.
Its minimum row count is 257 and each row has a multiple of 16 bytes. -/
theorem Host.k_limit (h : Host ℓ d a b c) : K ℓ ≤ 1122180320 := by
  have cap : 257 * K ℓ ≤ memory :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h.sizes.1)).trans h.capacity.1
  have aligned := h.sizes.2.2.2.2.2.2
  unfold memory at cap
  omega

/-- The rounding add stays positive as a signed word throughout the
host range. Both producers and consumers use exactly this many stages. -/
theorem Host.trip_counts (h : Host ℓ d a b c) :
    let n := (K ℓ + 127) / 128
    1 ≤ n ∧ n ≤ 8767034 ∧ trips (K ℓ) = ⟨min n 8, n - min n 8, n⟩ := by
  have pos := h.sizes.2.2.2.2.2.1
  have hi := h.k_limit
  dsimp only
  exact ⟨by omega,by omega,positive_trips (quotient_eq (by omega)) (by omega) (by omega)⟩

/-- The word after each increment, and the decision to take the back edge.
The starting word may wrap while counting up. -/
def Counted (start stop n : Nat) : Prop :=
  ∀ i < n,
    let next := AluOp.apply (.add 32) [(start + i) % 2 ^ 32, 1]
    next = (start + i + 1) % 2 ^ 32 ∧
      AluOp.apply (.setp .ne 32 false) [next, stop] = if i + 1 < n then 1 else 0

private theorem counted {start stop n : Nat} (small : n < 2 ^ 32)
    (endWord : (start + n) % 2 ^ 32 = stop % 2 ^ 32) : Counted start stop n := by
  intro i hi
  simp [AluOp.apply, Cmp.on, Cmp.test, Nat.mod_add_mod]
  split_ifs <;> omega

private theorem unsigned_less {x y : Nat} (h : x % 2 ^ 32 < y % 2 ^ 32) :
    AluOp.apply (.setp .lt 32 false) [x, y] = 1 := by
  simp [AluOp.apply, Cmp.on, Cmp.test]
  omega

/-- The preheader arithmetic and back edges for the loader's two passes
(722, 730–736, 779, 866–874, 950–954) and the paired MMA
(1506, 1525–1526, 1553, 1720–1724). The MMA's initial ordinal may
include any number of earlier assignments. -/
theorem Host.trip_branches (h : Host ℓ d a b c) :
    let k := K ℓ
    let t := trips k
    let q := quotient k
    let prior := AluOp.apply (.add 32) [k, 2 ^ 32 - 1]
    let choose := AluOp.apply (.setp .lt 32 false) [prior, 2 ^ 32 - 255]
    let offset := AluOp.apply .selp [2 ^ 32 - 1, 0, choose]
    let minus := AluOp.apply (.add 32) [t.first, offset]
    let head := AluOp.apply (.add 32) [minus, 1]
    let start := AluOp.apply (.neg 32) [minus]
    let skip := AluOp.apply (.setp .le 32 true) [q, t.first]
    let tail := AluOp.apply (.sub 32) [q, t.first]
    AluOp.apply (.setp .lt 32 false) [AluOp.apply (.add 32) [k, 254], 255] = 0 ∧
    head = t.first ∧ Counted start 1 t.first ∧
    (skip = 0 ↔ 0 < t.rest) ∧
    (skip = 0 → Counted head (AluOp.apply (.add 32) [tail, head]) t.rest) ∧
    AluOp.apply (.setp .lt 32 true) [k, 1] = 0 ∧
    ∀ base, Counted base (AluOp.apply (.add 32) [t.mma, base]) t.mma := by
  have pos := h.sizes.2.2.2.2.2.1
  have lt := h.k_limit
  have limits : 1 ≤ (trips (K ℓ)).first ∧ (trips (K ℓ)).first ≤ 8 ∧
      (trips (K ℓ)).rest < 2 ^ 32 ∧ (trips (K ℓ)).mma < 2 ^ 32 := by
    obtain ⟨lo,hi,eq⟩ := h.trip_counts
    rw [eq]
    dsimp only
    omega
  have choose : AluOp.apply (.setp .lt 32 false)
      [AluOp.apply (.add 32) [K ℓ, 2 ^ 32 - 1], 2 ^ 32 - 255] = 1 := by
    apply unsigned_less
    rw [AluOp.apply]
    omega
  have minus : AluOp.apply (.add 32) [(trips (K ℓ)).first, AluOp.apply .selp [2 ^ 32 - 1, 0, 1]] =
      (trips (K ℓ)).first - 1 := by
    simp [AluOp.apply]
    omega
  dsimp only
  rw [choose, minus]
  refine ⟨?_, ?_, counted (by omega) ?_, ?_, ?_, ?_, ?_⟩
  · simp [AluOp.apply, Cmp.on, Cmp.test]
    omega
  · simp [AluOp.apply]
    omega
  · simp [AluOp.apply, ofInt]
    omega
  · simp only [trips]
    split
    · rename_i take
      refine iff_of_true take ?_
      simp [AluOp.apply, Cmp.on, Cmp.test, toInt, ofInt] at take ⊢
      split_ifs at take ⊢ <;> omega
    · rename_i skip
      simp [skip]
  · intro take
    apply counted limits.2.2.1
    have tail : (trips (K ℓ)).rest =
        AluOp.apply (.sub 32) [quotient (K ℓ), (trips (K ℓ)).first] := by
      exact ite_eq_left take
    rw [tail]
    simp only [AluOp.apply, Nat.mod_mod]
    rw [Nat.add_comm]
  · simp [AluOp.apply, Cmp.on, Cmp.test, toInt]
    split <;> omega
  · intro base
    apply counted limits.2.2.2
    simp only [AluOp.apply, Nat.mod_mod]
    rw [Nat.add_comm]

end Lachesis.Gemm
