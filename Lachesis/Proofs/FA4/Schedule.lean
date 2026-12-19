import Proofs.FA4.Contract
import Proofs.Kit.Launch

/-!
# Tile ownership, iteration counts and bounds

The outer loop strides by the number of CTAs. The quotient and remainder at each of its two divides encode the work index injectively. The inner loop peels one key block even if the signed key length is nonpositive. LSE's two conditional stores need only a one-way implication from their signed guards.
-/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {c c' i i' t t' : Nat}

def work (ℓ : KLaunch) (c i : Nat) : Nat := c + ℓ.grid.1 * i

def passes (ℓ : KLaunch) (c : Nat) : Nat := (tiles ℓ + ℓ.grid.1 - 1 - c) / ℓ.grid.1

def query (ℓ : KLaunch) (t : Nat) : Nat := t % blocks ℓ

def head (ℓ : KLaunch) (t : Nat) : Nat := t / blocks ℓ % heads ℓ

def batch (ℓ : KLaunch) (t : Nat) : Nat := t / blocks ℓ / heads ℓ

/-- K:317–328. The loader visits key rows in reverse order from this signed count minus one. -/
def keyBlocks (ℓ : KLaunch) : Int := (toInt 32 (arg ℓ 1 0 4) + 127) / 128

def keys (ℓ : KLaunch) : Nat := max 1 (keyBlocks ℓ).toNat

theorem keyBlocks_range (ℓ : KLaunch) :
    -(2^24) ≤ keyBlocks ℓ ∧ keyBlocks ℓ ≤ 2^24 := by
  unfold keyBlocks toInt
  split <;> omega

theorem keys_range (ℓ : KLaunch) : 1 ≤ keys ℓ ∧ keys ℓ ≤ 2^24 := by
  have h := keyBlocks_range ℓ
  unfold keys
  omega

theorem work_succ (ℓ : KLaunch) (c i : Nat) : work ℓ c (i + 1) = work ℓ c i + ℓ.grid.1 := by
  simp [work, Nat.mul_succ, Nat.add_assoc]

theorem work_inj (hc : c < ℓ.grid.1) (hc' : c' < ℓ.grid.1)
    (h : work ℓ c i = work ℓ c' i') : c = c' ∧ i = i' := by
  have e := congrArg (· % ℓ.grid.1) h
  simp only [work, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at e
  subst c'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega : 0 < ℓ.grid.1) (Nat.add_left_cancel h)⟩

theorem tile_inj (hq : query ℓ t = query ℓ t') (hh : head ℓ t = head ℓ t')
    (hb : batch ℓ t = batch ℓ t') : t = t' := by
  have e : t / blocks ℓ = t' / blocks ℓ := by
    unfold head at hh
    unfold batch at hb
    calc
      t / blocks ℓ = heads ℓ * (t / blocks ℓ / heads ℓ) + t / blocks ℓ % heads ℓ :=
        (Nat.div_add_mod ..).symm
      _ = t' / blocks ℓ := by rw [hh, hb, Nat.div_add_mod]
  unfold query at hq
  calc
    t = blocks ℓ * (t / blocks ℓ) + t % blocks ℓ := (Nat.div_add_mod ..).symm
    _ = t' := by rw [e, hq, Nat.div_add_mod]

/-- Both schedulers take the query length from the low word of parameter 0. The guard (K:fa4-1cta:5445, :5460 and K:fa4-clc-causal:7522–7524, :7536–7539) skips the store at lane `lane < 128` when
`seqlen_q − row0 (− 128) ≤ lane`, subtracted in a 32-bit word and compared signed; `row0 = 256 ·` the query block,
at most `2^31 − 256` by `rows`. The subtraction wraps where `seqlen_q` is negative as a signed word (rows 128–255 are
stored at `seqlen_q = −2^31`), but those rows lie below `2^31 ≤ seqQ`, so `lse` covers them. -/
theorem lse_rows {sq row0 lane k : Nat} (hsq : sq < 2 ^ 32) (hr : row0 + 256 ≤ 2 ^ 31) (hl : lane < 128)
    (hk : k = 0 ∨ k = 128) (hg : (lane : Int) < toInt 32 (ofInt 32 ((sq : Int) - ↑(row0 + k : Nat)))) :
    row0 + k + lane < sq := by
  unfold toInt ofInt at hg
  split at hg <;> omega

#print axioms lse_rows

/-- The last byte of a store to a valid row lies in the host allocation. -/
theorem Forward.lse_bytes {q h b r i j : Nat} (hc : Forward ℓ d q h b)
    (hr : r < seqQ ℓ) (hi : i < h) (hj : j < b) : lseAt ℓ r i j + 4 ≤ 2^64 := by
  have hit := (hc.lse r hr _ hi _ hj).2.1 3 (by decide)
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hit
  obtain ⟨k, A, hA, _, hn, _⟩ := allocLoc_byte hl
  have htop := hc.admits.2.2.2.2.1 A (List.mem_of_getElem? hA)
  omega

namespace Contract

variable (hc : Contract ℓ d)

include hc

theorem grid_size : ℓ.nctas = ℓ.grid.1 := by
  simp [KLaunch.nctas, PTX.vol, hc.grid]

theorem threads (hd : decodeKernelText text = .ok d) : ℓ.nthreads = 512 := by
  simp [KLaunch.nthreads, PTX.vol, block_of hd hc.admits]

theorem work_lt : work ℓ c i < tiles ℓ ↔ i < passes ℓ c := by
  have hg := hc.admits.x_pos.1
  rw [← Nat.succ_le_iff (m := i), passes, Nat.le_div_iff_mul_le hg, Nat.succ_mul, Nat.mul_comm i]
  unfold work
  omega

theorem passes_le (c : Nat) : passes ℓ c ≤ tiles ℓ := by
  by_contra! h
  have he := hc.work_lt.mpr h
  have hk := Nat.mul_le_mul_right (tiles ℓ) hc.admits.x_pos.1
  rw [Nat.one_mul] at hk
  unfold work at he
  omega

theorem work_signed (h : i ≤ passes ℓ c) (hcta : c < ℓ.grid.1) : work ℓ c i < 2^31 := by
  have hn := hc.schedule
  cases i with
  | zero => simp [work]; omega
  | succ i =>
    have hi := hc.work_lt.mpr h
    rw [work_succ]
    omega

theorem query_lt (t : Nat) : query ℓ t < blocks ℓ := Nat.mod_lt _ hc.dividers.1.1

theorem query_row (t : Nat) : 256 * query ℓ t + 255 < 2^31 := by
  have h := hc.query_lt t
  have h' := hc.rows
  omega

theorem head_lt (t : Nat) : head ℓ t < heads ℓ := Nat.mod_lt _ hc.dividers.2.1

theorem batch_lt (ht : t < tiles ℓ) : batch ℓ t < batches ℓ := by
  have hp : 0 < blocks ℓ * heads ℓ := Nat.mul_pos hc.dividers.1.1 hc.dividers.2.1
  rw [batch, Nat.div_div_eq_div_mul, batches, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hp, Nat.succ_mul]
  have h := Nat.div_mul_le_self t (blocks ℓ * heads ℓ)
  omega

theorem tile_signed (ht : t < tiles ℓ) : head ℓ t < 2^31 ∧ batch ℓ t < 2^31 := by
  have h := hc.schedule
  have hd := Nat.div_le_self t (blocks ℓ)
  have hm := Nat.mod_le (t / blocks ℓ) (heads ℓ)
  have hd' := Nat.div_le_self (t / blocks ℓ) (heads ℓ)
  unfold head batch
  omega

/-- A passing guard at K:5445 or 5460 suffices even when the launch's row count has its sign bit set. -/
theorem guarded_row {k j : Nat} (hk : k < 2) (hj : j < 128)
    (h : (j : Int) < toInt 32 (ofInt 32 ((seqQ ℓ : Int) - ↑(256 * query ℓ t + 128 * k : Nat)))) :
    256 * query ℓ t + 128 * k + j < seqQ ℓ := by
  exact lse_rows (Nat.mod_lt _ (by decide : 0 < 256^4)) (by have := hc.query_row t; omega)
    hj (by omega) h

/-- All four bytes fit the 64-bit address window. -/
theorem lse_bound {r : Nat} (ht : t < tiles ℓ) (hr : r < seqQ ℓ) :
    lseAt ℓ r (head ℓ t) (batch ℓ t) + 4 ≤ 2^64 := by
  exact hc.toForward.lse_bytes hr (hc.head_lt t) (hc.batch_lt ht)

end Contract

end Lachesis.FA4
