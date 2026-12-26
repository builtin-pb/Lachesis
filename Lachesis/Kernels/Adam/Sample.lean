import Kernels.Adam.Contract
import Proofs.Kit.Sample

/-! # A three-CTA launch in either mode, with a full chunk and two tails -/

namespace Lachesis.Adam

open Front

/-- Slots 0 and 1 have 65537 and 4097 elements. CTA 1 gets the last
element of slot 0. CTA 2 moves on to slot 1. The eight arrays are views
one MiB apart in a single allocation filled with one FP32 word, zero by default. -/
def sample (adamw : Bool := true) (word : Nat := 0) (decay : Nat := 0x3dcccccd) : KLaunch :=
  let addr := fun i j : Nat => 2^32 + 2^20 * (2*j + i)
  let rows := (List.range 4).map fun j => (addr 0 j + 256^8 * addr 1 j) * 256^(288*j)
  let metadata := rows.sum + 65537 * 256^1152 + 4097 * 256^1160 + 256^1442 + 256^1764
  { grid := (3, 1, 1), block := (512, 1, 1), dyn := 0, arch := Env.b300,
    leader := fun _ _ _ => 0, policy := fun _ => false,
    args := [65536, 2^32 + 2^23 - 4, metadata, 0, 0x3f666666, 0x3f7fbe77, 0x3f800000,
      0x3f800000, 0x322bcc77, 0x3a83126f, adamw.toNat, decay],
    allocs := [⟨2^32, 2^23, fun b => some ⟨word / 256^(b%4) % 256, Nat.mod_lt _ (by decide)⟩⟩] }

theorem sample_admits (adamw : Bool) : (sample adamw).Admits text.program := by
  apply KLaunch.admits_of_check
  cases adamw <;> decide +kernel

theorem sample_contract {adamw : Bool} {word decay : Nat} :
    Contract (sample adamw word decay) := by
  have used : ∀ i, Used sample i → i < 2 := by
    rintro i ⟨b, hb, rfl⟩
    exact (show ∀ c < sample.grid.1, slot sample c < 2 by decide +kernel) b hb
  have small : ∀ i < 2, numel sample i < 2^31 - 1 := by decide +kernel
  have tensors : ∀ i < 2, ∀ j < 4, ptr sample i j % 4 = 0 ∧
      2^32 ≤ ptr sample i j ∧ ptr sample i j + 4 * numel sample i ≤ 2^32 + 2^23 := by decide +kernel
  have apart : ∀ i < 2, ∀ j < 4, ∀ i' < 2, ∀ j' < 4, (i, j) ≠ (i', j') →
      Apart (ptr sample i j) (4 * numel sample i) (ptr sample i' j') (4 * numel sample i') := by
    unfold Apart
    set_option synthInstance.maxSize 256 in decide +kernel
  have mode : adamw.toNat < 2 := by cases adamw <;> decide +kernel
  have work : ∀ b < sample.grid.1, slot sample b < 36 ∧ first sample b < numel sample (slot sample b) :=
    by decide +kernel
  have unique : ∀ b < sample.grid.1, ∀ c < sample.grid.1,
      slot sample b = slot sample c → chunk sample b = chunk sample c → b = c := by decide +kernel
  refine ⟨rfl, by exact (show (1,1) = (1,1) ∧ 3 ≤ 320 by decide +kernel),
    rfl, rfl, mode, by exact (show 0 < 65536 ∧ 65536 ≤ 2^31 - 2048 by decide +kernel),
    work, unique, ?_, ?_, ?_⟩
  · exact fun i hi => small i (used i hi)
  · intro i hi j hj
    obtain ⟨ha, hlo, hhi⟩ := tensors i (used i hi) j hj
    exact ⟨ha, (sample false word decay).allocs[0]'(by exact Nat.zero_lt_one),
      List.mem_cons_self, hlo, hhi, fun _ _ => rfl⟩
  · exact fun i hi j hj i' hi' => apart i (used i hi) j hj i' (used i' hi')

#print axioms sample_contract

end Lachesis.Adam
