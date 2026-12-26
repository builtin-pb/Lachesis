import Kernels.Sampler.Contract
import Proofs.Kit.Sample

namespace Lachesis.Sampling
open Front

/-! ## Four launches the contract admits

* The production index call, 32 rows of 151936 tokens.
* SGLang's for 256 requests of DeepSeek-V3 (129280 tokens), a top-k and a top-p for each: 256 CTAs.
* Four samples of one row of Qwen3's 151936 tokens, through `indices`, with one top-k and one top-p, and a seed and an
  offset for each: 4 CTAs.
* 40000 requests of Qwen3, a top-k and a top-p for each: 6.1 billion probabilities, 24 GB, past `2^32` entries. -/

/-- The tensors: `probs`, `top_k`, `top_p`, `indices`, `seed` and `offset`, and, their bytes leftover, the sampled ids
and `valid`; tensor `i` at `i · 2^36`. -/
def buffers (b rows n : Nat) : List Alloc :=
  [⟨1 * 2 ^ 36, 4 * rows * n, fun _ => some 0⟩, ⟨2 * 2 ^ 36, 4 * rows, fun _ => some 0⟩,
    ⟨3 * 2 ^ 36, 4 * rows, fun _ => some 0⟩, ⟨4 * 2 ^ 36, 4 * b, fun _ => some 0⟩, ⟨5 * 2 ^ 36, 8 * b, fun _ => some 0⟩,
    ⟨6 * 2 ^ 36, 8 * b, fun _ => some 0⟩, ⟨7 * 2 ^ 36, 4 * b, fun _ => none⟩, ⟨8 * 2 ^ 36, b, fun _ => none⟩]

/-- **FlashInfer's launch** for `b` outputs over `rows` rows of `n` tokens: with a top-k and a top-p for each row and one
seed and offset; or, `shared`, with `indices`, a top-k of 50 and a top-p of 0.9 for all, and a seed and an offset for each
output. -/
def launch (b rows n : Nat) (shared : Bool) : KLaunch :=
  { grid := (b, 1, 1), block := (1024, 1, 1), dyn := 2080, arch := Env.b300,
    leader := fun _ _ _ => 0, policy := fun _ => false, allocs := buffers b rows n,
    args := if shared then
        [1 * 2 ^ 36, 0, 0, 7 * 2 ^ 36, 8 * 2 ^ 36, 4 * 2 ^ 36, 50, 0x3F666666, n, 5 * 2 ^ 36, 0, 6 * 2 ^ 36, 0, 1, 1]
      else [1 * 2 ^ 36, 2 * 2 ^ 36, 3 * 2 ^ 36, 7 * 2 ^ 36, 8 * 2 ^ 36, 0, 0, 0, n, 0, 42, 0, 1024, 0, 0] }

private theorem launch_allocLoc {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) {A : Alloc}
    (hA : A ∈ ℓ.allocs) : ∃ i, ℓ.allocs[i]? = some A ∧
      ∀ j < A.size, ℓ.allocLoc 1 (A.base + j) = some (.heap i j) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hA
  exact ⟨i, hi, fun j hj => by
    simpa using allocLoc_eq ℓ hi (Nat.le_add_right _ j) (by omega : A.base + j + 1 ≤ A.base + A.size)
      (Nat.mod_one _) (by decide) fun k B hk => ha.apart k i B A hk hi⟩

/-- A byte of an allocation of zeros among disjoint ones holds 0. -/
theorem launch_byte {ℓ : KLaunch} {d : KDecoded}
    (hpw : ℓ.Admits d) {A : Alloc}
    (hA : A ∈ ℓ.allocs) (hi : A.init = fun _ => some 0) : ∀ j < A.size, byte ℓ d (A.base + j) = .num 0 := by
  obtain ⟨i, hA, h⟩ := launch_allocLoc hpw hA
  intro j hj
  simp [byte, h j hj, KLaunch.init, Loc.init, hA, hi]

theorem launches : ∀ s ∈ [(32, 32, 151936, false), (256, 256, 129280, false), (4, 1, 151936, true), (40000, 40000, 151936, false)],
    let ℓ := launch s.1 s.2.1 s.2.2.1 s.2.2.2
    ℓ.Admits Sampler.text.program ∧ Contract ℓ Sampler.text.program := by
  let d := Sampler.text.program
  -- the inputs lie in the first six tensors, all zeros, and the outputs in some
  have hin : ∀ (b rows n : Nat) (sh : Bool), (∀ x ∈ inputs (launch b rows n sh) rows, x.1 % x.2.1 = 0 ∧
      ∃ A ∈ (buffers b rows n).take 6, A.base = x.1 ∧ x.2.2 ≤ A.size) →
      (launch b rows n sh).Admits d →
      ∀ x ∈ inputs (launch b rows n sh) rows, x.1 % x.2.1 = 0 ∧
        ∀ j < x.2.2, byte (launch b rows n sh) d (x.1 + j) ≠ .leftover := by
    intro b rows n sh h hpw x hx
    obtain ⟨ha, A, hA, hb, hs⟩ := h x hx
    refine ⟨ha, fun j hj => ?_⟩
    rw [← hb, launch_byte (ℓ := launch b rows n sh) hpw (List.mem_of_mem_take hA) ?_ j (by omega)]
    · simp
    · simp only [buffers, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hA
      rcases hA with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hout : ∀ ℓ : KLaunch, (∀ o ∈ outputs ℓ, ∃ A ∈ ℓ.allocs, A.base = o.1 ∧ o.2 ≤ A.size) →
      ℓ.Admits d →
      ∀ o ∈ outputs ℓ, ∀ j < o.2, (ℓ.allocLoc 1 (o.1 + j)).isSome := by
    intro ℓ h hpw o ho j hj
    obtain ⟨A, hA, hb, hs⟩ := h o ho
    obtain ⟨i, -, h⟩ := launch_allocLoc hpw hA
    rw [← hb, h j (by omega)]; rfl
  -- four samples of row 0
  have hrow : ∀ b < 4, row (launch 4 1 151936 true) d b < 1 := by
    intro b hb
    have h0 := launch_byte (ℓ := launch 4 1 151936 true) (d := d) (A := ⟨4 * 2 ^ 36, 4 * 4, fun _ => some 0⟩) (KLaunch.admits_of_check (by decide +kernel))
      (by simp [launch, buffers]) rfl
    have hz : ∀ i < 4, byte (launch 4 1 151936 true) d (4 * 2 ^ 36 + 4 * b + i) = .num 0 := fun i hi => by
      rw [Nat.add_assoc]; exact h0 _ (by change _ < 4 * 4; omega)
    have hx : indices (launch 4 1 151936 true) = 4 * 2 ^ 36 := by decide
    simp only [row, hx, number, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, hz 0 (by omega), hz 1 (by omega), hz 2 (by omega), hz 3 (by omega)]
    rw [ite_eq_right (by decide)]
    decide
  intro s hs
  let ℓ := launch s.1 s.2.1 s.2.2.1 s.2.2.2
  suffices ℓ.Admits d ∧ Contract ℓ d from this
  have had : ℓ.Admits d := by
    apply KLaunch.admits_of_check
    unfold ℓ d
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide +kernel
  refine ⟨had, s.2.1, ?_⟩
  unfold ℓ at *
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> dsimp only
  all_goals
    refine ⟨by decide, rfl, rfl, rfl, by decide, by decide, ?_, hin _ _ _ _ (by decide) had, by decide,
      hout _ (by decide) had, by unfold Apart; decide, by unfold Apart; decide⟩
  all_goals first | exact hrow | exact fun b hb => hb

end Lachesis.Sampling
