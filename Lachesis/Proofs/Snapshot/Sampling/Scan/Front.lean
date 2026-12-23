import Proofs.Snapshot.Sampling.Global
import Proofs.Snapshot.Sampling.Carry

/-!
# The scan's loads

Each half of the scan loads a thread's four tokens of a chunk: at lines 319 to 331 those of chunk `i`, at 647 to 654 those of the
next, 16384 bytes on. -/
namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {t low high q g i b e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

set_option maxRecDepth 4000

theorem Chunk.on (B : Chunk ℓ c t low high q g i (C 319)) (u : Fin ℓ.nthreads) : On C 319 u := B.here u

row_quad four 321 291 292 296 300 299 298 297 early

/-- A thread's four tokens of a read chunk have 32-bit numbers. -/
theorem token_lt (H : Shape ℓ) (more : i < chunks ℓ) (u : Fin ℓ.nthreads) : 4096 * i + 4 * u + 4 ≤ 2 ^ 32 := by
  have := H.lt u
  unfold chunks at more; omega

section
variable (K : Known ℓ c) (S : Sweep table c 319 e C r) (B : Chunk ℓ c t low high q g i (C 319)) (u : Fin ℓ.nthreads)
include K S B

theorem front_token (hi : 321 ≤ e) : V (C 321) u 291 = 4096 * i + 4 * u := by
  have H := K.shape
  have lt := token_lt H B.more u
  have a := line% S (B.on u) 319 321 [B.index u]
  have b := line% S (B.on u) 320 321 [(fix% S B.sound (B.on u) 145 321).trans (r145 K u)]
  rw [a, show i * 4096 % 4294967296 = 2 ^ 12 * i by omega, ← Nat.two_pow_add_eq_or_of_lt (by have := H.lt u; omega)] at b
  omega

/-- Who loads, reads its row. -/
theorem front_reads (hi : 331 ≤ e) (here : On C 331 u) :
    Reads ℓ c (Lockstep.arg (C 331) u (.disp 296 64 0)) 4 4 fun k => prb ℓ c (4096 * i + 4 * u + k) :=
  have lt := token_lt K.shape B.more u
  four_reads K S B.sound (by omega) (at% S (B.on u) 321) (by omega) (by omega) (front_token K S B u (by omega)) (kept% S (B.place u) 321)
    ((fix% S B.sound (B.on u) 11 321).trans (r11 K.shape c u)) hi here

/-- **The four tokens of chunk `i`**, 0 past the row, and where the kernel keeps their number and address. -/
theorem front_row (hi : 332 ≤ e) : let R k := Samp.row (prb ℓ c) (voc ℓ) (4096 * i + 4 * u + k)
    V (C 332) u 291 = 4096 * i + 4 * u ∧ V (C 332) u 300 = R 0 ∧ V (C 332) u 299 = R 1 ∧ V (C 332) u 298 = R 2 ∧ V (C 332) u 297 = R 3 ∧
      (4096 * i + 4 * u < voc ℓ → V (C 332) u 296 =
        Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + (4096 * i + 4 * u))) := by
  have lt := token_lt K.shape B.more u
  have on := at% S (B.on u) 321
  have token := front_token K S B u (by omega)
  have place := kept% S (B.place u) 321
  have vocab := (fix% S B.sound (B.on u) 11 321).trans (r11 K.shape c u)
  obtain ⟨q0, q1, q2, q3⟩ := four_quad K S B.sound (by omega) on (by omega) (by omega) token place vocab hi
  exact ⟨kept% S token 332, q0, q1, q2, q3, fun h => kept% S (four_address K S B.sound (by omega) on (by omega) token place vocab (by omega) h) 332⟩

end

section
variable (K : Known ℓ c) (S : Sweep table c 647 e C r) (snd : Sound (c := c) written fixed (C 647)) (on : ∀ u, On C 647 u)
  (more : i + 1 < chunks ℓ) (vocab : ∀ u, V (C 647) u 11 = voc ℓ) (token : ∀ u : Fin ℓ.nthreads, V (C 647) u 291 = 4096 * i + 4 * u)
  (address : ∀ u : Fin ℓ.nthreads, 4096 * i + 4 * u < voc ℓ → V (C 647) u 296 =
    Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + (4096 * i + 4 * u))) (u : Fin ℓ.nthreads)
include K S on more token

theorem next_token (hi : 648 ≤ e) : V (C 648) u 646 = 4096 * (i + 1) + 4 * u := by
  have lt := token_lt K.shape more u
  have a := line% S (on u) 647 648 [token u]
  omega

include vocab
theorem next_past (hi : 653 ≤ e) : V (C 653) u 647 = if voc ℓ ≤ 4096 * (i + 1) + 4 * u then 1 else 0 := by
  have lt := token_lt K.shape more u
  have a := line% S (on u) 648 653 [next_token K S on more token u (by omega), vocab u]
  rw [show (4096 * (i + 1) + 4 * u.val) % 4294967296 = _ from Nat.mod_eq_of_lt (by omega),
    show voc ℓ % 4294967296 = voc ℓ from Nat.mod_eq_of_lt K.inputs.small] at a
  exact a

include address
omit K on more token vocab in
theorem next_address (hi : 654 ≤ e) (hj : 4096 * (i + 1) + 4 * u < voc ℓ) : V (C 654) u 296 + (16384 : Int).toNat =
    Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + (4096 * (i + 1) + 4 * u)) := by
  rw [kept% S (address u (by omega)) 654, show (16384 : Int).toNat = 16384 from rfl]
  omega

/-- Who loads, reads its row. -/
theorem next_reads (hi : 654 ≤ e) (here : On C 654 u) :
    Reads ℓ c (Lockstep.arg (C 654) u (.disp 296 64 16384)) 4 4 fun k => prb ℓ c (4096 * (i + 1) + 4 * u + k) :=
  quad_reads K S (p := 653) (by omega) (by omega) rfl (by by_reduction) (at% S (on u) 653) (by omega)
    (next_past K S on more vocab token u (by omega)) (next_address S address u hi) hi here

include snd
/-- **The four tokens of the next chunk.** -/
theorem next_row (hi : 655 ≤ e) : let R k := Samp.row (prb ℓ c) (voc ℓ) (4096 * (i + 1) + 4 * u + k)
    V (C 655) u 646 = 4096 * (i + 1) + 4 * u ∧ V (C 655) u 651 = R 0 ∧ V (C 655) u 650 = R 1 ∧ V (C 655) u 649 = R 2 ∧ V (C 655) u 648 = R 3 := by
  have a0 := line% S (on u) 649 653
  obtain ⟨q0, q1, q2, q3⟩ := quad_eq K S snd (p := 653) (m := 654) (o := 16384) (by omega) (by omega) rfl (by by_reduction) (at% S (on u) 653) (by omega)
    (next_past K S on more vocab token u (by omega)) (next_address S address u (by omega)) (by omega) rfl
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨(line% S (on u) 652 653).trans a0, (line% S (on u) 651 653).trans a0, (line% S (on u) 650 653).trans a0, a0⟩)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨by by_reduction, by by_reduction, by by_reduction, by by_reduction⟩)
  exact ⟨kept% S (next_token K S on more token u (by omega)) 655, q0, q1, q2, q3⟩

end

end Lachesis.Samp
