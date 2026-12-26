import Kernels.Sampler.Scan.Values

/-! # Each warp scans its threads' sums -/

namespace Lachesis.Sampler
open text (program decoded)
open Front Lockstep Lockstep.Read
open Sampling (Less Weigh add_val)

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

set_option maxRecDepth 4000

both

section
variable (H : Shape ℓ) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ l!332)
  (on : ∀ u, On C l!332 u)
include H S snd lo on

/-- The lanes' masks, wherever a thread stands from here on. -/
theorem masks {q : Nat} (h1 : l!433 ≤ q) (h2 : q ≤ l!642) (hi : q ≤ e) (u : Fin ℓ.nthreads) :
    V (C q) u 152 = u % 32 ∧ V (C q) u 156 = u % 2 ∧ V (C q) u 157 = (u + 1) % 4 ∧ V (C q) u 158 = (u + 1) % 8 ∧
      V (C q) u 159 = (u + 1) % 16 ∧ V (C q) u 160 = (u + 1) % 32 := by
  have k : ∀ {x : Nat}, table.free x l!332 l!642 = true → fixed.set.testBit x = true → (written.known l!332).testBit x = true →
      V (C q) u x = fixed.val c u x := fun {x} h h' h'' =>
    (S.kept (Table.free_iff.mpr fun a m lo => by have := Table.free_iff.mp h a m lo; omega) lo (by omega) hi u).trans
      ((S.sound snd (p := l!332) lo (by omega)).value (on u) (by rw [size]; omega) h' h'')
  exact ⟨(k (by by_reduction) (by by_reduction) (by by_reduction)).trans (r152 H c u),
    (k (by by_reduction) (by by_reduction) (by by_reduction)).trans (r156 H c u),
    (k (by by_reduction) (by by_reduction) (by by_reduction)).trans (r157 H c u),
    (k (by by_reduction) (by by_reduction) (by by_reduction)).trans (r158 H c u),
    (k (by by_reduction) (by by_reduction) (by by_reduction)).trans (r159 H c u),
    (k (by by_reduction) (by by_reduction) (by by_reduction)).trans (r160 H c u)⟩

/-- **Each warp's scan**: its total, which every lane holds, and in each the sum of the lanes before. -/
theorem lanes {K : Task} (I : Start K (C l!332)) (hi : l!485 ≤ e) (on' : ∀ u, On C l!433 u) :
    (∀ u : Fin ℓ.nthreads, V (C l!485) u r!450 = warpSum (row K.P K.n) K.x K.i (u / 32)) ∧
    ∀ u : Fin ℓ.nthreads, V (C l!485) u r!476 = exclusive (four (row K.P K.n) K.x K.i) u := by
  have n := H.threads
  have on₁ : ∀ (w : Nat) (u : Fin ℓ.nthreads), u.val / 32 = w → On C l!433 u := fun _ u _ => on' u
  have mask : ∀ t < 1024, col (C l!485) 152 t = t % 32 ∧ col (C l!485) 156 t = t % 2 ∧ col (C l!485) 157 t = (t + 1) % 4 ∧
      col (C l!485) 158 t = (t + 1) % 8 ∧ col (C l!485) 159 t = (t + 1) % 16 ∧ col (C l!485) 160 t = (t + 1) % 32 := fun t ht => by
    have := masks H S snd lo on (q := l!485) (by omega) (by omega) hi ⟨t, by omega⟩
    simpa only [col_eq] using this
  have I' := I.keep S lo on (q := l!485) (by omega) (by omega) hi
  have mk : ∀ u : Fin ℓ.nthreads, V (C l!485) u r!304 = K.kept (4096 * K.i + 4 * u) ∧ V (C l!485) u r!308 = K.kept (4096 * K.i + 4 * u + 1) ∧
      V (C l!485) u r!314 = K.kept (4096 * K.i + 4 * u + 2) ∧ V (C l!485) u r!320 = K.kept (4096 * K.i + 4 * u + 3) := fun u => by
    obtain ⟨m0, m1, m2, m3⟩ := masked H S lo on I (by omega) u
    exact ⟨(S.kept (by by_reduction) (by omega) (by omega) hi u).trans m0, (S.kept (by by_reduction) (by omega) (by omega) hi u).trans m1,
      (S.kept (by by_reduction) (by omega) (by omega) hi u).trans m2, (S.kept (by by_reduction) (by omega) (by omega) hi u).trans m3⟩
  have f := row_lt I.floats
  have scan : ∀ w < 32, _ := fun w hw => swept (w := w) (v₀ := col (C l!485) r!429) (v₁ := col (C l!485) r!433)
    (v₂ := col (C l!485) r!437) (v₃ := col (C l!485) r!441) (v₄ := col (C l!485) r!445) (v₅ := col (C l!485) r!449)
    (d₅ := col (C l!485) r!452) (d₄ := col (C l!485) r!457) (d₃ := col (C l!485) r!462) (d₂ := col (C l!485) r!467)
    (d₁ := col (C l!485) r!472) (d₀ := col (C l!485) r!476)
    (four_pos f I.pos K.i)
    (fun t ht => by
      obtain ⟨m0, m1, m2, m3⟩ := mk ⟨t, by omega⟩
      have h := (runs_eq f I.pos m0 m1 m2 m3 (.of (line% S (on' ⟨t, by omega⟩) l!444 l!485))
        (.of (line% S (on' ⟨t, by omega⟩) l!445 l!485)) (.of (line% S (on' ⟨t, by omega⟩) l!446 l!485))
        (.of (line% S (on' ⟨t, by omega⟩) l!447 l!485))).2.2.2
      rwa [col_eq] at h)
    (by way_up 1 (ℓ.nthreads) S (on₁ w) (C l!485) l!448 l!485 r!430 r!432 l!441 (fun t h => (mask t h).2.1))
    (by way_up 2 (ℓ.nthreads) S (on₁ w) (C l!485) l!451 l!485 r!434 r!436 l!440 (fun t h => (mask t h).2.2.1))
    (by way_up 4 (ℓ.nthreads) S (on₁ w) (C l!485) l!454 l!485 r!438 r!440 l!439 (fun t h => (mask t h).2.2.2.1))
    (by way_up 8 (ℓ.nthreads) S (on₁ w) (C l!485) l!457 l!485 r!442 r!444 l!438 (fun t h => (mask t h).2.2.2.2.1))
    (by way_up 16 (ℓ.nthreads) S (on₁ w) (C l!485) l!460 l!485 r!446 r!448 l!437 (fun t h => (mask t h).2.2.2.2.2))
    (fun t ht => by
      have h := line% S (on' ⟨t, by omega⟩) l!464 l!485
      have h' := line% S (on' ⟨t, by omega⟩) l!443 l!485
      have m := (mask t (by omega)).1
      simp only [col_eq] at h h'
      rw [m] at h'
      split_ifs at h h' ⊢ <;> omega)
    (by way_down 16 (ℓ.nthreads) S (on₁ w) (C l!485) l!465 l!485 r!453 r!455 l!437 l!436 (fun t h => (mask t h).2.2.2.2.2))
    (by way_down 8 (ℓ.nthreads) S (on₁ w) (C l!485) l!469 l!485 r!458 r!460 l!438 l!435 (fun t h => (mask t h).2.2.2.2.1))
    (by way_down 4 (ℓ.nthreads) S (on₁ w) (C l!485) l!473 l!485 r!463 r!465 l!439 l!434 (fun t h => (mask t h).2.2.2.1))
    (by way_down 2 (ℓ.nthreads) S (on₁ w) (C l!485) l!477 l!485 r!468 r!470 l!440 l!433 (fun t h => (mask t h).2.2.1))
    (by way_out (ℓ.nthreads) S (on₁ w) (C l!485) l!481 l!485 r!473 r!475 l!441 (fun t h => (mask t h).2.1))
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have h := (line% S (on' u) l!463 l!485).1
    have := u.isLt
    have at_ : (mate u 31).val = _ := mate_val (by omega) u (by decide)
    have whole := (scan (u / 32) (by omega)).1
    rw [shfl_idx, col_eq (mate u _), show (mate u (4294967295 % 32)).val = _ from at_, whole] at h
    exact h.trans (keep32 (warpSum_pos f I.pos K.i _).lt)
  · have := u.isLt
    rw [col_eq]; exact (scan (u / 32) (by omega)).2 u rfl

end

both_end

end Lachesis.Sampler
