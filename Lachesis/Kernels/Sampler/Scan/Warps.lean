import Kernels.Sampler.Scan.Lanes

/-! # Warp 0 scans the warps' sums -/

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

theorem on487 (hi : l!497 ≤ e) (on' : ∀ u, On C l!433 u) (u : Fin ℓ.nthreads) : On C l!487 u ↔ u.val < 32 := by
  have h1 := skip% S (on' u) l!486 l!487
  have h2 := fix% S snd (on' u) r!424 l!486
  have h3 := fixed% fixed c u r!424
  have := H.lt u
  rw [h1, h2, h3, r1 H, Nat.mod_eq_of_lt (a := u.val) (by omega)]
  by_cases z : 31 < u.val
  · rw [ite_eq_left z]; omega
  · rw [ite_eq_right z]; omega

/-- The warps' totals in the array: word `w` is warp `w`'s. -/
theorem totals {K : Task} (I : Start K (C l!332)) (hi : l!486 ≤ e) (on' : ∀ u, On C l!433 u) (u : Fin ℓ.nthreads) :
    Holds (C l!486).mem (cells c table 4 (4 * (u / 32))) (V (C l!485) u r!450) := by
  have lt : V (C l!485) u r!450 < 2 ^ 32 := (lanes H S snd lo on I (by omega) on').1 u ▸ (warpSum_pos (row_lt I.floats) I.pos K.i _).lt
  have h := store% S (on' u) l!484 l!485
  rw [fix% S snd (on' u) 150 l!485, r150 H, keep32 lt] at h
  have := H.lt u
  have e : (1024 + 4 * (u.val / 32)) % 4294967296 - 1024 = 4 * (u / 32) := by omega
  rw [e] at h; exact h

/-- **Warp 0 scans the totals**: thread `t` of it gets the sum of the warps before warp `t`. -/
theorem before {K : Task} (I : Start K (C l!332)) (hi : l!534 ≤ e) (on' : ∀ u, On C l!433 u) :
    ∀ u : Fin ℓ.nthreads, u.val < 32 → V (C l!534) u r!532 = exclusive (warpSum (row K.P K.n) K.x K.i) u := by
  have n := H.threads
  have on₁ : ∀ u : Fin ℓ.nthreads, u.val / 32 = 0 → On C l!487 u := fun u h => (on487 H S snd lo on (by omega) on' u).mpr (by omega)
  have mask : ∀ t < 32, col (C l!534) 152 t = t % 32 ∧ col (C l!534) 156 t = t % 2 ∧ col (C l!534) 157 t = (t + 1) % 4 ∧
      col (C l!534) 158 t = (t + 1) % 8 ∧ col (C l!534) 159 t = (t + 1) % 16 ∧ col (C l!534) 160 t = (t + 1) % 32 := fun t ht => by
    have := masks H S snd lo on (q := l!534) (by omega) (by omega) hi ⟨t, by omega⟩
    simpa only [col_eq] using this
  have scan := swept (w := 0) (v₀ := col (C l!534) r!487) (v₁ := col (C l!534) r!491)
    (v₂ := col (C l!534) r!495) (v₃ := col (C l!534) r!499) (v₄ := col (C l!534) r!503) (v₅ := col (C l!534) r!507)
    (d₅ := col (C l!534) r!508) (d₄ := col (C l!534) r!513) (d₃ := col (C l!534) r!518) (d₂ := col (C l!534) r!523)
    (d₁ := col (C l!534) r!528) (d₀ := col (C l!534) r!532)
    (warpSum_pos (row_lt I.floats) I.pos K.i)
    (fun t ht => by
      let u : Fin ℓ.nthreads := ⟨t, by omega⟩
      let v : Fin ℓ.nthreads := ⟨32 * t, by omega⟩
      have got := line% S (on₁ u ht) l!497 l!534
      rw [fix% S snd (on₁ u ht) 153 l!534, r153 H] at got
      have put := totals H S snd lo on I (by omega) on' v
      have sum := (lanes H S snd lo on I (by omega) on').1 v
      have same : (C l!497).mem = (C l!486).mem := S.mem (by by_reduction) (by omega) (by omega) (by omega)
      rw [← same, show 4 * (v.val / 32) = (1024 + 4 * u.val + 0) % 4294967296 - 1024 by show 4 * (32 * t / 32) = (1024 + 4 * t + 0) % 4294967296 - 1024; omega] at put
      rw [show v.val / 32 = t by show 32 * t / 32 = t; omega] at sum
      simp only [Nat.add_zero] at got put
      have eq := got.unique put
      rw [col_eq] at eq
      rw [show col (C l!534) r!487 t = _ from eq]
      exact sum)
    (by way_up 1 (ℓ.nthreads) S on₁ (C l!534) l!498 l!534 r!488 r!490 l!495 (fun t h => (mask t h).2.1))
    (by way_up 2 (ℓ.nthreads) S on₁ (C l!534) l!501 l!534 r!492 r!494 l!494 (fun t h => (mask t h).2.2.1))
    (by way_up 4 (ℓ.nthreads) S on₁ (C l!534) l!504 l!534 r!496 r!498 l!493 (fun t h => (mask t h).2.2.2.1))
    (by way_up 8 (ℓ.nthreads) S on₁ (C l!534) l!507 l!534 r!500 r!502 l!492 (fun t h => (mask t h).2.2.2.2.1))
    (by way_up 16 (ℓ.nthreads) S on₁ (C l!534) l!510 l!534 r!504 r!506 l!491 (fun t h => (mask t h).2.2.2.2.2))
    (fun t ht => by
      have h := line% S (on₁ ⟨t, by omega⟩ ht) l!513 l!534
      have h' := line% S (on₁ ⟨t, by omega⟩ ht) l!496 l!534
      have m := (mask t (by omega)).1
      simp only [col_eq] at h h'
      rw [m] at h'
      split_ifs at h h' ⊢ <;> omega)
    (by way_down 16 (ℓ.nthreads) S on₁ (C l!534) l!514 l!534 r!509 r!511 l!491 l!490 (fun t h => (mask t h).2.2.2.2.2))
    (by way_down 8 (ℓ.nthreads) S on₁ (C l!534) l!518 l!534 r!514 r!516 l!492 l!489 (fun t h => (mask t h).2.2.2.2.1))
    (by way_down 4 (ℓ.nthreads) S on₁ (C l!534) l!522 l!534 r!519 r!521 l!493 l!488 (fun t h => (mask t h).2.2.2.1))
    (by way_down 2 (ℓ.nthreads) S on₁ (C l!534) l!526 l!534 r!524 r!526 l!494 l!487 (fun t h => (mask t h).2.2.1))
    (by way_out (ℓ.nthreads) S on₁ (C l!534) l!530 l!534 r!529 r!531 l!495 (fun t h => (mask t h).2.1))
  intro u hu
  rw [col_eq]; exact scan.2 u (by omega)

/-- **Every thread reads the sum of the warps before its own.** -/
theorem warps {K : Task} (I : Start K (C l!332)) (hi : l!537 ≤ e) (on' : ∀ u, On C l!433 u) (u : Fin ℓ.nthreads) :
    V (C l!537) u r!534 = exclusive (warpSum (row K.P K.n) K.x K.i) (u / 32) := by
  have n := H.threads
  have := H.lt u
  let v : Fin ℓ.nthreads := ⟨u / 32, by omega⟩
  have on₁ : On C l!487 v := (on487 H S snd lo on (by omega) on' v).mpr (show u.val / 32 < 32 by omega)
  have sum := before H S snd lo on I (by omega) on' v (show u.val / 32 < 32 by omega)
  have lt : V (C l!534) v r!532 < 2 ^ 32 := sum ▸ (exclusive_pos (warpSum_pos (row_lt I.floats) I.pos K.i) _).lt
  have put := store% S on₁ l!533 l!534
  have got := line% S (on' u) l!536 l!537
  rw [fix% S snd on₁ 153 l!534, r153 H, keep32 lt] at put
  rw [fix% S snd (on' u) 150 l!537, r150 H] at got
  have e : (1024 + 4 * v.val + 0) = 1024 + 4 * (u.val / 32) + 0 := rfl
  simp only [Nat.add_zero] at put got e
  rw [e] at put
  rw [got.unique put]; exact sum

end

both_end

end Lachesis.Sampler
