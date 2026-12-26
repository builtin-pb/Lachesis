import Kernels.Sampler.Scan.First

/-! # The last candidate read -/

namespace Lachesis.Sampler
open text (program decoded)
open Front Lockstep Lockstep.Read
open Sampling (Less Weigh add_val)

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

set_option maxRecDepth 4000

private theorem greater {v w z : Nat} {b : Bool} (h : z = if (if true = true then decide (toInt 32 v < toInt 32 w) else b) = true then
    w % 4294967296 else v % 4294967296) : Smax v w z := by simpa [Smax] using h

both

section
variable (H : Shape ℓ) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ l!332)
  (on : ∀ u, On C l!332 u)
include H S snd lo on

/-- Each thread's last candidate, with its four tokens of the chunk. -/
theorem lasts_ {K : Task} (I : Start K (C l!332)) (hi : l!583 ≤ e)
    (prev : ∀ u : Fin ℓ.nthreads, Last (row K.P K.n) K.x (share (Finset.range (4096 * K.i)) u (u + 1)) (V (C l!332) u r!287)) (u : Fin ℓ.nthreads) :
    Last (row K.P K.n) K.x (share (Finset.range (4096 * (K.i + 1))) u (u + 1)) (V (C l!583) u r!570) := by
  have ht := H.lt u
  have top := I.top
  obtain ⟨p0, p1, p2, p3⟩ := candidates H S snd lo on I (q := l!583) (by omega) (by omega) hi u
  have t0 := (I.keep S lo on (q := l!583) (by omega) (by omega) hi).token u
  have s0 := line% S (on u) l!579 l!583 [t0]
  have s1 := line% S (on u) l!580 l!583 [(line% S (on u) l!341 l!583 [t0]).trans (keep32 (by omega))]
  have s2 := line% S (on u) l!581 l!583 [(line% S (on u) l!347 l!583 [t0]).trans (keep32 (by omega))]
  have s3 := line% S (on u) l!582 l!583 [(line% S (on u) l!353 l!583 [t0]).trans (keep32 (by omega))]
  have p := prev u
  rw [← S.kept (p := l!332) (q := l!579) (by by_reduction) lo (by omega) (by omega)] at p
  first
    | exact Last.four ht top p p0 p1 p2 p3 s0 s1 s2 s3
    | exact Last.four ht top ((S.kept (p := l!579) (q := l!583) (by by_reduction) (by omega) (by omega) hi u).symm ▸ p) p0 p1 p2 p3 s0 s1 s2 s3

/-- **Thread 0's maximum over the warps**, from what it reads. -/
theorem greatest {u : Fin ℓ.nthreads} (hi : l!639 ≤ e) (on' : On C l!599 u) {v : Nat → Nat} (words : Words c (C l!598) 4 32 v)
    {P : Nat → Nat} {x : Nat} {D : Finset Nat} (first : v 0 = V (C l!600) u r!579)
    (each : ∀ w < 32, Last P x (share D (32 * w) (32 * (w + 1))) (v w)) : Last P x D (V (C l!639) u r!579) := by
  have t := first ▸ each 0 (by omega)
  gather_ 1 0 (fun w s => Last P x (share D (32 * 0) (32 * w)) s) Smax
    (fun {_ _ _} _ hw h a => ((lasts (P := P) (x := x)).tree D).warps.join (Nat.zero_le _) (by omega) (.inl (by omega)) h (each _ hw) a) words
    (during S (p := l!598) (z := l!639) (by by_reduction) (by omega) hi) greater S on' l!639 t
    [l!599 1 1, l!601 2 2, l!604 4 4, l!609 4 8, l!614 4 12, l!619 4 16, l!624 4 20, l!629 4 24, l!634 4 28]
  exact share_all D ▸ t

/-- Each warp's last candidate, in all its lanes. -/
theorem lasts_warp {K : Task} (I : Start K (C l!332)) (hi : l!594 ≤ e) (on' : ∀ u, On C l!591 u)
    (prev : ∀ u : Fin ℓ.nthreads, Last (row K.P K.n) K.x (share (Finset.range (4096 * K.i)) u (u + 1)) (V (C l!332) u r!287)) (u : Fin ℓ.nthreads) :
    Last (row K.P K.n) K.x (share (Finset.range (4096 * (K.i + 1))) (32 * (u / 32)) (32 * (u / 32 + 1))) (V (C l!594) u r!579) := by
  have n := H.threads
  have hu := H.lt u
  refine Last.redux (f := fun k => col (C l!583) r!570 (32 * (u.val / 32) + k)) (fun k hk => ?_) ?_
  · have h := lasts_ H S snd lo on I (by omega) prev ⟨32 * (u.val / 32) + k, by omega⟩
    rwa [col_eq] at h
  have h := line% S (on' u) l!593 l!594
  rw [h]
  refine List.foldl_ext _ _ _ fun s k hk => ?_
  have at_ : (mate u k).val = _ := mate_val (by omega) u (List.mem_range.mp hk)
  rw [S.kept (p := l!583) (q := l!594) (x := r!570) (by by_reduction) (by omega) (by omega) (by omega), col_eq (mate u k), at_]
  simp

/-- After the barrier the array holds the warps' last candidates. -/
theorem words598 (hi : l!598 ≤ e) (on' : ∀ u, On C l!591 u) : Words c (C l!598) 4 32 fun w => col (C l!594) r!579 (32 * w) % 2 ^ 32 := by
  have n := H.threads
  intro w hw
  let v : Fin ℓ.nthreads := ⟨32 * w, by omega⟩
  have here : On C l!595 v := by
    rw [skip% S (on' v) l!594 l!595, fix% S snd (on' v) r!577 l!594, fixed% fixed c v r!577, r2]
    rw [ite_eq_right (by show ¬¬(32 * w) % 32 % 4294967296 = 0; omega)]
  have h := store% S here l!595 l!594
  rw [fix% S snd (on' v) 150 l!594, r150 H, col_eq] at h
  have e : (1024 + 4 * (v.val / 32) + 32) % 4294967296 - 1024 = 32 + 4 * w := by
    show (1024 + 4 * (32 * w / 32) + 32) % 4294967296 - 1024 = _; omega
  rwa [e] at h

/-- **The last candidate read**, in the array's second word once the scan ends. -/
theorem ended {K : Task} (I : Start K (C l!332)) (hi : l!643 ≤ e) (on' : ∀ u, On C l!591 u)
    (prev : ∀ u : Fin ℓ.nthreads, Last (row K.P K.n) K.x (share (Finset.range (4096 * K.i)) u (u + 1)) (V (C l!332) u r!287)) :
    ∃ b, Holds (C l!643).mem (cells c table 4 2052) b ∧ Last (row K.P K.n) K.x (Finset.range (4096 * (K.i + 1))) b := by
  have n := H.threads
  let u₀ : Fin ℓ.nthreads := ⟨0, by omega⟩
  have warp := lasts_warp H S snd lo on I (by omega) on' prev
  have words := words598 H S snd lo on (by omega) on'
  -- thread 0's maximum over them
  have g : V (C l!598) u₀ r!580 = 0 := by
    rw [fix% S snd (on' u₀) r!580 l!598, fixed% fixed c u₀ r!580, r1 H]
    rfl
  have on₀ : On C l!599 u₀ := fall% S (on' u₀) l!598 g
  have all := greatest H S snd lo on (by omega) on₀ words (by
      rw [S.kept (p := l!594) (q := l!600) (x := r!579) (by by_reduction) (by omega) (by omega) (by omega), col_eq]
      have h := warp u₀
      rw [col_eq] at h
      exact Nat.mod_eq_of_lt h.1) fun w hw => by
    have h := warp ⟨32 * w, by omega⟩
    rw [col_eq] at h
    rw [Nat.mod_eq_of_lt h.1]
    simpa only [show 32 * w / 32 = w by omega] using h
  have put := store% S (fall% S (at% S on₀ l!639) l!639 g) l!640 l!639
  exact ⟨_, put, by rw [keep32 all.1]; exact all⟩

end

both_end

end Lachesis.Sampler
