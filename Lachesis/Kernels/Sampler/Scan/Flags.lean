import Kernels.Sampler.Scan.Warps

/-! # Which tokens pass the target -/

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

/-- Which of a thread's four tokens are candidates: above the threshold, and in the row. -/
theorem candidates {K : Task} (I : Start K (C l!332)) {q : Nat} (h1 : l!362 ≤ q) (h2 : q ≤ l!642) (hi : q ≤ e) (u : Fin ℓ.nthreads) :
    let p j := if Less K.x (row K.P K.n (4096 * K.i + 4 * u + j)) then 1 else 0
    V (C q) u r!306 = p 0 ∧ V (C q) u r!312 = p 1 ∧ V (C q) u r!318 = p 2 ∧ V (C q) u r!324 = p 3 := by
  have I := I.keep S lo on (q := l!362) (by omega) (by omega) (by omega)
  have ht := H.lt u
  have top := I.top
  have small := I.small
  have back : ∀ {x : Nat}, table.free x l!362 l!642 = true → V (C q) u x = V (C l!362) u x := fun {x} h =>
    S.kept (Table.free_iff.mpr fun a m lo => by have := Table.free_iff.mp h a m lo; omega) (by omega) h1 hi u
  have t0 := I.token u
  have g0 := gt_eq (line% S (on u) l!336 l!362 [I.low u, I.p0 u])
  have g1 := gt_eq (line% S (on u) l!340 l!362 [I.low u, I.p1 u])
  have g2 := gt_eq (line% S (on u) l!346 l!362 [I.low u, I.p2 u])
  have g3 := gt_eq (line% S (on u) l!352 l!362 [I.low u, I.p3 u])
  have b0 := line% S (on u) l!332 l!362 [t0, I.vocab u]
  have b1 := line% S (on u) l!342 l!362 [line% S (on u) l!341 l!362 [t0], I.vocab u]
  have b2 := line% S (on u) l!348 l!362 [line% S (on u) l!347 l!362 [t0], I.vocab u]
  have b3 := line% S (on u) l!354 l!362 [line% S (on u) l!353 l!362 [t0], I.vocab u]
  rw [keep32 small, keep32 (by omega)] at b0
  rw [keep32 small, keep32 (by omega), keep32 (by omega)] at b1 b2 b3
  exact ⟨(back (by by_reduction)).trans (candidate I.pos rfl g0 b0 (line% S (on u) l!337 l!362)),
    (back (by by_reduction)).trans (candidate I.pos rfl g1 b1 (line% S (on u) l!343 l!362)),
    (back (by by_reduction)).trans (candidate I.pos rfl g2 b2 (line% S (on u) l!349 l!362)),
    (back (by by_reduction)).trans (candidate I.pos rfl g3 b3 (line% S (on u) l!355 l!362))⟩

/-- **The running sum at each token**, and whether the token is a candidate at which it passes the target. -/
theorem passing {K : Task} (I : Start K (C l!332)) (hi : l!557 ≤ e) (on' : ∀ u, On C l!433 u) :
    ∀ u : Fin ℓ.nthreads,
      let f j := if Less K.q (running (row K.P K.n) K.x K.i (4096 * K.i + 4 * u + j)) && Less K.x (row K.P K.n (4096 * K.i + 4 * u + j)) then 1 else 0
      V (C l!557) u r!542 = f 0 ∧ V (C l!557) u r!546 = f 1 ∧ V (C l!557) u r!549 = f 2 ∧ V (C l!557) u r!552 = f 3 := by
  have n := H.threads
  have I' := I.keep S lo on (q := l!557) (by omega) (by omega) hi
  -- each thread's four running sums
  have sums : ∀ u : Fin ℓ.nthreads, V (C l!557) u r!540 = running (row K.P K.n) K.x K.i (4096 * K.i + 4 * u + 0) ∧
      V (C l!557) u r!544 = running (row K.P K.n) K.x K.i (4096 * K.i + 4 * u + 1) ∧
      V (C l!557) u r!547 = running (row K.P K.n) K.x K.i (4096 * K.i + 4 * u + 2) ∧
      V (C l!557) u r!550 = running (row K.P K.n) K.x K.i (4096 * K.i + 4 * u + 3) := fun u => by
    have ht := H.lt u
    have f := row_lt I.floats
    obtain ⟨m0, m1, m2, m3⟩ := masked H S lo on I (by omega) u
    have mv : ∀ {x : Nat}, table.free x l!362 l!557 = true → V (C l!557) u x = V (C l!362) u x := fun h =>
      S.kept h (by omega) (by omega) hi u
    rw [← mv (by by_reduction)] at m0 m1 m2 m3
    obtain ⟨o0, o1, o2, o3⟩ := runs_eq f I.pos m0 m1 m2 m3 (.of (line% S (on' u) l!444 l!557))
      (.of (line% S (on' u) l!445 l!557)) (.of (line% S (on' u) l!446 l!557)) (.of (line% S (on' u) l!447 l!557))
    have before := (lanes H S snd lo on I (by omega) on').2 u
    have others := warps H S snd lo on I (by omega) on' u
    rw [← S.kept (p := l!485) (q := l!557) (by by_reduction) (by omega) (by omega) hi] at before
    rw [← S.kept (p := l!537) (q := l!557) (by by_reduction) (by omega) (by omega) hi] at others
    have joined := line% S (on' u) l!537 l!557
    have c0 := I'.weight u
    exact ⟨running_eq f I.pos ht (by omega) c0 before others o0 (.of joined) (.of (line% S (on' u) l!538 l!557)) (.of (line% S (on' u) l!542 l!557)),
      running_eq f I.pos ht (by omega) c0 before others o1 (.of joined) (.of (line% S (on' u) l!539 l!557)) (.of (line% S (on' u) l!546 l!557)),
      running_eq f I.pos ht (by omega) c0 before others o2 (.of joined) (.of (line% S (on' u) l!540 l!557)) (.of (line% S (on' u) l!549 l!557)),
      running_eq f I.pos ht (by omega) c0 before others o3 (.of joined) (.of (line% S (on' u) l!541 l!557)) (.of (line% S (on' u) l!552 l!557))⟩
  intro u
  obtain ⟨p0, p1, p2, p3⟩ := candidates H S snd lo on I (q := l!557) (by omega) (by omega) hi u
  have g0 := gt_eq (line% S (on' u) l!543 l!557)
  have g1 := gt_eq (line% S (on' u) l!547 l!557)
  have g2 := gt_eq (line% S (on' u) l!550 l!557)
  have g3 := gt_eq (line% S (on' u) l!553 l!557)
  rw [I'.target] at g0 g1 g2 g3
  obtain ⟨s0, s1, s2, s3⟩ := sums u
  rw [s0] at g0; rw [s1] at g1; rw [s2] at g2; rw [s3] at g3
  exact ⟨and_flag g0 p0 (line% S (on' u) l!544 l!557), and_flag g1 p1 (line% S (on' u) l!548 l!557),
    and_flag g2 p2 (line% S (on' u) l!551 l!557), and_flag g3 p3 (line% S (on' u) l!554 l!557)⟩

end

both_end

end Lachesis.Sampler
