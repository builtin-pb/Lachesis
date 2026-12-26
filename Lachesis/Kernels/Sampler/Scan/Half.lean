import Kernels.Sampler.Scan.Sites

/-! # What a half of the scan leaves

The weight so far, and the array's two words. Either the scan goes on, the words as they were, or it stops, and the words are what
`said_of` asks of them. -/

namespace Lachesis.Sampler
open text (program decoded)
open Front Lockstep Lockstep.Read
open Sampling (Less Weigh)

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

set_option maxRecDepth 4000

/-- A phase whose lines only read has written nothing. -/
theorem calm_reads (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) {p far : Nat} {D L : List Nat}
    (ph : Lockstep.Phase reach c C r p far D L) (pe : p ≤ e) (range : ∀ m ∈ D, b ≤ m ∧ m < p)
    (reads : (D.all fun m => (table.line m).all fun l => !stores l.2) = true) (n : Nat) : Calm (C p) c table 4 n := by
  have := ph.calm S snd pe range (a := table.base + n) (w := 4) (Nat.le_add_right _ _) fun m hm g i line st => by
    have := List.all_eq_true.mp reads m hm
    rw [line, Option.all_some, st] at this
    cases this
  rwa [Nat.add_sub_cancel_left] at this

both

section
variable (H : Shape ℓ) (S : Sweep table c b e C r) (snd : Sound (c := c) written fixed (C b)) (lo : b ≤ l!332)
  (on : ∀ u, On C l!332 u) {K : Task} (I : Start K (C l!332)) {N : Nat}
include H S snd lo on I

/-- **Who gathers the last candidates**: everyone, where the search found none and the scan stops; else nobody. -/
theorem gathers (hi : l!641 ≤ e) {a z : Nat} (small : a < 2 ^ 32) (word : Holds (C l!579).mem (cells c table 4 2048) a)
    (tot : ∀ u, V (C l!432) u r!413 = z) (step : ∀ u, On C l!586 u → V (C l!590) u r!574 = K.i + 1)
    (count : ∀ u : Fin ℓ.nthreads, fixed.val c u 144 = N) (few : N < 2 ^ 32) (more : K.i < N) :
    (a = K.n → (Less K.q z = true ∨ K.i + 1 = N) → ∀ u, On C l!591 u) ∧
      ((a ≠ K.n ∨ Less K.q z = false ∧ K.i + 1 ≠ N) → ∀ p, l!591 ≤ p → p < l!641 → ∀ u, ¬On C p u) := by
  have w := word
  rw [← (S.mem (p := l!579) (q := l!583) (by by_reduction) (by omega) (by omega) (by omega) : (C l!583).mem = _)] at w
  have e1 : ∀ u, V (C l!585) u r!572 = if a = K.n then 0 else 1 := fun u => by
    have h := line% S (on u) l!584 l!585
    rw [(line% S (on u) l!583 l!585).unique w, (I.keep S lo on (q := l!585) (by omega) (by omega) (by omega)).vocab u,
      keep32 small, keep32 I.small] at h
    simpa using h
  have e2 : ∀ u, On C l!586 u → V (C l!590) u r!576 = if Less K.q z = true ∨ K.i + 1 = N then 0 else 1 := fun u on' => by
    have I := I.keep S lo on (q := l!590) (by omega) (by omega) (by omega)
    have h1 := leu_eq (line% S on' l!586 l!590)
    have h2 := line% S on' l!588 l!590
    have h3 := line% S on' l!589 l!590
    rw [S.kept (p := l!432) (q := l!590) (x := r!413) (by by_reduction) (by omega) (by omega) (by omega), tot, I.target] at h1
    rw [step u on', fix% S snd on' 144 l!590, count, keep32 few, keep32 (by omega)] at h2
    rw [h3, h1, h2]
    cases Less K.q z <;> by_cases h : K.i + 1 = N <;> simp [h]
  constructor
  · intro an stop u
    have on' := fall% S (at% S (on u) l!585) l!585 ((e1 u).trans (ite_eq_left an))
    exact fall% S (at% S on' l!590) l!590 ((e2 u on').trans (ite_eq_left stop))
  · intro go p h1 h2 u at_
    by_cases an : a = K.n
    · have on' := fall% S (at% S (on u) l!585) l!585 ((e1 u).trans (ite_eq_left an))
      obtain ⟨g1, g2⟩ := go.resolve_left (not_not.mpr an)
      exact (S.taken (p := l!590) (by omega) (by omega) (at% S on' l!590) (g := some (r!576, true)) (by by_reduction)
        (by rw [act_pos, e2 u on', ite_eq_right (by simp [g1, g2])]; exact one_ne_zero)).2 p (by omega) h2 (by omega) at_
    · exact (S.taken (p := l!585) (by omega) (by omega) (at% S (on u) l!585) (g := some (r!572, true)) (by by_reduction)
        (by rw [act_pos, e1, ite_eq_right an]; exact one_ne_zero)).2 p (by omega) h2 (by omega) at_

/-- **What a half leaves.** -/
theorem outcome (hi : l!643 ≤ e) (calm : ∀ n, Calm (C l!332) c table 4 n)
    (w48 : Holds (C l!332).mem (cells c table 4 2048) K.n) (w52 : Holds (C l!332).mem (cells c table 4 2052) (2 ^ 32 - 1))
    (prev : ∀ u : Fin ℓ.nthreads, Last (row K.P K.n) K.x (share (Finset.range (4096 * K.i)) u (u + 1)) (V (C l!332) u r!287))
    (step : ∀ u, On C l!586 u → V (C l!590) u r!574 = K.i + 1)
    (count : ∀ u : Fin ℓ.nthreads, fixed.val c u 144 = N) (few : N < 2 ^ 32) (more : K.i < N) :
    (∀ u : Fin ℓ.nthreads, Last (row K.P K.n) K.x (share (Finset.range (4096 * (K.i + 1))) u (u + 1)) (V (C l!643) u r!570)) ∧
    let z := chunkSum (row K.P K.n) K.x (K.i + 1)
    (∀ u, V (C l!643) u r!413 = z) ∧
      let W n v := Holds (C l!643).mem (cells c table 4 n) v
      (Less K.q z = false ∧ K.i + 1 ≠ N ∧ W 2048 K.n ∧ W 2052 (2 ^ 32 - 1) ∨
        (Less K.q z = true ∨ K.i + 1 = N) ∧ ∃ a b, W 2048 a ∧ W 2052 b ∧
          (Less K.q z = false ∧ a = K.n ∨ Less K.q z = true ∧
            let f j := Less K.q (running (row K.P K.n) K.x K.i j) && Less K.x (row K.P K.n j)
            (K.n < 2 ^ 31 → First f K.i K.n a) ∧ (a = K.n ∨ a ∈ chunk K.i ∧ f a = true)) ∧
          (a = K.n → Last (row K.P K.n) K.x (Finset.range (4096 * (K.i + 1))) b)) := by
  refine ⟨fun u => ?_, ?_⟩
  · rw [S.kept (p := l!583) (q := l!643) (x := r!570) (by by_reduction) (by omega) (by omega) hi u]
    exact lasts_ H S snd lo on I (by omega) prev u
  obtain ⟨tot, flag⟩ := total H S snd lo on I (by omega)
  generalize chunkSum (row K.P K.n) K.x (K.i + 1) = z at tot flag ⊢
  refine ⟨fun u => (S.kept (by by_reduction) (by omega) (by omega) hi u).trans (tot u), ?_⟩
  have ph := phase579 H snd lo on I S (by omega)
  -- the first word is as the search left it
  have w48' : ∀ {a}, Holds (C l!579).mem (cells c table 4 2048) a → Holds (C l!643).mem (cells c table 4 2048) a :=
    keep H S snd (p := l!579) (by omega) (by omega) hi (by rw [size]; omega)
      (calm_reads S snd ph (by omega) (by simp; omega) (by by_reduction) 2048) (by by_reduction) (by omega)
  -- the second is as it was where nobody gathers
  have w52' : Holds (C l!579).mem (cells c table 4 2052) (2 ^ 32 - 1) → (∀ p, l!591 ≤ p → p < l!641 → ∀ u, ¬On C p u) →
      Holds (C l!643).mem (cells c table 4 2052) (2 ^ 32 - 1) := fun w no => by
    have w := keep H S snd (p := l!579) (q := l!591) (by omega) (by omega) (by omega) (by rw [size]; omega)
      (calm_reads S snd ph (by omega) (by simp; omega) (by by_reduction) 2052) (by by_reduction) (by omega) w
    have ph := ph.on S snd (p := l!591) (by by_reduction) (by omega) (by omega) (by omega)
    rw [show [l!429] ++ table.array_ l!579 l!591 = [l!429, l!583] by by_reduction] at ph
    have q := calm_reads S snd ph (by omega) (by simp; omega) (by by_reduction) 2052
    rw [← S.vacant (p := l!591) (q := l!641) (by omega) (by omega) (by omega) no] at q w
    exact keep H S snd (p := l!641) (by omega) (by omega) hi (by rw [size]; omega) q (by by_reduction) (by omega) w
  have gather := fun {a} (small : a < 2 ^ 32) word => gathers H S snd lo on I (a := a) (by omega) small word tot step count few more
  by_cases pass : Less K.q z = true
  · have on' : ∀ u, On C l!433 u := fun u => fall% S (at% S (on u) l!432) l!432 ((flag u).trans (ite_eq_left pass))
    have hb : Holds (C l!579).mem (cells c table 4 2052) (2 ^ 32 - 1) :=
      keep H S snd (p := l!566) (by omega) (by omega) (by omega) (by rw [size]; omega)
        (S.fresh (p := l!565) (by omega) (by omega) (at% S (on' ⟨0, by have := H.threads; omega⟩) l!565) (by by_reduction) _ _) (by by_reduction) (by omega)
        (waits H S snd lo on (.inr rfl) (by omega) on' (calm 2052) w52)
    obtain ⟨a, ha, first_, or_⟩ := least H S snd lo on I (by omega) on' (calm 2048) w48
    have small : a < 2 ^ 32 := by
      have := I.small; have := I.top
      rcases or_ with rfl | ⟨h, -⟩
      · exact I.small
      · have := (Finset.mem_Ico.mp h).2; omega
    obtain ⟨g1, g2⟩ := gather small ha
    refine .inr ⟨.inl pass, a, ?_⟩
    by_cases an : a = K.n
    · obtain ⟨b, hb, last⟩ := ended H S snd lo on I hi (g1 an (.inl pass)) prev
      exact ⟨b, w48' ha, hb, .inr ⟨pass, first_, or_⟩, fun _ => last⟩
    · exact ⟨_, w48' ha, w52' hb (g2 (.inl an)), .inr ⟨pass, first_, or_⟩, fun h => absurd h an⟩
  have pass : Less K.q z = false := by simpa using pass
  -- nobody searches, and the words stay
  have still := S.vacant (p := l!433) (q := l!579) (by omega) (by omega) (by omega) fun m h1 h2 u =>
    (S.taken (p := l!432) (by omega) (by omega) (at% S (on u) l!432) (g := some (r!414, true)) (by by_reduction)
      (by rw [act_pos, flag, pass]; exact one_ne_zero)).2 m (by omega) h2 (by omega)
  have ha := keep H S snd (p := l!332) (q := l!433) lo (by omega) (by omega) (by rw [size]; omega) (calm 2048) (by by_reduction) (by omega) w48
  have hb := keep H S snd (p := l!332) (q := l!433) lo (by omega) (by omega) (by rw [size]; omega) (calm 2052) (by by_reduction) (by omega) w52
  rw [← still] at ha hb
  obtain ⟨g1, g2⟩ := gather I.small ha
  by_cases last : K.i + 1 = N
  · obtain ⟨b, hb, l⟩ := ended H S snd lo on I hi (g1 rfl (.inr last)) prev
    exact .inr ⟨.inr last, K.n, b, w48' ha, hb, .inl ⟨pass, rfl⟩, fun _ => l⟩
  · exact .inl ⟨pass, last, w48' ha, w52' hb (g2 (.inr ⟨pass, last⟩))⟩

end

both_end

end Lachesis.Sampler
