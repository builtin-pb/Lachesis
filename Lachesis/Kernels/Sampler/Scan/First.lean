import Kernels.Sampler.Scan.Flags

/-! # The first token to pass the target -/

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

/-- **Where the flag turns**: whether a token's flag differs from the token's before it, the thread before telling its last. -/
theorem turned {K : Task} (hi : l!566 ≤ e) (on' : ∀ u, On C l!433 u) {f : Nat → Bool}
    (flags : ∀ u : Fin ℓ.nthreads, let p j := if f (4096 * K.i + 4 * u + j) then 1 else 0
      V (C l!557) u r!542 = p 0 ∧ V (C l!557) u r!546 = p 1 ∧ V (C l!557) u r!549 = p 2 ∧ V (C l!557) u r!552 = p 3) (u : Fin ℓ.nthreads) :
    let p j := if Turns f K.i (4096 * K.i + 4 * u + j) then 1 else 0
    V (C l!566) u r!543 = p 0 ∧ V (C l!566) u r!556 = p 1 ∧ V (C l!566) u r!555 = p 2 ∧ V (C l!566) u r!554 = p 3 := by
  have ht := H.lt u
  have bit : ∀ {b : Bool} {x y : Nat}, x = (if b then 1 else 0) → y = (if x = 0 then 0 else 1) → y = if b then 1 else 0 := by
    intro b x y h1 h2; subst h1 h2; cases b <;> rfl
  obtain ⟨f0, f1, f2, f3⟩ := flags u
  have mv : ∀ {x : Nat}, table.free x l!557 l!566 = true → V (C l!566) u x = V (C l!557) u x := fun h =>
    S.kept h (by omega) (by omega) hi u
  refine ⟨?_, ?_, ?_, ?_⟩
  · have mine := bit f0 (line% S (on' u) l!545 l!557)
    have who := skip% S (on' u) l!561 l!562
    rw [fix% S snd (on' u) r!533 l!561, fixed% fixed c u r!533, r1 H, keep32 (by omega)] at who
    by_cases z : u.val = 0
    · -- the chunk's first token has none before it
      have g : V (C l!561) u r!533 ≠ 0 := fun h => by
        rw [fix% S snd (on' u) r!533 l!561, fixed% fixed c u r!533, r1 H, keep32 (by omega), ite_eq_left z] at h
        cases h
      have same := S.leapt (p := l!561) (t := l!565) (g := some (r!533, true)) (by omega) (at% S (on' u) l!561) (by by_reduction)
        (act_pos.mpr g) (by omega) (by omega) r!543
      have first : 4096 * K.i + 4 * u.val + 0 = 4096 * K.i := by omega
      rw [S.kept (p := l!565) (q := l!566) (by by_reduction) (by omega) (by omega) hi, same,
        S.kept (p := l!557) (q := l!561) (by by_reduction) (by omega) (by omega) (by omega), mine]
      simp only [first, turns_first]
    · have here : On C l!562 u := by rw [who, ite_eq_right z]
      let v : Fin ℓ.nthreads := ⟨u.val - 1, by omega⟩
      have left := bit (flags v).2.2.2 (line% S (on' v) l!555 l!557)
      have put := store% S (on' v) l!556 l!557
      have got := line% S here l!562 l!565
      have place : ∀ w : Fin ℓ.nthreads, V (C l!557) w 154 = 1024 + w := fun w =>
        (fix% S snd (on' w) 154 l!557).trans (r154 H c w)
      rw [place] at put
      rw [S.kept (p := l!557) (q := l!565) (x := 154) (by by_reduction) (by omega) (by omega) (by omega), place] at got
      have same : (C l!562).mem = (C l!558).mem := S.mem (by by_reduction) (by omega) (by omega) (by omega)
      rw [same, show (1024 + u.val + 1023) % 4294967296 - 1024 = (1024 + v.val + 1024) % 4294967296 - 1024 by
        show _ = (1024 + (u.val - 1) + 1024) % 4294967296 - 1024; omega] at got
      have byte := got.unique put
      have cmp := line% S here l!563 l!565
      have new := line% S here l!564 l!566
      have old : V (C l!563) u r!543 = V (C l!557) u r!543 := S.kept (by by_reduction) (by omega) (by omega) (by omega) u
      have prev : 4096 * K.i + 4 * v.val + 3 = 4096 * K.i + 4 * u.val - 1 := by show 4096 * K.i + 4 * (u.val - 1) + 3 = _; omega
      have turn : Turns f K.i (4096 * K.i + 4 * u.val + 0) = (f (4096 * K.i + 4 * u.val + 0) ^^ f (4096 * K.i + 4 * u.val - 1)) := by
        simp [Turns, show 4096 * K.i < 4096 * K.i + 4 * u.val by omega]
      rw [new, S.kept (p := l!565) (q := l!566) (x := r!558) (by by_reduction) (by omega) (by omega) hi, cmp, byte, left, old, mine, prev]
      show _ = if Turns f K.i (4096 * K.i + 4 * u.val + 0) then 1 else 0
      rw [turn]
      cases f (4096 * K.i + 4 * u.val + 0) <;> cases f (4096 * K.i + 4 * u.val - 1) <;> rfl
  · have h : _ = _ := line% S (on' u) l!560 l!566
    rw [mv (x := r!546) (by by_reduction), mv (x := r!542) (by by_reduction)] at h
    refine (xor_flag f1 f0 h).trans ?_
    show _ = if Turns f K.i (4096 * K.i + 4 * u + 0 + 1) then 1 else 0
    rw [turns_next (by omega)]; rfl
  · have h : _ = _ := line% S (on' u) l!559 l!566
    rw [mv (x := r!549) (by by_reduction), mv (x := r!546) (by by_reduction)] at h
    refine (xor_flag f2 f1 h).trans ?_
    show _ = if Turns f K.i (4096 * K.i + 4 * u + 1 + 1) then 1 else 0
    rw [turns_next (by omega)]
  · have h : _ = _ := line% S (on' u) l!558 l!566
    rw [mv (x := r!549) (by by_reduction), mv (x := r!552) (by by_reduction)] at h
    refine (xor_flag f2 f3 h).trans ?_
    show _ = if Turns f K.i (4096 * K.i + 4 * u + 2 + 1) then 1 else 0
    rw [turns_next (by omega), Bool.xor_comm]

/-- The search's word and the scan's last are kept until the minima; only warp 0 stores at the line of its scan. -/
theorem waits {n v : Nat} (which : n = 2048 ∨ n = 2052) (hi : l!566 ≤ e) (on' : ∀ u, On C l!433 u) (calm : Calm (C l!332) c table 4 n)
    (word : Holds (C l!332).mem (cells c table 4 n) v) : Holds (C l!566).mem (cells c table 4 n) v := by
  have := H.threads
  let u₀ : Fin ℓ.nthreads := ⟨0, by omega⟩
  rcases which with rfl | rfl
  all_goals
    have w1 := keep H S snd (p := l!332) (q := l!486) lo (by omega) (by omega) (by rw [size]; omega) calm (by by_reduction) (by omega) word
    have w2 := S.keeps (p := l!486) (q := l!536) (by omega) (by omega) (by omega) (S.fresh (p := l!485) (by omega) (by omega) (at% S (on' u₀) l!485)
      (by by_reduction) _ _) (fun m hm u h => by
        rw [show table.between l!486 l!536 = [l!533] from by by_reduction, List.mem_singleton] at hm
        subst hm
        have := (on487 H S snd lo on (by omega) on' u).mp ((skip% S (on' u) l!486 l!487).mpr ((skip% S (on' u) l!486 l!533).mp h))
        intro _
        change arg (C l!533) u (.disp 153 32 0) + 4 ≤ _ ∨ _ ≤ arg (C l!533) u (.disp 153 32 0)
        rw [arg_disp le_rfl, fix% S snd h 153 l!533, r153 H, show table.base = 1024 from rfl]
        simp; omega) w1
    exact keep H S snd (p := l!536) (q := l!566) (by omega) (by omega) (by omega) (by rw [size]; omega)
      (S.fresh (p := l!535) (by omega) (by omega) (at% S (on' u₀) l!535) (by by_reduction) _ _) (by by_reduction) (by omega) w2

/-- **The first token to pass**: the word that held the vocabulary's size holds it, where there is one. -/
theorem least {K : Task} (I : Start K (C l!332)) (hi : l!579 ≤ e) (on' : ∀ u, On C l!433 u) (calm : Calm (C l!332) c table 4 2048)
    (word : Holds (C l!332).mem (cells c table 4 2048) K.n) : ∃ a, Holds (C l!579).mem (cells c table 4 2048) a ∧
      let f j := Less K.q (running (row K.P K.n) K.x K.i j) && Less K.x (row K.P K.n j)
      (K.n < 2 ^ 31 → First f K.i K.n a) ∧ (a = K.n ∨ a ∈ chunk K.i ∧ f a = true) := by
  have n := H.threads
  have flags := passing H S snd lo on I (by omega) on'
  have turns := turned H S snd lo on (K := K) (by omega) on' (f := fun j => Less K.q (running (row K.P K.n) K.x K.i j) && Less K.x (row K.P K.n j)) flags
  have start := waits H S snd lo on (.inl rfl) (by omega) on' calm word
  obtain ⟨a, ha, below, all, some'⟩ := (least% S (on' ⟨0, by omega⟩) l!566 l!579) start
  -- who takes part in each minimum
  have bit : ∀ {b : Bool} {x y : Nat}, x = (if b then 1 else 0) → (y = if x % 65536 = 0 then 1 else 0) → (y = 0 ↔ b = true) := by
    intro b x y h1 h2; subst h1 h2; cases b <;> simp
  have bit' : ∀ {b : Bool} {x y : Nat}, x = (if b then 1 else 0) → (y = 1 - x % 2) → (y = 0 ↔ b = true) := by
    intro b x y h1 h2; subst h1 h2; cases b <;> simp
  have hit : ∀ u : Fin ℓ.nthreads, _ := fun u => And.intro
    ((skip% S (on' u) l!567 l!568).trans (bit (turns u).1 (line% S (on' u) l!566 l!566)))
    (And.intro ((skip% S (on' u) l!570 l!571).trans (bit' (turns u).2.1 (line% S (on' u) l!569 l!566)))
      (And.intro ((skip% S (on' u) l!573 l!574).trans (bit' (turns u).2.2.1 (line% S (on' u) l!572 l!566)))
        ((skip% S (on' u) l!576 l!577).trans (bit' (turns u).2.2.2 (line% S (on' u) l!575 l!566)))))
  have ids : ∀ u : Fin ℓ.nthreads, V (C l!579) u r!291 = 4096 * K.i + 4 * u ∧ V (C l!579) u r!310 = 4096 * K.i + 4 * u + 1 ∧
      V (C l!579) u r!316 = 4096 * K.i + 4 * u + 2 ∧ V (C l!579) u r!322 = 4096 * K.i + 4 * u + 3 := fun u => by
    have ht := H.lt u
    have top := I.top
    have t0 := (I.keep S lo on (q := l!579) (by omega) (by omega) hi).token u
    have t1 := line% S (on u) l!341 l!579
    have t2 := line% S (on u) l!347 l!579
    have t3 := line% S (on u) l!353 l!579
    rw [t0, keep32 (by omega)] at t1 t2 t3
    exact ⟨t0, t1, t2, t3⟩
  refine ⟨a, ha, first I.small I.more (fun j h => lt_of_less I.pos (Bool.and_eq_true_iff.mp h).2) below (fun j hj turn => ?_) ?_⟩
  · have hj := Finset.mem_Ico.mp hj
    let u : Fin ℓ.nthreads := ⟨j / 4 % 1024, by omega⟩
    have e : j = 4096 * K.i + 4 * u.val + j % 4 := by show j = 4096 * K.i + 4 * (j / 4 % 1024) + j % 4; omega
    obtain ⟨h0, h1, h2, h3⟩ := hit u
    obtain ⟨i0, i1, i2, i3⟩ := ids u
    obtain ⟨a0, a1, a2, a3⟩ := all
    have k : j % 4 < 4 := by omega
    rw [e] at turn ⊢
    generalize j % 4 = m at k turn
    interval_cases m
    · exact i0 ▸ a0 u (h0.mpr turn)
    · exact i1 ▸ a1 u (h1.mpr turn)
    · exact i2 ▸ a2 u (h2.mpr turn)
    · exact i3 ▸ a3 u (h3.mpr turn)
  · have top := I.top
    refine some'.imp id fun h => ?_
    rcases h with ⟨u, h, rfl⟩ | ⟨u, h, rfl⟩ | ⟨u, h, rfl⟩ | ⟨u, h, rfl⟩ <;> obtain ⟨i0, i1, i2, i3⟩ := ids u <;> have ht := H.lt u
    · rw [i0, keep32 (by omega)]; exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (hit u).1.mp h⟩
    · rw [i1, keep32 (by omega)]; exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (hit u).2.1.mp h⟩
    · rw [i2, keep32 (by omega)]; exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (hit u).2.2.1.mp h⟩
    · rw [i3, keep32 (by omega)]; exact ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, (hit u).2.2.2.mp h⟩

end

both_end

end Lachesis.Sampler
