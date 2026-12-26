import Kernels.Sampler.Pick

/-! # The verdict on the drawn token: write it, or draw from a narrower interval (lines 1478 to 1503) -/
namespace Lachesis.Sampler
open text (program decoded)
open Front
open Lockstep.Read hiding operands
open Lockstep hiding arg
open Sampling hiding V

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {Says : Option Nat → Prop} {t low high q g n x : Nat} {C0 : Cfg ℓ.nthreads}

set_option maxRecDepth 8000

/-- **The way out with a token** (lines 1495 to 1504): thread 0 stores it and its flag. -/
theorem finish (K : Known ℓ c) (O : Outlets ℓ c) (here : ∀ u, (C0.st u).pc = 1495) (snd : Sound (c := c) written fixed C0) (legal : Legal ℓ c C0)
    (token : ∀ u, V C0 u 994 = x) (small : x < 2 ^ 32)
    (sampled : voc ℓ < 2 ^ 31 → Says (some x)) :
    Wins program c (End ℓ c Says) (1 + (1504 - 1495)) C0 := by
  have H := K.shape
  -- thread 0 alone comes past the branch at 1497
  have only : ∀ {C r e p}, C 1495 = C0 → 1498 ≤ p → p < 1504 → p ≤ e → table.inner 1498 p = true → Sweep table c 1495 e C r →
      ∀ u : Fin ℓ.nthreads, On C p u ↔ u.val = 0 := by
    intro C r e p h0 h1 h2 he inn S u
    have on : On C 1495 u := by rw [On, h0]; exact here u
    have := H.lt u
    have flag := line% S on 1495 1497 [(fix% S (h0 ▸ snd) on 22 1497).trans (fixed% fixed c u 22)]
    rw [r1 H] at flag
    rw [S.skip (p := 1497) (q := p) (by omega) (at% S on 1497) (g := some (1573, true)) (t := 1504) rfl (by omega) h2 he inn, act_pos, flag]
    split_ifs <;> omega
  have lines : globals 1495 1504 = [1501, 1503] := by by_reduction
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (here u).ge) snd
    (fun C r h0 p hp S snd' ⟨u, on'⟩ => ?_) fun C r h0 S snd' => ?_
  · have on (u) : On C 1495 u := by rw [On, h0]; exact here u
    have snd0 : Sound (c := c) written fixed (C 1495) := h0 ▸ snd
    rw [show table.busy 1495 1504 = [1496, 1501, 1503] from by by_reduction] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact can_bar H.flat snd'.good rfl fun u => at% S (on u) 1496
    · exact can_out K O S snd' (S.bar (p := 1496) (by omega) (by omega) (at% S (on u) 1496) rfl).2.2 (s := 1497) (by omega) (by omega) (by by_reduction)
        (line := rfl) (fun v hv => (only h0 (by omega) (by omega) le_rfl (by by_reduction) S v).mp hv)
        (fun v hv => .inl ⟨(out_at K O S snd0 (by omega) le_rfl (by rw [size]; omega) hv (by by_reduction)).1 (.inr rfl), rfl⟩)
        fun m hm => by rw [show globals 1497 1501 = [] from by by_reduction] at hm; cases hm
    · exact can_out K O S snd' (S.bar (p := 1496) (by omega) (by omega) (at% S (on u) 1496) rfl).2.2 (s := 1497) (by omega) (by omega) (by by_reduction)
        (line := rfl) (fun v hv => (only h0 (by omega) (by omega) le_rfl (by by_reduction) S v).mp hv)
        (fun v hv => .inr ⟨(out_at K O S snd0 (by omega) le_rfl (by rw [size]; omega) hv (by by_reduction)).2 (.inr rfl), rfl⟩)
        fun m hm v hv => by
          rw [show globals 1497 1503 = [1501] from by by_reduction, List.mem_singleton] at hm
          subst hm
          exact ⟨_, _, _, _, _, rfl, by omega, .inl ⟨(out_at K O S snd0 (by omega) (by omega) (by rw [size]; omega) hv (by by_reduction)).1 (.inr rfl), rfl⟩⟩
  have on (u) : On C 1495 u := by rw [On, h0]; exact here u
  have snd0 : Sound (c := c) written fixed (C 1495) := h0 ▸ snd
  refine leave H (fun u => at% S (on u) 1504) snd' (end_of H O S (by omega) (h0 ▸ legal) (s := some x) lines (lT := rfl) (lV := rfl) (by omega) (by omega)
    (fun u => only h0 (by omega) (by omega) (by omega) (by by_reduction) S u) (fun u => only h0 (by omega) (by omega) (by omega) (by by_reduction) S u)
    (fun u hu => (out_at K O S snd0 (by omega) (by omega) (by rw [size]; omega) hu (by by_reduction)).1 (.inr rfl))
    (fun u hu => (out_at K O S snd0 (by omega) (by omega) (by rw [size]; omega) hu (by by_reduction)).2 (.inr rfl))
    (fun u _ => ?_) (fun _ _ => rfl) sampled)
  rw [arg_reg, kept% S (h0 ▸ token u) 1501]
  exact Nat.mod_eq_of_lt small

open Classical in
/-- The kernel's two tests of a token: fewer than `k` above it, weighing less than `p`. -/
theorem kept_flag {P : Nat → Nat} {n k p y w j k' f f' z : Nat} (hj : j = (above P y n).length) (lj : j < 2 ^ 32) (hk : k' = k) (lk : k < 2 ^ 32)
    (h : f = if j % 4294967296 < k' % 4294967296 then 1 else 0) (h' : f' = if Less w p = true then 1 else 0) (hz : z = (f &&& f') % 2) :
    z = if Kept P n k p y w then 1 else 0 := by
  rw [hk, Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := k) (by omega), hj] at h
  rw [hz, h, h']
  unfold Kept
  split_ifs <;> simp_all

/-- **The verdict.** Kept, or with no narrower interval left, the token is written; else the next round begins. -/
theorem verdict (K : Known ℓ c) (O : Outlets ℓ c) {m cnt mid m' cnt' : Nat} (W : Weighed ℓ c t low high q g x m cnt mid m' cnt' C0)
    (last : (Kept (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) m ∨
        ¬Kept (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) m ∧
          let r := narrowed (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) high m mid m'
          ¬Less r.1 r.2.1) → voc ℓ < 2 ^ 31 →
      Says (some x))
    (again : let r := narrowed (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) high m mid m'
      ¬Kept (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) m → Less r.1 r.2.1 →
        ∀ C', Round ℓ c (t + 1) r.1 r.2.1 r.2.2 C' → Wins program c (End ℓ c Says) n C') :
    Wins program c (End ℓ c Says) (n + 10 + 1 + (1494 - 1478)) C0 := by
  have H := K.shape
  have small : x < 2 ^ 32 := W.lt.trans K.inputs.small
  obtain ⟨w1, w2, w3, w4⟩ := W.words
  have on {C : Nat → Cfg ℓ.nthreads} (h0 : C 1478 = C0) (u) : On C 1478 u := by rw [On, h0]; exact W.here u
  have word : ∀ {C r e p a v}, C 1478 = C0 → Sweep table c 1478 e C r → 1478 ≤ p → p ≤ e → p ≤ 1494 → Word ℓ c C0 a v → Holds (C p).mem (cells c table 4 a) v :=
    fun h0 S h1 h2 h3 w => by
      rw [S.mem (p := 1478) (Table.open_iff.mpr fun a m lo => (Table.open_iff.mp (by by_reduction : table.open_ 1478 1494 = true) a m lo).trans' h3) le_rfl h1 h2, h0]
      exact w
  have one : ∀ {D : Cfg ℓ.nthreads} {f : Nat → Nat} {n a : Nat}, n = 1024 + a → (∃ v, Holds D.mem (cells c table 4 a) v) →
      ∀ i < 1, ∃ v, Holds D.mem (cells c table 4 (valueOf f (.shared n) - 1024 + i * 4)) v := by
    rintro D f n a rfl h i hi
    obtain rfl : i = 0 := by omega
    rwa [value_shared, Nat.add_sub_cancel_left, Nat.zero_mul]
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (W.here u).ge) W.sound
    (fun C r h0 p hp S snd ⟨u, on'⟩ => ?_) fun C r h0 S snd => ?_
  · have snd0 : Sound (c := c) written fixed (C 1478) := h0 ▸ W.sound
    have ph : ∀ far, Lockstep.Phase reach c C r 1478 far [] [185] := fun far => Clear.phase (h0 ▸ W.clear far)
    rw [show table.busy 1478 1494 = [1478, 1479, 1484, 1485] from by by_reduction] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact can_load H S snd0 (by omega) (by rw [size]; omega) (ph 65536) rfl (line := rfl) rfl rfl rfl rfl fun _ _ =>
        one (a := 2060) rfl ⟨_, word h0 S le_rfl le_rfl (by omega) w1⟩
    · exact can_load H S snd0 (by omega) (by rw [size]; omega) ((ph 65536).on S snd0 (p := 1479) (by by_reduction) le_rfl (by omega) le_rfl) (by by_reduction)
        (line := rfl) rfl rfl (by by_reduction) rfl fun _ _ => one (a := 2064) rfl ⟨_, word h0 S (by omega) le_rfl (by omega) w2⟩
    · exact can_load H S snd0 (by omega) (by rw [size]; omega) ((ph 65536).on S snd0 (p := 1484) (by by_reduction) le_rfl (by omega) le_rfl) (by by_reduction)
        (line := rfl) rfl rfl (by by_reduction) rfl fun _ _ => one (a := 2068) rfl ⟨_, word h0 S (by omega) le_rfl (by omega) w3⟩
    · exact can_load H S snd0 (by omega) (by rw [size]; omega) ((ph 65536).on S snd0 (p := 1485) (by by_reduction) le_rfl (by omega) le_rfl) (by by_reduction)
        (line := rfl) rfl rfl (by by_reduction) rfl fun _ _ => one (a := 2072) rfl ⟨_, word h0 S (by omega) le_rfl (by omega) w4⟩
  have on := on h0
  have snd0 : Sound (c := c) written fixed (C 1478) := h0 ▸ W.sound
  have legal : Legal ℓ c (C 1494) := Legal.on S (h0 ▸ W.legal) (by omega) le_rfl fun m hm => by
    rw [show globals 1478 1494 = [] from by by_reduction] at hm; cases hm
  have back : ∀ {x : Nat}, table.free x 1478 1494 = true → ∀ u, V (C 1494) u x = V C0 u x := fun h u => by
    rw [S.kept h le_rfl (by omega) le_rfl u, h0]
  have few := K.inputs.bounded
  classical
  have flag (u) : V (C 1483) u 1566 = if Kept (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) m then 1 else 0 := by
    have a1 := (line% S (on u) 1478 1483).unique (word h0 S (by omega) (by omega) (by omega) w1)
    have a2 := (line% S (on u) 1479 1483).unique (word h0 S (by omega) (by omega) (by omega) w2)
    exact kept_flag W.count w2.1 (kept% S (h0 ▸ W.k u) 1483) few (line% S (on u) 1480 1483 [a2]) (line% S (on u) 1481 1483 [a1, h0 ▸ W.p u])
      (line% S (on u) 1482 1483)
  by_cases kept : Kept (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) m
  · -- the token is kept
    refine (finish K O (x := x) (fun u => ?_) snd legal (fun u => (back (by by_reduction) u).trans (W.token u)) small (last (.inl kept))).mono (by omega)
    have go := (S.branch (p := 1483) (by omega) (by omega) (at% S (on u) 1483) (g := some (1566, true)) (t := 1495) rfl).1 (by simp [flag, kept])
    rw [S.wait (p := 1484) (by omega) (by omega) le_rfl (by rw [go]; omega), go]
  have on' (u) : On C 1484 u := fall% S (on u) 1483 ((flag u).trans (ite_eq_right kept))
  let r := narrowed (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) (prb ℓ c x) high m mid m'
  have regs (u) : V (C 1494) u 176 = r.1 ∧ V (C 1494) u 178 = r.2.1 ∧ V (C 1494) u 174 = r.2.2 := by
    have a1 := (line% S (on' u) 1484 1494).unique (word h0 S (by omega) (by omega) (by omega) w3)
    have a2 := (line% S (on' u) 1485 1494).unique (word h0 S (by omega) (by omega) (by omega) w4)
    have a0 := (line% S (on u) 1478 1494).unique (word h0 S (by omega) (by omega) (by omega) w1)
    have f := kept_flag W.count' w4.1 ((back (by by_reduction) u).trans (W.k u)) few (line% S (on' u) 1486 1494 [a2]) (line% S (on' u) 1487 1494 [a1, h0 ▸ W.p u])
      (line% S (on' u) 1488 1494)
    rw [line% S (on' u) 1489 1494 [f, h0 ▸ W.prob u, h0 ▸ W.middle u], line% S (on' u) 1490 1494 [f, a1, a0],
      line% S (on' u) 1491 1494 [f, h0 ▸ W.isHigh u, h0 ▸ W.middle u]]
    change _ ∧ _ ∧ _
    unfold r narrowed
    by_cases h : Kept (prb ℓ c) (voc ℓ) (topK ℓ program c) (topP ℓ program c) mid m' <;> simp [h]
  have token (u) : V (C 1494) u 994 = x := (back (by by_reduction) u).trans (W.token u)
  refine Wins.turn (p := 1494) (t := 185) H.flat snd (g := some (1572, true)) rfl (fun u => at% S (on' u) 1494) fun C' T snd' => ?_
  have less (u) : V (C 1494) u 1572 = if Less r.1 r.2.1 = true then 1 else 0 := line% S (on' u) 1492 1494 [(regs u).1, (regs u).2.1]
  have legal' : Legal ℓ c C' := fun u fp k hs => legal u fp k ((T.seen u fp k).mp hs)
  by_cases narrower : Less r.1 r.2.1 = true
  · -- the next round
    refine (again kept narrower C' {
      sound := snd'
      legal := legal'
      k := fun u => (T.regs u _).trans ((back (by by_reduction) u).trans (W.k u))
      p := fun u => (T.regs u _).trans ((back (by by_reduction) u).trans (W.p u))
      keys := fun u => by
        simp only [T.regs]
        rw [back (x := 33) (by by_reduction), back (x := 35) (by by_reduction), back (x := 52) (by by_reduction), back (x := 53) (by by_reduction),
          back (x := 54) (by by_reduction), back (x := 55) (by by_reduction)]
        exact W.keys u
      place := fun u => (T.regs u _).trans ((back (by by_reduction) u).trans (W.place u))
      here := fun u => T.taken u (by simp [less, narrower])
      clear := ⟨_, (clear_reads (far := 2060) (far' := 65536) (p := 1494) (D := [1478, 1479, 1484, 1485]) S le_rfl rfl (by omega)
        ((Clear.phase (h0 ▸ W.clear 65536)).on S snd0 (by by_reduction) le_rfl (by omega) le_rfl) (by by_reduction)).turn T⟩
      isLow := fun u => (T.regs u _).trans (regs u).1
      isHigh := fun u => (T.regs u _).trans (regs u).2.1
      isQ := fun u => (T.regs u _).trans (regs u).2.2
      drawn := fun u => by
        simp only [T.regs]
        rw [line% S (on' u) 1493 1494, back (x := 179) (by by_reduction), back (x := 170) (by by_reduction), back (x := 171) (by by_reduction),
          back (x := 166) (by by_reduction), back (x := 172) (by by_reduction), back (x := 38) (by by_reduction), back (x := 40) (by by_reduction),
          back (x := 177) (by by_reduction), back (x := 175) (by by_reduction)]
        exact W.next u }).mono (by omega)
  · exact (finish K O (x := x) (fun u => T.fell u (by simp [less, narrower])) snd' legal' (fun u => (T.regs u _).trans (token u)) small
      (last (.inr ⟨kept, narrower⟩))).mono (by omega)

end Lachesis.Sampler
