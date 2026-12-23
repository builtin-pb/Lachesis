import Proofs.Snapshot.Sampling.Count.Chunk

/-!
# The drawn token's weighing: every thread's share

The row is read a second time, whole, with two thresholds: the drawn token's probability and the midpoint of it and `high`.
Each thread adds up the weight and the number of its own tokens above either (`Holding`), two chunks a pass (lines 1011 to 1148),
an odd last one apart (1153 to 1220).
-/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc} {b e : Nat}

variable (ℓ c) in
/-- **While the row is read again**, the chunks below `i` read. -/
structure Weighing (t low high q g x mid i : Nat) (C : Cfg ℓ.nthreads) : Prop extends Held ℓ c t low high q g C where
  clear : ∃ L, Clear ℓ c 2048 L C
  token : ∀ u, V C u 994 = x
  prob : ∀ u, V C u 1007 = prb ℓ c x
  middle : ∀ u, V C u 1010 = mid
  sums : ∀ u : Fin ℓ.nthreads, Holding ℓ c (prb ℓ c x) mid i u (V C u 1011) (V C u 1012) (V C u 1014) (V C u 1013)

variable (ℓ c) in
/-- At the loop's head with the chunks below `i` read. -/
structure Looping (i : Nat) (C : Cfg ℓ.nthreads) : Prop where
  here : ∀ u, (C.st u).pc = 1011
  upto : ∀ u, V C u 1016 = i
  token : ∀ u : Fin ℓ.nthreads, V C u 1017 = 4096 * i + 4 * u + 4099
  left : ∀ u, V C u 1018 = (2 ^ 32 + i - 2 * (chunks ℓ / 2)) % 2 ^ 32

/-- The even number at most `n`, as the kernel masks it. -/
theorem pairs {n : Nat} (h : n < 2 ^ 20) : n &&& 1048574 = 2 * (n / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 1048574 = 2 ^ 1 * (2 ^ 19 - 1) from rfl, show 2 * (n / 2) = 2 ^ 1 * (n / 2) from rfl,
    Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · simp
  rw [Nat.testBit_div_two, Nat.sub_add_cancel pos]
  by_cases lt : i < 20
  · simp [show i - 1 < 19 by omega, Bool.and_comm]
  · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))]; simp

/-- Register 162 is the loop's count, down from 0. -/
theorem r162 (K : Known ℓ c) (u : Fin ℓ.nthreads) : fixed.val c u 162 = (2 ^ 32 - 2 * (chunks ℓ / 2)) % 2 ^ 32 := by
  have h : (fixed.val c u 11 + 4095) % 4294967296 % 4294967296 / 4096 = chunks ℓ := by rw [r11 K.shape, Nat.mod_mod]; rfl
  have lt : chunks ℓ < 2 ^ 20 := by omega
  rw [fixed% fixed c u 162, h, pairs lt]
  unfold ofInt; omega

variable {t low high q g x : Nat}

/-- **The opening**: the token's probability and the midpoint, and the sums at nothing. -/
theorem opening (K : Known ℓ c) {Q : Cfg ℓ.nthreads → Prop} {n : Nat} {C0 : Cfg ℓ.nthreads} (P : Pivot ℓ c t low high q g x C0) (I : Span low high q)
    (rest : ∀ C mid, Midpoint (prb ℓ c x) high mid → Pos mid → Weighing ℓ c t low high q g x mid 0 C →
      (2 ≤ chunks ℓ ∧ Looping ℓ 0 C ∨ chunks ℓ = 1 ∧ ∀ u, (C.st u).pc = 1153 ∧ V C u 1016 = 0) → Wins program c Q n C) : Wins program c Q (n + (1011 - 986)) C0 := by
  have H := K.shape
  have small : voc ℓ < 2 ^ 32 := K.inputs.small
  have some_ := P.read
  have few : chunks ℓ < 2 ^ 20 := by unfold chunks; omega
  have xlt := P.lt
  -- where the probability lies
  have here : ∀ {e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}, C 986 = C0 → 991 ≤ e →
      Sweep table c 986 e C r → ∀ u, On C 991 u ∧ Reads ℓ c (Lockstep.arg (C 991) u (.disp 1006 64 0)) 4 1 fun _ => prb ℓ c x := by
    intro e C r h0 he S u
    have on : On C 986 u := by rw [On, h0]; exact P.here u
    have on' := at% S on 991
    have a1 := line% S on 987 991 [h0 ▸ P.token u]
    have a2 := line% S on 988 991 [h0 ▸ P.place u]
    have a3 := line% S on 989 991
    have a4 := line% S on 990 991
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at a1
    rw [a1] at a2
    rw [fix% S (h0 ▸ P.sound) on 20 991, fixed% fixed c u 20, r3 H, a3, a2] at a4
    have h := K.inputs.place x xlt
    have ad := K.address xlt a4
    refine ⟨on', ?_⟩
    rw [arg_disp le_rfl, ad]
    convert K.inputs.probs1 x xlt using 1
    exact Nat.mod_eq_of_lt (by change _ + 4 * (voc ℓ * _ + x) + 4 ≤ _ at h; simp; omega)
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (P.here u).ge) P.sound
    (fun C r h0 p hp S snd on => ?_) fun C r h0 S snd => ?_
  · rw [show table.busy 986 1011 = [991] from by by_reduction, List.mem_singleton] at hp
    subst hp
    exact can_read K snd (line := rfl) fun u _ => ⟨_, (here h0 le_rfl S u).2⟩
  have on : ∀ u, On C 986 u := fun u => by rw [On, h0]; exact P.here u
  have snd0 : Sound (c := c) written fixed (C 986) := h0 ▸ P.sound
  have legal : Legal ℓ c (C 1011) := Legal.on S (h0 ▸ P.legal) (by omega) le_rfl fun m hm u on' g i line act fp k tc => by
    rw [show globals 986 1011 = [991] from by by_reduction, List.mem_singleton] at hm
    subst hm
    cases line.symm.trans (show table.line 991 = _ from rfl)
    exact read_given (here h0 (by omega) S u).2 tc
  -- how many chunks there are, at the two branches
  have fix : ∀ p x, 986 ≤ p → p ≤ 1011 → ∀ u, On C p u → fixed.set.testBit x = true → (written.known p).testBit x = true →
      V (C p) u x = fixed.val c u x := fun p x lo hi u on f k => (S.sound snd0 lo hi).value on (by rw [size]; omega) f k
  have fell : ∀ u, On C 1000 u := fun u => fall% S (on u) 999 (show V (C 999) u 1002 = 0 by
    rw [fix 999 1002 (by omega) (by omega) u (at% S (on u) 999) (by by_reduction) (by by_reduction), fixed% fixed c u 1002,
      show (fixed.val c u 11 + 4095) % 4294967296 % 4294967296 / 4096 = chunks ℓ by rw [r11 H, Nat.mod_mod]; rfl,
      Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)])
  have two : ∀ u, V (C 1006) u 1015 = if chunks ℓ = 1 then 1 else 0 := fun u => by
    rw [fix 1006 1015 (by omega) (by omega) u (at% S (fell u) 1006) (by by_reduction) (by by_reduction), fixed% fixed c u 1015,
      show (fixed.val c u 11 + 4095) % 4294967296 % 4294967296 / 4096 = chunks ℓ by rw [r11 H, Nat.mod_mod]; rfl,
      Nat.mod_eq_of_lt (a := chunks ℓ) (by omega)]
    norm_cast
  have none_ : ∀ u, V (C 1006) u 1011 = 0 ∧ V (C 1006) u 1012 = 0 ∧ V (C 1006) u 1014 = 0 ∧ V (C 1006) u 1013 = 0 ∧ V (C 1006) u 1016 = 0 := fun u => by
    have a1 := line% S (fell u) 1001 1006
    have a2 := line% S (fell u) 1002 1006
    have a3 := line% S (fell u) 1003 1006
    have a4 := line% S (fell u) 1004 1006
    have a5 := line% S (fell u) 1005 1006
    exact ⟨a4.trans a1, a5.trans a2, a1, a3.trans a2, a2⟩
  -- the probability and the midpoint
  have prob' : ∀ u, V (C 1011) u 1007 = prb ℓ c x := fun u => by
    obtain ⟨at_, R⟩ := here h0 (by omega) S u
    rw [S.kept (p := 992) (x := 1007) (by by_reduction) (by omega) (by omega) le_rfl u]
    exact read_eq K S snd0 (by omega) (by omega) at_ (line := rfl) trivial R (1007, 0) (by simp)
  obtain ⟨posx, lowx⟩ := less_pos I.posLow (K.probs x) P.candidate
  obtain ⟨mid, only, posm, -⟩ := midpoint posx I.posHigh (by unfold Pos at posx; omega) (by have := I.open_; have := I.posHigh; unfold Pos at this; omega)
  have half : ∀ u, V (C 1011) u 1010 = mid := fun u => by
    have a1 := line% S (on u) 992 1011 [prob' u, h0 ▸ P.isHigh u]
    have a2 := line% S (on u) 993 1011
    have a3 := line% S (on u) 994 1011
    rw [a2] at a3
    exact (only _).mp (midpoint_of_gives a1 a3)
  have weighing : (∀ u, V (C 1011) u 1011 = 0 ∧ V (C 1011) u 1012 = 0 ∧ V (C 1011) u 1014 = 0 ∧ V (C 1011) u 1013 = 0 ∧ V (C 1011) u 1016 = 0) →
      Weighing ℓ c t low high q g x mid 0 (C 1011) := fun zero => by
    obtain ⟨L, cl⟩ := P.clear
    exact { Held.on S (by omega) (h0 ▸ P.toHeld) legal (by by_reduction) with
      clear := ⟨L, Clear.on S (by omega) snd0 (h0 ▸ cl) (by by_reduction) (by by_reduction)⟩
      token := fun u => kept% S (h0 ▸ P.token u) 1011
      prob := prob'
      middle := half
      sums := fun u => by
        obtain ⟨z1, z2, z3, z4, -⟩ := zero u
        unfold Holding
        rw [z1, z2, z3, z4, show share (Finset.range (4096 * 0)) u (u + 1) = ∅ from rfl]
        exact ⟨⟨rfl, .empty⟩, rfl, .empty⟩ }
  by_cases one : chunks ℓ = 1
  · have stay : ∀ u, (C 1011).st u = (C 1007).st u ∧ ((C 1007).st u).pc = 1153 := fun u => by
      have go := (S.branch (p := 1006) (by omega) (by omega) (at% S (fell u) 1006) rfl).1 (by rw [act_pos, two u, ite_eq_left one]; exact one_ne_zero)
      exact ⟨S.wait (by omega) (by omega) le_rfl (by rw [go]; omega), go⟩
    refine rest _ mid ((only mid).mpr rfl) posm (weighing fun u => ?_) (.inr ⟨one, fun u => ⟨(congrArg TState.pc (stay u).1).trans (stay u).2, ?_⟩⟩)
    all_goals
      have k : ∀ x, table.free x 1006 1007 = true → V (C 1011) u x = V (C 1006) u x := fun x f => by
        rw [V, (stay u).1, ← V]; exact S.kept f (by omega) (by omega) (by omega) u
    · rw [k 1011 (by by_reduction), k 1012 (by by_reduction), k 1014 (by by_reduction), k 1013 (by by_reduction), k 1016 (by by_reduction)]
      exact none_ u
    · rw [k 1016 (by by_reduction)]; exact (none_ u).2.2.2.2
  have in_ : ∀ u, On C 1007 u := fun u => fall% S (fell u) 1006 (show V (C 1006) u 1015 = 0 by rw [two u, ite_eq_right one])
  have still : ∀ u, V (C 1011) u 1011 = 0 ∧ V (C 1011) u 1012 = 0 ∧ V (C 1011) u 1014 = 0 ∧ V (C 1011) u 1013 = 0 ∧ V (C 1011) u 1016 = 0 := fun u => by
    obtain ⟨z1, z2, z3, z4, z5⟩ := none_ u
    exact ⟨kept% S z1 1011, kept% S z2 1011, line% S (in_ u) 1008 1011,
      kept% S z4 1011, line% S (in_ u) 1009 1011⟩
  refine rest _ mid ((only mid).mpr rfl) posm (weighing still) (.inl ⟨by omega, fun u => at% S (in_ u) 1011, fun u => (still u).2.2.2.2, fun u => ?_, fun u => ?_⟩)
  · have a := line% S (in_ u) 1007 1011
    have := H.lt u
    rw [fix 1011 145 (by omega) le_rfl u (at% S (in_ u) 1011) (by by_reduction) (by by_reduction), r145 K] at a
    omega
  · have a := line% S (in_ u) 1010 1011
    rw [fix 1011 162 (by omega) le_rfl u (at% S (in_ u) 1011) (by by_reduction) (by by_reduction), r162 K] at a
    exact a

variable {mid i n : Nat} {Q : Cfg ℓ.nthreads → Prop} {C0 : Cfg ℓ.nthreads}

/-- **A pass of the loop** reads two chunks, and goes round while there are two more. -/
theorem pass (K : Known ℓ c) (px : Pos (prb ℓ c x)) (pm : Pos mid) (even : i % 2 = 0) (more : i + 2 ≤ chunks ℓ)
    (W : Weighing ℓ c t low high q g x mid i C0) (A : Looping ℓ i C0)
    (rest : ∀ C, Weighing ℓ c t low high q g x mid (i + 2) C →
      (i + 4 ≤ chunks ℓ ∧ Looping ℓ (i + 2) C ∨ chunks ℓ < i + 4 ∧ ∀ u, (C.st u).pc = 1149 ∧ V C u 1016 = i + 2) → Wins program c Q n C) :
    Wins program c Q (n + 1 + (1148 - 1011)) C0 := by
  have H := K.shape
  have few : chunks ℓ < 2 ^ 20 := by unfold chunks; have := K.inputs.small; omega
  have voc0 : ∀ u, V C0 u 11 = voc ℓ := fun u => by
    rw [W.sound.value (x := 11) (A.here u) (by rw [size]; omega) (by by_reduction) (by by_reduction), r11 H]; rfl
  have reads : ∀ {e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}, C 1011 = C0 → Sweep table c 1011 e C r → ∀ u,
      (1023 ≤ e → On C 1023 u → Reads ℓ c (Lockstep.arg (C 1023) u (.disp 1029 64 0)) 4 4 fun k => prb ℓ c (4096 * i + 4 * u + k)) ∧
      (1089 ≤ e → On C 1089 u → Reads ℓ c (Lockstep.arg (C 1089) u (.disp 1093 64 0)) 4 4 fun k => prb ℓ c (4096 * (i + 1) + 4 * u + k)) := by
    intro e C r h0 S u
    have lt := H.lt u
    subst h0
    have on : On C 1011 u := A.here u
    refine ⟨fun hi here => ?_, fun hi here => ?_⟩
    · obtain ⟨n1, n0⟩ := numbers_ K S le_rfl on (by omega) (A.token u) (by omega)
      exact first_reads K S W.sound (by omega) (at% S on 1013) (j := 4096 * i + 4 * u) (by omega) (by omega) n0 (kept% S (W.place u) 1013)
        (kept% S (voc0 u) 1013) hi here
    · obtain ⟨n1, n0⟩ := numbers_ K S le_rfl on (by omega) (A.token u) (by omega)
      exact second_reads K S W.sound (by omega) (at% S on 1079) (j := 4096 * (i + 1) + 4 * u) (by omega) (by omega) (kept% S n1 1079)
        (kept% S (W.place u) 1079) (kept% S (voc0 u) 1079) hi here
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction) (fun u => (A.here u).ge) W.sound
    (fun C r h0 p hp S snd on => ?_) fun C r h0 S snd => ?_
  · rw [show table.busy 1011 1148 = [1023, 1089] from by by_reduction, List.mem_cons, List.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact can_read K snd (line := rfl) fun u on => ⟨_, (reads h0 S u).1 le_rfl on⟩
    · exact can_read K snd (line := rfl) fun u on => ⟨_, (reads h0 S u).2 le_rfl on⟩
  have legal : Legal ℓ c (C 1148) := Legal.on S (h0 ▸ W.legal) (by omega) le_rfl fun m hm u on' g i line act fp k tc => by
    rw [show globals 1011 1148 = [1023, 1089] from by by_reduction, List.mem_cons, List.mem_singleton] at hm
    rcases hm with rfl | rfl
    · cases line.symm.trans (show table.line 1023 = _ from rfl)
      exact read_given ((reads h0 S u).1 (by omega) on') tc
    · cases line.symm.trans (show table.line 1089 = _ from rfl)
      exact read_given ((reads h0 S u).2 (by omega) on') tc
  subst h0
  have on : ∀ u, On C 1011 u := A.here
  have sums : ∀ u : Fin ℓ.nthreads, Holding ℓ c (prb ℓ c x) mid (i + 2) u (V (C 1148) u 1011) (V (C 1148) u 1012) (V (C 1148) u 1014) (V (C 1148) u 1013) := fun u =>
    second_chunk K S W.sound le_rfl le_rfl (on u) (by omega) (A.token u) (W.place u) (voc0 u) px pm (W.prob u) (W.middle u)
      (first_chunk K S W.sound le_rfl le_rfl (on u) (by omega) (A.token u) (W.place u) (voc0 u) px pm (W.prob u) (W.middle u) (W.sums u))
  have count : ∀ u, V (C 1148) u 1016 = i + 2 ∧ V (C 1148) u 1017 = 4096 * (i + 2) + 4 * u + 4099 ∧
      V (C 1148) u 1018 = (2 ^ 32 + (i + 2) - 2 * (chunks ℓ / 2)) % 2 ^ 32 := fun u => by
    have a1 := line% S (on u) 1144 1148 [A.upto u]
    have a2 := line% S (on u) 1145 1148 [A.token u]
    have a3 := line% S (on u) 1146 1148 [A.left u]
    have lt := H.lt u
    exact ⟨by omega, by omega, by omega⟩
  have goes : ∀ u, V (C 1148) u 1144 = if i + 4 ≤ chunks ℓ then 1 else 0 := fun u => by
    have a := line% S (on u) 1147 1148
    rw [(count u).2.2] at a
    rw [a]; split_ifs <;> omega
  obtain ⟨L, cl⟩ := W.clear
  have held := Held.on S (by omega) W.toHeld legal (by by_reduction)
  have clear := Clear.on S (by omega) W.sound cl (by by_reduction) (by by_reduction)
  refine Wins.turn H.flat snd (show table.line 1148 = some (some (1144, true), .bra 1011) from rfl) (fun u => at% S (on u) 1148) fun D T snd' => rest D ?_ ?_
  · exact { Held.turn held T snd' with
      clear := ⟨L, clear.turn T⟩
      token := fun u => (T.regs u _).trans (kept% S (W.token u) 1148)
      prob := fun u => (T.regs u _).trans (kept% S (W.prob u) 1148)
      middle := fun u => (T.regs u _).trans (kept% S (W.middle u) 1148)
      sums := fun u => by simp only [T.regs]; exact sums u }
  · by_cases go : i + 4 ≤ chunks ℓ
    · exact .inl ⟨go, fun u => T.taken u (by rw [act_pos, goes u, ite_eq_left go]; exact one_ne_zero), fun u => (T.regs u _).trans (count u).1,
        fun u => (T.regs u _).trans (count u).2.1, fun u => (T.regs u _).trans (count u).2.2⟩
    · exact .inr ⟨by omega, fun u => ⟨T.fell u (by rw [act_pos, goes u, ite_eq_right go]; simp), (T.regs u _).trans (count u).1⟩⟩

/-- **An odd last chunk**, or straight on (lines 1149 to 1220): the whole row is read. -/
theorem tail (K : Known ℓ c) (px : Pos (prb ℓ c x)) (pm : Pos mid) (W : Weighing ℓ c t low high q g x mid i C0) (at_ : ∀ u, V C0 u 1016 = i)
    (A : i = 2 * (chunks ℓ / 2) ∧ (∀ u, (C0.st u).pc = 1149) ∨ i + 1 = chunks ℓ ∧ i % 2 = 0 ∧ ∀ u, (C0.st u).pc = 1153)
    (rest : ∀ C, Weighing ℓ c t low high q g x mid (chunks ℓ) C → (∀ u, (C.st u).pc = 1221) → Wins program c Q n C) :
    Wins program c Q (n + (1221 - 1149)) C0 := by
  have H := K.shape
  have few : chunks ℓ < 2 ^ 20 := by unfold chunks; have := K.inputs.small; omega
  -- who reads it: everyone, if the chunks are odd in number, else nobody
  have parts : ∀ {e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}, C 1149 = C0 → 1153 ≤ e → Sweep table c 1149 e C r →
      ∀ u, (i + 1 = chunks ℓ ∧ On C 1153 u) ∨ (i = chunks ℓ ∧ ((C 1153).st u).pc = 1221) := by
    intro e C r h0 he S u
    subst h0
    rcases A with ⟨two, here⟩ | ⟨odd, -, here⟩
    · have on : On C 1149 u := here u
      have on' := at% S on 1152
      have v : V (C 1152) u 1147 = if chunks ℓ % 2 = 1 then 0 else 1 := by
        have a1 := line% S on 1149 1152
        have a2 := line% S on 1150 1152
        have a3 := line% S on 1151 1152
        rw [fix% S W.sound on' 144 1152, r144 K,
          show chunks ℓ &&& 1 = chunks ℓ % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1] at a1
        rw [a1] at a2
        rw [a2] at a3
        rw [a3]; split_ifs <;> omega
      by_cases odd : chunks ℓ % 2 = 1
      · exact .inl ⟨by omega, fall% S on 1152 (show V (C 1152) u 1147 = 0 by rw [v, ite_eq_left odd])⟩
      · exact .inr ⟨by omega, (S.branch (p := 1152) (by omega) (by omega) on' rfl).1 (by rw [act_pos, v, ite_eq_right odd]; exact one_ne_zero)⟩
    · exact .inl ⟨odd, by rw [On, S.wait (p := 1149) le_rfl (by omega) he (by rw [here u]), here u]⟩
  have voc_ : ∀ {e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}, C 1149 = C0 → 1153 ≤ e → Sweep table c 1149 e C r →
      ∀ u, On C 1153 u → V (C 1153) u 11 = voc ℓ ∧ V (C 1153) u 145 = 4 * u := fun {e C r} h0 he S u on => by
    subst h0
    exact ⟨by rw [fix% S W.sound on 11 1153, r11 H]; rfl, by rw [fix% S W.sound on 145 1153, r145 K]⟩
  have reads : ∀ {e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}, C 1149 = C0 → 1165 ≤ e → Sweep table c 1149 e C r → ∀ u,
      On C 1165 u → Reads ℓ c (Lockstep.arg (C 1165) u (.disp 1158 64 0)) 4 4 fun k => prb ℓ c (4096 * i + 4 * u + k) := by
    intro e C r h0 he S u here
    have lt := H.lt u
    rcases parts h0 (by omega) S u with ⟨odd, on⟩ | ⟨-, pc⟩
    · obtain ⟨v1, v2⟩ := voc_ h0 (by omega) S u on
      subst h0
      exact third_reads K S W.sound (by omega) (at% S on 1155) (j := 4096 * i + 4 * u) (by omega) (by omega)
        (odd_number S (by omega) on (by omega) (kept% S (at_ u) 1153) v2 lt (by omega)) (kept% S (W.place u) 1155)
        (kept% S v1 1155) he here
    · rw [On, S.wait (p := 1153) (by omega) (by omega) he (by rw [pc]; omega), pc] at here
      omega
  refine Wins.run H.flat written fixed (by omega) (by rw [size]; omega) (by by_reduction)
    (fun u => by rcases A with ⟨-, h⟩ | ⟨-, -, h⟩ <;> (have := h u; omega)) W.sound (fun C r h0 p hp S snd on => ?_) fun C r h0 S snd => ?_
  · rw [show table.busy 1149 1221 = [1165] from by by_reduction, List.mem_singleton] at hp
    subst hp
    exact can_read K snd (line := rfl) fun u on => ⟨_, reads h0 le_rfl S u on⟩
  have legal : Legal ℓ c (C 1221) := Legal.on S (h0 ▸ W.legal) (by omega) le_rfl fun m hm u on' g i line act fp k tc => by
    rw [show globals 1149 1221 = [1165] from by by_reduction, List.mem_singleton] at hm
    subst hm
    cases line.symm.trans (show table.line 1165 = _ from rfl)
    exact read_given (reads h0 (by omega) S u on') tc
  have who_ := parts h0 (by omega) S
  have vocs := voc_ h0 (by omega) S
  subst h0
  obtain ⟨L, cl⟩ := W.clear
  refine rest _ { Held.on S (by omega) W.toHeld legal (by by_reduction) with
    clear := ⟨L, Clear.on S (by omega) W.sound cl (by by_reduction) (by by_reduction)⟩
    token := fun u => kept% S (W.token u) 1221
    prob := fun u => kept% S (W.prob u) 1221
    middle := fun u => kept% S (W.middle u) 1221
    sums := fun u => ?_ } fun u => ?_
  · have h : Holding ℓ c (prb ℓ c x) mid i u (V (C 1153) u 1011) (V (C 1153) u 1012) (V (C 1153) u 1014) (V (C 1153) u 1013) :=
      ⟨⟨kept% S (W.sums u).1.1 1153, kept% S (W.sums u).1.2 1153⟩, kept% S (W.sums u).2.1 1153, kept% S (W.sums u).2.2 1153⟩
    rcases who_ u with ⟨odd, on⟩ | ⟨rfl, pc⟩
    · obtain ⟨v1, v2⟩ := vocs u on
      rw [← odd]
      exact third_chunk (i := i) K S (by omega) on (by omega) (kept% S (at_ u) 1153) v2 W.sound le_rfl (kept% S (W.place u) 1153) v1 px pm
        (kept% S (W.prob u) 1153) (kept% S (W.middle u) 1153) h
    · have w : ∀ x, V (C 1221) u x = V (C 1153) u x := fun x => by rw [V, S.wait (p := 1153) (by omega) (by omega) le_rfl pc.ge, ← V]
      rw [w, w, w, w]; exact h
  · rcases who_ u with ⟨-, on⟩ | ⟨-, pc⟩
    · exact at% S on 1221
    · rw [S.wait (p := 1153) (by omega) (by omega) le_rfl pc.ge, pc]

/-- **The whole row read again**: each thread's share of it above either threshold. -/
theorem shares (K : Known ℓ c) (P : Pivot ℓ c t low high q g x C0) (I : Span low high q)
    (rest : ∀ C mid, Midpoint (prb ℓ c x) high mid → Pos mid → Weighing ℓ c t low high q g x mid (chunks ℓ) C → (∀ u, (C.st u).pc = 1221) →
      Wins program c Q n C) :
    Wins program c Q (n + 72 + 138 * chunks ℓ + 25) C0 := by
  have px := (less_pos I.posLow (K.probs x) P.candidate).1
  refine opening K P I fun C mid isMid pm W A => ?_
  have rest := fun C => rest C mid isMid pm
  rcases A with ⟨two, A⟩ | ⟨one, A⟩
  · suffices ∀ k i C, i % 2 = 0 → i + 2 ≤ chunks ℓ → chunks ℓ ≤ i + 1 + k → Weighing ℓ c t low high q g x mid i C → Looping ℓ i C →
        Wins program c Q (n + 72 + 138 * k) C by
      exact this _ 0 C rfl (by omega) (by omega) W A
    intro k
    induction k with
    | zero => intro i C _ h1 h2; omega
    | succ k ih =>
      intro i C even h1 h2 W A
      refine (pass (n := n + 72 + 138 * k) K px pm even h1 W A fun D W' A' => ?_).mono (by omega)
      rcases A' with ⟨more, A'⟩ | ⟨last, A'⟩
      · exact ih (i + 2) D (by omega) (by omega) (by omega) W' A'
      · exact (tail K px pm W' (fun u => (A' u).2) (.inl ⟨by omega, fun u => (A' u).1⟩) rest).mono (by omega)
  · exact (tail K px pm W (fun u => (A u).2) (.inr ⟨by omega, rfl, fun u => (A u).1⟩) rest).mono (by omega)

end Lachesis.Samp
