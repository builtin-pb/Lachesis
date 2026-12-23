import Proofs.Snapshot.Sampling.Scan.Half
import Proofs.Snapshot.Sampling.Scan.Front

/-!
# The scan of the row

A pass of the loop (319 to 969) reads two chunks, each half as `half_can` and `outcome` say. After either the scan may stop, with
the drawn token in the array's two words (`Picked`); after both it goes on with the next two (`scan`). `Middle` is what holds
between the halves.
-/

namespace Lachesis.Samp
open Front Lockstep Lockstep.Read
open Targets.FiTopkToppSampling hiding text V arg

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {t low high q g i j n b e : Nat} {Q : Cfg ℓ.nthreads → Prop} {C0 : Cfg ℓ.nthreads}
  {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

set_option maxRecDepth 4000

variable (ℓ c) in
/-- **Between the halves**: chunk `i` read too, and no token passed. -/
structure Middle (t low high q g i : Nat) (C : Cfg ℓ.nthreads) : Prop extends Held ℓ c t low high q g C where
  here : ∀ u, (C.st u).pc = 647
  clear : ∀ far, Clear ℓ c far [705] C
  lane : ∀ u, V C u 289 = u % 32
  even : i % 2 = 0
  more : i + 1 < chunks ℓ
  index : ∀ u, V C u 288 = i
  token : ∀ u : Fin ℓ.nthreads, V C u 291 = 4096 * i + 4 * u
  address : ∀ u : Fin ℓ.nthreads, 4096 * i + 4 * u < voc ℓ → V C u 296 =
    Targets.FiTopkToppSampling.probs ℓ + 4 * (voc ℓ * Targets.FiTopkToppSampling.row ℓ program c + (4096 * i + 4 * u))
  none_ : Word ℓ c C 2048 (voc ℓ)
  no_last : Word ℓ c C 2052 (2 ^ 32 - 1)
  carry : ∀ u : Fin ℓ.nthreads, V C u 413 = chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (i + 1)
  past : ∀ j < i + 1, Less g (chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (j + 1)) = false
  last : ∀ u : Fin ℓ.nthreads, Last (Samp.row (prb ℓ c) (voc ℓ)) low (share (Finset.range (4096 * (i + 1))) u (u + 1)) (V C u 570)

/-- The chunks there are begin in the row, and the last ends it. -/
theorem chunk_in (small : voc ℓ < 2 ^ 32) (more : j < chunks ℓ) : 4096 * j < voc ℓ ∧ 4096 * (j + 1) ≤ 2 ^ 32 ∧ (j + 1 = chunks ℓ → voc ℓ ≤ 4096 * (j + 1)) := by
  unfold chunks at *; omega

/-- **Where the scan stops**, chunk `j` read last, its words tell the token drawn. -/
theorem picked_of (K : Known ℓ c) {C : Cfg ℓ.nthreads} {z a b : Nat} (held : Held ℓ c t low high q g C) (I : Span low high q) (here : ∀ u, (C.st u).pc = 970)
    (clear : ∃ L, ∀ far, Clear ℓ c far L C) (more : j < chunks ℓ)
    (past : ∀ k < j, Less g (chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (k + 1)) = false)
    (now : z = chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (j + 1)) (stop : Less g z = true ∨ j + 1 = chunks ℓ)
    (wa : Word ℓ c C 2048 a) (wb : Word ℓ c C 2052 b)
    (ha : Less g z = false ∧ a = voc ℓ ∨ Less g z = true ∧
      let f k := Less g (running (Samp.row (prb ℓ c) (voc ℓ)) low j k) && Less low (Samp.row (prb ℓ c) (voc ℓ) k)
      (voc ℓ < 2 ^ 31 → First f j (voc ℓ) a) ∧ (a = voc ℓ ∨ a ∈ chunk j ∧ f a = true))
    (hb : a = voc ℓ → Last (Samp.row (prb ℓ c) (voc ℓ)) low (Finset.range (4096 * (j + 1))) b) :
    Picked ℓ c t low high q g (said (voc ℓ) a b) C := by
  obtain ⟨h1, -, h3⟩ := chunk_in K.inputs.small more
  subst now
  have floats := row_lt fun j (_ : j < voc ℓ) => K.probs j
  obtain ⟨-, cand⟩ := said_of I.posLow h1 (fun k hk => ⟨_, chunkSum_part floats I.posLow _, past k hk⟩) (chunkSum_part floats I.posLow _)
    (stop.imp id h3) (ha.imp id fun ⟨h, f⟩ => ⟨h, _, fun k hk => running_run floats I.posLow hk, f⟩) hb
  exact { held with
          here, clear, words := ⟨a, b, wa, wb, rfl⟩, candidate := fun x h => ⟨by omega, cand x h⟩
          passed := fun hn => .inr ⟨j, a, b, h1, past, stop.imp id h3, ha.imp id fun ⟨h, f⟩ => ⟨h, f.1 hn⟩, hb, rfl⟩ }

/-- After a barrier, while the array is not accessed, the phase is as clear as can be. -/
theorem clear_after (S : Sweep table c b e C r) {p s : Nat} (lo : b ≤ p) (ps : p + 1 ≤ s) (hi : s ≤ e) (all : ∀ v, On C p v)
    (snd : Sound (c := c) written fixed (C b)) (line : table.line p = some (none, .bar (.imm 0) (.imm 0) .sync))
    (none' : table.open_ (p + 1) s = true) (apart : table.array_ (p + 1) s = []) (far : Nat) :
    Clear ℓ c far (reach.near (p + 1)) (C s) := by
  have ph := (Phase.start reach S lo (by omega) all line far).on S snd none' (by omega) ps hi
  rw [apart] at ph
  exact clear_of ph

theorem Clear.quiet (h : ∀ far, Clear ℓ c far L C0) (n : Nat) : Calm C0 c table 4 n := by
  rintro v fp k hl ⟨l, l1, l2⟩
  obtain ⟨j, -, rfl⟩ := mem_cells.mp l1
  exact ((h 0).log v fp k hl _ l2).2

/-- **The first half**, chunk `i`. -/
theorem first_half (K : Known ℓ c) (B : Chunk ℓ c t low high q g i C0) (I : Span low high q)
    (rest : ∀ C', Middle ℓ c t low high q g i C' ∨ (∃ s, Picked ℓ c t low high q g s C') → Wins program c Q n C') :
    Wins program c Q (n + 328) C0 := by
  have H := K.shape
  obtain ⟨c1, c2, c3⟩ := chunk_in K.inputs.small B.more
  -- the half's start, wherever the sweep has got to
  have start : ∀ {e C r}, C 319 = C0 → 332 ≤ e → Sweep table c 319 e C r → (∀ u, On C 332 u) ∧
      First.Start ⟨prb ℓ c, voc ℓ, low, g, i⟩ (C 332) ∧ (∀ far, Clear ℓ c far [382] (C 332)) ∧ (∀ u, V (C 332) u 288 = i) ∧
      Holds (C 332).mem (cells c table 4 2048) (voc ℓ) ∧ Holds (C 332).mem (cells c table 4 2052) (2 ^ 32 - 1) ∧
      ∀ u : Fin ℓ.nthreads, Last (Samp.row (prb ℓ c) (voc ℓ)) low (share (Finset.range (4096 * i)) u (u + 1)) (V (C 332) u 287) := by
    rintro e C r rfl he S
    have row := fun u => front_row K S B u he
    have m : (C 332).mem = (C 319).mem := S.mem (by by_reduction) le_rfl (by omega) he
    exact ⟨fun u => at% S (B.on u) 332,
      { floats := fun j _ => K.probs j, pos := I.posLow, small := K.inputs.small, top := c2, more := c1
        vocab := fun u => by
          rw [fix% S B.sound (B.on u) 11 332, r11 H]; rfl
        low := fun u => kept% S (B.isLow u) 332
        target := fun u => kept% S (B.target u) 332
        weight := fun u => kept% S (B.carry u) 332
        token := fun u => (row u).1
        p0 := fun u => (row u).2.1
        p1 := fun u => (row u).2.2.1
        p2 := fun u => (row u).2.2.2.1
        p3 := fun u => (row u).2.2.2.2.1 },
      fun far => by
        have ph := ((B.clear far).phase (r := r)).on S B.sound (p := 332) (by by_reduction) le_rfl (by omega) he
        rw [show [] ++ table.array_ 319 332 = [] by by_reduction] at ph
        exact clear_of ph,
      fun u => kept% S (B.index u) 332, m ▸ B.none_, m ▸ B.no_last,
      fun u => by rw [S.kept (p := 319) (by by_reduction) le_rfl (by omega) he u]; exact B.last u⟩
  refine Wins.run (n := n + 1) H.flat written fixed (b := 319) (e := 646) (by omega) (by rw [size]; omega) (by by_reduction)
    (fun u => (B.here u).ge) B.sound (fun C r h0 p hp S snd ⟨u, at_⟩ => ?_) fun C r h0 S snd => ?_
  · subst h0
    have two : table.busy 319 646 = 331 :: table.busy 332 643 := by by_reduction
    rw [two, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact can_read K snd (line := rfl) fun u h => ⟨_, front_reads K S B u le_rfl h⟩
    have lo : 332 ≤ p := by
      have := List.mem_range'_1.mp (List.mem_filter.mp hp).1; omega
    obtain ⟨on, st, clear, idx, w, -, -⟩ := start rfl lo S
    exact First.half_can H B.sound (by omega) on st hp S ((clear 65536).phase) (Clear.quiet clear 2048) w idx at_
  subst h0
  obtain ⟨on, st, clear, idx, w48, w52, prev⟩ := start rfl (by omega) S
  have on5 : ∀ u, On C 646 u := fun u => at% S (on u) 646
  have few : chunks ℓ < 2 ^ 32 := by unfold chunks; omega
  obtain ⟨last, hz, out⟩ := First.outcome H S B.sound (by omega) on st (N := chunks ℓ) (by omega) (Clear.quiet clear) w48 w52 prev
    (fun u h => (line% S h 587 590 [idx u]).trans (Nat.mod_eq_of_lt (by have := B.more; omega))) (fun u => r144 K u) few B.more
  dsimp only at hz out
  generalize now : chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (i + 1) = z at hz out
  have legal : Legal ℓ c (C 646) := Legal.on S B.legal (by omega) le_rfl fun m hm u h g i line act fp k tc => by
    rw [show globals 319 646 = [331] by by_reduction, List.mem_singleton] at hm
    subst hm
    cases line.symm.trans (show table.line 331 = _ from rfl)
    exact read_given (front_reads K S B u (by omega) h) tc
  have held := Held.on S (by omega) B.toHeld legal (by by_reduction)
  have m : (C 646).mem = (C 643).mem := S.mem (by by_reduction) (by omega) (by omega) le_rfl
  have clear' := clear_after S (p := 642) (s := 646) (by omega) (by omega) le_rfl (fun u => at% S (on u) 642) B.sound rfl (by by_reduction)
    (by by_reduction)
  rw [show reach.near 643 = [705] by by_reduction] at clear'
  -- the last branch: it stops where a token passed or no chunk is left
  have br : ∀ u, V (C 646) u 645 = if Less g z = true ∨ i + 1 = chunks ℓ then 1 else 0 := fun u => by
    have h1 := gt_eq (line% S (on u) 641 646 [hz u, st.target u])
    have h2 := line% S (on u) 643 646 [idx u]
    have h3 := line% S (on u) 644 646
    have h4 := line% S (on u) 645 646
    rw [fix% S B.sound (on5 u) 144 646, r144 K, h2] at h3
    have : chunks ℓ % 4294967296 ≤ (i + 1) % 4294967296 % 4294967296 ↔ i + 1 = chunks ℓ := by have := B.more; omega
    rw [h4, h3, h1]
    simp only [this]
    cases Less g z <;> by_cases h : i + 1 = chunks ℓ <;> simp [h]
  refine Wins.turn H.flat snd (p := 646) rfl on5 fun C' T snd' => rest C' ?_
  have held' := held.turn T snd'
  have wd : ∀ {n v}, Holds (C 643).mem (cells c table 4 n) v → Word ℓ c C' n v := fun h => by rw [Word, T.mem, m]; exact h
  dsimp only at last
  rcases out with ⟨pass, notlast, wa, wb⟩ | ⟨stop, a, b, wa, wb, ha, hb⟩
  · refine .inl { held' with
      here := fun u => T.fell u (by rw [act_pos, br, ite_eq_right (by simp [pass, notlast])]; simp)
      clear := fun far => (clear' far).turn T
      lane := fun u => (T.regs u _).trans (kept% S (B.lane u) 646)
      even := B.even
      more := by have := B.more; omega
      index := fun u => (T.regs u _).trans (kept% S (idx u) 646)
      token := fun u => (T.regs u _).trans (kept% S (st.token u) 646)
      address := fun u h => (T.regs u _).trans (kept% S ((front_row K S B u (by omega)).2.2.2.2.2 h) 646)
      none_ := wd wa
      no_last := wd wb
      carry := fun u => (T.regs u _).trans ((kept% S (hz u) 646).trans now.symm)
      past := fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (B.past k) fun h => by rw [h, now]; exact pass
      last := fun u => by
        rw [T.regs, S.kept (p := 643) (x := 570) (by by_reduction) (by omega) (by omega) le_rfl u]; exact last u }
  · exact .inr ⟨_, picked_of K held' I (fun u => T.taken u (by rw [act_pos, br, ite_eq_left stop]; exact one_ne_zero))
      ⟨_, fun far => (clear' far).turn T⟩ B.more B.past now.symm stop (wd wa) (wd wb) ha hb⟩

/-- **The second half**, chunk `i + 1`. -/
theorem second_half (K : Known ℓ c) (M : Middle ℓ c t low high q g i C0) (I : Span low high q)
    (rest : ∀ C', Chunk ℓ c t low high q g (i + 2) C' ∨ (∃ s, Picked ℓ c t low high q g s C') → Wins program c Q n C') :
    Wins program c Q (n + 323) C0 := by
  have H := K.shape
  obtain ⟨c1, c2, c3⟩ := chunk_in K.inputs.small M.more
  have row_ : ∀ {e C r}, C 647 = C0 → Sweep table c 647 e C r → ∀ u, On C 647 u := by
    rintro e C r rfl _ u; exact M.here u
  have vocab : ∀ u, V C0 u 11 = voc ℓ := fun u => by
    rw [M.sound.value (M.here u) (by rw [size]; omega) (by by_reduction) (by by_reduction), r11 H]; rfl
  have start : ∀ {e C r}, C 647 = C0 → 655 ≤ e → Sweep table c 647 e C r → (∀ u, On C 655 u) ∧
      Second.Start ⟨prb ℓ c, voc ℓ, low, g, i + 1⟩ (C 655) ∧ (∀ far, Clear ℓ c far [705] (C 655)) ∧ (∀ u, V (C 655) u 288 = i) ∧
      Holds (C 655).mem (cells c table 4 2048) (voc ℓ) ∧ Holds (C 655).mem (cells c table 4 2052) (2 ^ 32 - 1) ∧
      ∀ u : Fin ℓ.nthreads, Last (Samp.row (prb ℓ c) (voc ℓ)) low (share (Finset.range (4096 * (i + 1))) u (u + 1)) (V (C 655) u 570) := by
    intro e C r h0 he S
    have on := row_ h0 S
    subst h0
    have row := fun u => next_row K S M.sound on M.more vocab M.token M.address u he
    have m : (C 655).mem = (C 647).mem := S.mem (by by_reduction) le_rfl (by omega) he
    exact ⟨fun u => at% S (on u) 655,
      { floats := fun j _ => K.probs j, pos := I.posLow, small := K.inputs.small, top := c2, more := c1
        vocab := fun u => kept% S (vocab u) 655
        low := fun u => kept% S (M.isLow u) 655
        target := fun u => kept% S (M.target u) 655
        weight := fun u => kept% S (M.carry u) 655
        token := fun u => (row u).1
        p0 := fun u => (row u).2.1
        p1 := fun u => (row u).2.2.1
        p2 := fun u => (row u).2.2.2.1
        p3 := fun u => (row u).2.2.2.2 },
      fun far => by
        have ph := ((M.clear far).phase (r := r)).on S M.sound (p := 655) (by by_reduction) le_rfl (by omega) he
        rw [show [] ++ table.array_ 647 655 = [] by by_reduction] at ph
        exact clear_of ph,
      fun u => kept% S (M.index u) 655, m ▸ M.none_, m ▸ M.no_last,
      fun u => by rw [S.kept (p := 647) (by by_reduction) le_rfl (by omega) he u]; exact M.last u⟩
  refine Wins.run (n := n + 1) H.flat written fixed (b := 647) (e := 969) (by omega) (by rw [size]; omega) (by by_reduction)
    (fun u => (M.here u).ge) M.sound (fun C r h0 p hp S snd ⟨u, at_⟩ => ?_) fun C r h0 S snd => ?_
  · have on6 := row_ h0 S
    subst h0
    have two : table.busy 647 969 = 654 :: table.busy 655 966 := by by_reduction
    rw [two, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact can_read K snd (line := rfl) fun u h => ⟨_, next_reads K S on6 M.more vocab M.token M.address u le_rfl h⟩
    have lo : 655 ≤ p := by
      have := List.mem_range'_1.mp (List.mem_filter.mp hp).1; omega
    obtain ⟨on, st, clear, idx, w, -, -⟩ := start rfl lo S
    exact Second.half_can H M.sound (by omega) on st hp S ((clear 65536).phase) (Clear.quiet clear 2048) w idx at_
  have on6 := row_ h0 S
  obtain ⟨on, st, clear, idx, w48, w52, prev⟩ := start h0 (by omega) S
  subst h0
  have on8 : ∀ u, On C 969 u := fun u => at% S (on u) 969
  have few : chunks ℓ < 2 ^ 32 := by unfold chunks; omega
  obtain ⟨last, hz, out⟩ := Second.outcome H S M.sound (by omega) on st (N := chunks ℓ) (by omega) (Clear.quiet clear) w48 w52 prev
    (fun u h => (line% S h 910 913 [idx u]).trans (Nat.mod_eq_of_lt (by have := M.more; omega))) (fun u => r144 K u) few M.more
  dsimp only at hz out
  generalize now : chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (i + 1 + 1) = z at hz out
  have legal : Legal ℓ c (C 969) := Legal.on S M.legal (by omega) le_rfl fun m hm u h g i line act fp k tc => by
    rw [show globals 647 969 = [654] by by_reduction, List.mem_singleton] at hm
    subst hm
    cases line.symm.trans (show table.line 654 = _ from rfl)
    exact read_given (next_reads K S on6 M.more vocab M.token M.address u (by omega) h) tc
  have held := Held.on S (by omega) M.toHeld legal (by by_reduction)
  have m : (C 969).mem = (C 966).mem := S.mem (by by_reduction) (by omega) (by omega) le_rfl
  have clear' := clear_after S (p := 965) (s := 969) (by omega) (by omega) le_rfl (fun u => at% S (on u) 965) M.sound rfl (by by_reduction)
    (by by_reduction)
  rw [show reach.near 966 = [382] by by_reduction] at clear'
  have index : ∀ u, V (C 969) u 288 = i + 2 := fun u => by
    have h2 := line% S (on u) 966 967 [idx u]
    exact (kept% S h2 969).trans (Nat.mod_eq_of_lt (by have := M.more; omega))
  -- the last branch: it goes back where no token passed and a chunk is left
  have br : ∀ u, V (C 969) u 993 = if Less g z = true ∨ i + 1 + 1 = chunks ℓ then 0 else 1 := fun u => by
    have h1 := leu_eq (line% S (on u) 964 969 [hz u, st.target u])
    have h3 := line% S (on u) 967 969
    have h4 := line% S (on u) 968 969
    rw [fix% S M.sound (on8 u) 144 969, r144 K, index] at h3
    have : (i + 2) % 4294967296 < chunks ℓ % 4294967296 ↔ ¬i + 1 + 1 = chunks ℓ := by have := M.more; omega
    rw [h4, h3, h1]
    simp only [this]
    cases Less g z <;> by_cases h : i + 1 + 1 = chunks ℓ <;> simp [h]
  refine Wins.turn H.flat snd (p := 969) rfl on8 fun C' T snd' => rest C' ?_
  have held' := held.turn T snd'
  have wd : ∀ {n v}, Holds (C 966).mem (cells c table 4 n) v → Word ℓ c C' n v := fun h => by rw [Word, T.mem, m]; exact h
  dsimp only at last
  rcases out with ⟨pass, notlast, wa, wb⟩ | ⟨stop, a, b, wa, wb, ha, hb⟩
  · refine .inl { held' with
      here := fun u => T.taken u (by rw [act_pos, br, ite_eq_right (by simp [pass, notlast])]; exact one_ne_zero)
      clear := fun far => (clear' far).turn T
      lane := fun u => (T.regs u _).trans (kept% S (M.lane u) 969)
      even := by have := M.even; omega
      more := by have := M.more; have : i + 1 + 1 ≠ chunks ℓ := notlast; omega
      index := fun u => (T.regs u _).trans (index u)
      none_ := wd wa
      no_last := wd wb
      carry := fun u => (T.regs u _).trans ((kept% S (hz u) 969).trans now.symm)
      past := fun k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (M.past k) fun h => by rw [h, now]; exact pass
      last := fun u => by
        rw [T.regs, S.kept (p := 966) (x := 287) (by by_reduction) (by omega) (by omega) le_rfl u]; exact last u }
  · exact .inr ⟨_, picked_of K held' I (fun u => T.fell u (by rw [act_pos, br, ite_eq_left stop]; simp))
      ⟨_, fun far => (clear' far).turn T⟩ M.more M.past now.symm stop (wd wa) (wd wb) ha hb⟩

/-- **A pass of the scan** reads two chunks more, or ends with the token drawn. -/
theorem scan (K : Known ℓ c) (B : Chunk ℓ c t low high q g i C0) (I : Span low high q)
    (rest : ∀ C', Chunk ℓ c t low high q g (i + 2) C' ∨ (∃ s, Picked ℓ c t low high q g s C') → Wins program c Q n C') :
    Wins program c Q (n + 651) C0 :=
  first_half (n := n + 323) K B I fun C' h => h.elim (fun M => second_half K M I rest) fun P => (rest C' (.inr P)).mono (by omega)

end Lachesis.Samp
