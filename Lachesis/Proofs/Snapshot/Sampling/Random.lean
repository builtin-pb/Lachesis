import Proofs.Snapshot.Sampling.Target
import Mathlib.Tactic.IntervalCases

/-!
# The kernel's random numbers

The kernel holds its place in the stream as a word's position, 0 to 3, the counter of the block that the word is in, as
four 32-bit words, and that block's four random words. `Drawn` says that they are the ones `random` names after `t`
draws. It holds once the prologue has set them (`Drawn.start`), gives the number drawn (`Drawn.word`), and holds after a
draw, within a block (`Drawn.next`) or into the next one (`Drawn.block`).

The kernel computes a block in two copies, before the loop and in it. Each is a chain of ten rounds: `Rounds.first` or
`Rounds.first_zero`, then `Rounds.next` nine times, then `Rounds.done`. Hypotheses are the values PTX gives the
kernel's lines (`AluOp.gives`), operands in the kernel's order.
-/

namespace Targets.FiTopkToppSampling
open Lachesis

/-! ## The operations on 32-bit numbers -/

section
variable {a b n : Nat}

theorem mulLo_gives : (AluOp.mulLo 32).gives [a, b] n = true ↔ n = a * b % 2 ^ 32 := beq_iff_eq

theorem add_gives : (AluOp.add 32).gives [a, b] n = true ↔ n = (a + b) % 2 ^ 32 := beq_iff_eq

theorem mulHi_gives (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : (AluOp.mulHi 32 false).gives [a, b] n = true) : n = a * b / 2 ^ 32 := by
  have lt : a * b / 2 ^ 32 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (Nat.mul_lt_mul'' ha hb)
  have h : n = ofInt 32 (product 32 false a b / 2 ^ 32) := beq_iff_eq.mp h
  rw [h, product, ite_eq_right (by simp), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    show ((a * b : Nat) : Int) / 2 ^ 32 = ((a * b / 2 ^ 32 : Nat) : Int) by push_cast; rfl]
  unfold ofInt; omega

/-- Two in a row. -/
theorem xor_gives {c d : Nat} (h : (AluOp.xor 32).gives [a, b] c = true) (h' : (AluOp.xor 32).gives [c, d] n = true) : n = (a ^^^ b ^^^ d) % 2 ^ 32 := by
  have h : c = (a ^^^ b) % 2 ^ 32 := beq_iff_eq.mp h
  have h' : n = (c ^^^ d) % 2 ^ 32 := beq_iff_eq.mp h'
  rw [h', h, Nat.xor_mod_two_pow, Nat.mod_mod, ← Nat.xor_mod_two_pow]

end

/-! ## A block -/

/-- **The generator's state after `i` rounds** on `counter` under `seed`. -/
def Rounds (seed counter i : Nat) (s : Nat × Nat × Nat × Nat) : Prop :=
  (List.range i).foldl (fun s i => philoxRound ((bits seed (32 * 0) 32 + i * 0x9E3779B9) % 2 ^ 32,
    (bits seed (32 * 1) 32 + i * 0xBB67AE85) % 2 ^ 32) s) (bits counter (32 * 0) 32, bits counter (32 * 1) 32,
      bits counter (32 * 2) 32, bits counter (32 * 3) 32) = s

namespace Rounds
variable {seed counter i k0 l0 c d k l x y z w hx hz a b x' y' z' w' : Nat}

/-- Its words have 32 bits. -/
theorem lt : ∀ {i x y z w}, Rounds seed counter i (x, y, z, w) → x < 2 ^ 32 ∧ y < 2 ^ 32 ∧ z < 2 ^ 32 ∧ w < 2 ^ 32
  | 0, _, _, _, _, h => by
    simp only [Rounds, List.range_zero, List.foldl_nil, Prod.mk.injEq] at h
    unfold bits at h; omega
  | i + 1, _, _, _, _, h => by
    rw [Rounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    generalize e : (List.range i).foldl _ _ = s at h
    have := lt (i := i) e
    simp only [philoxRound, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by omega) this.2.1) (by omega), by omega,
      Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (by omega) this.2.2.2) (by omega), by omega⟩

theorem start (h0 : x = bits counter 0 32) (h1 : y = bits counter 32 32) (h2 : z = bits counter 64 32)
    (h3 : w = bits counter 96 32) : Rounds seed counter 0 (x, y, z, w) := by
  subst h0 h1 h2 h3; rfl

theorem done (h : Rounds seed counter 10 (x, y, z, w)) : philox seed counter = [x, y, z, w] := by
  unfold philox
  dsimp only
  rw [h]

private theorem step (h : Rounds seed counter i (x, y, z, w)) (hk : k = (bits seed 0 32 + i * 0x9E3779B9) % 2 ^ 32)
    (hl : l = (bits seed 32 32 + i * 0xBB67AE85) % 2 ^ 32)
    (h1 : (AluOp.mulHi 32 false).gives [0xCD9E8D57, z] hz = true) (h2 : (AluOp.mulLo 32).gives [z, 0xCD9E8D57] y' = true)
    (h3 : (AluOp.mulHi 32 false).gives [0xD2511F53, x] hx = true) (h4 : (AluOp.mulLo 32).gives [x, 0xD2511F53] w' = true)
    (h5 : x' = (hz ^^^ y ^^^ k) % 2 ^ 32) (h6 : z' = (hx ^^^ w ^^^ l) % 2 ^ 32) : Rounds seed counter (i + 1) (x', y', z', w') := by
  obtain ⟨hx1, -, hz1, -⟩ := h.lt
  have next : Rounds seed counter (i + 1) (philoxRound (k, l) (x, y, z, w)) := by
    rw [Rounds, List.range_succ, List.foldl_append, h, List.foldl_cons, List.foldl_nil, hk, hl]
  have small := next.lt
  rw [mulHi_gives (by omega) hz1 h1, Nat.mod_eq_of_lt small.1] at h5
  rw [mulHi_gives (by omega) hx1 h3, Nat.mod_eq_of_lt small.2.2.1] at h6
  rw [mulLo_gives] at h2 h4
  rw [h2, h4, h5, h6, Nat.mul_comm x, Nat.mul_comm z]; exact next

/-- Round `i` from the second on: `k0` and `l0` are the seed's words, the round's key adds to them. -/
theorem next (h : Rounds seed counter i (x, y, z, w)) (hk0 : k0 = bits seed 0 32) (hl0 : l0 = bits seed 32 32)
    (hk : (AluOp.add 32).gives [k0, c] k = true) (hl : (AluOp.add 32).gives [l0, d] l = true)
    (h1 : (AluOp.mulHi 32 false).gives [0xCD9E8D57, z] hz = true) (h2 : (AluOp.mulLo 32).gives [z, 0xCD9E8D57] y' = true)
    (h3 : (AluOp.xor 32).gives [y, hz] a = true) (h4 : (AluOp.xor 32).gives [a, k] x' = true)
    (h5 : (AluOp.mulHi 32 false).gives [0xD2511F53, x] hx = true) (h6 : (AluOp.mulLo 32).gives [x, 0xD2511F53] w' = true)
    (h7 : (AluOp.xor 32).gives [w, hx] b = true) (h8 : (AluOp.xor 32).gives [b, l] z' = true)
    (hc : c = i * 0x9E3779B9 % 2 ^ 32 := by decide) (hd : d = i * 0xBB67AE85 % 2 ^ 32 := by decide) :
    Rounds seed counter (i + 1) (x', y', z', w') :=
  step h (by rw [add_gives.mp hk, hk0, hc, Nat.add_mod_mod]) (by rw [add_gives.mp hl, hl0, hd, Nat.add_mod_mod]) h1 h2 h5 h6
    (Nat.xor_comm y hz ▸ xor_gives h3 h4) (Nat.xor_comm w hx ▸ xor_gives h7 h8)

/-- The first round, whose key is the seed. -/
theorem first (h : Rounds seed counter 0 (x, y, z, w)) (hk0 : k0 = bits seed 0 32) (hl0 : l0 = bits seed 32 32)
    (h1 : (AluOp.mulHi 32 false).gives [0xCD9E8D57, z] hz = true) (h2 : (AluOp.mulLo 32).gives [z, 0xCD9E8D57] y' = true)
    (h3 : (AluOp.xor 32).gives [hz, k0] a = true) (h4 : (AluOp.xor 32).gives [a, y] x' = true)
    (h5 : (AluOp.mulHi 32 false).gives [0xD2511F53, x] hx = true) (h6 : (AluOp.mulLo 32).gives [x, 0xD2511F53] w' = true)
    (h7 : (AluOp.xor 32).gives [hx, l0] b = true) (h8 : (AluOp.xor 32).gives [b, w] z' = true) :
    Rounds seed counter 1 (x', y', z', w') :=
  step h (by unfold bits at *; omega) (by unfold bits at *; omega) h1 h2 h5 h6 (Nat.xor_right_comm hz .. ▸ xor_gives h3 h4) (Nat.xor_right_comm hx .. ▸ xor_gives h7 h8)

/-- The first round on a counter below `2 ^ 96`, whose last word the kernel leaves out. -/
theorem first_zero (h : Rounds seed counter 0 (x, y, z, 0)) (hk0 : k0 = bits seed 0 32) (hl0 : l0 = bits seed 32 32)
    (h1 : (AluOp.mulHi 32 false).gives [0xCD9E8D57, z] hz = true) (h2 : (AluOp.mulLo 32).gives [z, 0xCD9E8D57] y' = true)
    (h3 : (AluOp.xor 32).gives [hz, k0] a = true) (h4 : (AluOp.xor 32).gives [a, y] x' = true)
    (h5 : (AluOp.mulHi 32 false).gives [0xD2511F53, x] hx = true) (h6 : (AluOp.mulLo 32).gives [x, 0xD2511F53] w' = true)
    (h7 : (AluOp.xor 32).gives [hx, l0] z' = true) : Rounds seed counter 1 (x', y', z', w') :=
  first h hk0 hl0 h1 h2 h3 h4 h5 h6 h7 (beq_iff_eq.mpr (by
    have h7 : z' = (hx ^^^ l0) % 2 ^ 32 := beq_iff_eq.mp h7
    change z' = (z' ^^^ 0) % 2 ^ 32; rw [Nat.xor_zero]; omega))

end Rounds

/-! ## The stream -/

/-- After `t` draws: `pos` is the next word's place in its block, `x`, `y`, `z`, `w` the block's words, and `c0` to
`c3` its counter's. -/
structure Drawn (seed offset b t pos x y z w c0 c1 c2 c3 : Nat) : Prop where
  pos : pos = (offset + t) % 4
  words : philox seed (2 ^ 64 * b + (offset + t) / 4) = [x, y, z, w]
  small : c0 < 2 ^ 32 ∧ c1 < 2 ^ 32 ∧ c2 < 2 ^ 32 ∧ c3 < 2 ^ 32
  counter : (c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 + 2 ^ 96 * c3) % 2 ^ 128 = (2 ^ 64 * b + (offset + t) / 4) % 2 ^ 128

/-- The generator reads the counter's 128 bits. -/
theorem philox_mod (seed n : Nat) : philox seed (n % 2 ^ 128) = philox seed n := by
  have h : ∀ i < 4, bits (n % 2 ^ 128) (32 * i) 32 = bits n (32 * i) 32 := by
    intro i hi
    unfold bits
    interval_cases i <;> omega
  unfold philox
  dsimp only
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]

namespace Drawn
variable {seed offset b t pos x y z w c0 c1 c2 c3 : Nat}

/-- What the kernel's loop runs its rounds on. -/
theorem rounds (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32) (h3 : c3 < 2 ^ 32) :
    Rounds seed (c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 + 2 ^ 96 * c3) 0 (c0, c1, c2, c3) :=
  .start (by unfold bits; omega) (by unfold bits; omega) (by unfold bits; omega) (by unfold bits; omega)

/-- **The prologue**: the counter is `offset / 4` in the low 64 bits and the CTA above them. -/
theorem start (ho : offset < 2 ^ 64) (hb : b < 2 ^ 32) (hp : pos = offset % 4) (h0 : c0 = offset / 4 % 2 ^ 32)
    (h1 : c1 = offset / 2 ^ 34) (h : philox seed (c0 + 2 ^ 32 * c1 + 2 ^ 64 * b + 2 ^ 96 * 0) = [x, y, z, w]) :
    Drawn seed offset b 0 pos x y z w c0 c1 b 0 where
  pos := hp
  words := by rw [← h]; congr 1; omega
  small := by omega
  counter := by congr 1; omega

/-- **The number drawn**: the kernel picks the word by three tests of the position. -/
theorem word (h : Drawn seed offset b t pos x y z w c0 c1 c2 c3) :
    random seed offset b t = if pos = 3 then w else if pos = 2 then z else if pos = 1 then y else x := by
  unfold random
  rw [h.words, ← h.pos]
  have := h.pos
  have : pos < 4 := by omega
  interval_cases pos <;> rfl

theorem pos_lt (h : Drawn seed offset b t pos x y z w c0 c1 c2 c3) : pos < 4 := by have := h.pos; omega

/-- The next word of the block. -/
theorem next (h : Drawn seed offset b t pos x y z w c0 c1 c2 c3) (hp : pos ≠ 3) :
    Drawn seed offset b (t + 1) (pos + 1) x y z w c0 c1 c2 c3 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e : (offset + (t + 1)) / 4 = (offset + t) / 4 := by omega
  exact ⟨by omega, by rw [e]; exact h2, h3, by rw [e]; exact h4⟩

/-- **The next block**, its counter `c0'` to `c3'` the last one's plus one and its words that counter's. -/
theorem block {x' y' z' w' c0' c1' c2' c3' : Nat} (h : Drawn seed offset b t pos x y z w c0 c1 c2 c3) (hp : pos = 3)
    (hs : c0' < 2 ^ 32 ∧ c1' < 2 ^ 32 ∧ c2' < 2 ^ 32 ∧ c3' < 2 ^ 32)
    (hc : c0' + 2 ^ 32 * c1' + 2 ^ 64 * c2' + 2 ^ 96 * c3' =
      (c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 + 2 ^ 96 * c3 + 1) % 2 ^ 128)
    (hw : philox seed (c0' + 2 ^ 32 * c1' + 2 ^ 64 * c2' + 2 ^ 96 * c3') = [x', y', z', w']) :
    Drawn seed offset b (t + 1) 0 x' y' z' w' c0' c1' c2' c3' := by
  obtain ⟨h1, -, -, h4⟩ := h
  have e : (offset + (t + 1)) / 4 = (offset + t) / 4 + 1 := by omega
  have hc : c0' + 2 ^ 32 * c1' + 2 ^ 64 * c2' + 2 ^ 96 * c3' = (2 ^ 64 * b + (offset + (t + 1)) / 4) % 2 ^ 128 := by
    rw [hc, e, ← Nat.add_assoc, Nat.add_mod, h4, ← Nat.add_mod]
  exact ⟨by omega, by rw [← hw, hc, philox_mod], hs, by rw [hc, Nat.mod_mod]⟩

end Drawn

/-- **The kernel's carry chain adds one to the counter**, modulo `2 ^ 128`, on each of its paths: the first word does not
wrap to 0, the second does not, or the carry reaches the last two. -/
theorem carry {c0 c1 c2 c3 c0' c1' c2' c3' : Nat} (h0 : c0 < 2 ^ 32) (h1 : c1 < 2 ^ 32) (h2 : c2 < 2 ^ 32)
    (h3 : c3 < 2 ^ 32) (h0' : c0' = (c0 + 1) % 2 ^ 32)
    (h : c0' ≠ 0 ∧ c1' = c1 ∧ c2' = c2 ∧ c3' = c3 ∨
      c0' = 0 ∧ c1' = (c1 + 1) % 2 ^ 32 ∧ c1' ≠ 0 ∧ c2' = c2 ∧ c3' = c3 ∨
      c0' = 0 ∧ (c1 + 1) % 2 ^ 32 = 0 ∧ c1' = 0 ∧ c2' = (c2 + 1) % 2 ^ 32 ∧
        c3' = (c3 + if c2' = 0 then 1 else 0) % 2 ^ 32) :
    (c0' < 2 ^ 32 ∧ c1' < 2 ^ 32 ∧ c2' < 2 ^ 32 ∧ c3' < 2 ^ 32) ∧
      c0' + 2 ^ 32 * c1' + 2 ^ 64 * c2' + 2 ^ 96 * c3' =
        (c0 + 2 ^ 32 * c1 + 2 ^ 64 * c2 + 2 ^ 96 * c3 + 1) % 2 ^ 128 := by
  split_ifs at h <;> omega

/-- The random numbers have 32 bits. -/
theorem random_lt (seed offset b t : Nat) : random seed offset b t < 2 ^ 32 := by
  have h : Rounds seed (2 ^ 64 * b + (offset + t) / 4) 10 _ := rfl
  rw [random, h.done]
  have lt := h.lt
  have : (offset + t) % 4 < 4 := Nat.mod_lt _ (by omega)
  generalize (offset + t) % 4 = m at this
  interval_cases m
  exacts [lt.1, lt.2.1, lt.2.2.1, lt.2.2.2]

end Targets.FiTopkToppSampling
