import Proofs.Snapshot.Sampling.Sites
import Proofs.Snapshot.Sampling.Host
import Proofs.Snapshot.Sampling.Trees.Running
import Proofs.Snapshot.Sampling.Random
import Proofs.Snapshot.Sampling.Narrow

/-! # What holds of a CTA between the pieces of its code

The kernel's code splits at six lines, where the whole CTA stands together: the head of a round (185), of a pair of chunks
of the scan (319), the pick (970), the drawn token's weighing (986) and its verdict (1478). At each, the statement here says
what the registers and the shared memory hold; each piece of the proof leads from one to the next. -/
namespace Lachesis.Samp
open Front Lockstep
open Targets.FiTopkToppSampling hiding text V

variable (ℓ : KLaunch) (c : Fin ℓ.nctas)

/-- The vocabulary, and the CTA's row. -/
abbrev voc : Nat := arg ℓ 8
noncomputable abbrev prb : Nat → Nat := prob ℓ program c
/-- The random number of round `t`. -/
noncomputable abbrev rnd (t : Nat) : Nat := random (seed ℓ program c) (offset ℓ program c) c t

/-- Global memory was only read, and only where the output is decided from. -/
def Legal (C : Cfg ℓ.nthreads) : Prop := ∀ u fp k, C.seen u fp k → ∀ l ∈ fp, program.V.spaceOf l = .global → k = .read ∧ Given ℓ c l

/-- In this phase the shared array was only read, from byte `far` on, and only the lines `L` may still write it. -/
structure Clear (far : Nat) (L : List Nat) (C : Cfg ℓ.nthreads) : Prop where
  log : ∀ v fp k, C.log v fp k → ∀ j, cell c table j ∈ fp → far ≤ j ∧ k = .read
  near : ∀ v, ∀ m ∈ reach.near (C.head v).pc, m ∈ L

/-- The number of the word at byte `a` of the shared array. -/
abbrev Word (C : Cfg ℓ.nthreads) (a n : Nat) : Prop := Holds C.mem (cells c table 4 a) n

/-- The random generator's key and four of its round keys, computed once. -/
def Keys (C : Cfg ℓ.nthreads) : Prop := ∀ u, V C u 33 = bits (seed ℓ program c) 0 32 ∧ V C u 35 = bits (seed ℓ program c) 32 32 ∧
  V C u 52 = (V C u 35 + 1684936478) % 2 ^ 32 ∧ V C u 53 = (V C u 33 + 1401181199) % 2 ^ 32 ∧
  V C u 54 = (V C u 35 + 534103459) % 2 ^ 32 ∧ V C u 55 = (V C u 33 + 4055616968) % 2 ^ 32

/-- What holds from the prologue on. -/
structure Base (C : Cfg ℓ.nthreads) : Prop where
  sound : Sound (c := c) written fixed C
  legal : Legal ℓ c C
  k : ∀ u, V C u 9 = topK ℓ program c
  p : ∀ u, V C u 10 = topP ℓ program c
  keys : Keys ℓ c C
  place : ∀ u, V C u 146 = voc ℓ * Targets.FiTopkToppSampling.row ℓ program c

/-- **Between two rounds, before the `t`-th**: the interval, the weight of its candidates, and the random generator's state. -/
structure Round (t low high q : Nat) (C : Cfg ℓ.nthreads) : Prop extends Base ℓ c C where
  here : ∀ u, (C.st u).pc = 185
  clear : ∃ L, Clear ℓ c 2060 L C
  isLow : ∀ u, V C u 176 = low
  isHigh : ∀ u, V C u 178 = high
  isQ : ∀ u, V C u 174 = q
  drawn : ∀ u, Drawn (seed ℓ program c) (offset ℓ program c) c t (V C u 173) (V C u 170) (V C u 171) (V C u 166) (V C u 172)
    (V C u 38) (V C u 40) (V C u 177) (V C u 175)

/-- The interval of a round. -/
structure Span (low high q : Nat) : Prop where
  posLow : Pos low
  posHigh : Pos high
  posQ : Pos q
  open_ : low < high

/-- **After the draw of round `t`**: the target `g`, and the generator's state for the next round. -/
structure Held (t low high q g : Nat) (C : Cfg ℓ.nthreads) : Prop extends Base ℓ c C where
  isLow : ∀ u, V C u 176 = low
  isHigh : ∀ u, V C u 178 = high
  isQ : ∀ u, V C u 174 = q
  target : ∀ u, V C u 285 = g
  next : ∀ u, Drawn (seed ℓ program c) (offset ℓ program c) c (t + 1) (V C u 179) (V C u 170) (V C u 171) (V C u 166)
    (V C u 172) (V C u 38) (V C u 40) (V C u 177) (V C u 175)

/-- The number of chunks. -/
abbrev chunks : Nat := (voc ℓ + 4095) % 2 ^ 32 / 4096

/-- **At the head of the scan's loop**, chunks below `i` read and none passing the target. -/
structure Chunk (t low high q g i : Nat) (C : Cfg ℓ.nthreads) : Prop extends Held ℓ c t low high q g C where
  here : ∀ u, (C.st u).pc = 319
  clear : ∀ far, Clear ℓ c far [382] C
  lane : ∀ u, V C u 289 = u % 32
  even : i % 2 = 0
  more : i < chunks ℓ
  index : ∀ u, V C u 288 = i
  none_ : Word ℓ c C 2048 (voc ℓ)
  no_last : Word ℓ c C 2052 (2 ^ 32 - 1)
  carry : ∀ u : Fin ℓ.nthreads, V C u 286 = chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low i
  past : ∀ j < i, Less g (chunkSum (Samp.row (prb ℓ c) (voc ℓ)) low (j + 1)) = false
  last : ∀ u : Fin ℓ.nthreads, Last (Samp.row (prb ℓ c) (voc ℓ)) low (share (Finset.range (4096 * i)) u (u + 1)) (V C u 287)

/-- **After the scan**: the token drawn, or none. -/
structure Picked (t low high q g : Nat) (s : Option Nat) (C : Cfg ℓ.nthreads) : Prop extends Held ℓ c t low high q g C where
  here : ∀ u, (C.st u).pc = 970
  clear : ∃ L, ∀ far, Clear ℓ c far L C
  words : ∃ a b, Word ℓ c C 2048 a ∧ Word ℓ c C 2052 b ∧ s = said (voc ℓ) a b
  passed : voc ℓ < 2 ^ 31 → Passed (prb ℓ c) (voc ℓ) low g s
  candidate : ∀ x, s = some x → 0 < chunks ℓ ∧ x < voc ℓ ∧ Less low (prb ℓ c x) = true

/-- **With token `x` drawn**, before it is weighed. -/
structure Pivot (t low high q g x : Nat) (C : Cfg ℓ.nthreads) : Prop extends Held ℓ c t low high q g C where
  here : ∀ u, (C.st u).pc = 986
  read : 0 < chunks ℓ
  clear : ∃ L, Clear ℓ c 2048 L C
  token : ∀ u, V C u 994 = x
  lt : x < voc ℓ
  candidate : Less low (prb ℓ c x) = true

/-- **With the drawn token weighed**: the tokens above its probability, and above the midpoint of that and `high`. -/
structure Weighed (t low high q g x m n mid m' n' : Nat) (C : Cfg ℓ.nthreads) : Prop extends Held ℓ c t low high q g C where
  here : ∀ u, (C.st u).pc = 1478
  clear : ∀ far, Clear ℓ c far [185] C
  token : ∀ u, V C u 994 = x
  lt : x < voc ℓ
  candidate : Less low (prb ℓ c x) = true
  prob : ∀ u, V C u 1007 = prb ℓ c x
  middle : ∀ u, V C u 1010 = mid
  midpoint : Midpoint (prb ℓ c x) high mid
  words : Word ℓ c C 2060 m ∧ Word ℓ c C 2064 n ∧ Word ℓ c C 2068 m' ∧ Word ℓ c C 2072 n'
  weight : m = Samp.weight (Samp.row (prb ℓ c) (voc ℓ)) (prb ℓ c x) (chunks ℓ)
  count : n = (above (prb ℓ c) (prb ℓ c x) (voc ℓ)).length
  weight' : m' = Samp.weight (Samp.row (prb ℓ c) (voc ℓ)) mid (chunks ℓ)
  count' : n' = (above (prb ℓ c) mid (voc ℓ)).length

end Lachesis.Samp
