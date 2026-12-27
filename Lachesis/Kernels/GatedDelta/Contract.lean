import Proofs.Kit.Host

/-!
# FlashInfer's gated delta-rule prefill on a B300

One step has `B` sequences packed into `T` rows. Each of the 32 value heads of a sequence has its own state, a 128 by 128 matrix of f32 numbers. Two heads share one query and one key. A block takes one (sequence, head) at a time, from the state in the sequence's slot or from zero, through chunks of 64 tokens to the output and the state it leaves in that slot. There are up to 148 blocks. Each keeps four tensor maps in its own part of the workspace and clips them at the end of each sequence.

`Contract` describes the launch, with the host code for each clause in `host.md`. It leaves the numbers, scale, choice of slots, spacing of states and addresses open. The text is for the call with no intermediate state saves.
-/

namespace Lachesis.GatedDelta
open Front

/-- The kernel's global arrays. The input and output state share one pool. -/
inductive Arr
  | q | key | v | gate | beta | out | cu | pool | rd | wr | work
  deriving DecidableEq

/-- The maps for queries, keys, values and output, with the token axis ending just before `rows`. -/
def fourMaps (q key v out rows : Nat) : List (Nat × Tmap) :=
  let place (i : Nat) := paramGeneric + slotSize * (i + 1)
  let narrow (base : Nat) : Tmap :=
    { base, axes := [⟨128, 2, 64, 1⟩, ⟨rows, 4096, 64, 1⟩, ⟨16, 256, 1, 1⟩], span := 128, atom := 16 }
  let wide (base : Nat) : Tmap :=
    { base, axes := [⟨128, 2, 64, 1⟩, ⟨rows, 8192, 64, 1⟩, ⟨2, 256, 1, 1⟩, ⟨16, 512, 1, 1⟩], span := 128, atom := 16 }
  [(place 5, narrow q), (place 7, narrow key), (place 9, wide v), (place 13, wide out)]

/-- CuTe's divider for `d`, on the range of dividends below `limit`. The parameter holds the divisor, a multiplier and two shifts. -/
def Divides (a d limit : Nat) : Prop :=
  a.field 0 4 = d ∧ ∀ n < limit,
    let hi := n * a.field 4 4 / 2 ^ 32
    (hi + (n - hi) / 2 ^ a.field 8 1) / 2 ^ a.field 9 1 = n / d

variable (k : KLaunch)

/-- The pointer at the front of the tensor argument, or the workspace pointer. -/
def Arr.addr (x : Arr) : Nat :=
  let i := match x with
    | .q => 26 | .key => 27 | .v => 28 | .gate => 11 | .beta => 12 | .out => 29
    | .cu => 15 | .pool => 16 | .rd => 18 | .wr => 19 | .work => 30
  (k.arg i).field 0 8

/-- Sequences, cumulative token counts and the total number of tokens. -/
def B : Nat := (k.arg 24).field 0 4
def start (b : Nat) : Nat := k.word (Arr.cu.addr k + 4 * b)
def T : Nat := start k (B k)

/-- The f32 scale applied to the output. -/
def scale : Nat := k.arg 21

/-- Pool size and distance in f32 numbers between slots. -/
def slots : Nat := (k.arg 16).field 16 4
def stride : Nat := (k.arg 16).field 48 8
def state (slot : Nat) : Nat := Arr.pool.addr k + 4 * stride k * slot

/-- The slot numbers as 32-bit words. A read slot of −1 starts from zero. -/
def readSlot (b : Nat) : Nat := k.word (Arr.rd.addr k + 4 * b)
def writeSlot (b : Nat) : Nat := k.word (Arr.wr.addr k + 4 * b)

/-- The extent in bytes, including any padding between slots. -/
def Arr.size : Arr → Nat
  | .q | .key => T k * 4096
  | .v | .out => T k * 8192
  | .gate | .beta => T k * 128
  | .cu => (B k + 1) * 4
  | .pool => 4 * (stride k * (slots k - 1) + 524288)
  | .rd | .wr => B k * 4
  | .work => 148 * 512

def Arr.align : Arr → Nat
  | .q | .key | .v | .gate | .beta | .out => 16
  | .pool => 32
  | .work => 128
  | .cu | .rd | .wr => 4

def maps (rows : Nat) : List (Nat × Tmap) :=
  fourMaps (Arr.q.addr k) (Arr.key.addr k) (Arr.v.addr k) (Arr.out.addr k) rows

/-- **What the host gives.** -/
structure Contract : Prop where
  arch : k.arch = Env.b300
  grid : k.grid = (min (B k * 32) 148, 1, 1)
  block : k.block = (384, 1, 1)
  cluster : k.cluster = (1, 1, 1)
  dyn : k.dyn = 226304
  /-- A nonempty step of positive lengths. Even the largest output fits a B300. -/
  batch : 0 < B k
  first : start k 0 = 0
  rising : ∀ b < B k, start k b < start k (b + 1)
  height : (k.arg 29).field 8 4 = T k
  room : Arr.out.size k ≤ 275040 * 2 ^ 20
  /-- One task per sequence and value head. -/
  tiles : k.arg 23 = B k * 32
  dividers : Divides (k.arg 24) (B k) (B k) ∧ Divides (k.arg 25) 32 (B k * 32)
  /-- No input negations or disabled lanes in the tensor core products. -/
  mma : ∀ i ∈ [0, 1, 2, 4], (k.arg i).field 1 1 % 2 = 0 ∧ (k.arg i).field 2 1 % 2 = 0 ∧
    (k.arg i).field 16 16 = 0
  /-- The initial maps cover the whole step. The device can also represent the four maps of every nonempty prefix. -/
  maps : k.maps = GatedDelta.maps k (T k)
  encoded : ∀ n < T k, ∀ p ∈ GatedDelta.maps k (n + 1), ∃ y < 2 ^ 1024, k.mapOf y = some p.2
  /-- Both state arguments give the same pool, each slot dense in head, value, key order. -/
  pool : ∀ i ∈ [16, 17], (k.arg i).field 0 8 = Arr.pool.addr k ∧ (k.arg i).field 24 8 = 128 ∧
    (k.arg i).field 32 8 = 16384 ∧ (k.arg i).field 40 8 = 32768 ∧ (k.arg i).field 48 8 = stride k
  pitch : 524288 ≤ stride k ∧ 128 ∣ stride k
  /-- Each sequence has its own write slot, read in place if resumed. -/
  indices : ∀ b < B k, writeSlot k b < slots k ∧ writeSlot k b < 2 ^ 31 ∧
    (readSlot k b = 0xffffffff ∨ readSlot k b = writeSlot k b)
  distinct : ∀ b < B k, ∀ c < b, writeSlot k b ≠ writeSlot k c
  /-- Only resumed slots must have been written. No mutable array shares bytes with another array. -/
  aligned : ∀ x : Arr, x.align ∣ x.addr k
  outputs : ∀ x ∈ [Arr.out, .pool, .work], k.Buffer (x.addr k) (x.size k)
  written : ∀ x : Arr, x ∉ [Arr.out, .pool, .work] → k.Written (x.addr k) (x.size k)
  resumed : ∀ b < B k, readSlot k b ≠ 0xffffffff → k.Written (state k (readSlot k b)) 2097152
  apart : ∀ x ∈ [Arr.out, .pool, .work], ∀ y : Arr, x ≠ y → Apart (x.addr k) (x.size k) (y.addr k) (y.size k)

end Lachesis.GatedDelta
