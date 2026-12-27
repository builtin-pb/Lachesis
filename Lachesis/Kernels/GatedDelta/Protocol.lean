import Kernels.GatedDelta.Setup
import Kernels.FA4Causal.Ring.Word

/-! # The two directions of each pipeline

A slot is a physical stage of a channel. For that slot, the full word
records deliveries and the return word records releases. Four input
channels of the product warp have no return word in use. Their uses
are reported by the products' own full words.

A phase is zero based at an update and counts completed phases at a
wait. A seat identifies one update within a phase. The two half-tile
copies of a loader each own a seat in addition to the expectation. -/

namespace Lachesis.GatedDelta

inductive Channel
  | key | query | value | gate | beta | qs | state | kk | ks | inverse | weights
  | rounded | residual | correction | decayed | output
  deriving DecidableEq, Repr

namespace Channel

def depth : Channel → Nat
  | .key => 4
  | .query | .kk | .weights | .output => 2
  | .value | .inverse => 3
  | .gate | .beta => 5
  | _ => 1

/-- The first full word. The return array follows the full array. -/
def base : Channel → Nat
  | .key => 0 | .query => 64 | .value => 96 | .gate => 144
  | .beta => 224 | .qs => 304 | .state => 320 | .kk => 336
  | .ks => 368 | .inverse => 384 | .weights => 432 | .rounded => 464
  | .residual => 480 | .correction => 496 | .decayed => 512 | .output => 528

def paired : Channel → Bool
  | .rounded | .residual | .correction | .decayed => false
  | _ => true

def fullCount : Channel → Nat
  | .gate | .beta => 32
  | .inverse | .weights | .rounded | .residual | .correction | .decayed | .output => 128
  | _ => 1

def backCount : Channel → Nat
  | .key | .query => 2
  | .value => 4
  | .gate => 256
  | .inverse | .weights => 1
  | .output => 32
  | _ => 128

def parts : Channel → List Nat
  | .key | .query | .value => [8192, 8192]
  | _ => []

/-- Task i, absolute chunk n, subturn u. Initial state is an extra
turn per task. The two products in one slot alternate on every use. -/
def turn (x : Channel) (i n u : Nat) : Nat :=
  match x with
  | .state => n + i + u
  | .qs | .ks | .kk => 2 * (n / x.depth) + u
  | _ => n / x.depth

theorem depth_pos (x : Channel) : 0 < x.depth := by cases x <;> decide

end Channel

structure MbWord where
  channel : Channel
  back : Bool
  stage : Nat
  deriving DecidableEq, Repr

namespace MbWord
variable (w : MbWord)

def live : Prop := w.stage < w.channel.depth ∧ (w.back → w.channel.paired)

def off : Nat :=
  w.channel.base + 8 * ((if w.back then w.channel.depth else 0) + w.stage)

def mode : Exec.Ring.Mode :=
  if w.back then .ring w.channel.backCount [] else .ring w.channel.fullCount w.channel.parts

theorem valid : w.mode.Valid := by
  obtain ⟨x, b, j⟩ := w
  cases b <;> cases x <;> simp [mode, Exec.Ring.Mode.Valid, Channel.backCount,
    Channel.fullCount, Channel.parts]

end MbWord

inductive MbOp
  | wait (word : MbWord) (phase : Nat)
  | arrive (word : MbWord) (phase seat : Nat)
  deriving DecidableEq, Repr

namespace Channel

def word (x : Channel) (back : Bool) (n : Nat) : MbWord := ⟨x, back, n % x.depth⟩

def take (x : Channel) (back : Bool) (i n u : Nat) : MbOp :=
  .wait (x.word back n) (x.turn i n u + if back then 0 else 1)

def give (x : Channel) (back : Bool) (i n u seat : Nat) : MbOp :=
  .arrive (x.word back n) (x.turn i n u) seat

end Channel

end Lachesis.GatedDelta
