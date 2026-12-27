import Kernels.DeepSeekRouter.Producer.Actual

/-! # A row of traces and the values supplied to its loads

The row needs all 256 producer lanes. Only the first warp stores routes.
The reader of the shared sum table needs one elected store per group.
For the member and sigmoid arrays use the exact index the lane read.
-/

namespace Lachesis.Router.Producer
open Front Flow

def gateWord (g : Gate) (k : KLaunch) (r i : Nat) :=
  let j := 256*r+i
  match g with
  | .fp32 => k.word (Arr.logits.addr k + 4*j)
  | .bf16 => (k.word (Arr.logits.addr k + 4*(j/2))).field (2*(j%2)) 2

structure Token (g : Gate) (k : KLaunch) (S : Launches) (r : Nat) where
  lane : Nat → S.Thread
  d : ∀ i, Trace g k (lane i)
  producer : ∀ i < 256, (lane i).1.val = 0
  cta : ∀ i < 256, row (lane i) = r
  thread : ∀ i < 256, tid (lane i) = i

namespace Token

variable {g : Gate} {k : KLaunch} {S : Launches} {r : Nat}

theorem zero (W : Token g k S r) (i : Nat) (hi : i < 32) : group (W.lane i) = 0 := by
  unfold group
  rw [W.thread _ (by omega)]
  omega

def choice (W : Token g k S r) (i : Nat) (hi : i < 32) :=
  (W.d i).detail (W.zero i hi)

def value (W : Token g k S r) (i : Nat) := (W.d i).phase.scores.v
def score (W : Token g k S r) (i : Nat) := (W.d i).phase.scores.score
def correction (W : Token g k S r) (i : Nat) := (W.d i).phase.scores.narrow

def expert (W : Token g k S r) (i : Nat) :=
  if hi : i < 8 then (W.choice i (by omega)).expert else 0

def weight (W : Token g k S r) (i : Nat) :=
  if hi : i < 8 then (W.choice i (by omega)).weight % 65536 else 0

def member (W : Token g k S r) (i : Nat) (p : Pair) (v : Member p) :=
  p.value < 8 → v.reply = .num (W.score (32*p.value+i))

structure Received (W : Token g k S r) (sums : Nat → Nat) : Prop where
  bias : ∀ i < 256, (W.d i).phase.scores.correctionReply = .num (Router.bias k i)
  gate : ∀ i < 256, (W.d i).phase.scores.logitReply = .num (gateWord g k r i)
  joined : ∀ i < 256, ∀ m < rounds (W.lane i), ∀ q : Fin 32,
    ((W.d i).told m).ins q = some ⟨site g m,(W.d (i/32*32+q.val)).offer m⟩
  elected : ∀ j < 8, ∃ i < 256,
    i/32 = j ∧ isLeader (W.lane i) ∧ (W.d i).phase.sum = sums j
  group : ∀ i, ∀ hi : i < 8, (W.choice i (by omega)).groups.reply = .num (sums i)
  members : ∀ i, ∀ hi : i < 32,
    let d := W.choice i hi
    W.member i d.groups.a d.members.u ∧ W.member i d.groups.b d.members.v ∧
    W.member i d.groups.c d.members.w ∧ W.member i d.groups.d d.members.x
  saved : ∀ i, ∀ hi : i < 8, (W.choice i (by omega)).expert = stored (W.choice i (by omega)) i
  sigmoid : ∀ i, ∀ hi : i < 8, (W.choice i (by omega)).expert < 256 →
    (W.choice i (by omega)).reply = .num (W.value (W.choice i (by omega)).expert)

end Token
end Lachesis.Router.Producer
