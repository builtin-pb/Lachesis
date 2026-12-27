import Kernels.GatedDelta.ProtocolTrace

/-! # Ordering waits by the issues they require

A cut separates the updates needed at a slot from the waits for them.
Increasing a phase moves its cut forward, also on the words where the
slot changes hands twice per chunk. At a task boundary one only needs
to rule out updates from *later* tasks. -/

namespace Lachesis.GatedDelta.Protocol
open Front

def prefetch (j : Nat) := if j < 4 then 16 + 4 * j else single (j-4)

/-- Rank by which a delivery must have been issued, indexed by the
local chunk of the waiting thread. -/
def fullCut (j u : Nat) : Channel → Nat
  | .key => pair j + 25
  | .query => pair j + 42
  | .value => single j + 9
  | .gate => pair j + 30
  | .beta => pair j + 34
  | .qs => single j + (if u = 0 then 26 else 43)
  | .state => if (j+u) % 2 = 0 then pair (j+u) else single (j+u) + 5
  | .kk => pair j + (if u = 0 then 37 else 57)
  | .ks => single j + (if u = 0 then 18 else 28)
  | .inverse => single j + 23
  | .weights => single j + 35
  | .rounded => single j + 13
  | .residual => single j + 22
  | .correction => single j + 36
  | .decayed => single j + 40
  | .output => single j + 46

def backCut (j u : Nat) : Channel → Nat
  | .key => pair j
  | .query => pair j + 4
  | .value => pair j + 8
  | .gate => prefetch j
  | .beta => prefetch j + 2
  | .qs => single j + (if u = 0 then 15 else 34)
  | .state => if u = 0 then 0 else single j + 39
  | .kk => pair j + (if u = 0 then 24 else 43)
  | .ks => single j + (if u = 0 then 12 else 21)
  | .inverse => pair j + 36
  | .weights => pair j + 56
  | .output => single j + 33
  | _ => 0

/-- At a return the corresponding wait is for the *next* use.
At the end of a task the rank may lie beyond the end of its body. -/
def nextCut (j u : Nat) (x : Channel) : Nat :=
  match x with
  | .qs | .kk | .ks => if u = 0 then backCut j 1 x else backCut (j+x.depth) 0 x
  | .state => backCut j 1 x
  | _ => backCut (j+x.depth) 0 x

def Tick.Timed (t : Tick) (count : Nat) : Prop :=
  let x := t.channel
  (t.j < count ∨ x = .state ∧ t.j = count ∧ t.u = 0) ∧ t.u < 2 ∧
  (if t.back then x = .state → t.u = 0 → t.seat = none → t.j = 0 else True) ∧
  if t.seat = none then
    (if t.back then backCut t.j t.u x else fullCut t.j t.u x) ≤ t.rank
  else
    t.rank < (if t.back then nextCut t.j t.u x else fullCut t.j t.u x)

/-- The same stage, in different tasks. Every turn in the earlier
task is strictly earlier than every turn in the later task. -/
theorem far {i l a b c d : Nat} {s t : Tick} (si : s.Timed c) (tj : t.Timed d)
    (h : i < l) (h' : a+c ≤ b) (hw : s.channel.word s.back (a+s.j) =
      t.channel.word t.back (b+t.j)) :
    s.channel.turn i (a+s.j) s.u < t.channel.turn l (b+t.j) t.u := by
  obtain ⟨_, v, x, f, u, _⟩ := s
  obtain ⟨_, w, y, g, r, _⟩ := t
  simp only [Channel.word, MbWord.mk.injEq] at hw
  obtain ⟨rfl, rfl, mod⟩ := hw
  obtain ⟨sv, su, -⟩ := si
  cases x <;> simp [Channel.turn, Channel.depth] at sv su mod ⊢ <;> omega

set_option maxHeartbeats 2000000 in
/-- In one task a wait needs only arrivals ranked strictly before it.
No bound on the number of wraps through a stage. -/
theorem near {i a c m r p : Nat} {w : MbWord} {s t : Tick}
    (hs : s.Timed c) (ht : t.Timed c)
    (ha : s.op i a = .arrive w m p) (hq : t.op i a = .wait w r)
    (hm : m < r) : s.rank < t.rank := by
  obtain ⟨u, j, x, b, f, _|p'⟩ := s
  · simp [Tick.op, Channel.take] at ha
  obtain ⟨v, k, y, d, g, _|p''⟩ := t
  case some => simp [Tick.op, Channel.give] at hq
  simp only [Tick.op, Channel.give, Channel.take, MbOp.arrive.injEq,
    MbOp.wait.injEq] at ha hq
  obtain ⟨rfl, rfl, rfl⟩ := ha
  obtain ⟨e, rfl⟩ := hq
  simp only [Channel.word, MbWord.mk.injEq] at e
  obtain ⟨rfl, rfl, mod⟩ := e
  simp only [Tick.Timed, reduceCtorEq, ↓reduceIte] at hs ht
  change u < v
  have divmono : j ≤ k → j/2 ≤ k/2 := Nat.div_le_div_right
  have div1 : j+1 ≤ k → (j+1)/2 ≤ k/2 := Nat.div_le_div_right
  have div2 : j+5 ≤ k → (j+1)/2 ≤ (k-4)/2 := fun h => Nat.div_le_div_right (by omega)
  have div3 : j+f ≤ k+g → (j+f)/2 ≤ (k+g)/2 := Nat.div_le_div_right
  cases y <;> cases d <;>
    simp [fullCut, nextCut, backCut, prefetch, single, pair, Channel.turn, Channel.depth]
      at hs ht mod hm
  all_goals try split_ifs at hs ht
  all_goals omega

end Lachesis.GatedDelta.Protocol
