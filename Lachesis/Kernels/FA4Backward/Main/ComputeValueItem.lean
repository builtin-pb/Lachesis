import Kernels.FA4Backward.Main.ComputeValueSchedule

/-! # A cell's numerical events, including the scalar load of each result -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer
open Pulse (reduceBook)
open Load (statBook)

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x d r c k n g z : Nat}
  {a e : H.E} {op : AsyncOp} {p : Product t} {slot : Option Nat} {w : Grad}

structure Fetch (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) (i x g : Nat) : Prop where
  act : Data D H pos c r d e t (readAt D t i x g) .tcLd
  role : 4 ≤ warp t ∧ warp t < 12
  turn : i < work D t
  axis : x < 2
  half : g < 2
  cta : block t = c
  row : r < 128
  lo : 256*x+64*g ≤ d
  hi : d < 256*x+64*g+64
  reads : H.X.Reads e

structure Query (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) (i k : Nat) : Prop where
  act : Data D H pos c r d e t ((reduceBook D t).baseAt i+2+k) .tcLd
  role : warp t < 4
  turn : i < work D t
  half : k < 2
  cta : block t = c
  row : r < 128
  lo : 64 ≤ d
  hi : d < 128
  reads : H.X.Reads e

structure Burst (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) (w : Grad) (k : Nat) : Prop where
  act : Data D H pos c r d e t ((statBook D t).baseAt (work D t)+Final.atBurst D t w k) .tcLd
  role : 4 ≤ warp t ∧ warp t < 12
  cta : block t = c
  row : r < 128
  lo : (if w=.v then 128 else 384) ≤ d
  hi : d < (if w=.v then 128 else 384) + 128
  reads : H.X.Reads e

/-- The root thread indexes all items, including the actions performed
on the peer CTA. -/
inductive Item (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (c r d : Nat) (e : H.E) : Nat → Prop where
  | matrix {z k : Nat} (a : Matrix D H pos t c r d e z k) : Item D H pos t c r d e (2*k)
  | factor {i x j : Nat} (a : Factor D H pos t c r d e i x j) : Item D H pos t c r d e (2*lastStat i x+1)
  | put {u : S.Thread} {i x g : Nat} (a : Put D H pos u c r d e i x g) : Item D H pos t c r d e (2*lastStat i x+1)
  | fetch {u : S.Thread} {i x g : Nat} (a : Fetch D H pos u c r d e i x g) : Item D H pos t c r d e (2*lastStat i x)
  | query {u : S.Thread} {i g : Nat} (a : Query D H pos u c r d e i g) : Item D H pos t c r d e (2*dqAt D t i 1 7)
  | burst {u : S.Thread} {w : Grad} {g : Nat} (a : Burst D H pos u c r d e w g) : Item D H pos t c r d e (2*lastFinal D t w)

theorem Item.touch (a : Item D H pos t c r d e k) : Touch H e (some 1,.cell c r d) := by
  cases a with
  | matrix a | factor a | put a | fetch a | query a | burst a => exact a.act.touch

theorem Item.payload (a : Item D H pos t c r d e k) : Payload H e := by
  cases a with
  | matrix a | factor a | put a | fetch a | query a | burst a => exact a.act.payload

theorem put_bounds (a : Put D H pos u c r d e i x g) :
    256*x+32*g ≤ d ∧ d < 256*x+32*g+32 := by
  have := Compute.group_bound u
  have lo := a.lo
  have hi := a.hi
  unfold Compute.writeCol at lo hi
  omega

theorem Pairing.turn (h : Pairing D t c) (cta : block u = c) : work D u = work D t := by
  have even := h.even
  have eq := (Load.peer_indices D even (cta.trans h.rank) (by omega)).2.2.2
  rw [work,work,firstTile,firstTile,eq]

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Item.touch
#print axioms Lachesis.Backward.Main.Tensor.Pairing.turn
