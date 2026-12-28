import Kernels.MoeDispatch.Send.Atomic
import Kernels.MoeDispatch.Send.Arguments
import Kernels.MoeDispatch.Spin
import Kernels.MoeDispatch.Launch.Bank

/-! # The last block of dispatch

Lane zero either sees an empty grid or tests the release increment.
Its shuffle tells warp zero whether to finish the exchange. After
a GPU acquire in lane zero and a warp barrier, the first eight lanes
each send one count and one flag. All exit paths use the same return.
-/

namespace Lachesis.Dispatch
open Front Lachesis.Flow
open AllReduce (VectorRead)

abbrev Site.lastWarp := 744
abbrev Site.passCount := 750
abbrev Site.sendSpin := 804
abbrev Site.sendExit := 809

namespace Finish
noncomputable section
variable {S : Launches}

/-- Step numbers start at the launch-dependents instruction. -/
def shuffleAt (i n u : Nat) := if u ≠ 0 ∨ n = 0 then i+9 else i+13
def passAt (i n u : Nat) := shuffleAt i n u + (if u = 0 then 6 else 5)
def flagAt (i u : Nat) := if u < 8 then i+29 else i+2
def acquireAt (i u : Nat) := if u < 8 then i+28 else i+7

def word (u : Nat) := ind (u = 0)
def vote (n u : Nat) (a : VectorRead) :=
  if u ≠ 0 ∨ n = 0 then word u else ind ((a.get 0+1)%2^32 = n)

def arrival (κ : Fin S.launches.length) (C : Calls) (i r n u : Nat) (a : VectorRead) : Actions :=
  if u ≠ 0 ∨ n = 0 then [] else
    [(i+8,Send.field (S:=S) κ 14400 8 (C.buffer r r + At.done)),
     (i+9,Send.increment κ.val r At.done .release a)]

/-- The source can be absent in a walk before its offers are verified.
D-SH adds a failure stage after the rendezvous in that case. -/
def shuffle (t : S.Thread) (m x : Nat) (v : Told) : Record :=
  let b := ballot (S:=S) t m Site.lastWarp x v
  if (v.ins 0).isSome then b else b.fail

def pass (t : S.Thread) (m : Nat) (v : Told) : Record :=
  ⟨rendezvous (S:=S) t m Site.passCount 0 v true,[]⟩

structure Bid where
  done : VectorRead
  offers : Told
  other : Nat

def Bid.value (b : Bid) := ((b.offers.ins 0).map Offer.arg).getD b.other
def Bid.chosen (b : Bid) := b.value % 2^32 ≠ 0
instance (b : Bid) : Decidable b.chosen := inferInstanceAs (Decidable (b.value%2^32 ≠ 0))

def Bid.records (b : Bid) (t : S.Thread) (C : Calls) (i r n u m : Nat) : Actions :=
  arrival (S:=S) t.1 C i r n u b.done ++
  [(shuffleAt i n u,shuffle (S:=S) t m (vote n u b.done) b.offers)]

def handoff (t : S.Thread) (i n u m : Nat) (v : Told) : Actions :=
  (if u = 0 then [(shuffleAt i n u+5,⟨[[.fence (.thread .acquire .gpu)]],[]⟩)] else []) ++
  [(passAt i n u,pass (S:=S) t (m+1) v)]

structure Count where
  phase : VectorRead
  value : VectorRead

def Count.records (a : Count) (κ : Fin S.launches.length) (C : Calls) (i r u : Nat) : Actions :=
  if u < 8 then
    [(i+2,Send.field (S:=S) κ 10288 8 (C.buffer r r)),
     (i+4,readVec (heapVec κ.val r 0 4 1) .weak a.phase.told),
     (i+6,Send.field (S:=S) κ 12344 8 (C.buffer r r + At.sent 0)),
     (i+19,readVec (heapVec κ.val r (At.sent u) 4 1) .weak a.value.told),
     (i+20,Send.field (S:=S) κ (12352+8*u) 8 (C.buffer r u + At.received 0 0)),
     (i+23,writeVec (heapVec κ.val u (At.received (bank (a.phase.get 0)) r) 4 1) .weak 4 [a.value.get 0])]
  else []

structure Flag where
  phase : VectorRead
  spin : Told

/-- Dispatch posts the odd tag immediately before the stored even tag. -/
def Flag.value (a : Flag) := (a.phase.get 0 + 4294967295)%2^32

def Flag.records (a : Flag) (κ : Fin S.launches.length) (C : Calls) (i r u : Nat) : Actions :=
  [(i+1,Send.field (S:=S) κ 10288 8 (C.buffer r r)),
   (i+3,readVec (heapVec κ.val r 0 4 1) .weak a.phase.told),
   (i+5,⟨[[.fence (.thread .release .sys)]],[]⟩)] ++
  (if u < 8 then
    [(i+12,Send.field (S:=S) κ (8240+8*u) 8 (C.buffer r u + At.dispatch 0)),
     (i+14,writeVec (heapVec κ.val u (At.dispatch r) 4 1) (.strong .relaxed .sys) 4 [a.value]),
     (i+21,Send.field (S:=S) κ (8240+8*r) 8 (C.buffer r r + At.dispatch 0)),
     (i+24,Dispatch.spin (heapBytes κ.val r (At.dispatch u) 4) a.value a.spin)]
  else []) ++ [(acquireAt i u,⟨[[.fence (.thread .acquire .sys)]],[]⟩)]

structure Data where
  first : Bool
  bid : Bid
  warp : Told
  count : Count
  flag : Flag

namespace Data
variable (a : Data)

def meetings (m u : Nat) :=
  if u < 32 then if a.bid.chosen then m+2 else m+1 else m

def last (i n u : Nat) :=
  if u < 32 then if a.bid.chosen then acquireAt (flagAt (passAt i n u+1) u) u+1
    else shuffleAt i n u+3 else i+3

def endStep (i n u : Nat) := a.last i n u+1

def body (t : S.Thread) (C : Calls) (i r n u m : Nat) : Actions :=
    if u < 32 then
      a.bid.records (S:=S) t C i r n u m ++
        if a.bid.chosen then
          handoff (S:=S) t i n u m a.warp ++
          a.count.records (S:=S) t.1 C (passAt i n u+1) r u ++
          a.flag.records (S:=S) t.1 C (flagAt (passAt i n u+1) u) r u
        else []
    else []

def records (t : S.Thread) (C : Calls) (i _j r n u m : Nat) : Actions :=
  trigger i a.first ++ a.body (S:=S) t C i r n u m ++ [(a.last i n u,⟨[[.exit]],[]⟩)]

end Data
end
end Finish
end Lachesis.Dispatch
