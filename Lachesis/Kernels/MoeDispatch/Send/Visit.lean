import Kernels.MoeDispatch.Send.Schedule

/-! # Dispatch instructions, with their loop indices

An instruction position determines the lane, CTA, and all preceding
replies. Keep the tensor, vector and destination indices on the last
three cases of the copy. They select both the read and the store. -/

namespace Lachesis.Dispatch.Send.Plan
open Front
open AllReduce (sharedVec)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (fun _ => True)} {j r n z u : Nat}
    (p : Plan P j r n z u)

def elected := leads (p.a.lane.expert u) u (p.a.lane.peers u)
def addStep := p.a.lane.allocAt (rowAt t.1.val n) u + 11
def mapStep := p.a.lane.mapAt (rowAt t.1.val n) u
def occupied := p.a.lane.ticket u % 2^32 < C.slots j

instance : Decidable p.occupied := by unfold occupied; infer_instance

def cellStep (d : Nat) :=
  p.a.lane.cellsAt (rowAt t.1.val n) u +
    if p.occupied then (if d = 3 then 49 else 14 + 12*d)
    else if d = 3 then 17 else 6 + 4*d

def cellValue (d : Nat) :=
  if p.occupied then destCell C j r (p.a.lane.peer u) (p.a.lane.ticket u) d else 0

def payloadStep (d : Nat) := p.a.bundle.pos u (p.gate+1+12) d
def vecStep (d k : Nat) := (p.a.bundle d).pos d u (start (p.payloadStep d) d u) k
def colStep (d k a : Nat) := (p.a.bundle d k).atCol (p.vecStep d k) a
def ptr (d k a : Nat) := (p.a.bundle d k).pointers a
def input (d k : Nat) := (p.a.bundle d k).data

inductive Visit : Nat → Record → Prop where
  | start : Visit 0 ⟨[[.asyncWait .start]],[]⟩
  | grid {i} : Visit i ⟨[[.asyncWait .grid]],[]⟩
  | arg {i a b} (bound : a < 8) : Visit i (scalar (S:=S) t.1 a b)
  | param {i a b v} : Visit i (field (S:=S) t.1 a b v)
  | id (hn : n ≠ 0) (hu : u < 8) :
      Visit (rowAt t.1.val n+2+11) (readVec (heapVec t.1.val 10 (32*z+4*u) 4 1) .weak p.a.lane.id.told)
  | vote {m} (hn : n ≠ 0) (hu : u < 32) (hm : m < 4) :
      Visit (p.offerAt m) (ballot (S:=S) t m (voteSite m) (voteArg (p.a.lane.expert u) m)
        (p.a.lane.votes.atVote m))
  | add (hn : n ≠ 0) (hu : u < 8) (won : p.elected) :
      Visit p.addStep (increment t.1.val r (At.sent (rank (p.a.lane.expert u))) .relaxed p.a.lane.counter)
  | q (hn : n ≠ 0) (hu : u < 8) :
      Visit (p.mapStep+6) (writeVec (heapVec t.1.val r (At.ranks+(32*z+4*u)) 4 1)
        .weak 4 [p.a.lane.peer u])
  | y (hn : n ≠ 0) (hu : u < 8) :
      Visit (p.mapStep+10) (writeVec (heapVec t.1.val r (At.indices C.capacity+(32*z+4*u)) 4 1)
        .weak 4 [p.a.lane.ticket u])
  | scratchQ (hn : n ≠ 0) (hu : u < 8) :
      Visit (p.mapStep+14) (writeVec (sharedVec t.1.val t.2.1.val scratchName (4*u) 4 1)
        .weak 4 [p.a.lane.peer u])
  | scratchY (hn : n ≠ 0) (hu : u < 8) :
      Visit (p.mapStep+15) (writeVec (sharedVec t.1.val t.2.1.val scratchName (4*u+32) 4 1)
        .weak 4 [p.a.lane.ticket u])
  | publish {d} (hn : n ≠ 0) (hu : u < 8) (hd : d < 4) :
      Visit (p.cellStep d) (destWrite (S:=S) t u d (p.cellValue d))
  | ready (hn : n ≠ 0) :
      Visit p.gate (barrier (S:=S) t (firstMeet u) Site.destinations p.a.destinations)
  | get {d k} (hn : n ≠ 0) (hd : d < 4) (hv : k < iters d u) :
      Visit (p.vecStep d k+2) (sourceRead t.1.val d z (byteAt u k) (p.input d k))
  | dest {d k a} (hn : n ≠ 0) (hd : d < 4) (hv : k < iters d u) (ha : a < 8) :
      Visit (p.colStep d k a) (destRead (S:=S) t d a (p.ptr d k a))
  | put {d k a} (hn : n ≠ 0) (hd : d < 4) (hv : k < iters d u) (ha : a < 8)
      (go : ¬skip (p.ptr d k a)) :
      Visit (p.colStep d k a+4)
        (vectorStore (S.prog.env t) ((pointer (p.ptr d k a)+byteAt u k)%2^64) (quad (p.input d k)))
  | copied (hn : n ≠ 0) :
      Visit p.sent (barrier (S:=S) t (firstMeet u+1) Site.copied p.a.copied)
  | finish {i rc} (h : (i,rc) ∈ p.last.records (S:=S) t C p.triggerAt j r n u (beforeDone n u)) :
      Visit i rc

end Lachesis.Dispatch.Send.Plan
