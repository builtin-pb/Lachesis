import Kernels.FA4Backward.Main.PulseWait
import Kernels.FA4Backward.Main.LoadReadTicket

/-! # Numbering the internal messages

Both ranks use the same phase numbers. The thread that can send a
given seat is determined by the physical destination, the offset and
the seat. The peer arms and completes the exchange. The local
writer supplies the other arrival on that word. -/

namespace Lachesis.Backward.Main.Pulse
open Front Setup Exec Load

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {a e q : H.E} {w : Word} {i j n m c p k r : Nat}

def base (c : Nat) := c-c%2
def peer (c : Nat) := base c + (1-c%2)

def source (p c k : Nat) :=
  if p = 72 ∨ p = 88 ∨ p = 96 then c+k/8
  else if p = 152 then c+k/4
  else if p = 352 then c+k
  else if p = 296 then peer c
  else if p = 328 then c
  else if p = 104 then if k = 0 then c else peer c
  else if p = 344 then if k = 1 then c else peer c
  else base c

def sender (p k : Nat) :=
  if p = 72 ∨ p = 88 ∨ p = 96 then 4+k%8
  else if p = 152 then k%4
  else if p = 352 ∨ p = 104 then 14
  else if p = 328 then 13
  else if p = 344 then 8
  else 12

def stamp (p c k : Nat) : Stamp :=
  if p = 344 then if k = 2 then .completion else .localRmw
  else if p ∈ [64,80,112,120,144,336] then .commit (c%2)
  else .localRmw

structure Seat (D : Setup S) (t : S.Thread) (p c k : Nat) : Prop where
  active : Active D t
  port : p ∈ offsets
  limit : k < (Word.internal p).slots
  anchor : p ∈ [72,88,96,152,352] → c%2 = 0
  blockEq : block t = source p c k
  warpEq : warp t = sender p k
  laneEq : lane t = if p = 296 then k else if p = 344 then 0 else leader D t

theorem Seat.unique (x : Seat D t p c k) (y : Seat D u p c k) : t = u := by
  have be := x.blockEq.trans y.blockEq.symm
  have we := x.warpEq.trans y.warpEq.symm
  have le : lane t = lane u := by rw [x.laneEq,y.laneEq,leader,leader,be,we]
  exact Setup.thread_ext (x.active.launch.trans y.active.launch.symm) be
    (by unfold warp at we; unfold lane at le; omega)

theorem Seat.index (x : Seat D t p c k) (y : Seat D t p c r)
    (same : (stamp p c k).name t i = (stamp p c r).name t j) : k = r := by
  have be := x.blockEq.symm.trans y.blockEq
  have we := x.warpEq.symm.trans y.warpEq
  have le := x.laneEq.symm.trans y.laneEq
  have kl := x.limit
  have rl := y.limit
  have port := x.port
  simp only [offsets,List.mem_cons,List.not_mem_nil,or_false] at port
  rcases port with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [Word.internal,Ring.Mode.slots,source,sender,peer,base] at be we le kl rl
  all_goals try omega
  all_goals
    have sk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    have sr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases sk with rfl|rfl|rfl <;> rcases sr with rfl|rfl|rfl <;>
      simp [stamp,Stamp.name] at be same ⊢ <;> omega

def reduceBook (D : Setup S) (t : S.Thread) : Book :=
  ⟨lead D t ++ Reduce.start t,Reduce.iteration D t,work D t⟩

def relayBook (D : Setup S) (t : S.Thread) : Book :=
  ⟨lead D t,Relay.step D t,work D t⟩

def book (D : Setup S) (t : S.Thread) (p : Nat) :=
  if p = 152 then reduceBook D t
  else if p = 352 ∨ p = 104 then relayBook D t
  else if p ∈ [72,88,96,344] then statBook D t
  else mmaBook D t

def page (p i : Nat) := if p ∈ [96,144,336] then i+1 else i

end Lachesis.Backward.Main.Pulse
#print axioms Lachesis.Backward.Main.Pulse.Seat.index
