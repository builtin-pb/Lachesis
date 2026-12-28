import Kernels.FA4Backward.Main.LoadReadSpots
import Kernels.FA4Backward.Main.LoadReadStamp
import Kernels.FA4Backward.Main.Shape

/-! # Send positions and the thread for each seat

Every loader handles its own bytes. Rank one votes into rank zero.
Commit positions belong to the issuing warp of rank zero; one
commit supplies the two distinct return words. The release of a
statistic is distinguished by compute warp, not lane election. -/

namespace Lachesis.Backward.Main.Load.Feed
open Front Setup Exec Main.Bundle

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {i j k r c : Nat} {z : Feed} {b : Bool}

/-- Seat one is a vote only at an even tensor word. -/
def extra (z : Feed) (c k : Nat) :=
  decide (z.localWord = false ∧ c%2 = 0 ∧ k = 1)

def side (z : Feed) (b : Bool) (c k : Nat) := if b then !z.extra c k else false

def stamp (z : Feed) (b : Bool) (c k : Nat) : Stamp :=
  if b then if k = 0 ∨ z.extra c k then .localRmw else .completion
  else if z.localWord then .localRmw else .commit (c%2)

def fromBlock (z : Feed) (b : Bool) (c k : Nat) :=
  if b then (if z.extra c k then c+1 else c)
  else if z.localWord then c else c-c%2

def selected (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (k : Nat) : Prop :=
  if (!b) && z.localWord then lane t = 0 ∧ warp t = 4+k else lane t = leader D t

def sendQ (D : Setup S) (t : S.Thread) (i : Nat) :=
  (if i = 0 then (a887 D t).length + (Issuer.report D t 833 64).length
   else (a1117 D t).length + (Issuer.report D t 1052 64).length) + 4

def sendBack (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) : Nat :=
  match z with
  | .q => sendQ D t i
  | .g => (if i = 0 then (Issuer.warm D t).length
           else (Issuer.turn D t (i-1)).length)-1
  | .qt => if i < work D t-1 then (Issuer.a1114 D t i).length-1
           else (Issuer.report D t 1333 112).length + 3 + (aK D t 1341 (Issuer.acc i)).length + 1
  | .log => (Compute.probabilities D t i).length - 1
  | .dot => (Compute.probabilities D t i).length + (Compute.lowActs t i).length +
      (Compute.highActs t i).length + (Compute.returned D t).length +
        (Compute.writes t 132096).length + 1
  | .kt => 0

def send (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (i k : Nat) :=
  if b then z.slot true D t i + (if i = 0 ∧ z ≠ .qt then 2 else 3) +
      (if k = 0 then 0 else 2 + 2*(k-nFull (block t) z.ready))
  else z.sendBack D t i

def sendAt (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (i k : Nat) :=
  z.pageStart b D t i + z.send b D t i k

def releases (z : Feed) (n i : Nat) := decide (z ≠ .kt ∧ (z ≠ .qt ∨ i = n-1))

def voteAt (z : Feed) (D : Setup S) (t : S.Thread) (i : Nat) :=
  z.pollAt false D t i + (if z.releases (work D t) i then 3 else 2)

def postAt (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (c i k : Nat) :=
  if b && z.extra c k then z.voteAt D t i else z.sendAt b D t i k

def count (z : Feed) (b : Bool) (c i : Nat) :=
  if b then nFull c z.ready+(parts z.ready i).length else if z.localWord then 8 else 1

structure Ticket (z : Feed) (b : Bool) (D : Setup S) (t : S.Thread) (c i k : Nat) : Prop where
  active : Active D t
  role : z.roleOf (z.side b c k) t
  chosen : z.selected b D t k
  turn : i < work D t
  kt : z = .kt → b = true ∧ i = 0
  blockEq : block t = z.fromBlock b c k
  limit : k < z.count b c i

theorem mode_eq (z : Feed) (b : Bool) (c i : Nat) (ok : z = .kt → b = true) :
    Word.mode (.mb c (z.offset b)) i = z.mode b c i := by
  cases b
  · apply Word.mode_empty
    cases z <;> first | decide | exact False.elim (Bool.noConfusion (ok rfl))
  apply Word.mode_full
  cases z <;> decide

theorem slots (z : Feed) (b : Bool) (c i : Nat) (ok : z = .kt → b = true) :
    (Word.mode (.mb c (z.offset b)) i).slots = z.count b c i := by
  rw [mode_eq _ _ _ _ ok]
  cases b
  · cases z <;> rfl
  rfl

theorem nFull_eq (z : Feed) (c : Nat) :
    nFull c z.ready = if z.localWord then 1 else 2-c%2 := by
  cases z <;> simp [nFull,ready,localWord]

theorem extra_eq {c k : Nat} : z.extra c k = true ↔ nFull c z.ready = 2 ∧ k = 1 := by
  rw [nFull_eq]
  cases e : z.localWord <;> simp [extra,e]
  omega

theorem extra_zero : z.extra c 0 = false := by simp [extra]

theorem extra_part (z : Feed) (c k : Nat) :
    z.extra c (nFull c z.ready + k) = false := by
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,extra_eq]
  omega

namespace Ticket

theorem cluster (h : z.Ticket b D t c i k) :
    c-c%2 = block t-block t%2 := by
  have eq := h.blockEq
  cases b <;> simp only [fromBlock,extra,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte] at eq <;>
    split at eq <;> omega

theorem even (h : z.Ticket false D t c i k) (tile : z.localWord = false) :
    block t%2 = 0 := by
  have eq := h.blockEq
  simp only [fromBlock,tile,Bool.false_eq_true,↓reduceIte] at eq
  omega

theorem unique (h : z.Ticket b D t c i k) (g : z.Ticket b D u c i k) : t = u := by
  have eq := h.blockEq.trans g.blockEq.symm
  have hp := h.chosen
  have gp := g.chosen
  have ht := h.role
  have gt := g.role
  have we : warp t = warp u := by
    cases b <;> cases e : z.localWord <;> cases v : z.extra c k <;>
      simp [roleOf,selected,side,e,v] at ht gt hp gp
    all_goals first | omega | simp [extra,e] at v
  have le : lane t = lane u := by
    unfold selected at hp gp
    split at hp
    next e =>
      rw [ite_eq_left e] at gp
      exact hp.1.trans gp.1.symm
    next e =>
      rw [ite_eq_right e] at gp
      rw [hp,gp,leader,leader,eq,we]
  exact Setup.thread_ext (h.active.launch.trans g.active.launch.symm) eq
    (by unfold warp at we; unfold lane at le; omega)

theorem witness (h : z.Ticket b D t c i k) (ne : z ≠ .kt) :
    z.Valid b (work D t) i := by
  refine ⟨?_,fun eq => (ne eq).elim⟩
  have hi := h.turn
  split
  · exact hi.le
  exact hi

end Ticket

end Lachesis.Backward.Main.Load.Feed
#print axioms Lachesis.Backward.Main.Load.Feed.Ticket.unique
