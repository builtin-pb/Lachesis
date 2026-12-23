import Proofs.Snapshot.Fp8Gemm.Iterations.Recipients
import Proofs.Snapshot.Fp8Gemm.Iterations.Workers

/-! # One 48 KiB expectation per pair, six 8 KiB deliveries, and one return to a leader or two to a follower -/
namespace Lachesis.Gemm.Inputs
open Front Project Flow Scheduler Reader Traffic Prologue Iterations

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {u : Fin ℓ.nctas} {r : Fin 4}
  {n i : Nat}

  {h : Host ℓ program a b c} {v : View h runs G} {win : Nat → Nat → Fin 32}
  {p : Fin 2} {s : Fin 8} {m : Nat} {e f q : E} {d : Input}

open Protocol (Batch)

inductive Channel
  | full (pair : Fin 2)
  | empty (rank : Fin 4)
  deriving DecidableEq

inductive Seat
  | arm
  /-- A piece for the pair's leader (side 0) or follower (side 1). -/
  | copy (d : Input) (side : Fin 2)
  | release (pair : Fin 2)
  deriving DecidableEq

abbrev Key := Channel × Fin 8

def group (r : Fin 4) : Fin 2 := ⟨r.val/2,by omega⟩
def lead (p : Fin 2) : Fin 4 := ⟨p.val*2,by omega⟩

def rank : Channel → Fin 4
  | .full p => lead p
  | .empty r => r

def offset (w : Key) := (match w.1 with | .full _ => 0 | .empty _ => 64) + 8*w.2.val

def location (ℓ : KLaunch) (u : Fin ℓ.nctas) (w : Key) :=
  bytes (ℓ.clusters.cta u (rank w.1)) (offset w) 8

def turn (s : Fin 8) (n : Nat) := n*8 + s.val
def slot (n : Nat) : Fin 8 := ⟨n%8,by omega⟩

@[simp] theorem stage (s : Fin 8) (n : Nat) : turn s n % 8 = s.val := by unfold turn; omega
@[simp] theorem lap (s : Fin 8) (n : Nat) : turn s n / 8 = n := by unfold turn; omega
@[simp] theorem unturn (n : Nat) : turn (slot n) (n/8) = n := by simp only [slot,turn]; omega

def size : Channel → MbCount
  | .full _ => ⟨1,by decide,by decide⟩
  | .empty r => ⟨r.val%2+1,by omega,by omega⟩

def pieces : Finset Seat :=
  {.copy (.A 0) 0,.copy (.A 1) 0,.copy .B 0,.copy (.A 0) 1,.copy (.A 1) 1,.copy .B 1}

/-- Who sends a piece to a side of a pair: to the follower its leader; to the leader the follower of the pair that the
half's number names, or its own for `B`. -/
def source (p : Fin 2) (d : Input) (side : Fin 2) : Fin 4 :=
  if side = 1 then lead p else match d with
    | .A i => ⟨2*i.val+1,by omega⟩
    | .B => ⟨2*p.val+1,by omega⟩

def member (p side : Fin 2) : Fin 4 := ⟨2*p.val+side.val,by omega⟩

/-- Which of its copy's units it is: a follower's `A` has one for each pair. -/
def which (p : Fin 2) (d : Input) (side : Fin 2) : Nat :=
  match d with
  | .A _ => if side = 0 then p.val else 0
  | .B => 0

theorem sends (p : Fin 2) (d : Input) (side : Fin 2) : d.sent (source p d side) ∧
    (d.peers (source p d side))[which p d side]? = some (member p side).val := by
  rcases d with i|_
  · revert p side i; decide
  revert p side; decide

/-- Each unit a rank sends is one seat. -/
theorem seated {r : Fin 4} {d : Input} {m q : Nat} (sent : d.sent r) (kth : (d.peers r)[m]? = some q) :
    ∃ p side, q = (member p side).val ∧ r = source p d side ∧ m = which p d side := by
  have small : m < 2 := (List.getElem?_eq_some_iff.mp kth).1.trans_le (by rcases d with i|_ <;> simp [Input.peers]; split <;> simp)
  have lt := (Input.rank (List.mem_of_getElem? kth) r.isLt).1
  rcases d with i|_
  · have : ∀ (r : Fin 4) (m : Fin 2) (q : Fin 4) (i : Fin 2), (Input.A i).sent r → ((Input.A i).peers r)[m.val]? = some q.val →
        ∃ p side, q.val = (member p side).val ∧ r = source p (.A i) side ∧ m.val = which p (.A i) side := by decide
    exact this r ⟨m,small⟩ ⟨q,lt⟩ i sent kth
  have : ∀ (r : Fin 4) (m : Fin 2) (q : Fin 4), (Input.B.peers r)[m.val]? = some q.val →
      ∃ p side, q.val = (member p side).val ∧ r = source p .B side ∧ m.val = which p .B side := by decide
  exact this r ⟨m,small⟩ ⟨q,lt⟩ kth

theorem source_inj (p : Fin 2) (d : Input) {s s' : Fin 2} (eq : source p d s = source p d s') : s = s' := by
  rcases d with i|_
  · revert p s s' i; decide
  revert p s s'; decide

/-- A leader loads for its follower alone, whose memory its own pair reads. A follower loads for both leaders. -/
def returns (r : Fin 4) : Finset Seat := if r.val%2 = 0 then {.release (group r)} else {.release 0,.release 1}

def dues : Channel → Batch Seat
  | .full _ => .transfer pieces .arm 8192
  | .empty r => .uniform (returns r) 1

theorem six : pieces.card = 6 := by decide

theorem due (p : Fin 2) (d : Input) (side : Fin 2) : Seat.copy d side ∈ (dues (.full p)).due := by
  rcases d with i|_
  · revert p side i; decide
  revert p side; decide

/-- A pair returns a slot to exactly the ranks that send it a piece. -/
theorem back (r : Fin 4) (p : Fin 2) : Seat.release p ∈ (dues (.empty r)).due ↔ r.val ∈ Iterations.returned (lead p) := by
  revert r p; decide

theorem awaited (p : Fin 2) (d : Input) (side : Fin 2) : Seat.release p ∈ (dues (.empty (source p d side))).due := by
  rcases d with i|_
  · revert p side i; decide
  revert p side; decide

theorem feeds {r : Fin 4} {p : Fin 2} (due : Seat.release p ∈ (dues (.empty r)).due) : ∃ d side, source p d side = r := by
  revert r p
  have : ∀ (r : Fin 4) (p : Fin 2), Seat.release p ∈ (dues (.empty r)).due →
      (∃ side, source p .B side = r) ∨ ∃ i side, source p (.A i) side = r := by decide
  exact fun {r p} due => (this r p due).elim (fun ⟨s,e⟩ => ⟨_,s,e⟩) fun ⟨i,s,e⟩ => ⟨_,s,e⟩

theorem balanced (w : Channel) (n : Nat) : (dues w).Balanced (.mbar (size w)) n := by
  cases w with
  | full p =>
    apply Protocol.Batch.transfer_balanced pieces .arm (by simp [pieces]) 8192 (by decide)
    rw [six]; decide
  | empty r =>
    exact Protocol.Batch.uniform_balanced (returns r) 1 Nat.one_pos (by revert r; decide) _ _ (by change (returns r).card * 1 = r.val%2+1; revert r; decide)

end Lachesis.Gemm.Inputs
