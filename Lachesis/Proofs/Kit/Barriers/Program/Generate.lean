import Proofs.Kit.Barriers.Program.Slice

/-! # Replay one lane at a time on the projected control graph -/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

structure Head where
  pc : Nat
  constants : List (Nat × Nat)
  deriving Repr, DecidableEq, Hashable

def Head.resume (h : Head) : Bank :=
  h.constants.foldl (fun b (d,x) => b.insert d (some (.lit x))) (∅ : Bank)

def checkpoint (p : Program) (pc : Nat) (b : Bank) : Head :=
  let live := (p.sites[pc]?.getD {}).live
  ⟨pc,live.toList.filterMap fun d => do
    let some (.lit v) ← b[d]? | none
    return (d,v)⟩

def constant (inp : Inputs) (b : Bank) (a : Src Nat) : Option Nat := do
  let some (.lit v) ← read id inp.window b a | none
  return v

/-- External replies needed by this projection. Unknowns can erase
stale bindings but cannot supply a literal value. -/
def revise (inp : Inputs) (b : Bank) (pc : Nat) (i : Instr Nat) : Bank :=
  match silent id inp.window pc b i with
  | some (_,b') => b'
  | none =>
    match i with
    | .mapa d a (.imm 0) => b.insert d ((constant inp b a).map Term.lit)
    | .elect d q _ => (b.insert d none).insert q (some (.lit inp.elected.toNat))
    | .shfl .idx d q a (.imm 0) (.imm 31) _ =>
      (b.insert d ((constant inp b a).map fun x => .lit (bits x 0 32))).insert q (some (.lit 1))
    | _ => (Instr.dsts i).foldl (fun t d => t.erase d) b

inductive Error
  | compile
  | fuel (pc : Nat)
  | guard (pc : Nat)
  | operand (pc : Nat) (instr : Instr Nat)
  | mismatch (pc : Nat) (wanted got : List Pulse)
  | residual (pc : Nat)
  deriving Repr

/-- At an unknown guard the control proof supplies the direction for this
edge. Multiple possibilities use separate routes. All must pass. -/
abbrev Route := Nat → Option Bool

def signals (xs : List Pulse) := xs.filter fun u => !(u matches .init ..)

structure Tick where
  next : Nat
  bank : Bank
  got : List Pulse
  exits : Bool

def dest (size pc : Nat) : Instr Nat → Nat
  | .bra t => t
  | .exit => size
  | _ => pc+1

def execute (p : Program) (inp : Inputs) (route : Route) (pc : Nat) (b : Bank) : Except Error Tick :=
  match p.code[pc]?,p.sites[pc]? with
  | some (g,i),some step =>
    match (if step.directed then route pc else branch b g) with
    | none => .error (.guard pc)
    | some false => .ok ⟨pc+1,b,[],false⟩
    | some true =>
      match (uses i).bind (fun u => u.checked inp (g,i) (constant inp b)) with
      | some got => .ok ⟨dest p.code.size pc i,revise inp b pc i,got,i matches .exit⟩
      | none => .error (.operand pc i)
  | _,_ => .error (.residual pc)

/-- On a shortcut discard every binding outside the certified set. -/
def tick (p : Program) (inp : Inputs) (route : Route) (pc : Nat) (b : Bank) : Except Error Tick :=
  match p.sites[pc]? with
  | none => .error (.residual pc)
  | some s => execute p inp route s.next (if s.active then b else (checkpoint p s.next b).resume)

/-- Stop at a whole-instruction boundary. The final segment must reach
an actual exit even after the last pulse has been matched. -/
def scanAux (p : Program) (inp : Inputs) (route : Route) (last : Bool) :
    Nat → Nat → Bank → Nat → Except Error (Head × List Pulse)
  | 0, pc, _, _ => .error (.fuel pc)
  | fuel+1, pc, b, left =>
    if left == 0 && !last then .ok (checkpoint p pc b, []) else
    match tick p inp route pc b with
    | .error e => .error e
    | .ok step =>
      if step.exits then
        if last then .ok (⟨p.code.size,[]⟩,step.got) else .error (.residual pc)
      else
        match scanAux p inp route last fuel step.next step.bank (left - (signals step.got).length) with
        | .error e => .error e
        | .ok (h,xs) => .ok (h,step.got ++ xs)

def scan (p : Program) (inp : Inputs) (route : Route) (last : Bool)
    (h : Head) (count : Nat) : Except Error (Head × List Pulse) :=
  scanAux p inp route last (p.code.size + 1) h.pc h.resume count

/-- Check every projected operand on this lane, including init.
An initializer insertion must preserve the underlying projection. -/
def run (p : Program) (inp : Inputs) (route : Route) (last : Bool)
    (h : Head) (expected projected : List Pulse) : Except Error Head :=
  match scan p inp route last h projected.length with
  | .error e => .error e
  | .ok (u,got) =>
    if got == expected && signals got == projected then .ok u else .error (.mismatch h.pc expected got)

/-!
## Compare the schedule to every lane's operands

Match one edge at a time. A lane may be idle on that edge. Do not lose
the lane's PC in that case. A checked set of residual PCs and live
values closes both peeled and steady iterations.
-/

section

structure Lane (Q : Type) where
  inp : Inputs
  start : Head
  role : Nat
  seats : LocalWord → Nat → Upd → Nat
  -- An initialization is not an update seat. Check its position too.
  insertInits : Q → List Pulse → List Pulse
  routes : Q → Q → List Route
  last : Q → Bool

namespace Lane

variable {Q : Type} [DecidableEq Q] (l : Lane Q) (p : Program) (d : Schedule Q LocalWord Nat)

def slice (q : Q) (h : Head) (e : List (Packet LocalWord Nat) × Q) (r : Route) :=
  run p l.inp r (l.last e.2) h (l.insertInits q (project e.1 l.role l.seats)) (project e.1 l.role l.seats)

def matchEdge (q : Q) (h : Head) (e : List (Packet LocalWord Nat) × Q) : Except Error (List Head) := do
  let rs := l.routes q e.2
  if rs.isEmpty then throw (.guard h.pc)
  rs.mapM (l.slice p q h e)

def next (z : Q × Head) : Except Error (List (Q × Head)) := do
  let r ← (d.out z.1).mapM fun e => do
    let hs ← l.matchEdge p z.1 z.2 e
    return hs.map (e.2,·)
  return r.flatten

/-- Keep the witnesses in diagnostics. -/
def search (fuel : Nat) : Except (Q × Error) (List (Q × Head)) := do
  let mut seen := []
  let mut todo := [(d.start,l.start)]
  for _ in [:fuel] do
    let z :: rest := todo | return seen
    if z ∈ seen then todo := rest
    else
      seen := z :: seen
      let zs ← (l.next p d z).mapError (z.1,·)
      todo := zs ++ rest
  return seen

def closed (S : List (Q × Head)) : Bool :=
  decide ((d.start,l.start) ∈ S) && S.all fun z =>
    (d.out z.1).all fun e =>
      let rs := l.routes z.1 e.2
      !rs.isEmpty && rs.all fun r =>
        match l.slice p z.1 z.2 e r with
        | .error _ => false
        | .ok u => decide ((e.2,u) ∈ S)

def accepts (fuel : Nat) : Bool :=
  match l.search p d fuel with
  | .error _ => false
  | .ok S => l.closed p d S

end Lane

end

end Lachesis.Flow.Barriers

/-! ## Universal interpretation of a successful operand audit -/

namespace Lachesis.Flow.Barriers.Lane

open Exec.Protocol

variable {Q : Type} [DecidableEq Q] {p : Program} {l : Lane Q}
  {d : Schedule Q LocalWord Nat}

/-- It is possible to follow *every* listed route, matching each operand
and finishing at a known head of the successor. Routes include both
branches where the decision can change across visits to the same node. -/
def Mirrors (l : Lane Q) (p : Program) (d : Schedule Q LocalWord Nat) : Prop :=
  ∃ S : List (Q × Head), (d.start,l.start) ∈ S ∧
    ∀ q h, (q,h) ∈ S → ∀ xs r, (xs,r) ∈ d.out q →
      l.routes q r ≠ [] ∧ ∀ route ∈ l.routes q r,
        ∃ u, (r,u) ∈ S ∧ run p l.inp route (l.last r) h
          (l.insertInits q (project xs l.role l.seats)) (project xs l.role l.seats) = .ok u

theorem mirrors {fuel} (ha : l.accepts p d fuel) : l.Mirrors p d := by
  unfold accepts at ha
  cases he : l.search p d fuel with
  | error => simp [he] at ha
  | ok S =>
    have hs : l.closed p d S := by simpa [he] using ha
    simp only [closed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    refine ⟨S,hs.1,?_⟩
    intro q h hz xs r hr
    obtain ⟨hne,hstep⟩ := hs.2 (q,h) hz (xs,r) hr
    refine ⟨by simpa using hne,?_⟩
    intro route hc
    have ok := hstep route hc
    change (match l.slice p q h (xs,r) route with
        | .error _ => false
        | .ok u => decide ((r,u) ∈ S)) = true at ok
    cases hh : l.slice p q h (xs,r) route with
    | error => simp [hh] at ok
    | ok u => exact ⟨u,by simpa [hh] using ok,hh⟩

end Lachesis.Flow.Barriers.Lane

/-!
## Synthesize the supply order from a decoded program

This producer is outside the proof. It samples a head for each control
node, one lane per role and one route per edge. Advance a pending wait
when possible, otherwise an enabled send. Neither the greedy choice
nor the representative is trusted. The result must separately pass the
checks for phase closure, control coverage, and every projected lane.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

abbrev EventList := List (Packet LocalWord Nat)

structure Choice where
  packet : Packet LocalWord Nat
  board : Board LocalWord Nat
  rest : List EventList

private def choose (m : LocalWord → Mode) (b : Board LocalWord Nat)
    (waits : Bool) : List EventList → Option Choice
  | [] => none
  | [] :: ls => choose m b waits ls
  | (x :: xs) :: ls =>
    if (x.action matches .wait _) == waits then
      match b.step m x with
      | some z => some ⟨x,z,if xs.isEmpty then ls else xs :: ls⟩
      | none => (choose m b waits ls).map fun c => { c with rest := (x :: xs) :: c.rest }
    else (choose m b waits ls).map fun c => { c with rest := (x :: xs) :: c.rest }

inductive Failure (Q : Type)
  | scan (q r : Q) (role : Nat) (cause : Error)
  | merge (q r : Q) (heads : EventList)
  | missing (q : Q)
  deriving Repr

variable {Q : Type}

/-- A greedy topological merge. Its success does not suffice for acceptance. -/
def merge (m : LocalWord → Mode) (q r : Q) (b : Board LocalWord Nat)
    (queues : List EventList) : Except (Failure Q) (EventList × Board LocalWord Nat) := do
  let mut order := []
  let mut pending := queues
  let mut board := b
  for _ in [:(queues.map List.length).sum] do
    let some c := (choose m board true pending).orElse (fun _ => choose m board false pending)
      | throw (.merge q r (pending.filterMap List.head?))
    order := c.packet :: order
    pending := c.rest
    board := c.board
  return (order.reverse,board)

structure Sketch (Q : Type) where
  start : Q
  next : Q → List Q
  mode : LocalWord → Mode
  leaders : List (Lane Q)
  -- Number of non-initializing pulses up to a cut. The exit edge
  -- reads all the way to the exit instead.
  length : Q → Q → Nat → Nat
  width : LocalWord → Upd → Nat

namespace Sketch

variable (s : Sketch Q) (p : Program)

structure Sample (Q : Type) where
  cut : Q
  board : Board LocalWord Nat
  heads : List Head

def collect (a : Nat) (xs : List Pulse) : EventList :=
  xs.filterMap fun
    | .init .. => none
    | .post w u => some ⟨w,a,.send (s.width w u) u⟩
    | .wait w t => some ⟨w,a,.wait t⟩

def produce (x : Sample Q) (r : Q) : Except (Failure Q) (EventList × Sample Q) := do
  let q := x.cut
  let mut nextHeads := []
  let mut queues := []
  for l in s.leaders, h in x.heads do
    let some route := (l.routes q r).head? | throw (.missing q)
    let (h',stream) ← (scan p l.inp route (l.last r) h (s.length q r l.role)).mapError
      (.scan q r l.role ·)
    nextHeads := h' :: nextHeads
    queues := s.collect l.role stream :: queues
  let (packets,board) ← merge s.mode q r x.board queues.reverse
  return (packets,⟨r,board,nextHeads.reverse⟩)

variable [DecidableEq Q]

/-- Missing rows, absent successors, and exhausted search fail. -/
def generate (fuel : Nat) : Except (Failure Q) (List (Q × List (EventList × Q))) := do
  let mut table := []
  let mut pending := [Sample.mk s.start {} (s.leaders.map (·.start))]
  for _ in [:fuel] do
    let x :: rest := pending | return table
    pending := rest
    if (table.lookup x.cut).isSome then continue
    let mut out := []
    for r in s.next x.cut do
      let (packets,y) ← s.produce p x r
      out := (packets,r) :: out
      pending := y :: pending
    table := (x.cut,out.reverse) :: table
  throw (.missing s.start)

def graph (table : List (Q × List (EventList × Q))) : Schedule Q LocalWord Nat :=
  ⟨s.mode,s.start,fun q => (table.lookup q).getD []⟩

def complete (table : List (Q × List (EventList × Q))) : Bool :=
  let states := table.map Prod.fst
  decide (s.start ∈ states) && states.all fun q =>
    ((s.graph table).out q).map Prod.snd == s.next q &&
    (s.next q).all fun r => decide (r ∈ states)

/-- All successor choices must still exist, including every back edge. -/
inductive Reaches (s : Sketch Q) : Q → Prop
  | start : Reaches s s.start
  | step {q r} : Reaches s q → r ∈ s.next q → Reaches s r

theorem exact_edges {table : List (Q × List (EventList × Q))} (ok : s.complete table)
    (q : Q) (hq : s.Reaches q) : ((s.graph table).out q).map Prod.snd = s.next q := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  suffices h : q ∈ table.map Prod.fst from (ok.2 q h).1
  induction hq with
  | start => exact ok.1
  | step _ e ih => exact (ok.2 _ ih).2 _ e

end Sketch

end Lachesis.Flow.Barriers
