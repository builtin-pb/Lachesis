import Proofs.Kit.Barriers.Program.Resume
import Proofs.Kit.Barriers.Program.Participants
import Proofs.Kit.Barriers.Access.Writers
import Proofs.Kit.Barriers.Visits.Prologue

/-!
# Recognize a two-counter mailbox on paths with failures

Keep the same live constants as in a barrier projection. Once outside the
ordinary prefix, drop election and shuffle results and allow a failed step
to forget its destinations. Track the two wait parities and the interval
from acquiring a response to acknowledging it. Check the actual addresses
of writers, including those after the cut.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Front

structure Monitor where
  full : Nat
  empty : Nat
  box : Nat
  lanes : Nat
  sender : Nat
  seed : Nat
  /-- Possible live failures other than deallocation. -/
  output : Instr Nat → Bool
  /-- End of the initial interval with uniform shuffle operands. -/
  entry : Nat

inductive Stage | idle | cleared | sent | due
  deriving DecidableEq, Hashable, Repr

structure Cursor where
  late : Bool := false
  first : Bool := true
  odd : Bool := false
  stage : Stage := .idle
  initFull : Bool := false
  initEmpty : Bool := false
  deriving DecidableEq, Hashable, Repr

inductive Signal | quiet | init (full : Bool) | expect | send | wait (full : Bool) | ack
  deriving DecidableEq, Repr

def Cursor.after (q : Cursor) : Signal → Cursor
  | .init true => {q with initFull := true}
  | .init false => {q with initEmpty := true}
  | .wait false => {q with stage := .cleared}
  | .send => {q with stage := .sent}
  | .wait true => {q with stage := .due, first := false, odd := !q.odd}
  | .ack => {q with stage := .idle}
  | _ => q

namespace Monitor

variable (m : Monitor)

def band : Band := ⟨min m.full (min m.empty m.box), max (m.full+8) (max (m.empty+8) (m.box+16)), .unassigned⟩

def permits (role : Nat) (win : Bool) (q : Cursor) : Signal → Bool
  | .init f => role == m.seed && win && !q.late && q.first && !(if f then q.initFull else q.initEmpty)
  | .wait false => role == m.sender && q.stage == .idle
  | .send => role == m.sender && (win || q.late) && q.stage == .cleared
  | .wait true => if role == m.sender then q.stage == .cleared || q.stage == .sent else q.stage == .idle
  | .ack => q.stage == .due
  | _ => true

/-- Additional operands are required only for instructions in the reserved interval. -/
def extra : Instr Nat → List (Src Nat)
  | .mbInit _ k => [k]
  | .arrive _ _ _ _ k n => [k,n]
  | .waitLoop _ _ _ _ _ bit _ _ _ hint => bit::hint.toList
  | _ => []

def classify (q : Cursor) : Line → List Nat → List Nat → Option Signal
  | (none,.mbInit ..),[a],[k] =>
    if a == m.full && k == 1 then some (.init true) else
    if a == m.empty && k == m.lanes then some (.init false) else none
  | (none,.arrive (.strong (.relaxed,.release) .cta) .cluster ..),[a],[1,tx] =>
    if a == m.full && tx == 16 then some .expect else
    if a == m.empty && tx == 0 then some .ack else none
  | (none,.tryCancel _ _ true),[a,b],[] =>
    if a == m.box && b == m.full then some .send else none
  | (none,.waitLoop .acquire .cta d _ .parity _ [] p false _),[a],bit::_ =>
    if d != p then none else
    if a == m.full && bit == q.odd.toNat then some (.wait true) else
    if a == m.empty && bit == (!q.odd).toNat then some (.wait false) else none
  | _,_,_ => none

def signal (q : Cursor) (line : Line) (get : Src Nat → Option Nat) : Option Signal := do
  let vs ← (Writers.inputs line.2).mapM get
  if m.band.allow line vs then return .quiet
  m.classify q line vs (← (extra line.2).mapM get)

def boundary (i : Instr Nat) := i.mask.isSome || m.output i || (i matches .dealloc ..)

def watch : Watch where
  sources i :=
    let xs := Writers.inputs i
    if !xs.isEmpty || m.boundary i || ((uses i).any fun u => u.report.isSome) then some (xs ++ extra i)
    else none
  allow _ _ _ _ := true

def ordinary (inp : Inputs) (b : Bank) (pc : Nat) (i : Instr Nat) :=
  if pc ≥ m.entry && (i matches .shfl ..) then Queries.forget b i else revise inp b pc i

def finish (p : Program) (inp : Inputs) (pc : Nat) (b : Bank) :=
  (walk {window := inp.window, reply := fun _ _ _ => some []} p.code p.code.size 64 (pc+1) b).any fun path =>
    path.next == p.code.size && path.log.all fun pair => pair.2.all (·.tag == .exit)

abbrev Node := Cursor × Head
abbrev Graph := Std.HashSet Node

variable (p : Program) (inp : Inputs) (role : Nat)

def options (h : Head) (q : Cursor) (g : Guard Nat) (i : Instr Nat) (a : Signal) : List Node :=
  let b := h.resume
  let yes := branch b g == some true
  let no := branch b g == some false
  let next := h.pc+1
  let go := dest p.code.size h.pc i
  let after := q.after a
  let take := if q.late then resumeBank inp b h.pc i else m.ordinary inp b h.pc i
  let erase := Queries.forget b i
  let skip := if yes then take else erase
  let fall := if yes then [] else [(q,Watch.trim p next b)]
  let cut := if !q.late && !q.first && m.boundary i then [({q with late := true},h)] else []
  let run := [(after,Watch.trim p go take)]
  let past := if !q.late then [] else
    (if yes then [] else [(after,Watch.trim p go erase),(after,Watch.trim p next erase)]) ++
    (if i.mask.isSome then [(after,Watch.trim p h.pc skip)] else [])
  if no then fall else fall ++ cut ++ run ++ past

def inspect (h : Head) (q : Cursor) (g : Guard Nat) (i : Instr Nat) : Option Signal := do
  if i matches .dealloc .. then
    guard (!q.first && role != m.sender && finish p inp h.pc h.resume)
  if branch h.resume g == some false then return .quiet
  guard (!m.boundary i || q.stage != .due)
  let a ← m.signal q (g,i) (constant inp h.resume)
  guard (m.permits role inp.elected q a)
  return a

def start (h : Head) : Node := ({}, Watch.trim p h.pc h.resume)

def gather (starts : List Head) (fuel : Nat) : Except (Option Node) Graph := do
  let mut stack := starts.map (start p)
  let mut states : Graph := ∅
  for _ in [:fuel] do
    let z::todo := stack | return states
    stack := todo
    if states.contains z then continue
    states := states.insert z
    let some (g,i) := p.code[z.2.pc]? | continue
    let some a := m.inspect p inp role z.2 z.1 g i | throw (some z)
    stack := m.options p inp z.2 z.1 g i a ++ stack
  throw none

def valid (states : Graph) (z : Node) : Bool :=
  match p.code[z.2.pc]? with
  | none => true
  | some (g,i) =>
    (m.inspect p inp role z.2 z.1 g i).any fun a =>
      (m.options p inp z.2 z.1 g i a).all states.contains

variable {Q : Type} (c : Crew Q) (fuel : Nat)

def group (win : Bool) : Bool := Id.run do
  let l := c.lane role 0 win
  let lanes := (c.members role).map fun i => c.lane role i win
  let .ok states := m.gather p l.inp role (lanes.map Lane.start) fuel | return false
  return (lanes.all fun x => x.inp.window == l.inp.window && x.inp.elected == l.inp.elected &&
    states.contains (start p x.start)) && states.toList.all (m.valid p l.inp role states)

def focus : Option Program := do
  let l := c.lane role 0 true
  let ss ← (m.gather p l.inp role [l.start] fuel).toOption
  return m.watch.focus p l.start (Std.HashSet.ofList (ss.toList.map Prod.snd))

def audit (control : Nat → Bool) (d : KDecoded) (n : Nat) :=
  let code := d.body.take m.entry
  Warp.prologue d m.entry (Warp.infer false true code d.sregs (Warp.nregsOf code)) &&
    (m.watch.slice control d.body n).any fun s =>
    (List.range c.roles).all fun r => (m.focus s r c fuel).any fun x =>
      m.watch.eligible d.body x && [false,true].all (m.group x r c fuel)

end Monitor

end Lachesis.Flow.Barriers.Mailbox
