import Proofs.Kit.Flow.Program
import Proofs.Kit.Warp.Uniform
import Proofs.Kit.Barriers.Phase.Board

/-!
# Audit the protocol operands of a decoded program

A backwards pass drops calculations unable to affect a barrier or a
control decision. The closure test includes back edges and predicated
writes. Unknown inputs are allowed to stay unknown until observation.

Check each jump separately. The search for a live set is not trusted.
Use the same operand queries on a real state and in the phase audit.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

/-- A size is assigned to a descriptor address. The contract proof
checks a returned size against the actual launch at that address. -/
structure Inputs where
  base : Nat
  blockSize : Nat
  transferBytes : Nat → Option Nat
  elected : Bool
  window : Nat := 0
  source : Line → Pulse → Bool := fun _ _ => true

structure Uses where
  inputs : List (Src Nat) := []
  jump : Bool := false
  report : Option (Inputs → List Nat → Option (List Pulse)) := none

def Uses.observe (u : Uses) (inp : Inputs) (get : Src Nat → Option Nat) :
    Option (List Pulse) :=
  match u.report with
  | none => some []
  | some f => (u.inputs.mapM get).bind (f inp)

/-- A consumer may ask which instruction produced a particular pulse.
Checking this here keeps its classification tied to the same operands. -/
def Uses.checked (u : Uses) (inp : Inputs) (line : Line) (get : Src Nat → Option Nat) :=
  (u.observe inp get).filter fun ps => ps.all (inp.source line)

def onAddress (args : List (Src Nat)) (f : Inputs → Nat → List Nat → Option (List Pulse)) : Uses :=
  { inputs := args
    report := some fun inp ns => do
      let a :: rest := ns | none
      guard (inp.base ≤ a)
      f inp (a - inp.base) rest }

def arrival (args : List (Src Nat)) : Uses :=
  onAddress args fun _ a ns => do
    let [k,tx] := ns | none
    return [.post (.mb a) (.mb (k % 2^32) (tx % 2^32))]

/-- Instruction coverage and the operand query. Registers written are
taken from the existing step theorem's writesOf. -/
def uses : Instr Nat → Option Uses
  | .alu _ _ xs => some { inputs := xs }
  | .approx .. | .stmatrix .. | .clcQuery .. => some {}
  | .unpack _ _ a => some { inputs := [a] }
  | .bra _ => some { jump := true }
  | .mapa _ a (.imm 0) => some { inputs := [a] }
  | .tryCancel _ a true => some (onAddress [a] fun _ b _ => some [.post (.mb b) (.mb 0 (-16))])
  | .arrive (.strong (.relaxed,.release) .cta) .cluster _ a n tx => some (arrival [a,n,tx])
  | i => do
    let p ← port i
    match p.tag with
    | .exit => return { jump := true }
    | .init => return onAddress p.inputs fun _ a ns => do
      let [n] := ns | none
      return [.init a (n % 2^32)]
    | .arrive => return arrival p.inputs
    | .parity => return onAddress p.inputs fun _ a ns => do
      let [bit] := ns | none
      guard (bit < 2)
      return [.wait (.mb a) (some (bit == 1))]
    | .bar w => return { inputs := p.inputs, report := some fun inp ns => do
      let [id,n] := ns | none
      let k := n % 2^32
      let word := LocalWord.bar (id % 2^32)
      let size := if k = 0 then inp.blockSize else k
      return [.post word (.bar (k, none) 0 size 1)] ++ if w then [.wait word none] else [] }
    | .commit => return onAddress p.inputs fun _ a _ => some [.post (.mb a) (.mb 1 0)]
    | .loadBox => return onAddress [← p.inputs[2]?,← p.inputs[1]?] fun inp a ns => do
      let [src] := ns | none
      let bytes ← inp.transferBytes src
      return [.post (.mb a) (.mb 0 (-(bytes : Int)))]
    | .shuffle => return { inputs := p.inputs }
    | _ => return {}

abbrev Live := Std.HashSet Nat

def need (s : Live) : Src Nat → Live
  | .reg d | .disp d .. => s.insert d
  | _ => s

structure Site where
  live : Live := ∅
  active : Bool := false
  next : Nat := 0
  directed : Bool := false

def transfer (control : Nat → Bool) (n : Nat) (sites : Array Site) (pc : Nat) (line : Line) (u : Uses) : Site :=
  let (g,i) := line
  let after := (sites[pc+1]?.getD {}).live
  let out := match i with
    | .exit => if g.isSome then after else ∅
    | .bra t =>
      let taken := (sites[t]?.getD {}).live
      if g.isSome then taken.fold (fun s d => s.insert d) after else taken
    | _ => after
  -- Collapse a forward diamond only if both arms lead to the same
  -- next selected instruction. Ballot and store predicates then drop
  -- out exactly when they have no influence on this projection.
  let fall := (sites[pc+1]?.map Site.next).getD n
  let bypass := match i with
    | .bra t =>
      -- A client may also observe the jump itself.
      let target := (sites[t]?.map Site.next).getD n
      if u.report.isNone && t > pc && (g.isNone || target == fall) then some target else none
    | _ => none
  let active := bypass.isNone && (u.jump || u.report.isSome || (Warp.writesOf i).any out.contains)
  let directed := g.isSome && (i matches .bra ..) && control pc
  let before := if !active || directed then out else
    let kept := match g with
      | some (d,_) => out.insert d
      | none => (Warp.writesOf i).foldl (·.erase ·) out
    u.inputs.foldl need kept
  ⟨before, active, if active then pc else bypass.getD fall, directed⟩

structure Program where
  code : Array Line
  sites : Array Site

private def sweep (control : Nat → Bool) (code : Array Line) (info : Array Uses) (initial : Array Site) :
    Array Site × Bool := Id.run do
  let mut sites := initial
  let mut stable := true
  for j in [:code.size] do
    let i := code.size - (j+1)
    let some x := code[i]? | return (initial,false)
    let some u := info[i]? | return (initial,false)
    let some old := sites[i]? | return (initial,false)
    let s := transfer control code.size sites i x u
    if s.active != old.active || s.next != old.next || s.live.size != old.live.size ||
        !s.live.toList.all old.live.contains then stable := false
    sites := sites.setIfInBounds i s
  return (sites,stable)

def Program.backward (control : Nat → Bool) (code : Array Line) (info : Array Uses) (fuel : Nat) :
    Option (Array Site) := do
  let mut sites := Array.replicate code.size ({} : Site)
  for _ in [:fuel] do
    let (next,stable) := sweep control code info sites
    if stable then return sites
    sites := next
  none

/-- A proposed shortcut must preserve the live inputs of its
destination along every intermediate branch. -/
def Program.localCheck (p : Program) (pc : Nat) : Bool :=
  match p.code[pc]?,p.sites[pc]? with
  | some (g,i),some s =>
    if s.active then s.next == pc else
    match uses i, p.sites[s.next]? with
    | some u,some goal =>
      u.report.isNone && !(i matches .exit) && goal.active &&
      (Warp.writesOf i).all (fun d => !goal.live.contains d) &&
      (Warp.succs pc g i).all (fun r => pc < r && (p.sites[r]?.any (·.next == s.next)))
    | _,_ => false
  | _,_ => false

def Program.checked (p : Program) :=
  p.sites.size == p.code.size && (List.range p.code.size).all p.localCheck

/-- Fuel bounds the search for live sets. Check the actual shortcuts. -/
def compile (control : Nat → Bool) (body : List Line) (fuel : Nat) : Option Program := do
  let info ← body.mapM fun x => uses x.2
  let sites ← Program.backward control body.toArray info.toArray fuel
  let p := Program.mk body.toArray sites
  guard p.checked
  return p

theorem program {control body fuel p} (h : compile control body fuel = some p) :
    p.code = body.toArray ∧ p.checked ∧ ∃ info, body.mapM (fun x => uses x.2) = some info := by
  simp only [compile,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨info,hi,sites,_,⟨⟩,ok,rfl⟩ := h
  exact ⟨rfl,(Option.guard_eq_some' _).mp ok,_,hi⟩

/-!
## Classify the two sends used in a response exchange

A negative sixteen-byte update could also come from a bulk copy.
An arrival by one could come from a unit instead of a thread.
Use the source instruction of the actual post to distinguish them.
-/

def requestSources (w v : LocalWord) (line : Line) : Pulse → Bool
  | .post z u =>
    (!(z == w && u == .mb 0 (-16)) || (line matches (none,.tryCancel _ _ true))) &&
    (z != v || (line.2 matches .arrive ..))
  | _ => true

theorem requestSources.issue {w v g i}
    (h : requestSources w v (g,i) (.post w (.mb 0 (-16)))) :
    g = none ∧ ∃ a mb, i = .tryCancel a mb true := by
  simp [requestSources] at h
  split at h
  · rename_i eq
    cases eq
    exact ⟨rfl,_,_,rfl⟩
  simp at h

theorem requestSources.release {w v g i u}
    (h : requestSources w v (g,i) (.post v u)) :
    ∃ sem sp d a n b, i = .arrive sem sp d a n b := by
  have h := (Bool.and_eq_true_iff.mp h).2
  simp at h
  split at h <;> first | exact ⟨_,_,_,_,_,_,rfl⟩ | contradiction

end Lachesis.Flow.Barriers
