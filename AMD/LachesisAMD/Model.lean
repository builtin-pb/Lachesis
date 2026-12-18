import Std

/-!
An executable, store-only subset of gfx1201. One step acts on a whole wave.
The arguments are immutable, and no instruction observes another wave's stores.
The trace records all issued writes before checking for conflicting addresses.
-/

namespace Lachesis.AMD

abbrev Word := BitVec 32
abbrev Lane := Fin 32
abbrev Mask := Lane → Bool

structure Launch where
  groups : Nat
  threads : Nat
  value : Word
  base : Nat
  bytes : Nat
  deriving Repr

/-- The grid is one-dimensional. Addresses count bytes in one output allocation. -/
def Launch.Valid (a : Launch) : Prop :=
  0 < a.groups ∧ a.groups < 2^32 ∧ 0 < a.threads ∧ a.threads ≤ 1024 ∧
  a.base % 4 = 0 ∧ a.base + a.bytes ≤ 2^64

instance (a : Launch) : Decidable a.Valid := by unfold Launch.Valid; infer_instance

structure Write where
  addr : Nat
  value : Word
  deriving DecidableEq, Repr

def Write.Fits (e : Write) (a : Launch) : Prop :=
  e.addr % 4 = 0 ∧ a.base ≤ e.addr ∧ e.addr + 4 ≤ a.base + a.bytes

instance (e : Write) (a : Launch) : Decidable (e.Fits a) := by
  unfold Write.Fits; infer_instance

abbrev Trace := Lane → List Write

inductive Instr where
  | orGroup | saveExec | delay | cmpxZero | branchEmpty (dwords : Nat)
  | clause | loadValue | loadPtr | waitKM
  | dualZero | dualShift | store | halt
  deriving DecidableEq, Repr

def Instr.width : Instr → Nat
  | .loadValue | .loadPtr | .dualZero | .dualShift => 2
  | .store => 3
  | _ => 1

/-- s[0:1] starts out pointing at the kernarg segment. s2 is the scalar data
register. Pending loads cannot be consumed before s_wait_kmcnt 0. -/
inductive BaseReg where
  | kernarg | pending | output
  deriving DecidableEq

structure Wave where
  exec : Mask
  v0 : Lane → Word
  -- All supported writes to v1 broadcast s2. EXEC can only shrink.
  v1 : Option Word := none
  s2 : Option Word := none
  loadingValue : Bool := false
  s01 : BaseReg := .kernarg
  trace : Trace := fun _ => []

def localId (wave : Nat) (i : Lane) : Nat := 32 * wave + i.val

def start (a : Launch) (wave : Nat) : Wave where
  exec i := decide (localId wave i < a.threads)
  v0 i := BitVec.ofNat 32 (localId wave i)

def maskWord (m : Mask) : Word :=
  (List.finRange 32).foldl (fun x i => if m i then x ||| (1#32 <<< i.val) else x) 0

def Wave.mapV0 (s : Wave) (f : Word → Word) : Lane → Word :=
  fun i => if s.exec i then f (s.v0 i) else s.v0 i

/-- A missing result means the model refuses this execution. Only the two
fixed-offset kernarg loads are supported. Cache and scheduling hints have no
data effect under the assumption that the compiler schedules hazards correctly. -/
def step (a : Launch) (group : Nat) (s : Wave) : Instr → Option Wave
  | .orGroup => some {s with v0 := s.mapV0 (fun x => BitVec.ofNat 32 group ||| x)}
  | .saveExec =>
    if s.loadingValue then none else some {s with s2 := some (maskWord s.exec)}
  | .cmpxZero => some {s with exec := fun i => s.exec i && s.v0 i == 0}
  | .delay | .clause => some s
  | .loadValue =>
    if s.s01 == .kernarg && !s.loadingValue then
      some {s with loadingValue := true, s2 := none}
    else none
  | .loadPtr =>
    if s.s01 == .kernarg then some {s with s01 := .pending} else none
  | .waitKM => some {s with
      s2 := if s.loadingValue then some a.value else s.s2
      loadingValue := false
      s01 := if s.s01 == .pending then .output else s.s01}
  | .dualZero => do
    let x ← s.s2
    return {s with v0 := s.mapV0 (fun _ => 0), v1 := some x}
  | .dualShift => do
    let x ← s.s2
    return {s with v0 := s.mapV0 (· <<< 2), v1 := some x}
  | .store => do
    guard (s.s01 == .output)
    let x ← s.v1
    -- A nonwrapping address is checked against the allocation by Write.Fits.
    return {s with
      trace := fun i =>
        if s.exec i then ⟨a.base + (s.v0 i).toNat, x⟩ :: s.trace i else s.trace i}
  | .branchEmpty _ | .halt => none  -- control instructions handled in run

/-- Skip counts in dwords from the end of the branch, not in instructions.
There is no backward branch. Only a final s_endpgm completes a run.
Per-lane traces list the most recent store first. -/
def run (a : Launch) (group : Nat) : List Instr → Wave → Nat → Option Trace
  | [], _, _ => none
  | op :: rest, s, skip + 1 =>
    if op.width ≤ skip + 1 then run a group rest s (skip + 1 - op.width) else none
  | .halt :: rest, s, 0 => if rest.isEmpty then some s.trace else none
  | .branchEmpty n :: rest, s, 0 =>
    run a group rest s (if (List.finRange 32).any s.exec then 0 else n)
  | op :: rest, s, 0 => (step a group s op).bind fun t => run a group rest t 0

def execute (p : List Instr) (a : Launch) (g w : Nat) : Option Trace :=
  run a g p (start a w) 0

structure Coord where
  group : Nat
  wave : Nat
  lane : Lane
  deriving DecidableEq, Repr

def Issued (p : List Instr) (a : Launch) (c : Coord) (e : Write) : Prop :=
  c.group < a.groups ∧ 32 * c.wave < a.threads ∧
    ∃ t, execute p a c.group c.wave = some t ∧ e ∈ t c.lane

def Race (p : List Instr) (a : Launch) : Prop :=
  ∃ c d x y, Issued p a c x ∧ Issued p a d y ∧ c ≠ d ∧
    x.addr < y.addr + 4 ∧ y.addr < x.addr + 4

/-- Successful completion of every wave, valid stores, and byte disjointness
between distinct work-items. No global reads, barriers or loops in this ISA. -/
structure Safe (p : List Instr) (a : Launch) : Prop where
  completes : ∀ g w, g < a.groups → 32 * w < a.threads → ∃ t, execute p a g w = some t
  bounds : ∀ c e, Issued p a c e → e.Fits a
  raceFree : ¬ Race p a

end Lachesis.AMD
