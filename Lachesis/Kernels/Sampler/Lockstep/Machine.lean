import Proofs.Kit.Phased
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Flow.Tape
import Proofs.Kit.StepFacts
import Proofs.Kit.Launch
import Proofs.Kit.Warp.Footprint

/-!
# The lockstep machine: a kernel that meets only at `bar.sync`, run one CTA and one line at a time

A kernel whose threads synchronize by the whole-CTA barrier and by warp collectives alone needs no weak-memory argument
of its own. This module defines a machine that runs one CTA. Its configuration (`Cfg`) holds the state of every thread
and the memory as the last barrier left it. One tick (`Tick p`) executes line `p` for every thread standing there: a load
returns the memory of the last barrier, a collective's instance is what the warp's lanes offer, and at a barrier the
memory takes in the writes of the phase. `Can p` states what must hold for the tick to be sound: each thread has a step,
its accesses clash with nobody's in the phase, and a collective finds its whole warp, a barrier its whole CTA, at the line.
`Wins` says the CTA can be run so to its end whatever each tick's open choices give (a NaN's bits, what an atomic
returns).

`Safe.lean` proves that a launch each of whose CTAs wins is safe, and that every complete execution is such a run.
-/

namespace Lachesis.Lockstep
open Front

/-- An atomic update: the operation and its operands. -/
abbrev Update := AtomOp × List Nat

def Update.of (o : AtomOp) (xs : List Nat) : Option Update := if xs.length = o.arity then some (o, xs) else none

/-- What a data access does to its bytes. -/
inductive Kind
  | read
  | write (n : Nat)
  | atom (x : Update) (k : Nat)

/-- Record `r` holds an access of the bytes `fp` of kind `k`. -/
def Acc (r : StepOut Loc) (fp : List Loc) : Kind → Prop
  | .read => ∃ st ∈ r.own, ∃ sem v, Ev.acc ⟨fp, .read sem .ret v⟩ ∈ st
  | .write n => ∃ st ∈ r.own, ∃ sem, Ev.acc ⟨fp, .write sem n⟩ ∈ st
  | .atom x k => ∃ st ∈ r.own, ∃ sem u, Ev.acc ⟨fp, .rmw sem (.atom x.1 x.2 k) (some .ret) u⟩ ∈ st

/-- The bytes `fp` of memory hold the number `n`. -/
def Holds (mem : Loc → Val) (fp : List Loc) (n : Nat) : Prop :=
  n < 2 ^ (8 * fp.length) ∧ ∀ j l, fp[j]? = some l → mem l = .num (bits n (8 * j) 8)

/-- What an atomic update leaves where `v` was. -/
def updated (x : Update) (k v : Nat) : Nat := x.1.apply (v % 2 ^ (8 * k)) x.2 % 2 ^ (8 * k)

/-- Accesses by thread `u` and then thread `v` in one phase do not clash: they touch no common byte, both read, both write
one value to the same bytes, both update the same bytes atomically, or are one thread's read and what follows it. -/
def Compat {N : Nat} (u : Fin N) (fp : List Loc) (k : Kind) (v : Fin N) (fp' : List Loc) (k' : Kind) : Prop :=
  (∀ l ∈ fp, l ∉ fp') ∨ (k = .read ∧ (k' = .read ∨ u = v)) ∨ (fp = fp' ∧ ∃ n, k = .write n ∧ k' = .write n) ∨
    fp = fp' ∧ (∃ x m, k = .atom x m) ∧ ∃ x m, k' = .atom x m

/-- **A CTA between two ticks**: its threads' states, memory as the last barrier left it, the accesses of the phase and
of the whole run, and the states at the phase's start. -/
structure Cfg (N : Nat) where
  st : Fin N → TState Reg
  mem : Loc → Val
  log : Fin N → List Loc → Kind → Prop
  seen : Fin N → List Loc → Kind → Prop
  head : Fin N → TState Reg

/-- Until its first meeting, a thread's reads of its parameters return the launch's arguments. -/
def Honest (ℓ : KLaunch) (d : KDecoded) (s : TState Reg) (r : StepOut Loc) : Prop := s.meets = 0 →
  ∀ st ∈ r.own, ∀ fp sem v, Ev.acc ⟨fp, .read sem .ret v⟩ ∈ st → fp ≠ [] → (∀ l ∈ fp, d.V.spaceOf l = .param) →
    ∀ n, Holds (ℓ.init d) fp n → v = .num n

/-- A step of a program whose operands are initialized. In that case `Fails.of_set` rules out issuing an
access through an unset register. A failed access can still leave the thread at the next instruction. -/
def Issue (env : Env Reg Loc) (s : TState Reg) (r : StepOut Loc) (z : TState Reg) : Prop :=
  Valid env s r z ∨ Prog.NoStep env s ∧ r = ⟨[[.fail]], []⟩ ∧ ∃ g i,
    env.code[s.pc]? = some (g, i) ∧ z = { s with pc := if i.holds then env.code.length else s.pc + 1, regs := z.regs } ∧
    ∀ x ∉ i.dsts, z.regs x = s.regs x

/-- A path of issued steps from `s` that writes byte `l`, whatever its loads return where `ok` allows it: with `free`,
before any barrier. -/
inductive May (ok : TState Reg → StepOut Loc → Prop) (env : Env Reg Loc) (free : Bool) : TState Reg → Loc → Prop
  | here {s z r l fp k} : ok s r → Valid env s r z → Acc r fp k → k ≠ .read → l ∈ fp → May ok env free s l
  | later {s z r l} : ok s r → Issue env s r z → (free = true → ∀ b n f, env.code[s.pc]? ≠ some (none, .bar b n f)) →
      May ok env free z l → May ok env free s l

/-- What a lane at a collective offers: its line and operand. -/
def offer (env : Env Reg Loc) (s : TState Reg) : Option Offer := do
  let (_, i) ← env.code[s.pc]?
  let x ← match i with
    | .bar b _ _ => (s.barId env b).map (·.val)
    | .shfl _ _ _ a .. | .redux _ _ _ a _ => (s.val env a).map (· % 2 ^ 32)
    | _ => none
  pure ⟨s.pc, x⟩

section
variable (ℓ : KLaunch) (d : KDecoded) (c : Fin ℓ.nctas)

/-- What the lanes of thread `u`'s warp offer. -/
def offers (st : Fin ℓ.nthreads → TState Reg) (u : Fin ℓ.nthreads) : Offers := fun q =>
  if h : 32 * (u.val / 32) + q.val < ℓ.nthreads then
    offer (ℓ.env d c (32 * (u.val / 32) + q.val)) (st ⟨_, h⟩) else none

variable {ℓ}

/-- A record of thread `u` agrees with the machine: its loads read the memory, its meeting the warp's offers. -/
structure Fits (C : Cfg ℓ.nthreads) (u : Fin ℓ.nthreads) (r : StepOut Loc) : Prop where
  loads : ∀ st ∈ r.own, ∀ fp sem v, Ev.acc ⟨fp, .read sem .ret v⟩ ∈ st → ∃ n, v = .num n ∧ Holds C.mem fp n
  meets : ∀ st ∈ r.own, ∀ l o ins, Ev.meet l o ins ∈ st → ins = offers ℓ d c C.st u

/-- Memory after a barrier: a byte nobody wrote is as it was, a written one has its write's value, and updated ones hold
what the updates made of the old number, each done once in some order. -/
structure Absorb {N : Nat} (log : Fin N → List Loc → Kind → Prop) (mem mem' : Loc → Val) : Prop where
  kept : ∀ l, (∀ u fp k, log u fp k → l ∈ fp → k = .read) → mem' l = mem l
  wrote : ∀ u fp n, log u fp (.write n) → fp.Nodup → ∀ j l, fp[j]? = some l → mem' l = .num (bits n (8 * j) 8)
  updated : ∀ fp, (∃ u x k, log u fp (.atom x k)) → fp.Nodup → fp ≠ [] → ∀ n, Holds mem fp n → ∃ m, Holds mem' fp m ∧ ∀ P : Nat → Prop,
    (P n ∨ ∃ u x k, log u fp (.atom x k) ∧ ∀ v, P (updated x k v)) →
      (∀ u x k, log u fp (.atom x k) → ∀ v, P v → P (updated x k v)) → P m

/-- The line is the barrier. -/
def BarAt (d : KDecoded) (p : Nat) : Prop := d.body[p]? = some (none, .bar (.imm 0) (.imm 0) .sync)

open Classical in
/-- **One tick**: every thread at line `p` executes it. -/
structure Tick (p : Nat) (C C' : Cfg ℓ.nthreads) (r : Fin ℓ.nthreads → StepOut Loc) : Prop where
  moved : ∀ u : Fin ℓ.nthreads, (C.st u).pc = p →
    Valid (ℓ.env d c u) (C.st u) (r u) (C'.st u) ∧ Fits d c C u (r u) ∧ (r u).fails = false
  still : ∀ u : Fin ℓ.nthreads, (C.st u).pc ≠ p → C'.st u = C.st u
  seen : ∀ u : Fin ℓ.nthreads, ∀ fp k, C'.seen u fp k ↔ C.seen u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k
  log : ∀ u : Fin ℓ.nthreads, ∀ fp k, C'.log u fp k ↔ ¬BarAt d p ∧ (C.log u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k)
  head : C'.head = if BarAt d p then C'.st else C.head
  mem : if BarAt d p then Absorb C.log C.mem C'.mem else C'.mem = C.mem

/-- **What makes a tick sound.** -/
structure Can (p : Nat) (C : Cfg ℓ.nthreads) : Prop where
  /-- each thread at the line has a step that agrees with the machine -/
  step : ∀ u : Fin ℓ.nthreads, (C.st u).pc = p → ∃ r z, Valid (ℓ.env d c u) (C.st u) r z ∧ Fits d c C u r ∧ r.fails = false
  /-- its accesses clash with none of the phase -/
  log : ∀ u : Fin ℓ.nthreads, (C.st u).pc = p → ∀ r z, Valid (ℓ.env d c u) (C.st u) r z → ∀ fp k, Acc r fp k →
    ∀ v fp' k', C.log v fp' k' → Compat v fp' k' u fp k
  /-- nor with another of the same tick -/
  beside : ∀ u v : Fin ℓ.nthreads, (C.st u).pc = p → (C.st v).pc = p → ∀ r z r' z', Valid (ℓ.env d c u) (C.st u) r z →
    Valid (ℓ.env d c v) (C.st v) r' z' → ∀ fp k fp' k', Acc r fp k → Acc r' fp' k' → Compat u fp k v fp' k'
  /-- no other thread can write in this phase a byte it reads, whatever that thread loads -/
  quiet : ∀ u : Fin ℓ.nthreads, (C.st u).pc = p → ∀ r z, Valid (ℓ.env d c u) (C.st u) r z → ∀ fp, Acc r fp .read →
    ∀ l ∈ fp, ∀ v : Fin ℓ.nthreads, v ≠ u → ¬May (Honest ℓ d) (ℓ.env d c v) true (C.head v) l
  /-- what it updates holds a number -/
  full : ∀ u : Fin ℓ.nthreads, (C.st u).pc = p → ∀ r z, Valid (ℓ.env d c u) (C.st u) r z → ∀ fp x k, Acc r fp (.atom x k) →
    ∃ n, Holds C.mem fp n
  /-- no other CTA ever writes a byte it touches -/
  apart : ∀ u : Fin ℓ.nthreads, (C.st u).pc = p → ∀ r z, Valid (ℓ.env d c u) (C.st u) r z → ∀ fp k, Acc r fp k →
    ∀ l ∈ fp, ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, t.1 ≠ c → ¬May (Honest ℓ d) (ℓ.env d t.1 t.2) false (ℓ.env d t.1 t.2).start l
  /-- a collective is unguarded and finds its whole warp at the line -/
  warp : ∀ g i, d.body[p]? = some (g, i) → i.mask.isSome → g = none ∧
    ∀ u v : Fin ℓ.nthreads, u.val / 32 = v.val / 32 → (C.st u).pc = p → (C.st v).pc = p
  mask : ∀ g i, d.body[p]? = some (g, i) → i.mask.isSome →
    ∀ u : Fin ℓ.nthreads, (C.st u).pc = p → i.maskAt (ℓ.env d c u) (C.st u) = Lachesis.full
  /-- a barrier finds the whole CTA there -/
  bar : BarAt d p → ∀ u : Fin ℓ.nthreads, (C.st u).pc = p

/-- **The CTA runs to its end within `n` ticks**, whatever the open choices, and ends in `Q`. -/
inductive Wins (Q : Cfg ℓ.nthreads → Prop) : Nat → Cfg ℓ.nthreads → Prop
  | done {n C} : (∀ u : Fin ℓ.nthreads, Exited (ℓ.env d c u) (C.st u)) → Q C → Wins Q n C
  | tick {n C} (p : Nat) : Can d c p C → (∀ C' r, Tick d c p C C' r → Wins Q n C') → Wins Q (n + 1) C

/-- The CTA at its launch. -/
def first : Cfg ℓ.nthreads where
  st u := (ℓ.env d c u).start
  mem := ℓ.init d
  log _ _ _ := False
  seen _ _ _ := False
  head u := (ℓ.env d c u).start

end

/-- The state spaces the machine reads: shared memory of the thread's own CTA, global memory and the parameters. -/
def winOk : Win → Bool
  | .sp .shared | .sp .global | .sp .param => true
  | _ => false

/-- The lines the machine reads: register computations, branches, weak loads and stores, relaxed atomics at grid scope with a
result, shuffles, reductions, and the whole CTA's `bar.sync 0`. -/
def lineOk : Instr Reg → Bool
  | .alu .. | .unpack .. | .bra _ | .exit => true
  | .ld .weak w _ _ _ => winOk w
  | .st .weak w _ _ _ => winOk w && w != .sp .param
  | .atom (.strong (.relaxed, .relaxed) .gpu) w _ _ _ _ _ => winOk w && w != .sp .param
  | .shfl .. | .redux .. => true
  | .bar (.imm 0) (.imm 0) .sync => true
  | _ => false

/-- Every line of the kernel is one the machine reads, its variables have distinct names, and no statement pairs its CTAs. -/
structure Plain (d : KDecoded) : Prop where
  lines : d.body.all (fun p => lineOk p.2) = true
  names : (d.V.vars.map (·.name)).Nodup
  single : d.paired = false

end Lachesis.Lockstep
