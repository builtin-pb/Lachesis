import Front.Prog
import Front.Litmus
import Proofs.Kit.Host

/-!
# A stream of Mega mHC calls on one B300

Each call has its own input snapshots and result slots. Only the two banks of
counters persist. A later call may have a different row count, including a
short last tile or an unpaired last row. See host.md for the caller.
-/

namespace Lachesis.MegaMhc
open Front

def rows (k : KLaunch) : Nat := (k.arg 9).field 0 4

/-- Allocation order in one launch. -/
inductive Buf
  | counters | residual | x | fn | post | comb | pre | scales | bases | weight
  | newResidual | y | newPre | newPost | newComb | scratch
  deriving DecidableEq

def Buf.bytes (t : Nat) : Buf → Nat
  | .counters => 2 * 16384 * 128
  | .residual | .newResidual => t * 4 * 5120 * 2
  | .x | .y => t * 5120 * 2
  | .fn => 24 * 4 * 5120 * 4
  | .pre | .post | .newPre | .newPost => t * 4 * 4
  | .comb | .newComb => t * 16 * 4
  | .scales => 3 * 4
  | .bases => 24 * 4
  | .weight => 5120 * 2
  | .scratch => ((t + 63) / 64) * 20 * 64 * (24 + 2) * 4

def Buf.align : Buf → Nat
  | .counters | .scales | .bases | .newPre | .newPost | .newComb => 4
  | .scratch => 8
  | _ => 16

def inputs : List Buf := [.residual, .x, .fn, .post, .comb, .pre, .scales, .bases, .weight]

def buffers : List Buf :=
  [.counters] ++ inputs ++ [.newResidual, .y, .newPre, .newPost, .newComb, .scratch]

def Buf.addr (k : KLaunch) (b : Buf) : Nat := (k.allocs[buffers.idxOf b]?).elim 0 (·.base)

/-- The eight grid-constant parameters. Fn is observed only through its
TF32 map. The modeled array contains the words that map delivers. -/
def maps (t : Nat) (a : Buf → Nat) : List (Nat × Tmap) :=
  let hidden := fun b => ({ base := a b, axes := [⟨5120,2,64,1⟩, ⟨t,10240,64,1⟩],
                             span := 128, atom := 16 } : Tmap)
  let residual := fun b => ({ base := a b, axes := [⟨5120,2,64,1⟩, ⟨t,40960,64,1⟩, ⟨4,10240,4,1⟩],
                               span := 128, atom := 16 } : Tmap)
  let coeff := fun b n => ({ base := a b, axes := [⟨n,4,n,1⟩, ⟨t,4*n,64,1⟩],
                              span := 4*n, atom := 16 } : Tmap)
  let fn : Tmap := { base := a .fn, axes := [⟨5120,4,32,1⟩, ⟨24,81920,24,1⟩, ⟨4,20480,4,1⟩],
                     span := 128, atom := 16 }
  [residual .residual, hidden .x, fn, coeff .post 4, coeff .comb 16, coeff .pre 4,
   residual .newResidual, hidden .y].zipIdx.map fun (m,i) => (paramGeneric + (i+1) * slotSize, m)

/-- Fresh allocation lifetimes even if an address is recycled. -/
def memory (j i : Nat) : Nat := if i = 0 then 0 else j * 15 + i

structure Call (state j : Nat) (g : Launched) : Prop where
  device : g.device = 0 ∧ g.ℓ.arch = Env.b300
  stream : ∀ i < j, i ∈ g.prereqs ∨ i ∈ g.inFlight
  ordinary : g.multi = [] ∧ g.memory = memory j
  grid : g.ℓ.grid = (148,1,1) ∧ g.ℓ.cluster = (1,1,1)
  block : g.ℓ.block = (768,1,1) ∧ g.ℓ.dyn = 227328
  tokens : 1 ≤ rows g.ℓ ∧ rows g.ℓ ≤ 2^20
  layout : g.ℓ.allocs.map (fun x => (x.base, x.size)) =
    buffers.map fun b => (b.addr g.ℓ, b.bytes (rows g.ℓ))
  aligned : ∀ b : Buf, b.align ∣ b.addr g.ℓ
  written : ∀ b ∈ inputs, g.ℓ.Written (b.addr g.ℓ) (b.bytes (rows g.ℓ))
  tensors : g.ℓ.maps.Perm (maps (rows g.ℓ) (Buf.addr g.ℓ))
  mix : let m := g.ℓ.arg 8
        m.field 0 8 = Buf.scales.addr g.ℓ ∧ m.field 8 8 = Buf.bases.addr g.ℓ ∧
        m.field 16 8 = Buf.newPre.addr g.ℓ ∧ m.field 24 8 = Buf.newPost.addr g.ℓ ∧
        m.field 32 8 = Buf.newComb.addr g.ℓ ∧ 1 ≤ m.field 56 4 ∧ m.field 56 4 < 2^31
  norm : let n := g.ℓ.arg 9
         n.field 8 8 = Buf.weight.addr g.ℓ ∧ n.field 24 8 = Buf.y.addr g.ℓ ∧
         n.field 32 8 = Buf.y.addr g.ℓ ∧ n.field 40 48 = 0
  work : g.ℓ.arg 10 = Buf.scratch.addr g.ℓ ∧ g.ℓ.arg 11 = state ∧ Buf.counters.addr g.ℓ = state

/-- No hypothesis about a counter at the start of a later launch.
`Launches.Admits` supplies the initial-byte mapping and disjoint allocations. -/
def Contract (S : Launches) (_ : List KDecoded) : Prop :=
  (∀ b < Buf.counters.bytes 0, S.init 0 b = some 0) ∧
  ∃ state, ∀ j g, S.launches[j]? = some g → Call state j g

end Lachesis.MegaMhc
