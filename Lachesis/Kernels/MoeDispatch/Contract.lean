import Front.Prog
import Proofs.Kit.Host

/-!
# FlashInfer one-sided all-to-all on eight B300s

These are consecutive fence calls, for example the layers of one long prefill
step. If the busiest rank has at most 256 tokens, the host can switch to the
sentinel protocol on the same workspace. That call and sequences crossing it
are outside this contract. Individual ranks can have zero tokens.

Each rank has six launches in stream order. The fourth is a stand-in that reads
the delivered rows and supplies arbitrary BF16 expert results. The ranks share
eight workspaces with no launch order between ranks. The text is edited because
the shipped protocol races on the counts and token rows, the phase word and
the returned rows. Prepare-dispatch and sanitize give up early starts on every
call, at a cost that host.md gives for two GPUs. See host.md for host lines and the restart invariant.
-/
namespace Lachesis.Dispatch
open Front

/-- Byte widths of an FP8 activation row, its FP32 scales, IDs and weights. -/
def widths : List Nat := [7168, 4 * (7168 / 128), 8 * 4, 8 * 4]
def width (p : Nat) : Nat := widths.getD p 0
def rowBytes := 2 * 7168

/-- Fixed capacity, per-call stride in tokens, local row counts and whether
the expert writes directly into the combine input. The driver chooses addresses. -/
structure Calls where
  count : Nat
  before : Nat
  capacity : Nat
  slots : Nat → Nat
  rows : Nat → Nat → Nat
  direct : Nat → Nat → Bool
  base : Nat → Nat
  stride : Nat → Nat
  tensor : Nat → Nat → Nat → Nat
  data : Nat → Nat → Fin 256

/-- Six groups of eight launches per call, in text order. -/
def launch (j s r : Nat) := 48 * j + 8 * s + r

/-- Private tensors 0–3 are inputs, 4 arbitrary expert values, 5 an optional
staging tensor, 6 the final output. Each call has fresh memory identities. -/
def localMem (j r p : Nat) := 8 + (8 * j + r) * 7 + p

namespace At
def align (n k : Nat) := (n + k - 1) / k * k
def done := 4
def sent (q : Nat) := 8 + 4 * q
def received (j r : Nat) := 40 + 32 * (j % 2) + 4 * r
def dispatch (r : Nat) := 128 + 4 * r
def ranks := 256
def indices (c : Nat) := align (ranks + 32 * c) 128
def payload (c : Nat) := align (indices c + 32 * c) 256
def array (c m p : Nat) := payload c + 8 * m * (widths.take p).sum
def combine (c r : Nat) := array c c 4 + 4 * 256 + 4 * r
def contributions (c : Nat) := align (combine c 8) 256
def size (c : Nat) := contributions c + 8 * c * rowBytes
end At

/-- Words required at the next call, including the ready receive bank. -/
def ready (c n : Nat) : List (Nat × Nat) :=
  (0, 2 * n % 2^32) :: (List.range 8).flatMap fun r =>
    [(At.received n r, 2^32 - 1), (At.dispatch r, (2 * n - 1) % 2^32),
     (At.combine c r, 2 * n % 2^32)]

namespace Calls
variable (a : Calls)

def buffer (r q : Nat) := a.base r + a.stride r * q

/-- Every byte not fixed by the protocol may have any value. -/
def init (m b : Nat) : Option (Fin 256) :=
  some (if m < 8 then
    match (ready a.capacity a.before).lookup (b / 4 * 4) with
    | some v => Fin.ofNat 256 (bits v (8 * (b % 4)) 8)
    | none => a.data m b
  else a.data m b)

structure Valid : Prop where
  calls : 0 < a.count
  room : a.capacity ≤ 16384
  step : ∀ j < a.count, 256 < a.slots j ∧ a.slots j ≤ a.capacity ∧
    (∀ r < 8, a.rows j r ≤ a.slots j) ∧ (∃ r < 8, a.rows j r = a.slots j)
  mapped : ∀ r < 8, 128 ∣ a.base r ∧ 128 ∣ a.stride r
  aligned : ∀ j < a.count, ∀ r < 8, ∀ p < 7, 16 ∣ a.tensor j r p

/-- Little-endian fields of the two by-value pointer structs. -/
def pack (fields : List (Nat × Nat)) : Nat :=
  (fields.map fun (off, v) => v <<< (8 * off)).sum

def budget := 300 * 2000000000

def dispatchArgs (j r : Nat) : Nat :=
  let w := a.buffer r r
  let ps := List.range 4
  pack ([(10288, w), (12344, w + At.sent 0), (14400, w + At.done),
         (14408, w + At.ranks), (14416, w + At.indices a.capacity),
         (17568, 2^256 - 1), (17600, budget)] ++
    (ps.flatMap fun p => [(8 * p, a.tensor j r p), (8224 + 4 * p, width p)]) ++
    (List.range 8).flatMap fun q =>
      let b := a.buffer r q
      [(8240 + 8 * q, b + At.dispatch 0), (10296 + 8 * q, b),
       (12352 + 8 * q, b + At.received 0 0)] ++
      ps.map fun p => (32 + 32 * q + 8 * p, b + At.array a.capacity (a.slots j) p))

def combineArgs (j r : Nat) : Nat :=
  let w := a.buffer r r
  pack ([(0, a.tensor j r 6), (4104, w), (4112, w + At.ranks), (4120, w + At.indices a.capacity),
         (4152, 2^256 - 1), (4184, budget)] ++
    (List.range 8).flatMap fun q =>
      let b := a.buffer r q
      [(8 + 8 * q, b + At.contributions a.capacity + r * a.slots j * rowBytes),
       (2056 + 8 * q, b + At.combine a.capacity 0)])

def tensorSize (j r p : Nat) :=
  if p < 4 then a.rows j r * width p
  else if p = 6 then a.rows j r * rowBytes else 8 * a.slots j * rowBytes

def tensors (j r s : Nat) : List Nat :=
  match s with
  | 1 => [0,1,2,3]
  | 3 => if a.direct j r then [4] else [4,5]
  | 4 => if a.direct j r then [] else [5]
  | 5 => [6]
  | _ => []

def memory (j r s i : Nat) :=
  if i < 8 then i else localMem j r ((a.tensors j r s).getD (i - 8) 0)

def allocations (j r s : Nat) : List Alloc :=
  ((List.range 8).map (fun q => (a.buffer r q, At.size a.capacity)) ++
    (a.tensors j r s).map (fun p => (a.tensor j r p, a.tensorSize j r p))).zipIdx.map
      fun ((b, n), i) => ⟨b, n, a.init (a.memory j r s i)⟩

def geometry (j r s : Nat) : Nat × Nat × Nat × List Nat :=
  let n := a.rows j r
  let m := a.slots j
  let w := a.buffer r r
  let out := w + At.contributions a.capacity
  let src := if a.direct j r then out else a.tensor j r 5
  let copies := if a.direct j r then 0 else 8 * m
  match s with
  | 0 => (1, 8, 0, [w + At.sent 0, w + At.received 0 0, w + At.done, 8, w])
  | 1 => (max n 1, 256, 64, [a.tensor j r 2, a.dispatchArgs j r, 4, m, n, r, 8, 256, 0])
  | 2 => ((8 * m + 255) / 256, 256, 0,
          [w + At.array a.capacity m 2, w + At.received 0 0, w, 8, m, 8, 2^32 - 1])
  | 3 => (8 * m * rowBytes / (256 * 16), 256, 0,
          [w + At.payload a.capacity, 8 * m * widths.sum / 16, a.tensor j r 4, src])
  | 4 => (max copies 1, 256, 0,
          [out, src, 7168, 8, m, w, w + At.received 0 0, rowBytes, rowBytes, 0, copies, 0, r])
  | _ => (max n 1, 256, 0, [a.combineArgs j r, m, 7168, n, r, 8, rowBytes])

/-- The preparations and the expert can release dependents early. Ordinary
starts carry the preceding round, and dispatch to its local consumers. -/
def run (j r s : Nat) (d : KDecoded) : Launched :=
  let (blocks, threads, dyn, args) := a.geometry j r s
  let first := match s with | 1 => 0 | 4 | 5 => 3 | _ => s
  let here := fun k => launch j k r
  { d, device := r
    memory := a.memory j r s
    prereqs := (if j = 0 then [] else (List.range 6).map (fun k => launch (j-1) k r)) ++
      (List.range first).map here
    inFlight := (List.range' first (s - first)).map here
    ℓ := { grid := (blocks, 1, 1), block := (threads, 1, 1), dyn, args
           allocs := a.allocations j r s, arch := Env.b300
           leader := fun _ _ _ => 0, policy := fun _ => false } }

def program (ds : List KDecoded) : Launches where
  init := a.init
  launches := (List.range a.count).flatMap fun j =>
    ds.zipIdx.flatMap fun (d, s) => (List.range 8).map fun r => a.run j r s d

end Calls

def Contract (S : Launches) (ds : List KDecoded) : Prop :=
  ∃ a : Calls, a.Valid ∧ S = a.program ds

end Lachesis.Dispatch
