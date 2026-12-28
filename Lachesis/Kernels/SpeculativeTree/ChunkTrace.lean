import Kernels.SpeculativeTree.Entry
import Kernels.SpeculativeTree.Scalar
import Kernels.SpeculativeTree.Walk
import Kernels.MoeDispatch.Meeting
import Kernels.AllReduce.Shared

/-! # Chunk replies and the arithmetic they determine

Only global reads are prescribed on a thread's continuation. Keep every
warp and shared reply in the trace. Agreement with the corresponding
offer or shared store is needed only when deducing output values. -/

namespace Lachesis.SpeculativeTree.Chunk
open Front Flow
variable {S : Launches}

def path (x : Batch) (b : Nat) := walk (x.tree b) x.single x.acc (supplied x b) (x.depth-1) 0
def row (x : Batch) (b : Nat) := x.row b (path x b).stop
def weights (x : Batch) (b : Nat) := residual (x.tree b) (path x b) x.vocab
def base (c u : Nat) := 4096*c+4*u
def arrayIndex (x : Batch) (b c u : Nat) := row x b * x.vocab + base c u

def token (x : Batch) (b : Nat) (a : Tensor) (z : Nat) : Nat :=
  let w := path x b
  if a = .target ∨ (w.stop,z) ∈ w.rejected then (x.tree b).prob w.stop z else 0

def metaRead (x : Batch) (t : S.Thread) (i : Nat) (y : Val) : Record :=
  ⟨[[.acc ⟨arrayBytes (S:=S) S.launches[t.1].ℓ x t .metadata (8*i) 4,
    .read .weak .ret y⟩]],[]⟩

def fourRead (x : Batch) (t : S.Thread) (a : Tensor) (i : Nat) (f : Nat → Val) : Record :=
  readVec ((List.range 4).map fun j =>
    arrayBytes (S:=S) S.launches[t.1].ℓ x t a (4*(i+j)) 4) .weak { Told.all with own := f }

def tokens (x : Batch) (b c u : Nat) (a : Tensor) (j : Nat) :=
  Val.num (token x b a (base c u+j))

def batch (x : Batch) (t : S.Thread) := t.2.1.val / x.chunks
def chunk (x : Batch) (t : S.Thread) := t.2.1.val % x.chunks

structure Allow (x : Batch) (t : S.Thread) (r : Record) : Prop where
  available : ∀ l o ins more rest, r.own = (.meet l o ins :: more) :: rest → r.fails = false
  metadata : let b := batch x t
    base (chunk x t) t.2.2.val < x.vocab →
      ∀ i < 2, ∀ y, r = metaRead (S:=S) x t (3*b+i) y →
        y = .num (if i = 0 then row x b*x.vocab else (path x b).accepted.length)
  four : let b := batch x t
    let c := chunk x t
    let u := t.2.2.val
    base c u < x.vocab → ∀ a : Tensor, a = .target ∨ a = .draft →
      ∀ f, r = fourRead (S:=S) x t a (arrayIndex x b c u) f →
        ∀ j < 4, f j = tokens x b c u a j

abbrev LaneTrack (x : Batch) (t : S.Thread) :=
  Track (S.prog.env t) (Follows (S:=S) t.1 (Allow (S:=S) x t))

def add : AluOp := .flt .add Float.f32 1 .rn false false
def smax (a b : Nat) := (AluOp.max 32 true).apply [a,b]
def key (r : Nat → Nat) (z : Nat) := if below 0 (r z) then z else 2^32-1
def localMax (r : Nat → Nat) (z : Nat) :=
  smax (smax (key r z) (key r (z+1))) (smax (key r (z+2)) (key r (z+3)))

structure Sweep where
  told : Nat → Told
  step : Nat → Nat

/-- The out-of-range half of a shuffle cannot contribute to lane zero. -/
structure Sweep.Fits (d : Sweep) (u v : Nat) : Prop where
  start : d.step 0 = v
  down : ∀ i < 5, ∀ l : Fin 32, l.val = u%32 + 2^i →
    ∀ o, (d.told i).ins l = some o → add.gives [o.arg,d.step i] (d.step (i+1))

/-- Thread zero reads words 1, 2–3, 4–7, …, 28–31. -/
def firstWord : Nat → Nat
  | 0 => 1
  | 1 => 2
  | n+2 => 4*(n+1)

def width : Nat → Nat
  | 0 => 1
  | 1 => 2
  | _ => 4

def group (w : Nat) := if w = 1 then 0 else if w < 4 then 1 else w/4+1

structure Gather where
  bar : Told
  read : Nat → Told
  acc : Nat → Nat

def Gather.value (d : Gather) (w : Nat) :=
  (d.read (group w)).own (w-firstWord (group w))

structure Gather.Fits (d : Gather) (op : AluOp) (v : Nat) : Prop where
  start : d.acc 0 = v
  step : ∀ i < 31, ∀ z, d.value (i+1) = .num z →
    op.gives [d.acc i,z%2^32] (d.acc (i+1))

structure Trace where
  first : Sweep
  second : Sweep
  high : Nat
  redux : Told
  collect : Nat → Gather
  clear : Nat → Told
  trigger : Bool

def Trace.subtotal (d : Trace) : Nat → Nat
  | 0 => d.first.step 5
  | 1 => d.second.step 5
  | _ => reduxOf (.max 32 true) (2^31) d.redux.ins

def Trace.result (d : Trace) (s : Nat) := (d.collect s).acc 31 % 2^32
def Trace.sharedValue (d : Trace) (s w : Nat) := (d.collect s).value w

structure Trace.Fits (d : Trace) (x : Batch) (b c u : Nat) : Prop where
  first : d.first.Fits u (balanced (weights x b) 2 (base c u))
  second : d.second.Fits u (balanced (weights x b) 2 (base c u))
  high : d.high = localMax (weights x b) (base c u)
  shared : u = 0 → ∀ s < 3, (d.collect s).Fits (if s < 2 then add else .max 32 true)
    (d.subtotal s)

def site : Nat → Nat
  | 0 => 81 | 1 => 85 | 2 => 89 | 3 => 93 | 4 => 97 | 5 => 107 | 6 => 151
  | 7 => 158 | 8 => 162 | 9 => 166 | 10 => 170 | 11 => 174 | 12 => 180
  | 13 => 223 | 14 => 228 | _ => 232

def isBar (m : Nat) : Bool := m == 5 || m == 6 || m == 12 || m == 13 || m == 15

def Trace.told (d : Trace) (m : Nat) :=
  if m < 5 then d.first.told m
  else if m = 5 then (d.collect 0).bar
  else if m = 6 then d.clear 0
  else if m < 12 then d.second.told (m-7)
  else if m = 12 then (d.collect 1).bar
  else if m = 13 then d.clear 1
  else if m = 14 then d.redux
  else (d.collect 2).bar

def Trace.offer (d : Trace) (m : Nat) :=
  if isBar m then 0 else
    (if m < 5 then d.first.step m else if m < 12 then d.second.step (m-7) else d.high) % 2^32

def Trace.meetRecord (d : Trace) (t : S.Thread) (m : Nat) : Record :=
  if isBar m then Dispatch.barrier (S:=S) t m (site m) (d.told m)
  else Dispatch.ballot (S:=S) t m (site m) (d.offer m) (d.told m)

def Matched (d : Nat → Trace) : Prop :=
  ∀ u < 1024, ∀ m < 16, isBar m = false → ∀ l : Fin 32,
    ((d u).told m).ins l = some ⟨site m,(d (32*(u/32)+l.val)).offer m⟩

def Shared (d : Nat → Trace) : Prop :=
  ∀ s < 3, ∀ w, 0 < w → w < 32 →
    (d 0).sharedValue s w = .num ((d (32*w)).subtotal s % 2^32)

def Correct (d : Trace) (x : Batch) (b c : Nat) : Prop :=
  d.result 0 = chunkSum (weights x b) c ∧ d.result 1 = chunkSum (weights x b) c ∧
  d.result 2 = chunkMax (weights x b) c

end Lachesis.SpeculativeTree.Chunk
