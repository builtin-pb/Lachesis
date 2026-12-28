import Kernels.SpeculativeTree.ChunkTrace

/-! # The actions of one chunk thread, by instruction count

Subtract the skipped code on each of the branches for vector padding,
full depth, nonleaders and nonzero threads. Each barrier is also a warp
meeting. Shared word w is reused after each of the two clearing barriers. -/

namespace Lachesis.SpeculativeTree.Chunk
open Front
variable {S : Launches}

def name := "_ZN6sglang25multi_cta_verify_sampling10smem_chunkE"
def smem (t : S.Thread) (w : Nat) :=
  AllReduce.sharedBytes t.1.val t.2.1.val name (32+4*w) 4

def stored (t : S.Thread) (v : Nat) : Record :=
  writeVec [smem t (t.2.2.val/32)] .weak 4 [v]

def fetched (t : S.Thread) (g : Nat) (u : Told) : Record :=
  readVec (AllReduce.sharedVec t.1.val t.2.1.val name (32+4*firstWord g) 4 (width g)) .weak u

def vectorEvents (x : Batch) (t : S.Thread) : List (Nat × Record) :=
  let b := batch x t
  let c := chunk x t
  let u := t.2.2.val
  let i := arrayIndex x b c u
  if base c u < x.vocab then
    [(31,metaRead (S:=S) x t (3*b+1) (.num (path x b).accepted.length)),
     (34,metaRead (S:=S) x t (3*b) (.num (row x b*x.vocab))),
     (40,fourRead (S:=S) x t .target i (tokens x b c u .target))] ++
    if x.depth-1 = (path x b).accepted.length then []
    else [(44,fourRead (S:=S) x t .draft i (tokens x b c u .draft))]
  else []

def at43 (x : Batch) (t : S.Thread) :=
  if base (chunk x t) t.2.2.val < x.vocab then
    if x.depth-1 = (path x (batch x t)).accepted.length then 42 else 45
  else 28

def leaderCost (u : Nat) := if u%32 = 0 then 1 else 0
def readerCost (u : Nat) := if u = 0 then 40 else 0
def at107 (x : Batch) (t : S.Thread) := at43 x t + 63 + leaderCost t.2.2.val
def at150 (x : Batch) (t : S.Thread) := at107 x t + 3 + readerCost t.2.2.val
def at179 (x : Batch) (t : S.Thread) := at150 x t + 28 + leaderCost t.2.2.val
def at222 (x : Batch) (t : S.Thread) := at179 x t + 3 + readerCost t.2.2.val
def at231 (x : Batch) (t : S.Thread) := at222 x t + 8 + leaderCost t.2.2.val
def at274 (x : Batch) (t : S.Thread) := at231 x t + 3 + readerCost t.2.2.val
def at290 (x : Batch) (t : S.Thread) := at274 x t + (if t.2.2.val = 0 then 16 else 2)
def endStep (x : Batch) (t : S.Thread) := at290 x t + 2

def meetAt (x : Batch) (t : S.Thread) (m : Nat) : Nat :=
  if m < 5 then at43 x t + 38 + 4*m
  else if m = 5 then at107 x t
  else if m = 6 then at150 x t + 1
  else if m < 12 then at150 x t + 8 + 4*(m-7)
  else if m = 12 then at179 x t + 1
  else if m = 13 then at222 x t + 1
  else if m = 14 then at222 x t + 6
  else at231 x t + 1

def storeAt (x : Batch) (t : S.Thread) : Nat → Nat
  | 0 => at43 x t + 63
  | 1 => at150 x t + 28
  | _ => at222 x t + 8

def readStart (x : Batch) (t : S.Thread) : Nat → Nat
  | 0 => at107 x t + 3
  | 1 => at179 x t + 3
  | _ => at231 x t + 3

def readAt (x : Batch) (t : S.Thread) (s g : Nat) :=
  readStart x t s + (g + firstWord g - 1)

def outputAt (x : Batch) (t : S.Thread) : Nat → Nat
  | 0 => at274 x t + 7
  | 1 => at274 x t + 12
  | _ => at274 x t + 15

def output (x : Batch) (t : S.Thread) (s v : Nat) :=
  wordWrite (S:=S) x t (if s < 2 then .sums else .valid)
    (if s = 1 then x.size*x.chunks+t.2.1.val else t.2.1.val) v

namespace Trace
variable (d : Trace) (x : Batch) (t : S.Thread)

def meets (m n : Nat) : List (Nat × Record) :=
  (List.range' m n).map fun l => (meetAt x t l,d.meetRecord (S:=S) t l)

def share (s : Nat) : List (Nat × Record) :=
  if t.2.2.val%32 = 0 then [(storeAt x t s,stored (S:=S) t (d.subtotal s))] else []

def reads (s : Nat) : List (Nat × Record) :=
  if t.2.2.val = 0 then (List.range 9).map fun g =>
    (readAt x t s g,fetched (S:=S) t g ((d.collect s).read g))
  else []

def outputs : List (Nat × Record) :=
  if t.2.2.val = 0 then (List.range 3).map fun s =>
    (outputAt x t s,output (S:=S) x t s (d.result s))
  else []

def events : List (Nat × Record) :=
  History.entryEvents t 0 8 ++ [(11,⟨[[.asyncWait .grid]],[]⟩)] ++ vectorEvents x t ++
  d.meets x t 0 5 ++ d.share x t 0 ++ d.meets x t 5 1 ++ d.reads x t 0 ++
  d.meets x t 6 6 ++ d.share x t 1 ++ d.meets x t 12 1 ++ d.reads x t 1 ++
  d.meets x t 13 2 ++ d.share x t 2 ++ d.meets x t 15 1 ++ d.reads x t 2 ++
  d.outputs x t ++ [(at290 x t,⟨[[.launchDependents d.trigger]],[]⟩),
                    (at290 x t+1,⟨[[.exit]],[]⟩)]

end Trace
end Lachesis.SpeculativeTree.Chunk
