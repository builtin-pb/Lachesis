import Kernels.SpeculativeTree.FinalShared

/-! # Publications and events before the final local scan

Each thread copies at most one chunk from all three planes. Thread zero
first visits the whole first plane in order, then reads the second and
third until the first crossing, skipping the maximum at the crossing.
The publication of y may keep any NaN payload. -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front Flow
open Chunk (row path weights metaRead)
open FinalShared (planeName scalarName dynName read write)
variable {S : Launches}

def regs (x : Batch) (t : S.Thread) : Regs :=
  let b := t.2.1.val
  [(2,t.2.2.val%32),(10,x.rows),(7,x.depth),(8,x.vocab),(15,t.2.2.val),
   (19,row x b*x.vocab),(23,(path x b).accepted.length),(27,row x b)]

def pref (x : Batch) (b : Nat) := sequential (chunkSum (weights x b))
def scaled (x : Batch) (b : Nat) := (supplied x b).scale (pref x b x.chunks)
def test (x : Batch) (b c : Nat) := below (scaled x b) (pref x b (c+1))
def crossing (x : Batch) (b : Nat) := (List.range x.chunks).find? (test x b)
def limit (x : Batch) (b : Nat) := (crossing x b).getD x.chunks
def best (x : Batch) (b c : Nat) := ((List.range (4096*c)).reverse.find?
  fun z => below 0 (weights x b z)).getD (2^32-1)

def plane (x : Batch) (b s c : Nat) :=
  if s < 2 then chunkSum (weights x b) c else chunkMax (weights x b) c

def fetched (x : Batch) (t : S.Thread) (s c : Nat) :=
  read (S:=S) t (planeName s) (4*c) (.num (plane x t.2.1.val s c))

def slot (x : Batch) (b s c : Nat) :=
  if s = 1 then x.size*x.chunks+(b*x.chunks+c) else b*x.chunks+c

def globalRead (x : Batch) (t : S.Thread) (s : Nat) (y : Val) :=
  wordRead (S:=S) x t (if s < 2 then .sums else .valid) (slot x t.2.1.val s t.2.2.val) y

structure Reads (x : Batch) (t : S.Thread) (allow : Record → Prop) : Prop where
  params : ∀ p v, allow (argumentRead (S:=S) t.1 p 0 p.size (.num v))
  meet : Dispatch.AllowsMeet allow
  head : ∀ y, allow (wordRead (S:=S) x t .metadata (3*t.2.1.val) y) ↔
    y = .num (row x t.2.1.val*x.vocab)
  count : ∀ y, allow (metaRead (S:=S) x t (3*t.2.1.val+1) y) ↔
    y = .num (path x t.2.1.val).accepted.length
  tail : ∀ y, allow (wordRead (S:=S) x t .metadata (3*t.2.1.val+2) y) ↔
    y = .num (row x t.2.1.val)
  copy : t.2.2.val < x.chunks → ∀ s < 3, ∀ y, allow (globalRead (S:=S) x t s y) ↔
    y = .num (plane x t.2.1.val s t.2.2.val)
  coin : t.2.2.val = 0 → ∀ y, allow (wordRead (S:=S) x t .finalCoin t.2.1.val y) ↔
    y = .num (x.coin t.2.1.val x.nodes)
  copied : t.2.2.val = 0 → ∀ s < 3, ∀ c < x.chunks, ∀ y,
    allow (read (S:=S) t (planeName s) (4*c) y) ↔ y = .num (plane x t.2.1.val s c)

def copyPair (x : Batch) (t : S.Thread) (s i : Nat) :=
  let c := t.2.2.val
  let v := plane x t.2.1.val s c
  [(i,globalRead (S:=S) x t s (.num v)),(i+1,write (S:=S) t (planeName s) (4*c) v)]

def opened (x : Batch) (t : S.Thread) :=
  let b := t.2.1.val
  History.entryEvents t 4 8 ++ [(13,⟨[[.asyncWait .grid]],[]⟩),
    (19,wordRead (S:=S) x t .metadata (3*b) (.num (row x b*x.vocab))),
    (23,metaRead (S:=S) x t (3*b+1) (.num (path x b).accepted.length)),
    (27,wordRead (S:=S) x t .metadata (3*b+2) (.num (row x b)))]

def setup (x : Batch) (t : S.Thread) := opened x t ++
  if t.2.2.val < x.chunks then copyPair x t 0 57 ++ copyPair x t 1 61 ++ copyPair x t 2 64 else []

def first (x : Batch) (t : S.Thread) := if t.2.2.val < x.chunks then 76 else 30

def searched (x : Batch) (t : S.Thread) (c : Nat) :=
  (List.range c).flatMap fun i => [fetched x t 1 i,fetched x t 2 i]

def posted (x : Batch) (t : S.Thread) (y j : Nat) :=
  let b := t.2.1.val
  let c := limit x b
  [(j,writeVec (AllReduce.sharedVec t.1.val b dynName 2048 4 2) .weak 4 [x.vocab,best x b c]),
   (j+1,write (S:=S) t (scalarName 0) 0 y),
   (j+2,write (S:=S) t (scalarName 1) 0 (pref x b c)),
   (j+3,write (S:=S) t (scalarName 2) 0 ((crossing x b).getD (2^32-1)))]

structure Trace where
  copied : Told
  published : Told
  y : Nat
  total : List (Nat × Record)
  scan : List (Nat × Record)
  coinAt : Nat
  second : Nat

def Trace.events (d : Trace) (x : Batch) (t : S.Thread) :=
  let b := t.2.1.val
  setup x t ++ [(first x t,Dispatch.barrier (S:=S) t 0 145 d.copied)] ++
    (if t.2.2.val = 0 then d.total ++ argEvents (S:=S) t.1 1 d.coinAt 1 ++
      [(d.coinAt+5,wordRead (S:=S) x t .finalCoin b (.num (x.coin b x.nodes)))] ++
      d.scan ++ posted x t d.y (d.second-4) else []) ++
    [(d.second,Dispatch.barrier (S:=S) t 1 291 d.published)]

structure Trace.Fits (d : Trace) (x : Batch) (t : S.Thread) : Prop where
  order : first x t < d.second
  end_lt : d.second+1 < History.entryStep t + 2^20
  word : t.2.2.val = 0 → d.y < 2^32
  scale : t.2.2.val = 0 → Float.f32.ex false d.y = Float.f32.ex false (scaled x t.2.1.val)
  gathered : t.2.2.val = 0 → d.total.map Prod.snd = (List.range x.chunks).map (fetched x t 0)
  visited : t.2.2.val = 0 → d.scan.map Prod.snd =
    searched x t (limit x t.2.1.val) ++ (crossing x t.2.1.val).toList.map (fetched x t 1)
  coin : t.2.2.val = 0 → first x t < d.coinAt ∧ d.coinAt+5 < d.second-4
  before : t.2.2.val = 0 → ∀ i r, (i,r) ∈ d.total → first x t < i ∧ i < d.coinAt
  after : t.2.2.val = 0 → ∀ i r, (i,r) ∈ d.scan → d.coinAt+5 < i ∧ i < d.second-4

end Lachesis.SpeculativeTree.CoarseStage
