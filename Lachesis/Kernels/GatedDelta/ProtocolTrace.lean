import Kernels.GatedDelta.Protocol

/-! # The mbarrier projection of a task

The rank is a proposed order of issue. It is local to a task and, for
a given warp, identical on all lanes that issue the operation. A loader
copy's completion and a product commit are listed at their issues.
This imposes no order on when the corresponding unit events happen. -/

namespace Lachesis.GatedDelta.Protocol
open Front

structure Tick where
  rank : Nat
  j : Nat
  channel : Channel
  back : Bool
  u : Nat
  seat : Option Nat
  deriving DecidableEq, Repr

def Tick.op (t : Tick) (i start : Nat) : MbOp :=
  match t.seat with
  | none => t.channel.take t.back i (start + t.j) t.u
  | some p => t.channel.give t.back i (start + t.j) t.u p

/-- Each pair has 256 positions. Each chunk has 64 positions within
the second half after the two products of the first issuer. -/
def pair (j : Nat) : Nat := 256 + 256 * (j / 2)
def single (j : Nat) : Nat := pair j + 128 + 64 * (j % 2)

def wait (r j : Nat) (x : Channel) (b : Bool) (u := 0) : Tick :=
  ⟨r, j, x, b, u, none⟩
def post (r j : Nat) (x : Channel) (b : Bool) (p : Nat) (u := 0) : Tick :=
  ⟨r, j, x, b, u, some p⟩

/-- I, the 128 inverse threads. -/
def inverse (p j : Nat) : List Tick :=
  let r := pair j
  [wait (r+30) j .gate false, wait (r+31) (j+1) .gate false,
   post (r+32) j .gate true p, post (r+33) (j+1) .gate true p,
   wait (r+34) j .beta false, wait (r+35) (j+1) .beta false,
   wait (r+36) j .inverse true, wait (r+37) j .kk false, post (r+38) j .kk true p,
   wait (r+39) (j+1) .inverse true, wait (r+40) (j+1) .kk false, post (r+41) (j+1) .kk true p,
   post (r+52) j .inverse false p, post (r+53) j .beta true p,
   post (r+54) (j+1) .inverse false p, post (r+55) (j+1) .beta true p,
   wait (r+56) j .weights true, wait (r+57) j .kk false 1,
   post (r+58) j .kk true p 1, post (r+59) j .weights false p,
   wait (r+60) (j+1) .weights true, wait (r+61) (j+1) .kk false 1,
   post (r+62) (j+1) .kk true p 1, post (r+63) (j+1) .weights false p]

/-- S, one turn before the chunks and one after them. The first
128 seats returning the gate belong to I, the last 128 to S. -/
def init (p : Nat) : List Tick :=
  [wait 0 0 .state true] ++ if p = 0 then [post 1 0 .state false 0] else []

def state (p j : Nat) : List Tick :=
  let r := single j
  [wait (r+4) j .gate false, wait (r+5) j .state false,
   post (r+6) j .rounded false p, post (r+7) j .state true p,
   post (r+8) j .gate true (128+p), wait (r+9) j .value false,
   wait (r+18) j .ks false, post (r+19) j .ks true p,
   post (r+20) j .residual false p, wait (r+26) j .qs false,
   post (r+27) j .qs true p, wait (r+28) j .ks false 1] ++
  (if p % 32 = 0 then [post (r+29) j .value true (p / 32)] else []) ++
  [post (r+30) j .ks true p 1, post (r+31) j .correction false p,
   post (r+32) j .decayed false p, wait (r+33) j .output true,
   wait (r+43) j .qs false 1, post (r+44) j .qs true p 1, post (r+45) j .output false p]

def finish (p count : Nat) : List Tick :=
  [wait (pair count) count .state false, post (pair count+1) count .state true p]

/-- A. Only the elected lane commits. -/
def first (elect : Bool) (j : Nat) : List Tick :=
  let r := pair j
  [wait (r+24) j .kk true, wait (r+25) j .key false] ++
  (if elect then [post (r+26) j .kk false 0] else []) ++
  [wait (r+27) (j+1) .kk true, wait (r+28) (j+1) .key false] ++
  (if elect then [post (r+29) (j+1) .kk false 0] else []) ++
  [wait (r+42) j .query false, wait (r+43) j .kk true 1] ++
  (if elect then [post (r+44) j .kk false 0 1] else []) ++
  [wait (r+45) (j+1) .query false, wait (r+46) (j+1) .kk true 1] ++
  (if elect then [post (r+47) (j+1) .kk false 0 1,
    post (r+48) j .query true 0, post (r+49) (j+1) .query true 0,
    post (r+50) j .key true 0, post (r+51) (j+1) .key true 0] else [])

/-- L. One expectation, then a signal for each of the two copies. -/
def fill (elect : Bool) (r j : Nat) (x : Channel) : List Tick :=
  [wait r j x true] ++ if elect then
    [post (r+1) j x false 0, post (r+2) j x false 1, post (r+3) j x false 2]
  else []

def load (elect : Bool) (j : Nat) : List Tick :=
  let r := pair j + 12 * (j % 2)
  fill elect r j .key ++ fill elect (r+4) j .query ++ fill elect (r+8) j .value

/-- B. The state update is turn 1 relative to the input state. -/
def second (elect : Bool) (j : Nat) : List Tick :=
  let r := single j
  [wait (r+10) j .key false, wait (r+11) j .query false,
   wait (r+12) j .ks true, wait (r+13) j .rounded false] ++
  (if elect then [post (r+14) j .ks false 0] else []) ++
  [wait (r+15) j .qs true] ++
  (if elect then [post (r+16) j .qs false 0, post (r+17) j .query true 1] else []) ++
  [wait (r+21) j .ks true 1, wait (r+22) j .residual false,
   wait (r+23) j .inverse false] ++
  (if elect then [post (r+24) j .ks false 0 1, post (r+25) j .inverse true 0] else []) ++
  [wait (r+34) j .qs true 1, wait (r+35) j .weights false,
   wait (r+36) j .correction false] ++
  (if elect then [post (r+37) j .weights true 0, post (r+38) j .qs false 0 1] else []) ++
  [wait (r+39) j .state true 1, wait (r+40) j .decayed false] ++
  (if elect then [post (r+41) j .state false 0 1, post (r+42) j .key true 1] else [])

/-- E. Up to four initial prefetches and then one before each output. -/
def fetch (lane j : Nat) : List Tick :=
  let r := if j < 4 then 16 + 4 * j else single (j-4)
  [wait r j .gate true, post (r+1) j .gate false lane,
   wait (r+2) j .beta true, post (r+3) j .beta false lane]

def store (lane count j : Nat) : List Tick :=
  (if j+4 < count then fetch lane (j+4) else []) ++
  [wait (single j+46) j .output false, post (single j+47) j .output true lane]

def body (w lane : Nat) (elected : Bool) (count : Nat) : List Tick :=
  let p := 32 * w + lane
  if w < 4 then (List.range (count/2)).flatMap fun a => inverse p (2*a)
  else if w < 8 then
    init (p-128) ++ (List.range count).flatMap (state (p-128)) ++ finish (p-128) count
  else if w = 8 then (List.range (count/2)).flatMap fun a => first elected (2*a)
  else if w = 9 then (List.range count).flatMap (load elected)
  else if w = 10 then (List.range count).flatMap (second elected)
  else (List.range (min count 4)).flatMap (fetch lane) ++
    (List.range count).flatMap (store lane count)

/-- The end drains start at the next use of each stage. -/
def sweep (r : Nat) (x : Channel) : List Tick :=
  (List.range x.depth).map fun a => wait (r+a) a x true

def drain (w : Nat) : List Tick :=
  if w < 4 then sweep 0 .inverse ++ sweep 3 .weights
  else if w < 8 then sweep 0 .output
  else if w = 8 then [wait 0 1 .kk true]
  else if w = 9 then sweep 0 .query ++ sweep 2 .key ++ sweep 6 .value
  else if w = 10 then [wait 0 0 .ks true, wait 1 0 .qs true, wait 2 0 .state true]
  else sweep 0 .gate ++ sweep 5 .beta

def trace (k : KLaunch) (c w lane : Nat) (elected : Bool) : List MbOp :=
  ((List.range (tasks k c)).flatMap fun i =>
    (body w lane elected (chunks k c i)).map fun t => t.op i (prior k c i)) ++
  (drain w).map fun t => t.op (tasks k c) (prior k c (tasks k c))

end Lachesis.GatedDelta.Protocol
