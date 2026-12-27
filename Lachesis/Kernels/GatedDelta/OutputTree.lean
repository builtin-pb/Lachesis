import Kernels.GatedDelta.LoaderPublish
import Kernels.GatedDelta.ProductLoop
import Kernels.GatedDelta.ProductSteps
import Kernels.GatedDelta.MeetExchange

/-! # Warp 11 prepares the gates and stores the output

It works four chunks ahead of the output. For each chunk every lane
takes the gates of two rows, and the warp sums their logarithms over the
chunk in five shuffles for each half. The sums, their powers and copies
of the β go into the next stage of two rings. The output's two halves
leave through the fourth map. -/

namespace Lachesis.GatedDelta
open Front Flow
open Lachesis.Float (f32)
variable {k : KLaunch}

/-- A number that the model leaves open. -/
def Tree.calc (op : AluOp) (xs : List Nat) (next : Nat → Tree) : Tree :=
  .ask { effect := fun _ _ p r => r = ⟨[],[]⟩ ∧ op.gives xs (p.num 0) = true } fun _ p => next (p.num 0)

/-- An approximate result, known only within its bound. -/
def Tree.approx (g : Float.Fn) (xs : List Nat) (next : Nat → Tree) : Tree :=
  .ask { effect := fun _ _ p r => r = ⟨[],[]⟩ ∧ Float.Holds g true xs (p.num 0) } fun _ p => next (p.num 0)

def Tree.asyncWait (a : AsyncWait) : Tree → Tree := record none fun _ => ⟨[[.asyncWait a]],[]⟩

namespace Output

def add : AluOp := .flt .add f32 1 .rn false false

/-- A number of row `r` for head `h`, or `pad` past the last row. -/
def scalar (k : KLaunch) (x : Arr) (pad r last h : Nat) (next : Nat → Tree) : Tree :=
  let a := x.addr k + 4*(32*r + h)
  if r < last then Tree.fixed 4 [gl k a 4] (fun _ => k.word a) (next (k.word a)) else next pad

/-- One word per row: `z` counts chunks, `u` is the half and `l` the lane. -/
def place (base z u l : Nat) := base + 256*(z%5) + 128*u + 4*l
def word (c o : Nat) : List Loc := (List.range 4).map fun b => sm c (o+b)

/-- One lane's part in a shuffle that adds the sum `x` of the lane `2^p` below, where there is one. -/
def hop (t : Thread k) (pc p x : Nat) (next : Nat → Tree) : Tree :=
  .ask (Tree.exchange t pc (x % 2^32) (upLane t (2^p))) fun u _ =>
    Tree.calc add [((u.ins (upLane t (2^p))).map Offer.arg).getD 0, x] fun z =>
      next ((if 2^p ≤ ln t then z else x) % 2^32)

/-- The inclusive sums over the lanes, of both halves in turn. -/
def scan (t : Thread k) (pc x y : Nat) (next : Nat → Nat → Tree) : Tree :=
  (List.range 5).foldr (fun p next x y =>
    hop t (pc+10*p) p x fun x => hop t (pc+10*p+5) p y fun y => next x y) next x y

/-- log₂(g + 10⁻¹⁰) -/
def log (g : Nat) (next : Nat → Tree) : Tree :=
  Tree.calc add [g,0x2edbe6ff] fun u => Tree.approx .lg2 [u] next

/-- Both numbers of the lane, summed over the chunk. The second half adds the sum of lane 31. -/
def sums (t : Thread k) (pc g g' : Nat) (next : Nat → Nat → Tree) : Tree :=
  log g fun x => log g' fun y => scan t pc x (y % 2^32) fun x y =>
    .ask (Tree.exchange t (pc+50) (x % 2^32) 31) fun u _ =>
      Tree.calc add [((u.ins 31).map Offer.arg).getD 0, y] fun y => next x y

/-- The copy of a β, or a zero past the last row. -/
def feed (t : Thread k) (o r last h : Nat) : Tree → Tree :=
  Tree.record none fun u => ⟨[[.issue .cpAsync]],
    [if r < last then [⟨gl k (Arr.beta.addr k + 4*(32*r + h)) 4, .read .weak (.feed .src) (u.unit 0 0)⟩,
      ⟨word t.1 o, .copy 0⟩] else [⟨word t.1 o, .write .weak 0⟩]]⟩

/-- The arrival that follows the lane's copies. -/
def arrived (c : Nat) (w : MbWord) (phase seat : Nat) : Tree → Tree :=
  Tree.record (some (.arrive w phase seat)) fun u =>
    ⟨[[.issue .cpArrive]], [[.signal (mb c w.off) (w.mode.upd seat) (u.unit 0 0)]]⟩

/-- Prepare chunk `z`, the first of whose rows for this lane is `r`. The first shuffle is at `pc`. -/
def fetch (t : Thread k) (pc i z r last h : Nat) (q : Tree) : Tree :=
  scalar k .gate 0x3f800000 r last h fun g => scalar k .gate 0x3f800000 (r+32) last h fun g' =>
  sums t pc g g' fun x y => Tree.approx .ex2 [x] fun gx => Tree.approx .ex2 [y] fun gy =>
  Tree.await t.1 .gate true i z 0 <|
  Tree.store 4 [word t.1 (place 222208 z 0 (ln t))] [x] <|
  Tree.store 4 [word t.1 (place 222208 z 1 (ln t))] [y] <|
  Tree.store 4 [word t.1 (place 223488 z 0 (ln t))] [gx] <|
  Tree.store 4 [word t.1 (place 223488 z 1 (ln t))] [gy] <|
  Tree.arrive t.1 (Channel.gate.word false z) (Channel.gate.turn i z 0) (ln t) <|
  Tree.await t.1 .beta true i z 0 <|
  feed t (place 224768 z 0 (ln t)) r last h <| feed t (place 224768 z 1 (ln t)) (r+32) last h <|
  arrived t.1 (Channel.beta.word false z) (Channel.beta.turn i z 0) (ln t) q

/-- The two copies of output chunk `z` from row `r` on, and the return of its stage. -/
def send (t : Thread k) (i z r last h : Nat) (q : Tree) : Tree :=
  Tree.await t.1 .output false i z 0 <|
  .ask (Walk.storeBox k t.1 last h r 0 (189440 + 16384*(z%2))) fun _ _ =>
  .ask (Walk.storeBox k t.1 last h r 1 (189440 + 16384*(z%2) + 8192)) fun _ _ =>
  Tree.groupCommit <| Tree.asyncWait (.group true 0) <|
  Tree.arrive t.1 (Channel.output.word true z) (Channel.output.turn i z 0) (ln t) q

/-- The first shuffle of each copy of the text: four before the loop and the one in it. -/
def site : Nat → Nat
  | 0 => 6625 | 1 => 6807 | 2 => 6994 | 3 => 7176 | _ => 7367

/-- The preparation of a task's chunk `j`. -/
def fetches (t : Thread k) (i j : Nat) : Tree → Tree :=
  fetch t (site j) i (prior k t.1 i + j) (start k (seqNo k t.1 i) + 64*j + ln t) (rowEnd k t.1 i) (headNo k t.1 i)

/-- One task. The warp prepares up to four chunks, and then one more before it sends each. -/
def round (d : KDecoded) (t : Thread k) (i : Nat) (q : Tree) : Tree :=
  let s := seqNo k t.1 i
  let n := chunks k t.1 i
  Tree.outBounds t s <| Tree.renew d t i [3] 6499 6532 <| Tree.fence (.tmapAcquire (work k t.1 3)) <|
  (List.range (min n 4)).foldr (fetches t i) <|
  (List.range n).foldr (fun j q => (if j+4 < n then fetches t i (j+4) else id) <|
    send t i (prior k t.1 i + j) (start k s + 64*j) (rowEnd k t.1 i) (headNo k t.1 i) q) q

def tree (d : KDecoded) (t : Thread k) : Tree :=
  let last := prior k t.1 (tasks k t.1)
  Tree.tiles k <| Tree.seedMap t 3 <| Tree.fence (.thread .acqRel .cta) <| Tree.tiles k <| Tree.tiles k <|
  (List.range (tasks k t.1)).foldr (round d t) <|
  (List.range 5).foldr (fun a => Tree.await t.1 .gate true (tasks k t.1) (last+a) 0) <|
  (List.range 5).foldr (fun a => Tree.await t.1 .beta true (tasks k t.1) (last+a) 0) Tree.quit

end Output
end Lachesis.GatedDelta
