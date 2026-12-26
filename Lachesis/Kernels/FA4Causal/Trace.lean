import Kernels.FA4Causal.Acts

/-! # What each thread does, in order

A thread's trace is a list of entries, given its warp `w`, its lane `l` and the *world* `W` of its block: what the block's threads learn while they run and nobody knows before. An entry's place is its tile `t` (0 before the tiles, `t + 1` in the block's tile `t`, `W.T + 1` after them), its part `j` of the tile (0 for what begins it and its first block of 128 keys, `j` for the block of keys `j`, one more than the last for its end) and a number `s` in it. Meetings are not numbered: a lane's `m`-th meeting is the `m`-th of its list.
-/

namespace Lachesis.FA4Causal
open Front

/-! ## The tile of a block number -/

namespace Call
variable (q : Call) (L : Nat)
/-- The scheduler's group of heads that tile `L` is in, how many heads it has, and which of the group's tiles it is. -/
def gid : Nat := L / (q.group * q.blocks)
def gsize : Nat := if q.gid L < q.pairs / q.group then q.group else max (q.pairs % q.group) 1
def grem : Nat := L % (q.group * q.blocks)
/-- The tile in its head, from the last rows to the first; the head among all sequences' heads; the head and the sequence. -/
def tileX : Nat := q.grem L / q.gsize L
def pair_ : Nat := q.gid L * q.group + q.grem L % q.gsize L
def tileH : Nat := q.pair_ L % q.heads
def tileB : Nat := q.pair_ L / q.heads
/-- Its first row, and the blocks of 128 keys that its last row reaches: none, or fewer, where the queries outnumber the keys. -/
def row0 : Nat := 256 * (q.blocks - 1 - q.tileX L)
def reach : Int := min (((q.keys : Int) + 127) / 128) (((q.keys : Int) - q.queries + 256 * (q.blocks - q.tileX L : Nat) + 127) / 128)
/-- The blocks of keys that the kernel visits, from the last one down, and how many of them after the first the causal mask cuts. -/
def visits_ : Nat := max 1 (q.reach L).toNat
def cutBy : Nat := (q.reach L - 1 - max 0 (((q.keys : Int) - q.queries + 256 * (q.blocks - q.tileX L : Nat) - 256) / 128)).toNat
/-- The first key of the block of keys `j`. -/
def key0 (j : Nat) : Int := 128 * (q.reach L - 1 - j)
end Call

/-! ## The world -/

/-- What a block's threads learn: the lane that each warp elects, how many tiles the block works on, the scheduler's answers, and in which meetings a warp hears that a row's sums must be scaled. -/
structure World where
  lead : Nat → Nat
  T : Nat
  resp : Nat → Nat
  hot : Nat → Nat → Bool

/-- `f 0 + ... + f (t - 1)`. -/
def cum (f : Nat → Nat) : Nat → Nat | 0 => 0 | t + 1 => cum f t + f t

variable (k : KLaunch) (q : Call) (c : Nat) (W : World)

/-- The number of the block whose tile is the block's tile `t`: itself, or the one that it was given. -/
def World.block : Nat → Nat
  | 0 => c
  | t + 1 => ((clcAnswer k.clusters (W.resp t)).bind id).getD 0

/-- The blocks of keys of tile `t`, and all before it. -/
def World.n (t : Nat) : Nat := q.visits_ (W.block k c t)
def World.K (t : Nat) : Nat := cum (W.n k q c) t

/-- The world is one that the scheduler allows: each answer but the last names another block of the grid, the last is a refusal. -/
structure World.Lawful : Prop where
  pos : 0 < W.T
  yes : ∀ t, t + 1 < W.T → ∃ c' < q.nblocks, clcAnswer k.clusters (W.resp t) = some (some c')
  no : clcAnswer k.clusters (W.resp (W.T - 1)) = some none
  few : W.T ≤ q.nblocks
  lead : ∀ w, W.lead w = k.leader c w full % 32

theorem World.Lawful.at {k : KLaunch} {q : Call} {c w w' : Nat} {W : World} (h : W.Lawful k q c) (hw : w' = w) : W.lead w = k.leader c w' full % 32 := hw ▸ h.lead w

/-! ## Entries -/

structure Entry where
  t : Nat
  j : Nat
  s : Nat
  act : Act

def Entry.lt (x y : Entry) : Prop := x.t < y.t ∨ x.t = y.t ∧ (x.j < y.j ∨ x.j = y.j ∧ x.s < y.s)

/-- A phase's parity: the wait for `m` completed phases. -/
def odd (m : Nat) : Bool := m % 2 == 0
/-- What some lanes alone do. -/
def only (p : Prop) [Decidable p] (xs : List Entry) : List Entry := if p then xs else []
/-- The meetings in a list. -/
def mets (F : List Entry) : Nat := (F.filter (·.act.site.isSome)).length

/-- `f j m`, `f (j + 1) m'`, ..., `n` of them, each told how many meetings came before it. -/
def run (f : Nat → Nat → List Entry) : Nat → Nat → Nat → List Entry
  | 0, _, _ => []
  | n + 1, j, m => f j m ++ run f n (j + 1) (m + mets (f j m))

section
variable (w l : Nat)
local notation "e" => l = W.lead w

/-- The barriers that warp 0 sets up, a few after each election. -/
def inits : List (Nat × List Nat × Nat) :=
  [(50, [0, 8], 1), (58, [16, 24], 1), (64, [32, 40, 48], 1), (73, [56, 64, 72], 1), (80, [80, 88], 1), (89, [96, 104], 256), (95, [112, 120], 4), (103, [128, 136], 1), (109, [144, 152], 1),
   (116, [160, 168], 128), (122, [176, 184], 128), (131, [192, 200], 128), (137, [208, 216], 128), (145, [224, 232], 32)]

/-- What every thread begins with. -/
def start : List Entry :=
  [⟨0, 0, 0, .shfl 22 (fun _ => adr 0) 0⟩, ⟨0, 0, 1, .shfl 25 (fun _ => w) 0⟩, ⟨0, 0, 2, .shfl 26 (fun _ => w) 0⟩] ++
  (if w = 0 then inits.zipIdx.flatMap fun ((p, os, n), i) => ⟨0, 1 + i, 0, .elect p⟩ :: only e (os.zipIdx.map fun (o, h) => ⟨0, 1 + i, 1 + h, .init o n⟩) else []) ++
  [⟨0, 20, 0, .fence (.restricted .mbarInit)⟩, ⟨0, 20, 1, .bar 154 0 0 true⟩] ++
  (if w = 0 then ⟨0, 21, 0, .elect 159⟩ :: only e [⟨0, 21, 1, .init answered 1⟩] ++ ⟨0, 21, 2, .elect 167⟩ :: only e [⟨0, 21, 3, .init noted 512⟩] else []) ++
  [⟨0, 22, 0, .fence (.restricted .mbarInit)⟩, ⟨0, 22, 1, .bar 174 0 0 true⟩] ++
  if 12 ≤ w then [⟨0, 23, 0, .regs 177⟩] else []

/-- The answer that ends a tile, read and noted, by the numbers `s` on. -/
def answer (t j s : Nat) : List Entry :=
  [⟨t + 1, j, s, .wait answered (odd (t + 1))⟩, ⟨t + 1, j, s + 1, .told (W.resp t)⟩, ⟨t + 1, j, s + 2, .fence (.proxy (.sp .shared))⟩, ⟨t + 1, j, s + 3, .arrive noted 0⟩]

/-! ### Warp 15 reads the answers, warp 13 stores the output -/

def step15 (t _m : Nat) : List Entry := answer W t 0 0

def step13 (t _m : Nat) : List Entry :=
  let L := W.block k c t; let h := q.tileH L; let b := q.tileB L; let r := q.row0 L
  [⟨t + 1, 0, 0, .wait (laid 0) (odd (t + 1))⟩, ⟨t + 1, 0, 1, .store (outAt_ 0) 0 r h b⟩, ⟨t + 1, 0, 2, .store (outAt_ 0 + 16384) 64 r h b⟩, ⟨t + 1, 0, 3, .commitG⟩,
   ⟨t + 1, 0, 4, .wait (laid 1) (odd (t + 1))⟩, ⟨t + 1, 0, 5, .store (outAt_ 1) 0 (r + 128) h b⟩, ⟨t + 1, 0, 6, .store (outAt_ 1 + 16384) 64 (r + 128) h b⟩, ⟨t + 1, 0, 7, .commitG⟩,
   ⟨t + 1, 0, 8, .waitRead 1⟩, ⟨t + 1, 0, 9, .fence (.proxy (.sp .shared))⟩, ⟨t + 1, 0, 10, .arrive (sent 0) 0⟩,
   ⟨t + 1, 0, 11, .waitRead 0⟩, ⟨t + 1, 0, 12, .fence (.proxy (.sp .shared))⟩, ⟨t + 1, 0, 13, .arrive (sent 1) 0⟩] ++ answer W t 0 14

/-! ### Warp 14 has the inputs copied, and asks for the next tile -/

/-- The `i`-th copy of keys or values: into stage `i mod 3`, once its last tile is there and used. -/
def bring (t j s i : Nat) (y : Input) (row : Int) (h b p0 p1 p2 : Nat) : List Entry :=
  [⟨t + 1, j, s, .wait (kFull (i % 3)) (odd (i / 3))⟩, ⟨t + 1, j, s + 1, .wait (kUsed (i % 3)) (odd (i / 3))⟩, ⟨t + 1, j, s + 2, .elect p0⟩] ++
  only e [⟨t + 1, j, s + 3, .arrive (kFull (i % 3)) 32768⟩] ++ [⟨t + 1, j, s + 4, .elect p1⟩] ++ only e [⟨t + 1, j, s + 5, .load (kAt (i % 3)) (kFull (i % 3)) y 0 row h b⟩] ++
  [⟨t + 1, j, s + 6, .elect p2⟩] ++ only e [⟨t + 1, j, s + 7, .load (kAt (i % 3) + 16384) (kFull (i % 3)) y 64 row h b⟩]

/-- The queries of half `u`. -/
def bringQ (t s u : Nat) (row : Int) (h b p0 p1 p2 : Nat) : List Entry :=
  [⟨t + 1, 0, s, .wait (qFull u) (odd t)⟩, ⟨t + 1, 0, s + 1, .wait (qUsed u) (odd t)⟩, ⟨t + 1, 0, s + 2, .elect p0⟩] ++
  only e [⟨t + 1, 0, s + 3, .arrive (qFull u) 32768⟩] ++ [⟨t + 1, 0, s + 4, .elect p1⟩] ++ only e [⟨t + 1, 0, s + 5, .load (qAt u) (qFull u) .q 0 row h b⟩] ++
  [⟨t + 1, 0, s + 6, .elect p2⟩] ++ only e [⟨t + 1, 0, s + 7, .load (qAt u + 16384) (qFull u) .q 64 row h b⟩]

def part14 (t j : Nat) : List Entry :=
  let L := W.block k c t; let h := q.tileH L; let b := q.tileB L; let i := 2 * (W.K k q c t + j)
  if j = 0 then bring W w l t 0 0 i .k (q.key0 L 0) h b 422 430 441 ++ bringQ W w l t 10 0 (q.row0 L) h b 454 459 470 ++ bringQ W w l t 20 1 (q.row0 L + 128) h b 488 494 505 ++
    bring W w l t 0 30 (i + 1) .v (q.key0 L 0) h b 523 530 541
  else bring W w l t j 0 i .k (q.key0 L j) h b 567 576 587 ++ bring W w l t j 30 (i + 1) .v (q.key0 L j) h b 609 616 627

def step14 (t m : Nat) : List Entry :=
  let n := W.n k q c t
  run (fun j _ => part14 k q c W w l t j) n 0 m ++ [⟨t + 1, n, 0, .wait noted (odd t)⟩] ++ only (l = 0) [⟨t + 1, n, 1, .arrive answered 16⟩] ++ [⟨t + 1, n, 2, .elect 652⟩] ++ only e [⟨t + 1, n, 3, .ask⟩] ++
    answer W t n 4

def fin14 : List Entry :=
  let T := W.T; let i := 2 * W.K k q c T
  [⟨T + 1, 0, 0, .wait noted (odd T)⟩, ⟨T + 1, 0, 1, .wait (kUsed (i % 3)) (odd (i / 3))⟩, ⟨T + 1, 0, 2, .wait (kUsed ((i + 1) % 3)) (odd ((i + 1) / 3))⟩, ⟨T + 1, 0, 3, .wait (kUsed ((i + 2) % 3)) (odd ((i + 2) / 3))⟩,
   ⟨T + 1, 0, 4, .wait (qFull 1) (odd T)⟩, ⟨T + 1, 0, 5, .wait (qUsed 1) (odd T)⟩, ⟨T + 1, 0, 6, .elect 736⟩] ++ only e [⟨T + 1, 0, 7, .arrive (qFull 1) 32768⟩]

/-! ### Warp 12 multiplies -/

/-- The lower half of a descriptor of the tiles at `o`, row by row or, for the values, column by column. -/
def descK (o : Nat) : Nat := (adr o / 16 &&& 32704) ||| 65536
def descV (o : Nat) : Nat := (adr o / 16 &&& 32704) ||| 67108864

/-- Eight products of queries and keys, by numbers `s` on; and the rest: the sums, six and two. -/
def eight (t j s u st : Nat) : List Entry := only e ((List.range 8).map fun i => ⟨t + 1, j, s + i, .scores u st i⟩)
def six (t j s u st from_ upto : Nat) (acc : Bool) : List Entry := only e ((List.range (upto - from_)).map fun i => ⟨t + 1, j, s + i, .sums u st (from_ + i) (decide (from_ + i ≠ 0) || acc)⟩)
def done_ (t j s p o : Nat) : List Entry := ⟨t + 1, j, s, .elect p⟩ :: only e [⟨t + 1, j, s + 1, .commit o⟩]

/-- The probabilities of half `u`, block of keys `g` of the block's run, times its values, in stage `st`. -/
def weigh (t j s u st g : Nat) (acc : Bool) (p0 p1 p2 p3 : Nat) (vals : Bool) : List Entry :=
  [⟨t + 1, j, s, .wait (ready u) (odd (g + 1))⟩, ⟨t + 1, j, s + 1, .fence .tcAfter⟩, ⟨t + 1, j, s + 2, .shfl p0 (fun _ => 64 + 128 * u) 0⟩] ++
  (if vals then [⟨t + 1, j, s + 3, .shfl p1 (fun _ => descV (kAt st)) 0⟩] else []) ++ [⟨t + 1, j, s + 4, .shfl p2 (fun _ => 256 + 128 * u) 0⟩, ⟨t + 1, j, s + 5, .elect p3⟩] ++
  six W w l t j (s + 6) u st 0 6 acc ++ [⟨t + 1, j, s + 12, .wait (tail_ u) (odd (g + 1))⟩, ⟨t + 1, j, s + 13, .fence .tcAfter⟩] ++ six W w l t j (s + 14) u st 6 8 acc

def part12 (t j : Nat) : List Entry :=
  let i := 2 * (W.K k q c t + j); let st := i % 3; let sv := (i - 1) % 3; let g := W.K k q c t + j - 1
  if j = 0 then
    [⟨t + 1, 0, 0, .wait (qFull 0) (odd (t + 1))⟩, ⟨t + 1, 0, 1, .fence .tcAfter⟩, ⟨t + 1, 0, 2, .wait (kFull st) (odd (i / 3 + 1))⟩, ⟨t + 1, 0, 3, .fence .tcAfter⟩,
     ⟨t + 1, 0, 4, .shfl 843 (fun _ => descK (kAt st)) 0⟩, ⟨t + 1, 0, 5, .shfl 845 (fun _ => 0) 0⟩, ⟨t + 1, 0, 6, .elect 846⟩] ++ eight W w l t 0 10 0 st ++ done_ W w l t 0 20 898 (scored 0) ++
    [⟨t + 1, 0, 22, .wait (qFull 1) (odd (t + 1))⟩, ⟨t + 1, 0, 23, .fence .tcAfter⟩, ⟨t + 1, 0, 24, .shfl 905 (fun _ => 128) 0⟩, ⟨t + 1, 0, 25, .elect 907⟩] ++ eight W w l t 0 30 1 st ++
    done_ W w l t 0 40 959 (scored 1) ++ done_ W w l t 0 42 963 (kUsed st)
  else
    [⟨t + 1, j, 0, .wait (kFull sv) (odd ((i - 1) / 3 + 1))⟩, ⟨t + 1, j, 1, .fence .tcAfter⟩] ++ weigh W w l t j 2 0 sv g (decide (j ≠ 1)) 992 993 995 996 true ++
    [⟨t + 1, j, 20, .wait (kFull st) (odd (i / 3 + 1))⟩, ⟨t + 1, j, 21, .fence .tcAfter⟩, ⟨t + 1, j, 22, .shfl 1044 (fun _ => descK (kAt st)) 0⟩, ⟨t + 1, j, 23, .elect 1046⟩] ++ eight W w l t j 24 0 st ++
    done_ W w l t j 32 1098 (scored 0) ++ weigh W w l t j 34 1 sv g (decide (j ≠ 1)) 1105 0 1107 1108 false ++ done_ W w l t j 52 1140 (kUsed sv) ++ [⟨t + 1, j, 54, .elect 1145⟩] ++ eight W w l t j 55 1 st ++
    done_ W w l t j 64 1197 (scored 1) ++ done_ W w l t j 66 1201 (kUsed st)

def step12 (t m : Nat) : List Entry :=
  let n := W.n k q c t; let i := 2 * (W.K k q c t + n); let sv := (i - 1) % 3; let g := W.K k q c t + n - 1
  run (fun j _ => part12 k q c W w l t j) n 0 m ++ done_ W w l t n 0 1216 (qUsed 0) ++ done_ W w l t n 2 1220 (qUsed 1) ++
    [⟨t + 1, n, 4, .wait (kFull sv) (odd ((i - 1) / 3 + 1))⟩, ⟨t + 1, n, 5, .fence .tcAfter⟩] ++ weigh W w l t n 6 0 sv g (decide (n ≠ 1)) 1238 1239 1241 1242 true ++ done_ W w l t n 24 1274 (summed 0) ++
    weigh W w l t n 26 1 sv g (decide (n ≠ 1)) 1281 0 1283 1284 false ++ done_ W w l t n 44 1316 (summed 1) ++ done_ W w l t n 46 1320 (kUsed sv) ++ answer W t n 48

def start12 : List Entry := [⟨0, 30, 0, .alloc 746⟩, ⟨0, 30, 1, .bar 747 2 416 true⟩, ⟨0, 30, 2, .handle⟩, ⟨0, 30, 3, .shfl 753 (fun _ => descK (qAt 1)) 0⟩]
def fin12 : List Entry := [⟨W.T + 1, 0, 0, .relinq 1374⟩, ⟨W.T + 1, 0, 1, .bar 1375 2 416 true⟩, ⟨W.T + 1, 0, 2, .dealloc 1377⟩]

/-! ### Warps 0 to 7 turn scores into probabilities, four warps to a half -/

/-- The lane's row in its half. -/
abbrev rowOf (w l : Nat) : Nat := 32 * (w % 4) + l
/-- The barrier that a warp of the scores shares with the warp that takes its scales. -/
def bar_ (z : Nat) : Fin 16 := Fin.ofNat 16 (3 + z)

/-- The numbers of the block of keys `g` of the block's run, after its scores were waited for: its scale, if it is not a tile's first, is handed on; its probabilities stored; then the wait for `v` readings. The lines `p` of its meetings. -/
def soft (t j g v : Nat) (p : Nat → Nat) : List Entry :=
  let u := w / 4
  [⟨t + 1, j, 1, .wait (scored u) (odd (g + 1))⟩, ⟨t + 1, j, 2, .fence .tcAfter⟩, ⟨t + 1, j, 3, .tcld (p 0) (128 * u) 32⟩, ⟨t + 1, j, 4, .tcld (p 1) (128 * u + 32) 32⟩, ⟨t + 1, j, 5, .tcld (p 2) (128 * u + 64) 32⟩, ⟨t + 1, j, 6, .tcld (p 3) (128 * u + 96) 32⟩] ++
  (if j = 0 then [] else [⟨t + 1, j, 7, .st fun l => scaleAt u (rowOf w l)⟩]) ++
  [⟨t + 1, j, 8, .bar (p 4) (bar_ w) 64 false⟩, ⟨t + 1, j, 9, .tcst (p 5) (128 * u + 64) 16⟩, ⟨t + 1, j, 10, .tcst (p 6) (128 * u + 80) 16⟩, ⟨t + 1, j, 11, .tcst (p 7) (128 * u + 96) 16⟩, ⟨t + 1, j, 12, .tcwait (p 8) true⟩, ⟨t + 1, j, 13, .fence .tcBefore⟩,
   ⟨t + 1, j, 14, .arrive (ready u) 0⟩, ⟨t + 1, j, 15, .tcst (p 9) (128 * u + 112) 16⟩, ⟨t + 1, j, 16, .tcwait (p 10) true⟩, ⟨t + 1, j, 17, .tcwait (p 11) false⟩, ⟨t + 1, j, 18, .fence .tcBefore⟩, ⟨t + 1, j, 19, .wbar (p 12)⟩, ⟨t + 1, j, 20, .elect (p 13)⟩] ++
  only e [⟨t + 1, j, 21, .fence .tcBefore⟩, ⟨t + 1, j, 22, .arrive (tail_ u) 0⟩] ++ [⟨t + 1, j, 23, .wait (heeded u) (odd v)⟩]

def pick (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

def part0 (t j : Nat) : List Entry :=
  let L := W.block k c t; let g := W.K k q c t + j
  if j = 0 then ⟨t + 1, 0, 0, .wait (heeded (w / 4)) (odd (g + t))⟩ :: soft W w l t 0 g (g + t + 1) (pick [1468, 1470, 1472, 1474, 1948, 2377, 2386, 2395, 2396, 2408, 2409, 2410, 2412, 2413])
  else soft W w l t j g (g + t + 1) (if j ≤ q.cutBy L then pick [2591, 2593, 2595, 2597, 3076, 3506, 3515, 3524, 3525, 3537, 3538, 3539, 3541, 3542] else pick [3720, 3738, 3756, 3774, 3811, 4177, 4186, 4195, 4196, 4208, 4209, 4210, 4212, 4213])

def step0 (t m : Nat) : List Entry :=
  let n := W.n k q c t
  run (fun j _ => part0 k q c W w l t j) n 0 m ++ [⟨t + 1, n, 0, .st fun l => scaleAt (w / 4) (rowOf w l)⟩, ⟨t + 1, n, 1, .st fun l => maxAt (w / 4) (rowOf w l)⟩, ⟨t + 1, n, 2, .bar 4376 (bar_ w) 64 false⟩] ++ answer W t n 3

def start0 : List Entry := [⟨0, 30, 0, .regs 1383⟩, ⟨0, 30, 1, .bar 1384 2 416 true⟩]
def fin0 : List Entry := [⟨W.T + 1, 0, 0, .wait (heeded (w / 4)) (odd (W.K k q c W.T + W.T))⟩, ⟨W.T + 1, 0, 1, .bar 4426 2 416 false⟩]

/-! ### Warps 8 to 11 scale the sums, and at a tile's end lay the output out and store the log-sum-exp -/

/-- Eight times 16 numbers from column `a` on, loaded and stored again. -/
def again (t j s a : Nat) (p : List (Nat × Nat)) : List Entry := p.zipIdx.flatMap fun ((p0, p1), i) => [⟨t + 1, j, s + 2 * i, .tcld p0 (a + 16 * i) 16⟩, ⟨t + 1, j, s + 2 * i + 1, .tcst p1 (a + 16 * i) 16⟩]

/-- The sums of half `u`: the scales are taken, and if any is below 1 the sums are scaled. -/
def scale_ (t j u m : Nat) (p0 p1 p2 p3 : Nat) (p : List (Nat × Nat)) : List Entry :=
  let s := 50 * u
  [⟨t + 1, j, s, .bar p0 (bar_ (w - 8 + 4 * u)) 64 true⟩, ⟨t + 1, j, s + 1, .ld fun l => scaleAt u (rowOf w l)⟩, ⟨t + 1, j, s + 2, .arrive (heeded u) 0⟩, ⟨t + 1, j, s + 3, .vote p1 (W.hot w (m + 1))⟩] ++
  (if W.hot w (m + 1) then ⟨t + 1, j, s + 4, .fence .tcAfter⟩ :: again t j (s + 5) (256 + 128 * u) p ++ [⟨t + 1, j, s + 25, .tcwait p2 true⟩, ⟨t + 1, j, s + 26, .tcwait p3 false⟩] else []) ++
  [⟨t + 1, j, s + 27, .fence .tcBefore⟩, ⟨t + 1, j, s + 28, .arrive (ready u) 0⟩]

def part8 (t j m : Nat) : List Entry :=
  if j = 0 then [⟨t + 1, 0, 0, .bar 4563 (bar_ (w - 8)) 64 true⟩, ⟨t + 1, 0, 1, .arrive (heeded 0) 0⟩, ⟨t + 1, 0, 2, .bar 4566 (bar_ (w - 4)) 64 true⟩, ⟨t + 1, 0, 3, .arrive (heeded 1) 0⟩]
  else
    let F := scale_ W w t j 0 m 4571 4576 4796 4797 [(4587, 4613), (4614, 4639), (4640, 4665), (4666, 4691), (4692, 4717), (4718, 4743), (4744, 4769), (4770, 4795)]
    F ++ scale_ W w t j 1 (m + mets F) 4801 4805 5026 5027 [(4817, 4843), (4844, 4869), (4870, 4895), (4896, 4921), (4922, 4947), (4948, 4973), (4974, 4999), (5000, 5025)]

/-- Where a lane puts the `i`-th 16 bytes of row `r` of its half: 8 numbers of the output. -/
def pieceAt (u r i : Nat) : Nat := outAt_ u + 16384 * (i / 8) + 128 * r + 16 * (i % 8 ^^^ r % 8)

/-- The output of half `u` laid out, once its last sums are done and its staging was sent. -/
def layOut (t n u : Nat) (p0 p1 : Nat) (p : List Nat) : List Entry :=
  let s := 50 * u
  [⟨t + 1, n, s, .bar p0 (bar_ (w - 8 + 4 * u)) 64 true⟩, ⟨t + 1, n, s + 1, .ld fun l => scaleAt u (rowOf w l)⟩, ⟨t + 1, n, s + 2, .ld fun l => maxAt u (rowOf w l)⟩, ⟨t + 1, n, s + 3, .arrive (heeded u) 0⟩,
   ⟨t + 1, n, s + 4, .wait (summed u) (odd (t + 1))⟩, ⟨t + 1, n, s + 5, .fence .tcAfter⟩, ⟨t + 1, n, s + 6, .wait (sent u) (odd t)⟩] ++
  p.zipIdx.flatMap (fun (p, i) => [⟨t + 1, n, s + 7 + 3 * i, .tcld p (256 + 128 * u + 16 * i) 16⟩, ⟨t + 1, n, s + 8 + 3 * i, .stv fun l => pieceAt u (rowOf w l) (2 * i)⟩, ⟨t + 1, n, s + 9 + 3 * i, .stv fun l => pieceAt u (rowOf w l) (2 * i + 1)⟩]) ++
  [⟨t + 1, n, s + 40, .fence (.proxy (.sp .shared))⟩, ⟨t + 1, n, s + 41, .tcwait p1 false⟩, ⟨t + 1, n, s + 42, .fence .tcBefore⟩, ⟨t + 1, n, s + 43, .arrive (ready u) 0⟩, ⟨t + 1, n, s + 44, .arrive (laid u) 0⟩]

def step8 (t m : Nat) : List Entry :=
  let n := W.n k q c t; let L := W.block k c t; let r := q.row0 L + rowOf w l
  run (part8 W w t) n 0 m ++ layOut w t n 0 5035 5386 [5048, 5084, 5133, 5169, 5218, 5254, 5303, 5339] ++ layOut w t n 1 5391 5743 [5404, 5440, 5489, 5525, 5574, 5610, 5659, 5695] ++
    only (r < q.queries) [⟨t + 1, n, 100, .stl (q.tileH L) (q.tileB L) r⟩] ++ only (r + 128 < q.queries) [⟨t + 1, n, 101, .stl (q.tileH L) (q.tileB L) (r + 128)⟩] ++ answer W t n 102

def start8 : List Entry := [⟨0, 30, 0, .regs 4434⟩, ⟨0, 30, 1, .bar 4435 2 416 true⟩, ⟨0, 30, 2, .fence .tcBefore⟩, ⟨0, 30, 3, .arrive (ready 0) 0⟩, ⟨0, 30, 4, .fence .tcBefore⟩, ⟨0, 30, 5, .arrive (ready 1) 0⟩]
def fin8 : List Entry := [⟨W.T + 1, 0, 0, .wait (sent 1) (odd W.T)⟩, ⟨W.T + 1, 0, 1, .bar 5837 2 416 false⟩]

/-! ### The whole -/

/-- What a warp does before its tiles, in each and after them. -/
def before : List Entry := start W w l ++ if w < 8 then start0 else if w < 12 then start8 else if w = 12 then start12 else []
def step (t m : Nat) : List Entry :=
  if w < 8 then step0 k q c W w l t m else if w < 12 then step8 k q c W w l t m else if w = 12 then step12 k q c W w l t m else if w = 13 then step13 k q c W t m else if w = 14 then step14 k q c W w l t m else step15 W t m
def fin : List Entry := if w < 8 then fin0 k q c W w else if w < 12 then fin8 W else if w = 12 then fin12 W else if w = 14 then fin14 k q c W w l else []

/-- **All that lane `l` of warp `w` of block `c` does** in the world `W`. -/
def prog : List Entry := before W w l ++ run (step k q c W w l) W.T 0 (mets (before W w l)) ++ fin k q c W w l
end

end Lachesis.FA4Causal
