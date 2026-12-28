import Kernels.MoeGemm.Acts

/-! # What each thread does, in order

A thread's trace is a list of entries, by the thread's block `c`, its warp `w`, and whether it is the lane that its warp elects. An entry's place is `ph` (0 before the loops, 1 in them, 2 after) and `n`, which is `64 g` and its number in step `g`, a step being one stage's filling, or, for the warps that store, one round of a store buffer. `m` counts the meetings before it.
-/

namespace Lachesis.MoeGemm
open Front

section
variable (k : KLaunch)

/-! ## The tiles -/

/-- The tiles of 128 tokens that expert `g` has, and all before it. -/
def mbs (g : Nat) : Nat := (count k g + 127) / 128
def pre : Nat → Nat | 0 => 0 | g + 1 => pre g + mbs k g
/-- All tiles, of 128 tokens by 128 rows of weight. -/
def tiles : Nat := 32 * pre k 32
/-- The tiles that a block of pair `L` takes. -/
def its (c : Nat) : Nat := (tiles k + 147 - ld c) / 148

/-- The expert of tile `i`, from the `g`-th on, `f` of them. -/
def expert (i : Nat) : Nat → Nat → Nat
  | 0, g => g
  | f + 1, g => if i < 32 * pre k (g + 1) then g else expert i f (g + 1)
def expertOf (i : Nat) : Nat := expert k i 32 0
/-- Tile `i` among its expert's, and its place among them: a column of 16 weight tiles at a time. -/
def inExpert (i : Nat) : Nat := i - 32 * pre k (expertOf k i)
def colOf (i : Nat) : Nat := let r := inExpert k i; let m := mbs k (expertOf k i); r / (16 * m) * 16 + r % (16 * m) % 16
def rowOf (i : Nat) : Nat := let r := inExpert k i; let m := mbs k (expertOf k i); r % (16 * m) / 16
/-- The first row and column of the tile in the output. -/
def tileY (i : Nat) : Nat := expertOf k i * M k + 128 * rowOf k i
def tileX (i : Nat) : Nat := 128 * colOf k i
end

section
variable (k : KLaunch)
/-- The tile of each matrix that block `c` has copied at step `g`: its column and row. -/
def srcOf (c g : Nat) : Mat → Mat × Nat × Nat
  | .tokens => (.tokens, 128 * (g % 56), tileY k (c + 148 * (g / 56)) + 64 * (c % 2))
  | .weights => (.weights, 128 * (g % 56), 4096 * expertOf k (c + 148 * (g / 56)) + tileX k (c + 148 * (g / 56)))
  | .tokenScales => (.tokenScales, 128 * rowOf k (c + 148 * (g / 56)), 14 * expertOf k (c + 148 * (g / 56)) + g % 56 / 4)
  | .weightScales => (.weightScales, tileX k (c + 148 * (g / 56)), 14 * expertOf k (c + 148 * (g / 56)) + g % 56 / 4)
  | .out => (.out, 0, 0)
end

/-! ## Entries -/

structure Entry where
  ph : Nat
  n : Nat
  m : Nat
  act : Act

def Entry.lt (x y : Entry) : Prop := x.ph < y.ph ∨ x.ph = y.ph ∧ x.n < y.n

/-- A phase's parity. -/
def odd (m : Nat) : Bool := m % 2 == 0
def pick (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

/-- What the elected lane alone does. -/
def only (e : Prop) [Decidable e] (xs : List Entry) : List Entry := if e then xs else []

/-- The barriers that the first pair of lanes sets up. -/
def inits (c : Nat) : List (Nat × Nat) :=
  ((List.range 8).flatMap fun s => [(sfAt s, 1), (emptyAt s, 1), (fullAt s, if c % 2 = 0 then 34 else 33)]) ++ [(tfullAt 0, 1), (temptyAt 0, 256), (213216, 256), (tfullAt 1, 1), (temptyAt 1, 256), (213224, 256)]

section
variable (k : KLaunch) (c w : Nat) (e : Prop) [Decidable e]

/-- Meetings before the loops, and in one step of them. -/
def m0 : Nat := if w = 1 ∨ w = 2 then 6 else 5

def start : List Entry :=
  [⟨0, 0, 0, .clu (some .relaxed) 7 0⟩, ⟨0, 1, 1, .clu none 8 0⟩, ⟨0, 2, 2, .shfl 12 (fun _ => w) 0⟩] ++
  (if w = 1 then ⟨0, 3, 3, .elect 50⟩ :: only e ((inits c).zipIdx.map (fun (p, i) => ⟨0, 4 + i, 4, .init p.1 p.2⟩) ++ [⟨0, 40, 4, .fence (.restricted .mbarInit)⟩]) else []) ++
  (if w = 2 then [⟨0, 3, 3, .alloc 125⟩] else []) ++
  [⟨0, 50, m0 w - 2, .clu (some .release) 127 1⟩, ⟨0, 51, m0 w - 1, .clu none 128 1⟩]

def fin (m : Nat) : List Entry :=
  [⟨2, 0, m, .bar 1733 false⟩, ⟨2, 1, m + 1, .clu (some .relaxed) 1734 2⟩, ⟨2, 2, m + 2, .clu none 1735 2⟩] ++ if w = 0 then [⟨2, 3, m + 3, .dealloc 1740⟩] else []

/-- Step `g` of the lane that has the copies made. -/
def step0 (g : Nat) : List Entry :=
  let s := g % 8
  ⟨1, 64 * g, 6, .wait (emptyAt s) (odd (g / 8)) .relaxed .cluster⟩ ::
  ⟨1, 64 * g + 2, 6, .wait (fullAt s) (odd (g / 8)) .relaxed .cluster⟩ :: ⟨1, 64 * g + 3, 6, .fence (.thread .acquire .cluster)⟩ ::
  ((if g % 4 = 0 then [⟨1, 64 * g + 4, 6, .fence (.proxy (.sp .shared))⟩, ⟨1, 64 * g + 5, 6, .load 512 (sfaAt s) c (sfAt s) (srcOf k c g .tokenScales)⟩, ⟨1, 64 * g + 6, 6, .load 512 (sfbAt s) c (sfAt s) (srcOf k c g .weightScales)⟩] else []) ++
  [⟨1, 64 * g + 7, 6, .arrive c (sfAt s) (if g % 4 = 0 then 1024 else 0) .release .cta⟩, ⟨1, 64 * g + 8, 6, .load 8192 (tokAt s) c (fullAt s) (srcOf k c g .tokens)⟩, ⟨1, 64 * g + 9, 6, .load 16384 (wtAt s) c (fullAt s) (srcOf k c g .weights)⟩,
   ⟨1, 64 * g + 10, 6, .arrive c (fullAt s) 24576 .relaxed .cluster⟩])

/-- Step `g` of the warp that multiplies, after what begins a tile. -/
def step1b (g : Nat) : List Entry :=
  let s := g % 8; let a := g / 56 % 2; let m := 6 + 8 * g + g / 56; let u := g % 4
  [⟨1, 64 * g + 3, m, .shfl (pick [615, 705, 775, 845] u) (fun q => if q < 8 then 576 + 512 * q else 0) (.ofNat 32 s)⟩, ⟨1, 64 * g + 4, m + 1, .shfl (pick [616, 706, 776, 846] u) (fun q => if q < 8 then 4672 + 1024 * q else 0) (.ofNat 32 s)⟩,
   ⟨1, 64 * g + 5, m + 2, .wait (fullAt s) (odd (g / 8 + 1)) .relaxed .cluster⟩, ⟨1, 64 * g + 6, m + 2, .fence (.thread .acquire .cluster)⟩, ⟨1, 64 * g + 7, m + 2, .fence .tcAfter⟩, ⟨1, 64 * g + 8, m + 2, .elect (pick [628, 719, 789, 859] u)⟩] ++
  (if g % 4 = 0 then only e [⟨1, 64 * g + 9, m + 3, .cp (sfaAt s) 256⟩, ⟨1, 64 * g + 10, m + 3, .cp (sfbAt s) 260⟩] else []) ++
  [⟨1, 64 * g + 11, m + 3, .wbar (pick [648, 722, 792, 862] u)⟩, ⟨1, 64 * g + 12, m + 4, .elect (pick [652, 724, 794, 864] u)⟩] ++
  only e [⟨1, 64 * g + 13, m + 5, .mma s a (decide (g % 56 ≠ 0)) (4 * (g % 56))⟩, ⟨1, 64 * g + 14, m + 5, .mma s a true (4 * (g % 56) + 1)⟩, ⟨1, 64 * g + 15, m + 5, .mma s a true (4 * (g % 56) + 2)⟩, ⟨1, 64 * g + 16, m + 5, .mma s a true (4 * (g % 56) + 3)⟩] ++
  [⟨1, 64 * g + 17, m + 5, .wbar (pick [686, 756, 826, 896] u)⟩, ⟨1, 64 * g + 18, m + 6, .elect (pick [690, 760, 830, 900] u)⟩] ++
  only e [⟨1, 64 * g + 19, m + 7, .commit (emptyAt s)⟩] ++
  (if g % 56 = 55 then ⟨1, 64 * g + 20, m + 7, .elect 913⟩ :: only e [⟨1, 64 * g + 21, m + 8, .commit (tfullAt a)⟩] else []) ++
  [⟨1, 64 * g + 22, if g % 56 = 55 then m + 8 else m + 7, .wbar (pick [698, 768, 838, 920] u)⟩]

def step1 (g : Nat) : List Entry :=
  let m := 6 + 8 * g + g / 56
  (if g % 56 = 0 then [⟨1, 64 * g, m, .wait (temptyAt (g / 56 % 2)) (odd (g / 56 / 2)) .relaxed .cluster⟩, ⟨1, 64 * g + 2, m, .fence .tcAfter⟩] else []) ++ step1b e g

/-- Step `g` of the warp that turns the scales. -/
def step2 (g : Nat) : List Entry :=
  let s := g % 8; let m := 6 + 2 * (g / 4)
  ⟨1, 64 * g, 6 + 2 * ((g + 3) / 4), .wait (sfAt s) (odd (g / 8 + 1)) .acquire .cta⟩ ::
  ((if g % 4 = 0 then
    [⟨1, 64 * g + 1, m, .ld fun q => sfaAt s + 4 * q⟩, ⟨1, 64 * g + 2, m, .ld fun q => sfaAt s + 128 + 4 * q⟩, ⟨1, 64 * g + 3, m, .ld fun q => sfaAt s + 256 + 4 * q⟩, ⟨1, 64 * g + 4, m, .ld fun q => sfaAt s + 384 + 4 * q⟩,
     ⟨1, 64 * g + 5, m, .wbar 1010⟩, ⟨1, 64 * g + 6, m + 1, .stv fun q => sfaAt s + 16 * q⟩,
     ⟨1, 64 * g + 7, m + 1, .ld fun q => sfbAt s + 4 * q⟩, ⟨1, 64 * g + 8, m + 1, .ld fun q => sfbAt s + 128 + 4 * q⟩, ⟨1, 64 * g + 9, m + 1, .ld fun q => sfbAt s + 256 + 4 * q⟩, ⟨1, 64 * g + 10, m + 1, .ld fun q => sfbAt s + 384 + 4 * q⟩,
     ⟨1, 64 * g + 11, m + 1, .wbar 1027⟩, ⟨1, 64 * g + 12, m + 2, .stv fun q => sfbAt s + 16 * q⟩] else []) ++
   [⟨1, 64 * g + 13, m + 2, .fence (.proxy (.sp .shared))⟩, ⟨1, 64 * g + 14, m + 2, .fence (.restricted (.sharedCta false))⟩, ⟨1, 64 * g + 15, m + 2, .arrive c (fullAt s) 0 .relaxed .cluster⟩])

/-- Where lane `q` of warp `w` stores its row of a buffer's first half. -/
def rowAt (q : Nat) : Nat := 16 * ((4 * (w % 2) + q / 8) ^^^ (q % 8)) + 128 * (q % 8) + 2048 * (w / 2 % 2)

/-- Round `r` of a warp that stores: a store buffer filled and sent, eight for each tile. -/
def step3 (r : Nat) : List Entry :=
  let it := r / 8; let q := r % 8; let A := (w - 4) * 2 ^ 21 + 128 * (it % 2) + 16 * q; let m := 5 + (if w = 4 then 12 else 11) * r
  let y := tileY k (c + 148 * it) + 16 * q; let z := tileX k (c + 148 * it)
  (if q = 0 then [⟨1, 64 * r, m, .wait (tfullAt (it % 2)) (odd (it / 2 + 1)) .relaxed .cluster⟩, ⟨1, 64 * r + 2, m, .fence .tcAfter⟩] else []) ++
  (if w = 4 then [⟨1, 64 * r + 3, m, .waitRead 1⟩, ⟨1, 64 * r + 4, m, .fence (.proxy (.sp .shared))⟩] else []) ++
  [⟨1, 64 * r + 5, m, .bar (pick [1351, 1396, 1444, 1491, 1539, 1586, 1634, 1682] q) true⟩,
   ⟨1, 64 * r + 6, m + 1, .tcld (pick [1352, 1398, 1446, 1493, 1541, 1588, 1636, 1684] q) A⟩, ⟨1, 64 * r + 7, m + 2, .tcld (pick [1354, 1400, 1448, 1495, 1543, 1590, 1638, 1686] q) (A + 2 ^ 20)⟩,
   ⟨1, 64 * r + 8, m + 3, .tcwait (pick [1355, 1401, 1449, 1496, 1544, 1591, 1639, 1687] q)⟩, ⟨1, 64 * r + 9, m + 4, .stmat (pick [1360, 1406, 1454, 1501, 1549, 1596, 1644, 1692] q) fun l => 4096 * (q % 2) + rowAt w l⟩,
   ⟨1, 64 * r + 10, m + 5, .tcld (pick [1362, 1408, 1456, 1503, 1551, 1598, 1646, 1694] q) (A + 8)⟩, ⟨1, 64 * r + 11, m + 6, .tcld (pick [1364, 1410, 1458, 1505, 1553, 1600, 1648, 1696] q) (A + 8 + 2 ^ 20)⟩,
   ⟨1, 64 * r + 12, m + 7, .tcwait (pick [1365, 1411, 1459, 1506, 1554, 1601, 1649, 1697] q)⟩] ++
  (if q = 7 then [⟨1, 64 * r + 13, m + 8, .fence .tcBefore⟩, ⟨1, 64 * r + 14, m + 8, .arrive (ld c) (temptyAt (it % 2)) 0 .relaxed .cluster⟩] else []) ++
  [⟨1, 64 * r + 15, m + 8, .stmat (pick [1370, 1416, 1464, 1511, 1559, 1606, 1654, 1706] q) fun l => 4096 * (q % 2) + 1024 + rowAt w l⟩, ⟨1, 64 * r + 16, m + 9, .fence (.proxy (.sp .shared))⟩,
   ⟨1, 64 * r + 17, m + 9, .bar (pick [1372, 1418, 1466, 1513, 1561, 1608, 1656, 1708] q) true⟩] ++
  (if w = 4 then ⟨1, 64 * r + 18, m + 10, .elect (pick [1377, 1423, 1471, 1518, 1566, 1613, 1661, 1713] q)⟩ ::
    only e [⟨1, 64 * r + 19, m + 11, .store (4096 * (q % 2)) z y⟩, ⟨1, 64 * r + 20, m + 11, .store (4096 * (q % 2) + 2048) (z + 64) y⟩, ⟨1, 64 * r + 21, m + 11, .commitG⟩] else []) ++
  [⟨1, 64 * r + 22, if w = 4 then m + 11 else m + 10, .wbar (pick [1389, 1437, 1484, 1532, 1579, 1627, 1674, 1726] q)⟩]

/-- The steps from the `g`-th on, `f` of them. -/
def steps (st : Nat → List Entry) : Nat → Nat → List Entry
  | 0, _ => []
  | f + 1, g => st g ++ steps st f (g + 1)

/-- One lane in the second block publishes the completed local stage to the first. -/
def stepR (g : Nat) : List Entry :=
  let s := g % 8
  [⟨1, 64 * g + 5, 7, .wait (fullAt s) (odd (g / 8 + 1)) .acquire .cta⟩, ⟨1, 64 * g + 6, 7, .fence (.restricted (.sharedCta false))⟩, ⟨1, 64 * g + 7, 7, .arrive (ld c) (fullAt s) 0 .relaxed .cluster⟩]

/-- The next return on every stage, including an unused stage. -/
def tail0 (n : Nat) : List Entry :=
  (List.range 8).map fun i => ⟨1, 64 * (56 * n + i), 6, .wait (emptyAt i) (odd (7 * n)) .relaxed .cluster⟩

/-- The corresponding two returns on the accumulator slots. -/
def tail1 (n : Nat) : List Entry :=
  let m := 6 + 449 * n
  [⟨1, 64 * (56 * n), m, .wait (temptyAt (n % 2)) (odd (n / 2)) .relaxed .cluster⟩,
   ⟨1, 64 * (56 * (n + 1)), m, .wait (temptyAt ((n + 1) % 2)) (odd ((n + 1) / 2)) .relaxed .cluster⟩]

/-- The trace after the pair's second barrier. -/
def main : List Entry :=
  let n := its k c
  if w = 0 then ⟨0, 52, 5, .elect 170⟩ :: (only e (steps (step0 k c) (56 * n) 0 ++ tail0 n) ++ fin w 6)
  else if w = 1 then if c % 2 = 0 then steps (step1 e) (56 * n) 0 ++ tail1 n ++ fin w (6 + 449 * n)
    else ⟨0, 52, 6, .elect 1090⟩ :: (only e (steps (stepR c) (56 * n) 0) ++ fin w 7)
  else if w = 2 then steps (step2 c) (56 * n) 0 ++ fin w (6 + 28 * n)
  else if w = 3 then fin w 5
  else ⟨0, 60, 5, .ptr⟩ :: (steps (step3 k c w e) (8 * n) 0 ++ (if w = 4 then [⟨1, 64 * (8 * n), 5 + 12 * (8 * n), .waitRead 0⟩] else []) ++ fin w (5 + (if w = 4 then 12 else 11) * (8 * n)))

/-- All that a thread of warp `w` in block `c` does, `e` saying that its lane is the elected one. -/
def prog : List Entry := start c w e ++ main k c w e
end

/-- The lane that the launch elects in warp `w` of block `c`. -/
def Elected (k : KLaunch) (c w : Nat) : Nat := k.leader c w full % 32
theorem elected_lt (c w : Nat) : Elected k c w < 32 := Nat.mod_lt _ (by decide)

end Lachesis.MoeGemm
