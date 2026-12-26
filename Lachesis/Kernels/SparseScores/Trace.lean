import Kernels.SparseScores.Acts

/-! # What each thread does, in order

A thread's trace is a list of entries, by the thread's block `c`, its warp `w`, and whether it is the lane that its warp elects. A block takes the pairs of rows `c`, `c + 148`, …, its tasks; a task's keys go through in splits of 384, which are counted through all tasks of the block. An entry's place is `ph` (0 before the loops, 1 in them, 2 after) and `n`, which is `128 g` and its number in step `g`: a step is a task's head, one split, or a task's tail. `m` counts the warp's meetings before it.
-/

namespace Lachesis.SparseScores.Pf
open Front

section
variable (k : KLaunch)

/-! ## The tasks -/

/-- The pairs of rows, and how many of them block `c` takes. -/
def pairs : Nat := (rows k + 1) / 2
def its (c : Nat) : Nat := (pairs k + 147 - c) / 148
/-- The row from which half `h` of pair `b` has its span. -/
def rowOf (b h : Nat) : Nat := min (2 * b + h) (rows k - 1)
/-- The first key of pair `b`, down to a multiple of 4, and the end of its keys. -/
def lo (b : Nat) : Nat := min (first k (rowOf k b 0)) (first k (rowOf k b 1)) / 4 * 4
def hi (b : Nat) : Nat := max (last k (rowOf k b 0)) (last k (rowOf k b 1))
/-- The splits of task `i` of block `c`, and of all before it. -/
def sp (c i : Nat) : Nat := (hi k (c + 148 * i) - lo k (c + 148 * i) + 383) / 384
def pre (c : Nat) : Nat → Nat | 0 => 0 | i + 1 => pre c i + sp k c i
/-- The steps: task `i`'s head, its split `j` (of all of the block), its tail. -/
def hd (c i : Nat) : Nat := 2 * i + pre k c i
def tl (c i : Nat) : Nat := 2 * i + 1 + pre k c (i + 1)
end

/-- A split's step, `i` being its task. -/
abbrev sj (i j : Nat) : Nat := 2 * i + 1 + j

/-! ## Entries -/

structure Entry where
  ph : Nat
  n : Nat
  m : Nat
  act : Act

/-- A phase's parity: that of a wait for `m` phases. -/
def odd (m : Nat) : Bool := m % 2 == 0
def pick (xs : List Nat) (i : Nat) : Nat := xs.getD i 0

/-- What the elected lane alone does. -/
def only (e : Prop) [Decidable e] (xs : List Entry) : List Entry := if e then xs else []

/-- The barriers that one lane sets up. -/
def inits : List (Nat × Nat) :=
  ((List.range 3).flatMap fun s => [(qF s, 2), (sfqF s, 1), (qE s, 416)]) ++ ((List.range 3).flatMap fun s => [(kvF s, 2), (sfkF s, 1), (kvE s, 1)]) ++ (List.range 3).flatMap fun g => [(tF g, 1), (tE g, 128)]

section
variable (k : KLaunch) (c w : Nat) (e : Prop) [Decidable e]

/-- Meetings before the loops. -/
def m0 : Nat := if w = 13 ∨ w = 14 ∨ w = 15 then 5 else 4

def start : List Entry :=
  [⟨0, 0, 0, .shfl 14 (fun _ => w) 0⟩] ++
  (if w = 13 then ⟨0, 1, 1, .elect 49⟩ :: only e (inits.zipIdx.map (fun (p, i) => ⟨0, 4 + i, 2, .init p.1 p.2⟩) ++ [⟨0, 40, 2, .fence (.restricted .mbarInit)⟩]) else []) ++
  [⟨0, 50, if w = 13 then 2 else 1, .wbar 108⟩] ++
  (if w = 14 then [⟨0, 51, 2, .alloc 114⟩] else []) ++
  [⟨0, 52, if w = 13 ∨ w = 14 then 3 else 2, .bar 115 0 0⟩, ⟨0, 53, if w = 13 ∨ w = 14 then 4 else 3, .regs (if 12 ≤ w then 118 else 797)⟩] ++
  (if w = 14 then [⟨0, 54, 5, .ptr⟩] else []) ++
  (if w = 15 then [⟨0, 54, 4, .ptr⟩, ⟨0, 55, 4, .elect 155⟩] else [])

/-! ## Warp 12: the queries, the weights, all scales -/

def head12 (i : Nat) : List Entry :=
  let s := i % 3; let m := 4 + 3 * i + 2 * pre k c i; let g := 128 * hd k c i
  ⟨1, g, m, .elect 434⟩ :: only e [⟨1, g + 1, m + 1, .wait (qE s) (odd (i / 3))⟩] ++ [⟨1, g + 2, m + 1, .wbar 446⟩, ⟨1, g + 3, m + 2, .elect 450⟩] ++
  only e [⟨1, g + 4, m + 3, .load 512 (sfqAt s) (sfqF s)⟩, ⟨1, g + 5, m + 3, .arrive (sfqF s) 1 512⟩, ⟨1, g + 6, m + 3, .load 16384 (qAt s) (qF s)⟩, ⟨1, g + 7, m + 3, .load 256 (wtAt s) (qF s)⟩, ⟨1, g + 8, m + 3, .arrive (qF s) 1 16640⟩]
def split12 (i j : Nat) : List Entry :=
  let s := j % 3; let m := 4 + 3 * (i + 1) + 2 * j; let g := 128 * sj i j
  ⟨1, g, m, .elect 491⟩ :: only e [⟨1, g + 1, m + 1, .wait (kvE s) (odd (j / 3))⟩, ⟨1, g + 2, m + 1, .wait (kvF s) (odd (j / 3))⟩, ⟨1, g + 3, m + 1, .fence (.proxy (.sp .shared))⟩,
    ⟨1, g + 4, m + 1, .load 512 (sfkAt s) (sfkF s)⟩, ⟨1, g + 5, m + 1, .load 512 (sfkAt s + 512) (sfkF s)⟩, ⟨1, g + 6, m + 1, .load 512 (sfkAt s + 1024) (sfkF s)⟩, ⟨1, g + 7, m + 1, .arrive (sfkF s) 1 1536⟩] ++
  [⟨1, g + 8, m + 1, .wbar 524⟩]

/-! ## Warp 13: the keys -/

def split13 (i j : Nat) : List Entry :=
  let s := j % 3; let m := 5 + 2 * j; let g := 128 * sj i j
  ⟨1, g, m, .elect 576⟩ :: only e [⟨1, g + 1, m + 1, .wait (kvE s) (odd (j / 3))⟩, ⟨1, g + 2, m + 1, .wait (kvF s) (odd (j / 3))⟩,
    ⟨1, g + 4, m + 1, .load 16384 (kvAt s) (kvF s)⟩, ⟨1, g + 5, m + 1, .load 16384 (kvAt s + 16384) (kvF s)⟩, ⟨1, g + 6, m + 1, .load 16384 (kvAt s + 32768) (kvF s)⟩, ⟨1, g + 7, m + 1, .arrive (kvF s) 1 49152⟩] ++
  [⟨1, g + 8, m + 1, .wbar 607⟩]

/-! ## Warp 14: the scales are turned -/

/-- 512 bytes from `o` on. -/
def turn (g n m o site : Nat) : List Entry :=
  [⟨1, g + n, m, .ld fun q => o + 4 * q⟩, ⟨1, g + n + 1, m, .ld fun q => o + 128 + 4 * q⟩, ⟨1, g + n + 2, m, .ld fun q => o + 256 + 4 * q⟩, ⟨1, g + n + 3, m, .ld fun q => o + 384 + 4 * q⟩,
   ⟨1, g + n + 4, m, .wbar site⟩, ⟨1, g + n + 5, m + 1, .stv fun q => o + 16 * q⟩]
def head14 (i : Nat) : List Entry :=
  let s := i % 3; let m := 5 + 3 * i + 5 * pre k c i; let g := 128 * hd k c i
  ⟨1, g, m, .wait (sfqF s) (odd (i / 3 + 1))⟩ :: turn g 1 m (sfqAt s) 690 ++ [⟨1, g + 19, m + 1, .fence (.proxy (.sp .shared))⟩, ⟨1, g + 20, m + 1, .wbar 696⟩, ⟨1, g + 21, m + 2, .elect 700⟩] ++
  only e [⟨1, g + 22, m + 3, .arrive (qF s) 1 0⟩]
def split14 (i j : Nat) : List Entry :=
  let s := j % 3; let m := 5 + 3 * (i + 1) + 5 * j; let g := 128 * sj i j
  ⟨1, g, m, .wait (sfkF s) (odd (j / 3 + 1))⟩ :: turn g 1 m (sfkAt s) 742 ++ turn g 7 (m + 1) (sfkAt s + 512) 757 ++ turn g 13 (m + 2) (sfkAt s + 1024) 773 ++
  [⟨1, g + 19, m + 3, .fence (.proxy (.sp .shared))⟩, ⟨1, g + 20, m + 3, .wbar 778⟩, ⟨1, g + 21, m + 4, .elect 782⟩] ++ only e [⟨1, g + 22, m + 5, .arrive (kvF s) 1 0⟩]

/-! ## Warp 15, its elected lane alone: the products -/

def head15 (i : Nat) : List Entry :=
  let s := i % 3; let g := 128 * hd k c i
  [⟨1, g, 5, .wait (qF s) (odd (i / 3 + 1))⟩, ⟨1, g + 1, 5, .fence .tcAfter⟩] ++ if sp k c i = 0 then [] else [⟨1, g + 2, 5, .cp (sfqAt s) (384 + 4 * s)⟩]
/-- The products of the `a`-th 128 keys. -/
def third (g sq j a : Nat) : List Entry :=
  let s := j % 3
  [⟨1, g + 10 * a + 1, 5, .wait (tE a) (odd j)⟩, ⟨1, g + 10 * a + 2, 5, .fence .tcAfter⟩] ++
  (if a = 0 then [⟨1, g + 3, 5, .cp (sfkAt s) (396 + 12 * s)⟩, ⟨1, g + 4, 5, .cp (sfkAt s + 512) (400 + 12 * s)⟩, ⟨1, g + 5, 5, .cp (sfkAt s + 1024) (404 + 12 * s)⟩] else []) ++
  [⟨1, g + 10 * a + 6, 5, .mma sq s a false⟩, ⟨1, g + 10 * a + 7, 5, .mma sq s a true⟩, ⟨1, g + 10 * a + 8, 5, .mma sq s a true⟩, ⟨1, g + 10 * a + 9, 5, .mma sq s a true⟩, ⟨1, g + 10 * a + 10, 5, .commit (tF a)⟩]
def split15 (i j : Nat) : List Entry :=
  let g := 128 * sj i j
  ⟨1, g, 5, .wait (kvF (j % 3)) (odd (j / 3 + 1))⟩ :: third g (i % 3) j 0 ++ third g (i % 3) j 1 ++ third g (i % 3) j 2 ++ [⟨1, g + 31, 5, .commit (kvE (j % 3))⟩]
def tail15 (i : Nat) : List Entry := [⟨1, 128 * tl k c i, 5, .arrive (qE (i % 3)) 32 0⟩]

/-! ## Warps 0 to 11: the scores -/

def head0 (i : Nat) : List Entry :=
  let s := i % 3; let m := 4 + 16 * pre k c i; let g := 128 * hd k c i
  ⟨1, g, m, .wait (qF s) (odd (i / 3 + 1))⟩ :: (List.range 64).map fun x => ⟨1, g + 1 + x, m, .ld fun _ => wtAt s + 4 * x⟩
/-- Which of the text's three copies of a split's lines the split `j` goes through: two for the two of a pair, and one for the last of an odd number. -/
def copyOf (i j : Nat) : Nat := let q := j - pre k c i; if q % 2 = 0 ∧ q + 1 = sp k c i then 2 else q % 2
/-- The `a`-th 16 columns of a third, their load and its wait at lines `p` and `p + 1`. -/
def take_ (g n m a p : Nat) : List Entry := [⟨1, g + n, m, .tcld p (128 * (w / 4) + 16 * a)⟩, ⟨1, g + n + 1, m + 1, .tcwait (p + 1)⟩]
/-- The key that the lane `l` scores in split `j`, and where row `2 b + h` has it. -/
def keyOf (l i j : Nat) : Nat := lo k (c + 148 * i) + 384 * (j - pre k c i) + (32 * w + l)
def cellOf (l i j h : Nat) : Nat := Arr.out.addr k + 2 * ((2 * (c + 148 * i) + h) * SparseScores.line k + (keyOf k c w l i j - first k (rowOf k (c + 148 * i) h)))
/-- A score, where the key is one of the row's. -/
def score (g n m l i j h : Nat) : List Entry :=
  if first k (rowOf k (c + 148 * i) h) ≤ keyOf k c w l i j ∧ keyOf k c w l i j < last k (rowOf k (c + 148 * i) h) then [⟨1, g + n, m, .put (cellOf k c w l i j h)⟩] else []
def split0 (l i j : Nat) : List Entry :=
  let m := 4 + 16 * j; let g := 128 * sj i j; let u := copyOf k c i j
  [⟨1, g, m, .wait (tF (w / 4)) (odd (j + 1))⟩, ⟨1, g + 1, m, .fence .tcAfter⟩] ++
  take_ w g 2 m 0 (pick [1082, 1325, 1584] u) ++ take_ w g 4 (m + 2) 1 (pick [1108, 1351, 1610] u) ++ take_ w g 6 (m + 4) 2 (pick [1134, 1377, 1636] u) ++ take_ w g 8 (m + 6) 3 (pick [1160, 1403, 1662] u) ++
  score k c w g 10 (m + 8) l i j 0 ++
  take_ w g 11 (m + 8) 4 (pick [1201, 1445, 1705] u) ++ take_ w g 13 (m + 10) 5 (pick [1227, 1471, 1731] u) ++ take_ w g 15 (m + 12) 6 (pick [1253, 1497, 1757] u) ++ take_ w g 17 (m + 14) 7 (pick [1279, 1523, 1783] u) ++
  [⟨1, g + 20, m + 16, .fence .tcBefore⟩, ⟨1, g + 21, m + 16, .arrive (tE (w / 4)) 1 0⟩] ++ score k c w g 22 (m + 16) l i j 1
def tail0 (i : Nat) : List Entry :=
  let m := 4 + 16 * pre k c (i + 1); let g := 128 * tl k c i
  [⟨1, g, m, .fence (.proxy (.sp .shared))⟩, ⟨1, g + 1, m, .arrive (qE (i % 3)) 1 0⟩]
def fin0 (m : Nat) : List Entry := ⟨2, 0, m, .bar 1840 8 384⟩ :: if w = 0 then [⟨2, 1, m + 1, .dealloc 1845⟩] else []

/-! ## The traces -/

/-- The steps from the `g`-th on, `f` of them. -/
def steps (st : Nat → List Entry) : Nat → Nat → List Entry
  | 0, _ => []
  | f + 1, g => st g ++ steps st f (g + 1)

/-- Task `i`: its head, its splits, its tail. -/
def task (hd_ : Nat → List Entry) (sp_ : Nat → Nat → List Entry) (tl_ : Nat → List Entry) (i : Nat) : List Entry := hd_ i ++ steps (sp_ i) (sp k c i) (pre k c i) ++ tl_ i

/-- What lane `l` of warp `w` does in task `i`. -/
def job (l i : Nat) : List Entry :=
  if w < 12 then task k c (head0 k c) (split0 k c w l) (tail0 k c) i
  else if w = 12 then task k c (head12 k c e) (split12 e) (fun _ => []) i
  else if w = 13 then task k c (fun _ => []) (split13 e) (fun _ => []) i
  else if w = 14 then task k c (head14 k c e) (split14 e) (fun _ => []) i
  else only e (task k c (head15 k c) split15 (tail15 k c) i)

/-- All that lane `l` of warp `w` in block `c` does, `e` saying that it is the elected one. -/
def prog (l : Nat) : List Entry := start w e ++ steps (job k c w e l) (its k c) 0 ++ if w < 12 then fin0 w (4 + 16 * pre k c (its k c)) else []
end

/-- The lane that the launch elects in warp `w` of block `c`. -/
def Elected (k : KLaunch) (c w : Nat) : Nat := k.leader c w full % 32
theorem elected_lt {k : KLaunch} (c w : Nat) : Elected k c w < 32 := Nat.mod_lt _ (by decide)

end Lachesis.SparseScores.Pf
