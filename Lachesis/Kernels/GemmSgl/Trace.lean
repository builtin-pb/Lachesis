import Kernels.GemmSgl.Acts

/-! # What each thread does, in order

A thread's trace is a list of entries. It is fixed by the thread's block `c`, warp `w` and lane `l`; by the lane `W` that its warp elects at the opening; by the answers `a` that the thread itself is told, one after another; and by the number `V` of squares that these answers make it visit.

An entry's place is `v` (0 the opening, `v + 1` the `v`-th square, `V + 1` the end), `j` within a square (0 before its steps, `j + 1` the `j`-th step, 128 numbers of each row and column, `S + 1` after them), and `i`, its line in the text. `m` counts the meetings before it. `lead`: only the lane that the last election named does it.
-/

namespace Lachesis.GemmSgl
open Front

structure Entry where
  v : Nat
  j : Nat
  i : Nat
  m : Nat
  act : Act
  lead : Bool := false

def Entry.lt (x y : Entry) : Prop := x.v < y.v ∨ x.v = y.v ∧ (x.j < y.j ∨ x.j = y.j ∧ x.i < y.i)
theorem Entry.lt_irrefl {x : Entry} : ¬x.lt x := by unfold Entry.lt; omega
theorem lt_line {x y : Entry} (hv : x.v = y.v) (hj : x.j = y.j) (hi : x.i < y.i) : x.lt y := .inr ⟨hv, .inr ⟨hj, hi⟩⟩

/-- The number of a step names its square and its place there. -/
theorem step_inj {S v v' j j' : Nat} (hj : j < S) (hj' : j' < S) (h : v * S + j = v' * S + j') : v = v' ∧ j = j' := by
  have h1 := congrArg (· / S) h
  simp only [Nat.add_comm (_ * S), Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', Nat.zero_add] at h1
  subst h1; exact ⟨rfl, by omega⟩

/-- `f` times, from `g` on. -/
def loop {α : Type} (st : Nat → List α) : Nat → Nat → List α
  | 0, _ => []
  | f + 1, g => st g ++ loop st f (g + 1)

theorem mem_loop {α : Type} {st : Nat → List α} {x : α} : ∀ {f g : Nat}, x ∈ loop st f g ↔ ∃ i, g ≤ i ∧ i < g + f ∧ x ∈ st i
  | 0, g => by simp only [loop, List.not_mem_nil, false_iff]; rintro ⟨i, h1, h2, -⟩; omega
  | f + 1, g => by
    rw [loop, List.mem_append, mem_loop]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨g, by omega, by omega, h⟩
      · exact ⟨i, by omega, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · exact .inl h3
      · exact .inr ⟨i, by omega, by omega, h3⟩

/-! ## Answers and squares -/

/-- The answer says yes. -/
def more (x : Nat) : Bool := x.testBit 64

/-- The answers `a` give `V` squares: the thread's own, and one for each yes before the first no. -/
def Visits (a : Nat → Nat) (V : Nat) : Prop := 0 < V ∧ (∀ v, v + 1 < V → more (a v) = true) ∧ more (a (V - 1)) = false

section
variable (k : KLaunch) (c : Nat) (a : Nat → Nat)

/-- The first block of the cluster whose square is the `v`-th: its column, row and slice in the grid. -/
def corner : Nat → Nat × Nat × Nat
  | 0 => (cx k c - cx k c % 2, cy k c - cy k c % 2, 0)
  | v + 1 => (bits (a v) 0 32, bits (a v) 32 16, bits (a v) 48 16)

/-- The names of the square's two halves both ways, as the thread's registers have them: rows, then columns, turned if the grid is. -/
def down2 (v : Nat) : Nat := let q := corner k c a v; ((if turned k then 2 * (q.2.1 / 2) + q.1 % 2 else q.1) + cx k c % 2) % 2 ^ 32
def across2 (v : Nat) : Nat := let q := corner k c a v; ((if turned k then 2 * (q.1 / 2) + q.2.1 % 2 else q.2.1) + cy k c % 2) % 2 ^ 32
def slice (v : Nat) : Nat := (corner k c a v).2.2

/-- The first row of the square, and the first column of the pair's half of it. -/
def firstRow (v : Nat) : Nat := (down2 k c a v + down2 k c a v / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32 / 256 * 256
def firstCol (v : Nat) : Nat := across2 k c a v * 128 % 2 ^ 32
/-- The first of the block's own 128 rows. -/
def ownRow (v : Nat) : Nat := down2 k c a v * 128 % 2 ^ 32

/-- `x < n`, and `x < y`, as the text compares them, with a sign, and `x < n` once more, as `n - x` is positive: for a senseless square it takes a number for negative. -/
def Low (x n : Nat) : Prop := 2 ^ 31 ≤ x ∨ x < n
def Low2 (x y : Nat) : Prop := y < 2 ^ 31 ∧ x < y
def Up (x n : Nat) : Prop := 0 < (n + (2 ^ 32 - x % 2 ^ 32)) % 2 ^ 32 ∧ (n + (2 ^ 32 - x % 2 ^ 32)) % 2 ^ 32 < 2 ^ 31
instance (x n : Nat) : Decidable (Low x n) := by unfold Low; infer_instance
instance (x n : Nat) : Decidable (Low2 x n) := by unfold Low2; infer_instance
instance (x n : Nat) : Decidable (Up x n) := by unfold Up; infer_instance

/-- The square is one of the grid's: the thread's own, or that of an answer that the launch can give. -/
def Real (v : Nat) : Prop := v = 0 ∨ ∃ q, clcAnswer k.clusters (a (v - 1)) = some (some q)
end

/-- The steps of a square: 128 terms of its sums each. -/
def steps (k : KLaunch) : Nat := (K k + 127) / 128

/-! ## Entries -/

/-- The parity of a wait that needs `n` phases complete. -/
def odd (n : Nat) : Bool := n % 2 == 0

section
variable (k : KLaunch) (c w l W : Nat) (a : Nat → Nat) (V : Nat)

/-- The barriers that a warp's elected lane sets up, each with its line and count. -/
def inits0 : List (Nat × Nat × Nat) := loop (fun s => [(67 + 4 * s + min s 1, fullAt s, 2 - rk k c % 2), (70 + 4 * s, emptyAt s, 4)]) 8 0
def inits1 : List (Nat × Nat × Nat) := [(122, 128, 32), (125, 160, 128), (127, 136, 32), (129, 168, 128), (131, 144, 32), (133, 176, 128), (135, 152, 32), (137, 184, 128)]
def inits3 : List (Nat × Nat × Nat) := [(153, 192, 32), (155, 200, 32)]
def inits4 : List (Nat × Nat × Nat) := [(172, ansAt 0, 1), (175, backAt 0, 928), (177, ansAt 1, 1), (179, backAt 1, 928)]
def inits5 : List (Nat × Nat × Nat) := [(196, tfullAt 0, 1), (199, temptyAt 0, 256), (201, tfullAt 1, 1), (203, temptyAt 1, 256), (205, tfullAt 2, 1), (207, temptyAt 2, 256), (209, tfullAt 3, 1), (211, temptyAt 3, 256)]
def inits6 : List (Nat × Nat × Nat) := [(228, goAt 0, 32), (230, askedAt 0, 32), (232, goAt 1, 32), (234, askedAt 1, 32)]

/-- An opening's entry; and the setting up of barriers by the lane that the `m`-th meeting elected. -/
def op (i m : Nat) (x : Act) : Entry := ⟨0, 0, i, m, x, false⟩
def setUp (i m : Nat) (xs : List (Nat × Nat × Nat)) : List Entry := op i (m - 1) .elect :: xs.map fun p => ⟨0, 0, p.1, m, .init p.2.1 p.2.2, true⟩
def initFence (i m : Nat) : Entry := op i m (.fence (.restricted .mbarInit))

/-- How many meetings the warp has made before the third, fifth, … barriers are set up. -/
def u0 : Nat := if w = 0 then 6 else 5
def u1 : Nat := u0 w + if w = 1 then 4 else 3
def u3 : Nat := u1 w + if w = 3 then 2 else 1
def u4 : Nat := u3 w + if w = 4 then 2 else 1
def u5 : Nat := u4 w + if w = 5 then 2 else 1
def u6 : Nat := u5 w + if w = 3 then 2 else 1
/-- The meetings of the opening. -/
def m0 : Nat := u6 w + 2

def opening : List Entry :=
  [op 5 0 .shfl, op 9 1 .elect, op 45 2 .shfl, op 49 3 .elect, op 52 4 .shfl] ++
  (if w = 0 then setUp 59 6 (inits0 k c) else []) ++ [initFence 99 (u0 w), op 101 (u0 w) .shfl, op 105 (u0 w + 1) .elect, op 108 (u0 w + 2) .shfl] ++
  (if w = 1 then setUp 114 (u1 w) inits1 else []) ++ [initFence 138 (u1 w), op 139 (u1 w) .shfl] ++
  (if w = 3 then setUp 145 (u3 w) inits3 else []) ++ [initFence 156 (u3 w), op 158 (u3 w) .shfl] ++
  (if w = 4 then setUp 164 (u4 w) inits4 else []) ++ [initFence 180 (u4 w), op 182 (u4 w) .shfl] ++
  (if w = 5 then setUp 188 (u5 w) inits5 else []) ++ [initFence 212 (u5 w), op 214 (u5 w) .shfl] ++
  (if w = 3 then setUp 220 (u6 w) inits6 else []) ++ [initFence 236 (u6 w)] ++
  (if w = 0 ∧ l = W then [op 242 (u6 w) (.init doneAt 32)] else []) ++ [initFence 244 (u6 w), op 245 (u6 w) (.clu true), op 345 (u6 w + 1) (.clu false)]

/-- Reading the `v`-th answer: at the lines `i`. -/
def reading (v j m : Nat) (i : Fin 5 → Nat) : List Entry :=
  [⟨v + 1, j, i 0, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, j, i 1, m, .answer (v % 2) v, false⟩, ⟨v + 1, j, i 2, m, .fence (.proxy (.sp .shared)), false⟩,
   ⟨v + 1, j, i 3, m, .fence (.restricted (.sharedCta true)), false⟩, ⟨v + 1, j, i 4, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩]

/-- Step `j` of square `v` of the warp that loads, from line `i` on: the `g`-th filling of a stage. Each block copies half of its rows, for itself and the like block of the other pair, and its own columns. -/
def load1 (v j g m i : Nat) : List Entry :=
  let r := rk k c; let s := g % 8; let y := firstRow k c a v; let x := firstCol k c a v; let z := slice k c a v; let i' := if i = 410 then 0 else 1
  [⟨v + 1, j + 1, i + 5, m, .wait (emptyAt s) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, i + 6, m, .fence (.restricted (.sharedCluster false)), false⟩] ++
  (if l = W then [⟨v + 1, j + 1, i + 9, m, .arrive r (fullAt s) 24576 .relaxed .cluster, false⟩] else []) ++
  [⟨v + 1, j + 1, i + 18, m, .elect, false⟩, ⟨v + 1, j + 1, i + 30 + i', m + 1, .load [r % 2, r % 2 + 2] (rowsAt s + 8192 * (r / 2)) (fullAt s) .tokens (128 * j) (y + 128 * (r % 2) + 64 * (r / 2)) z, true⟩,
   ⟨v + 1, j + 1, i + 35 + i', m + 1, .load [r] (colsAt s) (fullAt s) .weight (128 * j) (x + 64 * (r % 2)) z, true⟩]

def loading (v : Nat) : List Entry :=
  let S := steps k; let m := m0 w + v * (S + 1)
  (if rk k c = 0 then [⟨v + 1, 0, 389, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩, ⟨v + 1, 0, 391, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩] else []) ++
  loop (fun j => load1 k c l W a v j (v * S + j) (m + j) (if j < 8 then 410 else 456)) S 0 ++
  [⟨v + 1, S + 1, 498, m + S, .wbar, false⟩] ++ reading v (S + 1) (m + S + 1) ![504, 507, 516, 517, 521]

/-- Step `j` of the thread that listens: once the `g`-th filling of a stage has landed in its block, it tells a pair's first block, from the second, and the two blocks that fill the stage. -/
def hear1 (v j g m : Nat) : List Entry :=
  let r := rk k c; let s := g % 8
  [⟨v + 1, j + 1, 1708, m, .wait (fullAt s) (odd (g / 8 + 1)) .acquire .cluster, true⟩, ⟨v + 1, j + 1, 1709, m, .fence (.restricted (.sharedCta false)), true⟩] ++
  (if r % 2 = 1 then [⟨v + 1, j + 1, 1712, m, .arrive (lead r) (fullAt s) 0 .relaxed .cluster, true⟩] else []) ++
  [⟨v + 1, j + 1, 1717 + 4 * (r % 2), m, .arrive (r % 2) (emptyAt s) 0 .relaxed .cluster, true⟩, ⟨v + 1, j + 1, 1725 + 4 * (r % 2), m, .arrive (r % 2 + 2) (emptyAt s) 0 .relaxed .cluster, true⟩]

/-- Square `v` of the warp that listens. -/
def listening (v : Nat) : List Entry :=
  let S := steps k; let m := m0 w + v * 2
  [⟨v + 1, 0, 1694, m, .elect, false⟩] ++ loop (fun j => hear1 k c v j (v * S + j) (m + 1)) S 0 ++ [⟨v + 1, S + 1, 1750, m + 1, .wbar, false⟩] ++ reading v (S + 1) (m + 2) ![1756, 1759, 1768, 1770, 1774]

/-- Round `v` of the warp that asks. -/
def asking (v : Nat) : List Entry :=
  let m := m0 w + v; let s := v % 2
  [⟨v + 1, 0, 683, m, .wait (goAt s) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, 0, 687, m, .arrive 0 (askedAt s) 0 .relaxed .cluster, false⟩, ⟨v + 1, 0, 692, m, .wait (backAt s) (odd (v / 2)) .relaxed .cluster, false⟩,
   ⟨v + 1, 0, 693, m, .fence (.restricted (.sharedCluster true)), false⟩] ++ (if l < 4 then [⟨v + 1, 0, 698, m, .arrive l (ansAt s) 16 .release .cta, false⟩] else []) ++
  [⟨v + 1, 0, 701, m, .elect, false⟩, ⟨v + 1, 0, 706, m + 1, .fence (.thread .release .cta), true⟩, ⟨v + 1, 0, 709, m + 1, .ask s, true⟩] ++ reading v 0 (m + 1) ![721, 724, 733, 735, 739]

/-- Step `j` of the warp that multiplies, the `g`-th. -/
def mul1 (v j g m : Nat) : List Entry :=
  let s := g % 8; let t := v % 4
  [⟨v + 1, j + 1, 853, m, .wait (fullAt s) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 854, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 855, m, .fence .tcAfter, false⟩,
   ⟨v + 1, j + 1, 869, m, .elect, false⟩, ⟨v + 1, j + 1, 881, m + 1, .mma s t (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 885, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 900, m + 2, .mma s t true 1, true⟩,
   ⟨v + 1, j + 1, 904, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 919, m + 3, .mma s t true 2, true⟩, ⟨v + 1, j + 1, 925, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 938, m + 4, .mma s t true 3, true⟩,
   ⟨v + 1, j + 1, 942, m + 4, .elect, false⟩,
   ⟨v + 1, j + 1, 948, m + 5, .commit (emptyAt s) [0, 1, 2, 3], true⟩]

def multiplying (v : Nat) : List Entry :=
  let S := steps k; let r := rk k c; let m := m0 w + 3 + v * (5 * S + 1)
  if r % 2 = 0 then
    reading v 0 m ![815, 818, 827, 828, 832] ++ [⟨v + 1, 0, 843, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩] ++ loop (fun j => mul1 v j (v * S + j) (m + 5 * j)) S 0 ++
    [⟨v + 1, S + 1, 956, m + 5 * S, .elect, false⟩, ⟨v + 1, S + 1, 963, m + 5 * S + 1, .commit (tfullAt (v % 4)) [r, r + 1], true⟩]
  else reading v 0 (m0 w + 3) ![815, 818, 827, 828, 832]

/-- Whether the `i`-th of the block's own rows has a scale: behind the result's end it has none, and none has where the pair's columns all lie there. -/
def isRow (v i : Nat) : Bool := decide (Up (ownRow k c a v + i) (M k) ∧ Up (firstCol k c a v) (N k))
/-- A storing thread's scales: of its row; and of its column, which it stages for the block. Then all lanes meet. -/
def scaleRow (v m : Nat) : List Entry :=
  if isRow k c a v (32 * (w - 4) + l) then [⟨v + 1, 0, 1190, m, .row (ownRow k c a v + (32 * (w - 4) + l)), false⟩] else []
def scaleCol (v m : Nat) : List Entry :=
  (if Low (ownRow k c a v) (M k) ∧ Low2 (32 * (w - 4) + l) ((N k + (2 ^ 32 - firstCol k c a v)) % 2 ^ 32) then [⟨v + 1, 0, 1199, m, .colOne (firstCol k c a v + (32 * (w - 4) + l)), false⟩, ⟨v + 1, 0, 1201, m, .stage (32 * (w - 4) + l) true, false⟩]
    else [⟨v + 1, 0, 1201, m, .stage (32 * (w - 4) + l) false, false⟩]) ++ [⟨v + 1, 0, 1204, m, .barSync 1 128, false⟩]

/-- A quarter `q` of a square's results is 32 columns. Its lines: the loads of its scales, and of its sums; the first store to its buffer; the fence before all meet; the copy; the meeting behind it. -/
def scL (q j : Nat) : Nat := [1207 + j + min j 1, 1307 + j, 1413 + j, 1520 + j].getD q 0
def ldL (q : Nat) : Nat := [1222, 1316, 1422, 1529].getD q 0
def putL (q : Nat) : Nat := [1303, 1409, 1516, 1629].getD q 0
def barL (q : Nat) : Nat := [1397, 1503, 1616, 1633].getD q 0
def cpL (q : Nat) : Nat := [1402, 1509, 1622, 1639].getD q 0
def endL (q : Nat) : Nat := [1408, 1515, 1628, 1648].getD q 0

/-- The quarter's scales and sums are loaded; before the first the thread waits until the sums are there, and with the last it is done with them. -/
def taken (v q m : Nat) : List Entry :=
  let e (i m : Nat) (x : Act) : Entry := ⟨v + 1, 0, i, m, x, false⟩
  (List.range 8).map (fun j => e (scL q j) m (.cols (8 * q + j))) ++
  (if q = 0 then [e 1220 m (.wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta), e 1221 m (.fence .tcAfter)] else []) ++
  [e (ldL q) m (.tcld ((w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q))] ++
  (if q = 3 then [e 1530 (m + 1) .tcwait, e 1531 (m + 2) (.fence .tcBefore), e 1534 (m + 2) (.arrive (lead (rk k c)) (temptyAt (v % 4)) 0 .relaxed .cluster)] else [])
/-- The scaled sums are kept in the quarter's buffer. -/
def kept (v q m : Nat) : List Entry :=
  let at' := 32 * (w - 4) + l
  (List.range 4).map fun j => ⟨v + 1, 0, putL q + j, m, .put (bufAt q + (64 * at' + 16 * (at' / 2 % 4 ^^^ j))) q j (isRow k c a v at'), false⟩
/-- All lanes meet; the buffer is copied out by one warp, all its lanes doing the same; and all lanes meet. -/
def copied (v q m : Nat) : List Entry :=
  let e (i m : Nat) (x : Act) : Entry := ⟨v + 1, 0, i, m, x, false⟩
  [e (barL q) m (.fence (.proxy (.sp .shared))), e (barL q + 1) m (.barSync 1 128)] ++
  (if w = 4 then [e (cpL q) (m + 1) (.store q ((firstCol k c a v + 32 * q) % 2 ^ 32) (ownRow k c a v) (slice k c a v)), e (cpL q + 1) (m + 1) .commitG, e (cpL q + 2) (m + 1) .waitRead,
    e (cpL q + 3) (m + 1) (.fence (.proxy (.sp .shared)))] else []) ++
  [e (endL q) (m + 1) (.barSync 1 128)]

/-- A square of a warp that stores: each quarter's sums are loaded while the one before is still at its place, and kept once that one is copied out. -/
def storing (v : Nat) : List Entry :=
  let m := m0 w + 1 + v * 14
  reading v 0 m ![1085, 1088, 1097, 1098, 1102] ++ scaleRow k c w l a v m ++ scaleCol k c w l a v m ++
  taken k c w v 0 (m + 1) ++ kept k c w l a v 0 (m + 2) ++ taken k c w v 1 (m + 2) ++ copied k c w a v 0 (m + 3) ++
  kept k c w l a v 1 (m + 5) ++ taken k c w v 2 (m + 5) ++ copied k c w a v 1 (m + 6) ++
  kept k c w l a v 2 (m + 8) ++ taken k c w v 3 (m + 8) ++ copied k c w a v 2 (m + 10) ++
  kept k c w l a v 3 (m + 12) ++ copied k c w a v 3 (m + 12)

/-- The end of each warp's work: the loading warp and the asking warp wait until all signals to their block have come; the warp that multiplies gives Tensor Memory back when both blocks of the pair are done. -/
def closing : List Entry :=
  let S := steps k; let r := rk k c; let e (i m : Nat) (x : Act) : Entry := ⟨V + 1, 0, i, m, x, false⟩
  if w = 2 then (List.range 8).map fun i => e (601 + 9 * i) (m0 w + V * (S + 1)) (.wait (emptyAt ((V * S + i) % 8)) (odd ((V * S + i) / 8)) .relaxed .cluster)
  else if w = 1 ∧ r = 0 then [e 754 (m0 w + V) (.wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta), e 763 (m0 w + V) (.wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta)]
  else if w = 0 then
    let m := m0 w + 3 + if r % 2 = 0 then V * (5 * S + 1) else 0
    [e 975 m .relinquish] ++ (if r % 2 = 0 then (List.range 4).map fun i => e (982 + 9 * i) (m + 1) (.wait (temptyAt ((V + i) % 4)) (odd ((V + i) / 4)) .relaxed .cluster) else [e 1014 (m + 1) (.arrive (mate r) doneAt 0 .release .cluster)]) ++
    [e 1019 (m + 1) (.wait doneAt (odd 1) .acquire .cluster), e 1020 (m + 1) (.fence .tcAfter), e 1021 (m + 1) (.fence .tcBefore)] ++
    (if r % 2 = 0 then [e 1026 (m + 1) (.arrive (mate r) doneAt 0 .relaxed .cluster)] else []) ++ [e 1028 (m + 1) .dealloc]
  else []

/-- What a warp does once, before its first square. -/
def before : List Entry :=
  if w = 0 then [op 770 (m0 w) .alloc, op 771 (m0 w + 1) .wbar, op 774 (m0 w + 2) (.barArr 6 160), op 775 (m0 w + 3) .ptr]
  else if 4 ≤ w then [op 1034 (m0 w) (.barSync 6 160), op 1035 (m0 w + 1) .ptr] else []

def visit : Nat → List Entry :=
  if w = 2 then loading k c w l W a else if w = 3 then listening k c w else if w = 1 ∧ rk k c = 0 then asking w l else if w = 0 then multiplying k c w else if 4 ≤ w then storing k c w l a else fun _ => []

/-- All that lane `l` of warp `w` in block `c` does. -/
def acts : List Entry := opening k c w l W ++ before w ++ loop (visit k c w l W a) V 0 ++ closing k c w V
end

theorem of_visit {k : KLaunch} {c w l W V v : Nat} {a : Nat → Nat} {x : Entry} (hv : v < V) (h : x ∈ visit k c w l W a v) : x ∈ acts k c w l W a V :=
  List.mem_append_left _ (List.mem_append_right _ (mem_loop.2 ⟨v, Nat.zero_le _, by omega, h⟩))
theorem in_before {k : KLaunch} {c w l W V : Nat} {a : Nat → Nat} {x : Entry} (h : x ∈ before w) : x ∈ acts k c w l W a V := by
  unfold acts; simp only [List.mem_append]; exact .inl (.inl (.inr h))
theorem in_closing {k : KLaunch} {c w l W V : Nat} {a : Nat → Nat} {x : Entry} (h : x ∈ closing k c w V) : x ∈ acts k c w l W a V := by
  unfold acts; simp only [List.mem_append]; exact .inr h

/-- What a square of a storing warp is made of. -/
theorem forall_storing {k : KLaunch} {c w l v : Nat} {a : Nat → Nat} {P : Entry → Prop} (hr : ∀ m, ∀ x ∈ reading v 0 m ![1085, 1088, 1097, 1098, 1102], P x) (h1 : ∀ m, ∀ x ∈ scaleRow k c w l a v m, P x) (h2 : ∀ m, ∀ x ∈ scaleCol k c w l a v m, P x)
    (ht : ∀ q < 4, ∀ m, ∀ x ∈ taken k c w v q m, P x) (hk : ∀ q < 4, ∀ m, ∀ x ∈ kept k c w l a v q m, P x) (hc : ∀ q < 4, ∀ m, ∀ x ∈ copied k c w a v q m, P x) : ∀ x ∈ storing k c w l a v, P x := by
  unfold storing; simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr _, h1 _⟩, h2 _⟩, ht 0 (by decide) _⟩, hk 0 (by decide) _⟩, ht 1 (by decide) _⟩, hc 0 (by decide) _⟩, hk 1 (by decide) _⟩, ht 2 (by decide) _⟩, hc 1 (by decide) _⟩, hk 2 (by decide) _⟩, ht 3 (by decide) _⟩, hc 2 (by decide) _⟩, hk 3 (by decide) _⟩, hc 3 (by decide) _⟩
theorem in_storing {k : KLaunch} {c w l v : Nat} {a : Nat → Nat} : let m := m0 w + 1 + v * 14
    (∀ x ∈ reading v 0 m ![1085, 1088, 1097, 1098, 1102], x ∈ storing k c w l a v) ∧ (∀ x ∈ scaleRow k c w l a v m, x ∈ storing k c w l a v) ∧ (∀ x ∈ scaleCol k c w l a v m, x ∈ storing k c w l a v) ∧
    ∀ q < 4, (∃ m, ∀ x ∈ taken k c w v q m, x ∈ storing k c w l a v) ∧ (∃ m, ∀ x ∈ kept k c w l a v q m, x ∈ storing k c w l a v) ∧ ∃ m, ∀ x ∈ copied k c w a v q m, x ∈ storing k c w l a v := by
  dsimp only
  refine ⟨?_, ?_, ?_, fun q hq => ⟨⟨m0 w + 1 + v * 14 + [1, 2, 5, 8].getD q 0, ?_⟩, ⟨m0 w + 1 + v * 14 + [2, 5, 8, 12].getD q 0, ?_⟩, m0 w + 1 + v * 14 + [3, 6, 10, 12].getD q 0, ?_⟩⟩
  iterate 3 (intro x hx; unfold storing; simp only [List.mem_append]; tauto)
  iterate 3 (interval_cases q <;> intro x hx <;> dsimp only [List.getD] at hx <;> unfold storing <;> simp only [List.mem_append] <;> tauto)

end Lachesis.GemmSgl
