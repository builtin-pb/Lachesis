import Kernels.GemmListener.Acts

/-! # What each thread does, in order

A thread's trace is a list of entries. It is fixed by the thread's block `c`, warp `w` and lane `l`; by the lane `W` that its warp elects at the opening; by the answers `a` that the thread itself is told, one after another; and by the number `V` of squares that these answers make it visit.

An entry's place is `v` (0 the opening, `v + 1` the `v`-th square, `V + 1` the end), `j` within a square (0 before its steps, `j + 1` the `j`-th step, 128 numbers of each row and column, `S + 1` after them), and `i`, its line in the text. `m` counts the meetings before it. `lead`: only the lane that the last election named does it.
-/

namespace Lachesis.GemmListener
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

theorem loop_none {f g : Nat} : loop (fun _ => ([] : List Entry)) f g = [] := by
  induction f generalizing g with
  | zero => rfl
  | succ f ih => rw [loop, ih]; rfl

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

/-- `x < n`, and `x < y`, as the text compares them, with a sign: for a senseless square it takes a number for negative. -/
def Low (x n : Nat) : Prop := 2 ^ 31 ≤ x ∨ x < n
def Low2 (x y : Nat) : Prop := y < 2 ^ 31 ∧ x < y
instance (x n : Nat) : Decidable (Low x n) := by unfold Low; infer_instance
instance (x n : Nat) : Decidable (Low2 x n) := by unfold Low2; infer_instance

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
def inits0 : List (Nat × Nat × Nat) := loop (fun s => [(74 + 4 * s, fullAt s, 2 - rk k c % 2), (76 + 4 * s, emptyAt s, 2 + 2 * (rk k c % 2))]) 8 0
def inits1 : List (Nat × Nat × Nat) := [(128, 128, 32), (131, 160, 128), (133, 136, 32), (135, 168, 128), (137, 144, 32), (139, 176, 128), (141, 152, 32), (143, 184, 128)]
def inits3 : List (Nat × Nat × Nat) := [(159, 192, 32), (161, 200, 32)]
def inits4 : List (Nat × Nat × Nat) := [(178, ansAt 0, 1), (181, backAt 0, 802), (183, ansAt 1, 1), (185, backAt 1, 802)]
def inits5 : List (Nat × Nat × Nat) := [(202, tfullAt 0, 1), (205, temptyAt 0, 256), (207, tfullAt 1, 1), (209, temptyAt 1, 256), (211, tfullAt 2, 1), (213, temptyAt 2, 256), (215, tfullAt 3, 1), (217, temptyAt 3, 256)]
def inits6 : List (Nat × Nat × Nat) := [(234, goAt 0, 32), (236, askedAt 0, 32), (238, goAt 1, 32), (240, askedAt 1, 32)]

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
  [op 5 0 .shfl, op 9 1 .elect, op 48 2 .shfl, op 52 3 .elect, op 55 4 .shfl] ++
  (if w = 0 then setUp 63 6 (inits0 k c) else []) ++ [initFence 105 (u0 w), op 107 (u0 w) .shfl, op 111 (u0 w + 1) .elect, op 114 (u0 w + 2) .shfl] ++
  (if w = 1 then setUp 120 (u1 w) inits1 else []) ++ [initFence 144 (u1 w), op 145 (u1 w) .shfl] ++
  (if w = 3 then setUp 151 (u3 w) inits3 else []) ++ [initFence 162 (u3 w), op 164 (u3 w) .shfl] ++
  (if w = 4 then setUp 170 (u4 w) inits4 else []) ++ [initFence 186 (u4 w), op 188 (u4 w) .shfl] ++
  (if w = 5 then setUp 194 (u5 w) inits5 else []) ++ [initFence 218 (u5 w), op 220 (u5 w) .shfl] ++
  (if w = 3 then setUp 226 (u6 w) inits6 else []) ++ [initFence 243 (u6 w)] ++
  (if w = 0 ∧ l = W then [op 249 (u6 w) (.init doneAt 32)] else []) ++ [initFence 251 (u6 w), op 252 (u6 w) (.clu true), op 362 (u6 w + 1) (.clu false)]

/-- Reading the `v`-th answer: at the lines `i`. -/
def reading (v j m : Nat) (i : Fin 5 → Nat) : List Entry :=
  [⟨v + 1, j, i 0, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, j, i 1, m, .answer (v % 2) v, false⟩, ⟨v + 1, j, i 2, m, .fence (.proxy (.sp .shared)), false⟩,
   ⟨v + 1, j, i 3, m, .fence (.restricted (.sharedCta true)), false⟩, ⟨v + 1, j, i 4, m, .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩]

/-- Step `j` of square `v` of the warp that loads, from line `i` on: the `g`-th filling of a stage. Each block copies half of its rows, for itself and the like block of the other pair, and its own columns. -/
def load1 (v j g m i : Nat) : List Entry :=
  let r := rk k c; let s := g % 8; let y := firstRow k c a v; let x := firstCol k c a v; let z := slice k c a v; let i' := if i = 437 then 0 else 1
  [⟨v + 1, j + 1, i + 5, m, .wait (emptyAt s) (odd (g / 8)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, i + 6, m, .fence (.restricted (.sharedCluster false)), false⟩] ++
  (if l = W then [⟨v + 1, j + 1, i + 9, m, .arrive r (fullAt s) 24576 .relaxed .cluster, false⟩] else []) ++
  [⟨v + 1, j + 1, i + 19, m, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩, ⟨v + 1, j + 1, i + 24, m, .elect, false⟩, ⟨v + 1, j + 1, i + 34 + i', m + 1, .load [r % 2, r % 2 + 2] (rowsAt s + 8192 * (r / 2)) (fullAt s) .tokens (128 * j) (y + 128 * (r % 2) + 64 * (r / 2)) z, true⟩,
   ⟨v + 1, j + 1, i + 40 + i', m + 1, .load [r] (colsAt s) (fullAt s) .weight (128 * j) (x + 64 * (r % 2)) z, true⟩] ++
  if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, .query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta, false⟩] else []

def loading (v : Nat) : List Entry :=
  let S := steps k; let m := m0 w + v * (S + 1)
  (if rk k c = 0 then [⟨v + 1, 0, 410, m, .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩, ⟨v + 1, 0, 412, m, .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩] else []) ++
  [⟨v + 1, 0, 430, m, .query (emptyAt (v * S % 8)) (odd (v * S / 8)) .cta, false⟩] ++
  loop (fun j => load1 k c l W a v j (v * S + j) (m + j) (if j < 8 then 437 else 494)) S 0 ++
  [⟨v + 1, S + 1, 540, m + S, .wbar, false⟩] ++ reading v (S + 1) (m + S + 1) ![546, 549, 558, 559, 563]

/-- Step `j` of the thread that listens, in a pair's second block: once the `g`-th filling of a stage has landed there, it tells the first block, and the two blocks that fill the stage. -/
def hear1 (v j g m : Nat) : List Entry :=
  let s := g % 8; let e (i : Nat) (x : Act) : Entry := ⟨v + 1, j + 1, i, m, x, false⟩
  [e 1904 (.wait (fullAt s) (odd (g / 8 + 1)) .acquire .cta), e 1905 (.fence (.restricted (.sharedCta false))), e 1907 (.arrive (lead (rk k c)) (fullAt s) 0 .relaxed .cluster),
   e 1912 (.arrive 1 (emptyAt s) 0 .relaxed .cluster), e 1917 (.arrive 3 (emptyAt s) 0 .relaxed .cluster)]

/-- Square `v` of the thread that listens. -/
def listening (v : Nat) : List Entry :=
  let S := steps k; loop (fun j => hear1 k c v j (v * S + j) (m0 w)) S 0 ++ reading v (S + 1) (m0 w) ![1931, 1934, 1943, 1945, 1949]

/-- Round `v` of the warp that asks. -/
def asking (v : Nat) : List Entry :=
  let m := m0 w + v; let s := v % 2
  [⟨v + 1, 0, 731, m, .wait (goAt s) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, 0, 735, m, .arrive 0 (askedAt s) 0 .relaxed .cluster, false⟩, ⟨v + 1, 0, 740, m, .wait (backAt s) (odd (v / 2)) .relaxed .cluster, false⟩,
   ⟨v + 1, 0, 741, m, .fence (.restricted (.sharedCluster true)), false⟩] ++ (if l < 4 then [⟨v + 1, 0, 746, m, .arrive l (ansAt s) 16 .release .cta, false⟩] else []) ++
  [⟨v + 1, 0, 749, m, .elect, false⟩, ⟨v + 1, 0, 754, m + 1, .fence (.thread .release .cta), true⟩, ⟨v + 1, 0, 757, m + 1, .ask s, true⟩] ++ reading v 0 (m + 1) ![769, 772, 781, 783, 787]

/-- Step `j` of the warp that multiplies, the `g`-th. It waits for the other block's word, and then once more, at its own block, for the tiles; and it looks at the next stage. -/
def mul1 (v j g m : Nat) : List Entry :=
  let s := g % 8; let t := v % 4
  [⟨v + 1, j + 1, 901, m, .wait (fullAt s) (odd (g / 8 + 1)) .relaxed .cluster, false⟩, ⟨v + 1, j + 1, 902, m, .fence (.restricted (.sharedCluster false)), false⟩, ⟨v + 1, j + 1, 903, m, .wait (fullAt s) (odd (g / 8 + 1)) .acquire .cta, false⟩, ⟨v + 1, j + 1, 904, m, .fence (.restricted (.sharedCta false)), false⟩, ⟨v + 1, j + 1, 905, m, .fence .tcAfter, false⟩] ++
  (if j + 1 ≠ steps k then [⟨v + 1, j + 1, 917, m, .query (fullAt ((g + 1) % 8)) (odd ((g + 1) / 8 + 1)) .cta, false⟩] else []) ++
  [⟨v + 1, j + 1, 926, m, .elect, false⟩, ⟨v + 1, j + 1, 938, m + 1, .mma s t (decide (j ≠ 0)) 0, true⟩, ⟨v + 1, j + 1, 942, m + 1, .elect, false⟩, ⟨v + 1, j + 1, 957, m + 2, .mma s t true 1, true⟩,
   ⟨v + 1, j + 1, 961, m + 2, .elect, false⟩, ⟨v + 1, j + 1, 976, m + 3, .mma s t true 2, true⟩, ⟨v + 1, j + 1, 982, m + 3, .elect, false⟩, ⟨v + 1, j + 1, 995, m + 4, .mma s t true 3, true⟩,
   ⟨v + 1, j + 1, 999, m + 4, .elect, false⟩,
   ⟨v + 1, j + 1, 1005, m + 5, .commit (emptyAt s) [0, 1, 2, 3], true⟩]

def multiplying (v : Nat) : List Entry :=
  let S := steps k; let r := rk k c; let m := m0 w + 3 + v * (5 * S + 1)
  if r % 2 = 0 then
    reading v 0 m ![855, 858, 867, 868, 872] ++ [⟨v + 1, 0, 882, m, .query (fullAt (v * S % 8)) (odd (v * S / 8 + 1)) .cta, false⟩, ⟨v + 1, 0, 890, m, .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩] ++ loop (fun j => mul1 k v j (v * S + j) (m + 5 * j)) S 0 ++
    [⟨v + 1, S + 1, 1014, m + 5 * S, .elect, false⟩, ⟨v + 1, S + 1, 1021, m + 5 * S + 1, .commit (tfullAt (v % 4)) [r, r + 1], true⟩]
  else reading v 0 (m0 w + 3) ![855, 858, 867, 868, 872]

/-- Whether the `i`-th of the block's own rows has a scale: behind the result's end it has none, unless there is one for all. -/
def isRow (v i : Nat) : Bool := decide (field k 1288 1 = 1 → Low (ownRow k c a v + i) (M k))
/-- A storing thread's scales: of its row, unless that lies behind the result's end; and of its column, which it stages for the block, or the one of all columns. -/
def scaleRow (v m : Nat) : List Entry :=
  if field k 1288 1 = 1 then if Low (ownRow k c a v + (32 * (w - 4) + l)) (M k) then [⟨v + 1, 0, 1353, m, .row (ownRow k c a v + (32 * (w - 4) + l)), false⟩] else [] else [⟨v + 1, 0, 1247, m, .row 0, false⟩]
def scaleCol (v m : Nat) : List Entry :=
  if field k 1304 1 = 1 then
    (if Low (ownRow k c a v) (M k) ∧ Low2 (32 * (w - 4) + l) ((N k + (2 ^ 32 - firstCol k c a v)) % 2 ^ 32) then [⟨v + 1, 0, 1365, m, .colOne (firstCol k c a v + (32 * (w - 4) + l)), false⟩, ⟨v + 1, 0, 1366, m, .stage (32 * (w - 4) + l) true, false⟩]
      else [⟨v + 1, 0, 1366, m, .stage (32 * (w - 4) + l) false, false⟩]) ++ [⟨v + 1, 0, 1369, m, .barSync 1 128, false⟩]
  else [⟨v + 1, 0, 1356, m, .colOne 0, false⟩]

/-- A quarter `q` of a square's results is 32 columns. Their scales, if each has its own: at line `i`. -/
def scales (v q m i : Nat) : List Entry := if field k 1304 1 = 1 then (List.range 8).map fun j => ⟨v + 1, 0, i + j, m, .cols (8 * q + j), false⟩ else []
/-- The sums loaded, at line `i`, scaled and stored in the quarter's buffer, at line `i'`; all lanes meet at line `i''`. Before the first the thread waits until the sums are there, and with the last it is done with them. -/
def scaled (v q m i i' i'' : Nat) : List Entry :=
  let at' := 32 * (w - 4) + l; let e (i m : Nat) (x : Act) : Entry := ⟨v + 1, 0, i, m, x, false⟩
  let m' := if q = 3 then m + 2 else m + 1
  (if q = 0 then [e 1423 m (.wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta), e 1424 m (.fence .tcAfter)] else []) ++
  [e i m (.tcld ((w - 4) * 2 ^ 21 + 128 * (v % 4) + 32 * q))] ++
  (if q = 3 then [e 1758 (m + 1) .tcwait, e 1759 (m + 2) (.fence .tcBefore), e 1762 (m + 2) (.arrive (lead (rk k c)) (temptyAt (v % 4)) 0 .relaxed .cluster)] else []) ++
  (List.range 4).map (fun j => e (i' + j) m' (.put (bufAt q + (64 * at' + 16 * (at' / 2 % 4 ^^^ j))) q j (isRow k c a v at'))) ++
  [e (i' + 4) m' (.fence (.proxy (.sp .shared))), e i'' m' (.barSync 1 128)]
/-- The buffer copied out by one warp, all its lanes doing the same, at line `i`; all lanes meet at line `i'`. -/
def copied (v q m i i' : Nat) : List Entry :=
  let e (i : Nat) (x : Act) : Entry := ⟨v + 1, 0, i, m, x, false⟩
  (if w = 4 then [e i (.store q ((firstCol k c a v + 32 * q) % 2 ^ 32) (ownRow k c a v) (slice k c a v)), e (i + 1) .commitG, e (i + 2) .waitRead] else []) ++ [e i' (.barSync 1 128)]

/-- The meetings of a square. -/
def meets4 : Nat := if field k 1304 1 = 1 then 14 else 13
def storing (v : Nat) : List Entry :=
  let m := m0 w + 1 + v * meets4 k; let m' := if field k 1304 1 = 1 then m + 1 else m
  reading v 0 m ![1143, 1146, 1155, 1156, 1160] ++ scaleRow k c w l a v m ++ scaleCol k c w l a v m ++
  [⟨v + 1, 0, 1376, m', .query (tfullAt (v % 4)) (odd (v / 4 + 1)) .cta, false⟩] ++ scales k v 0 m' 1412 ++ scaled k c w l a v 0 m' 1425 1506 1513 ++ copied k c w a v 0 (m' + 2) 1517 1523 ++
  scales k v 1 (m' + 3) 1525 ++ scaled k c w l a v 1 (m' + 3) 1535 1616 1623 ++ copied k c w a v 1 (m' + 5) 1628 1634 ++
  scales k v 2 (m' + 6) 1636 ++ scaled k c w l a v 2 (m' + 6) 1646 1727 1734 ++ copied k c w a v 2 (m' + 8) 1739 1745 ++
  scales k v 3 (m' + 9) 1747 ++ scaled k c w l a v 3 (m' + 9) 1757 1844 1851 ++ copied k c w a v 3 (m' + 12) 1856 1864

/-- The end of each warp's work: the loading warp and the asking warp wait until all signals to their block have come; the warp that multiplies gives Tensor Memory back when both blocks of the pair are done. -/
def closing : List Entry :=
  let S := steps k; let r := rk k c; let e (i m : Nat) (x : Act) : Entry := ⟨V + 1, 0, i, m, x, false⟩
  if w = 2 then (List.range 8).map fun i => e (649 + 9 * i) (m0 w + V * (S + 1)) (.wait (emptyAt ((V * S + i) % 8)) (odd ((V * S + i) / 8)) .relaxed .cluster)
  else if w = 1 ∧ r = 0 then [e 802 (m0 w + V) (.wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta), e 811 (m0 w + V) (.wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta)]
  else if w = 0 then
    let m := m0 w + 3 + if r % 2 = 0 then V * (5 * S + 1) else 0
    [e 1034 m .relinquish] ++ (if r % 2 = 0 then (List.range 4).map fun i => e (1041 + 9 * i) (m + 1) (.wait (temptyAt ((V + i) % 4)) (odd ((V + i) / 4)) .relaxed .cluster) else [e 1073 (m + 1) (.arrive (mate r) doneAt 0 .release .cluster)]) ++
    [e 1078 (m + 1) (.wait doneAt (odd 1) .acquire .cluster), e 1079 (m + 1) (.fence .tcAfter), e 1080 (m + 1) (.fence .tcBefore)] ++
    (if r % 2 = 0 then [e 1086 (m + 1) (.arrive (mate r) doneAt 0 .relaxed .cluster)] else []) ++ [e 1088 (m + 1) .dealloc]
  else []

/-- What a warp does once, before its first square. -/
def before : List Entry :=
  if w = 0 then [op 818 (m0 w) .alloc, op 819 (m0 w + 1) .wbar, op 822 (m0 w + 2) (.barArr 6 160), op 823 (m0 w + 3) .ptr]
  else if 4 ≤ w then [op 1094 (m0 w) (.barSync 6 160), op 1095 (m0 w + 1) .ptr] else []

def visit : Nat → List Entry :=
  if w = 2 then loading k c w l W a else if w = 3 ∧ rk k c % 2 = 1 ∧ l = W then listening k c w else if w = 1 ∧ rk k c = 0 then asking w l else if w = 0 then multiplying k c w else if 4 ≤ w then storing k c w l a else fun _ => []

/-- All that lane `l` of warp `w` in block `c` does. -/
def acts : List Entry := opening k c w l W ++ before w ++ loop (visit k c w l W a) V 0 ++ closing k c w V
end

theorem of_visit {k : KLaunch} {c w l W V v : Nat} {a : Nat → Nat} {x : Entry} (hv : v < V) (h : x ∈ visit k c w l W a v) : x ∈ acts k c w l W a V :=
  List.mem_append_left _ (List.mem_append_right _ (mem_loop.2 ⟨v, Nat.zero_le _, by omega, h⟩))
theorem in_before {k : KLaunch} {c w l W V : Nat} {a : Nat → Nat} {x : Entry} (h : x ∈ before w) : x ∈ acts k c w l W a V := by
  unfold acts; simp only [List.mem_append]; exact .inl (.inl (.inr h))
theorem in_closing {k : KLaunch} {c w l W V : Nat} {a : Nat → Nat} {x : Entry} (h : x ∈ closing k c w V) : x ∈ acts k c w l W a V := by
  unfold acts; simp only [List.mem_append]; exact .inr h

end Lachesis.GemmListener
