import Kernels.GemmListener.Host
import Kernels.GemmListener.Computes

/-! # What a thread does

`Act` is one action of a thread that others may mind: a meeting, a barrier, a copy, an access. `Did` says which records are the action's, whatever its reads return and whatever is heard at its meeting; what a thread was told and still goes by is in `St`.
-/

namespace Lachesis.GemmListener
open Front

abbrev Fp := List Loc
abbrev Rec := StepOut Loc

/-! ## Places -/

/-- `n` bytes of block `c` from `o` on. -/
def by_ (c o n : Nat) : Fp := (List.range n).map fun j => sm c (o + j)
/-- The barrier at `o`. -/
abbrev mb (c o : Nat) : Fp := by_ c o 8

theorem sm_inj {c c' p p' : Nat} (h : sm c p = sm c' p') : c = c' ∧ p = p' := by rw [sm_eq, sm_eq] at h; cases h; exact ⟨rfl, rfl⟩
theorem mem_by {c o n : Nat} {l : Loc} : l ∈ by_ c o n ↔ ∃ p, l = sm c p ∧ o ≤ p ∧ p < o + n := by
  simp only [by_, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
  · rintro ⟨p, rfl, h1, h2⟩; exact ⟨p - o, by omega, by rw [Nat.add_sub_cancel' h1]⟩
theorem sm_mem {c c' p o n : Nat} : sm c p ∈ by_ c' o n ↔ c = c' ∧ o ≤ p ∧ p < o + n := by
  rw [mem_by]
  exact ⟨fun ⟨_, h, h1, h2⟩ => by obtain ⟨rfl, rfl⟩ := sm_inj h; exact ⟨rfl, h1, h2⟩, fun ⟨h, h1, h2⟩ => ⟨p, by rw [h], h1, h2⟩⟩
theorem by_inj {c c' o o' n n' : Nat} (hn : 0 < n) (h : by_ c o n = by_ c' o' n') : c = c' := by
  obtain ⟨p, hp, -⟩ := mem_by.1 (h ▸ mem_by.2 ⟨o, rfl, le_rfl, by omega⟩ : sm c o ∈ by_ c' o' n')
  exact (sm_inj hp).1
/-- What is no byte of a block's array is not the only place of a run of bytes. -/
theorem by_one {c o n : Nat} {z : Loc} (hz : ∀ c o, z ≠ sm c o) : by_ c o n ≠ [z] := fun h => by
  obtain ⟨_, h, -⟩ := mem_by.1 (h ▸ List.mem_singleton.2 rfl : z ∈ by_ c o n); exact hz _ _ h
theorem by_meet {c o n a b m : Nat} : by_ c o n ≠ [.meet a b full m] := by_one fun _ _ h => by rw [sm_eq] at h; cases h
theorem by_bar {c o n a : Nat} {b : Fin 16} : by_ c o n ≠ [.bar a b] := by_one fun _ _ h => by rw [sm_eq] at h; cases h

attribute [irreducible] by_

/-- The barriers of the ring of eight stages: a stage is full, or empty. -/
def fullAt (s : Nat) : Nat := 8 * s
def emptyAt (s : Nat) : Nat := 64 + 8 * s
/-- The barriers of the four accumulators: a tile's sums are there, or read. -/
def tfullAt (s : Nat) : Nat := 240 + 8 * s
def temptyAt (s : Nat) : Nat := 272 + 8 * s
/-- An answer has come, and all have read it (the latter in the cluster's first block). -/
def ansAt (s : Nat) : Nat := 208 + 8 * s
def backAt (s : Nat) : Nat := 224 + 8 * s
/-- The loading warp and the asking warp of the first block, turn by turn. -/
def goAt (s : Nat) : Nat := 304 + 8 * s
def askedAt (s : Nat) : Nat := 320 + 8 * s
/-- The other block of the pair is done. -/
def doneAt : Nat := 336
def ptrAt : Nat := 384
/-- An answer's 16 bytes; a store buffer's quarter; the columns' scales; a stage's rows and columns. -/
def respAt (s : Nat) : Nat := 352 + 16 * s
def bufAt (q : Nat) : Nat := 512 + 8192 * q
def scaleAt (i : Nat) : Nat := 33280 + 4 * i
def rowsAt (s : Nat) : Nat := 33792 + 16384 * s
def colsAt (s : Nat) : Nat := 164864 + 8192 * s

/-- The arrays that tiles are copied from and to: how a tile's row `q1` and number `q0` lie, `e` the byte of the number, in the packed tile, which is swizzled over 8 or 4 rows of 128 bytes, and in the array. -/
def Arr.elem : Arr → Nat | .out => 2 | .tokenScale | .weightScale => 4 | _ => 1
def Arr.box : Arr → Nat × Nat | .out => (32, 128) | _ => (128, 64)
def Arr.turn : Arr → Nat | .out => 4 | _ => 8
def Arr.spot (a : Arr) (q1 q0 e : Nat) : Nat :=
  let b := q1 * (a.box.1 * a.elem) + q0 * a.elem + e
  b ^^^ b / 128 % a.turn * 16
def Arr.wide (k : KLaunch) : Arr → Nat | .out => N k | _ => K k
def Arr.lines (k : KLaunch) : Arr → Nat | .out | .tokens => M k | .weight => N k | _ => 0

/-- The place in memory of byte `e` of number `q0` in row `q1` of the tile at column `x`, row `y` and slice `z`, if it lies in the array. -/
def Arr.at (k : KLaunch) (a : Arr) (x y z q1 q0 e : Nat) : Option Loc :=
  if x + q0 < a.wide k ∧ y + q1 < a.lines k ∧ z = 0 then k.allocLoc 1 (a.addr k + (a.elem * (a.wide k * (y + q1) + (x + q0)) + e)) else none

/-- A byte that the host wrote and that is not the result's. -/
def Given (k : KLaunch) (d : KDecoded) (l : Loc) : Prop := (∃ i o, l = .heap i o) ∧ (∃ n, k.init d l = .num n) ∧ ∀ j < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + j) ≠ some l
theorem given_sm {k : KLaunch} {d : KDecoded} {c o : Nat} {l : Loc} (h : Given k d l) : l ≠ sm c o := by obtain ⟨⟨_, _, rfl⟩, -⟩ := h; rw [sm_eq]; exact fun h => nomatch h

/-! ## Actions -/

inductive Act
  /-- The arrival at the cluster's barrier, or the wait. -/
  | clu (arr : Bool)
  /-- Lane 0 tells the warp's number. -/
  | shfl
  | elect
  | wbar
  /-- `bar.arrive` and `bar.sync` at a barrier of the block, for `n` threads. -/
  | barArr (id : Fin 16) (n : Nat)
  | barSync (id : Fin 16) (n : Nat)
  /-- A load of 32 columns of Tensor Memory, from the told base on. -/
  | tcld (a : Nat)
  | tcwait
  | alloc
  | relinquish
  | dealloc
  | init (o cnt : Nat)
  | fence (f : Fence)
  | wait (o : Nat) (odd : Bool) (rd : Rd) (s : Scope)
  /-- One look at a barrier of the block, whose answer nobody reads. -/
  | query (o : Nat) (odd : Bool) (s : Scope)
  /-- An arrival at a barrier of the block of rank `r`. -/
  | arrive (r o tx : Nat) (wr : Wr) (s : Scope)
  /-- The request for a square, into the answers' slot `s` of all four blocks. -/
  | ask (s : Nat)
  /-- The load of the `v`-th answer. -/
  | answer (s v : Nat)
  /-- Tiles into `o` of the blocks of the ranks `ds`, each told to the barrier `o'` of the block where it lands. -/
  | load (ds : List Nat) (o o' : Nat) (a : Arr) (x y z : Nat)
  /-- The quarter `q` of the store buffers, to column `x` and row `y`. -/
  | store (q x y z : Nat)
  | commitG
  | waitRead
  /-- The product of the `q`-th 32 numbers of stage `s` into the accumulator `a`. -/
  | mma (s a : Nat) (acc : Bool) (q : Nat)
  | commit (o : Nat) (ds : List Nat)
  /-- The base of Tensor Memory. -/
  | ptr
  /-- The scale of the thread's row, the `n`-th of the rows' scales; and that of its column, or of all columns, the `n`-th of the columns'. -/
  | row (n : Nat)
  | colOne (n : Nat)
  /-- A column's scale staged (`own`: the one just loaded; else whatever the thread has, for a column that is none), and four of them loaded. -/
  | stage (i : Nat) (own : Bool)
  | cols (i : Nat)
  /-- Eight results, the `i`-th eight columns of quarter `q`, to the thread's row of the buffer (`own`: the row is one of the result's; behind its end the text takes 0 for its scale). -/
  | put (o q i : Nat) (own : Bool)
  deriving DecidableEq

namespace Act
def isMeet : Act → Bool
  | .clu _ | .shfl | .elect | .wbar | .barArr .. | .barSync .. | .tcld _ | .tcwait | .alloc | .relinquish | .dealloc => true
  | _ => false

/-- Whether a meeting orders the lanes' memory. -/
def ord : Act → Bool | .wbar => true | _ => false
end Act

/-- What a thread was told and goes by: whether it is its warp's elected lane by the last election; the base of Tensor Memory; the scale of its row, the scales of the 32 columns at hand and the sums there; and how many of the plan's meetings it has missed, which happens only behind a wrong base. -/
structure St where
  fl : Bool := false
  ptr : Nat := 0
  scale : Nat := 0
  row : Nat := 0
  col : Nat → Nat := fun _ => 0
  sums : Nat → Nat := fun _ => 0
  slip : Nat := 0

/-- What a lane offers at a meeting that has the lanes agree: a barrier's number, an address and a size. -/
def Act.given (k : KLaunch) (c : Nat) (q : St) : Act → Option Nat
  | .barArr id _ | .barSync id _ => some id
  | .alloc => some (Nat.pair 512 (adr (rk k c) ptrAt))
  | .dealloc => some (Nat.pair 512 q.ptr)
  | .elect | .wbar | .tcwait | .relinquish => some 0
  | _ => none

/-! ## Records -/

/-- A meeting's two stages. -/
def met (c w m site arg : Nat) (ord : Bool) (told : Told) : List (List (Ev Loc)) :=
  [[.meet (.meet c w full m) ⟨site, arg⟩ told.ins, .acc ⟨[.meet c w full m], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none (told.own 0)⟩],
   [.acc ⟨[.meet c w full m], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) (told.own 1)⟩]]

/-- The cells of a lane's share of a Tensor Memory load at address `a`: 32 columns of its row. -/
def ldCells (c l a : Nat) : List Loc := (List.range 32).map fun j => .cell c (a / 2 ^ 16 + l) (a % 2 ^ 16 + j)

/-- The cells that a product writes in one block. -/
def accFp (c a : Nat) : Fp := ((List.range 128).flatMap fun r => (List.range 128).map fun q => (r, q)).map fun p => .cell c p.1 (128 * a + p.2)

theorem mem_acc {c a : Nat} {l : Loc} : l ∈ accFp c a ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * a + q) := by
  simp only [accFp, List.mem_map, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨_, ⟨r, hr, q, hq, rfl⟩, rfl⟩; exact ⟨r, hr, q, hq, rfl⟩
  · rintro ⟨r, hr, q, hq, rfl⟩; exact ⟨_, ⟨r, hr, q, hq, rfl⟩, rfl⟩

theorem acc_ne (c a : Nat) : accFp c a ≠ [] := fun e => by
  have := (mem_acc (c := c) (a := a) (l := .cell c 0 (128 * a + 0))).2 ⟨0, by decide, 0, by decide, rfl⟩
  rw [e] at this; cases this

/-- The reads of a product's unit: its block's rows, both blocks' columns, the accumulator if it adds. -/
def readList (A B0 B1 : Fp) (c a : Nat) (acc : Bool) : List (Fp × AsyncOperand) := (A, .src) :: [(B0, .src), (B1, .src)] ++ (if acc then [(accFp c a, .acc)] else [])

/-- The descriptors' upper half: rows of 128 bytes, eight of them 1,024 bytes apart, swizzled; the lower half names the place, and 65,502 beside it. -/
def hiDesc : Nat := 1073758272

/-- The product of 32 of the 128 numbers of stage `s`, the `q`-th 32. -/
def prodOf (s q a : Nat) (acc : Bool) : Mma :=
  { kind := .f8f6f4, aTmem := false, d := 128 * a, a := (67712 + 1024 * s + 2 * q) + 2 ^ 32 * hiDesc, b := (75904 + 512 * s + 2 * q) + 2 ^ 32 * hiDesc,
    dtype := 1, atype := 0, btype := 0, transA := false, transB := false, n := 128, m := 256, sat := false, accumulate := acc, masks := List.replicate 8 0, scales := none }

/-- What a product's unit does in block `c`, the `h`-th of its pair, the blocks `p0` and `p1`: its reads, by position, and its write, a number for each cell that is the model's where the model has one. -/
def MmaSum (c h p0 p1 s a : Nat) (acc : Bool) (q : Nat) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ (A B0 B1 : Fp) (vs : List Val) (ws : List Nat) (f : _), (prodOf s q a acc).arith Env.b300 = some f ∧
    U = ((readList A B0 B1 c a acc).zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ++ [⟨accFp c a, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩] ∧
    vs.length = (readList A B0 B1 c a acc).length ∧ ws.length = ((prodOf s q a acc).outs f vs 2 h).length ∧
    (∀ p ∈ ((prodOf s q a acc).outs f vs 2 h).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) ∧
    ((∀ l ∈ A, l ∈ by_ c (rowsAt s) 16384) ∧ (∀ l ∈ B0, l ∈ by_ p0 (colsAt s) 8192) ∧ ∀ l ∈ B1, l ∈ by_ p1 (colsAt s) 8192) ∧
    (∀ r < 128, ∀ i < 32, A[32 * r + i]? = some (sm c (rowsAt s + Arr.tokens.spot r (32 * q + i) 0))) ∧
    (∀ r < 64, ∀ i < 32, B0[32 * r + i]? = some (sm p0 (colsAt s + Arr.weight.spot r (32 * q + i) 0))) ∧
    ∀ r < 64, ∀ i < 32, B1[32 * r + i]? = some (sm p1 (colsAt s + Arr.weight.spot r (32 * q + i) 0))

/-- All cells of block `c`. -/
def cells (c : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 512).map fun q => .cell c r q
theorem mem_cells {c : Nat} {l : Loc} : l ∈ cells c ↔ ∃ r < 128, ∃ q < 512, l = .cell c r q := by
  unfold cells; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, q, hq, rfl⟩; exact ⟨r, hr, q, hq, rfl⟩
  · rintro ⟨r, hr, q, hq, rfl⟩; exact ⟨r, hr, q, hq, rfl⟩
/-- A wait for the byte through which a pair hands an address on, and a store to it. -/
def handWait (L : Nat) (c : Cmp) (v : Val) : List (Ev Loc) := [.acc ⟨[.hand L], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v⟩]
def handPut (L n : Nat) : List (Ev Loc) := [.acc ⟨[.hand L], .write (.strong .relaxed .cluster) n⟩]
/-- The lane that leads arrives again once the allocation is made, and each lane waits for it. -/
def allocAgain (c w m : Nat) (u : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none u⟩]
def allocLast (c w m : Nat) (v : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .read .weak (.wait (.reached 33)) v⟩]
def ptrPut (c n : Nat) : List (Ev Loc) := [.acc ⟨by_ c ptrAt 4, .write .weak n⟩]

attribute [irreducible] cells accFp

/-- `v` holds the results for two columns, from their sums `x`, their scales `b` and the row's scale `a`: the first in its low half. -/
def Two (x0 x1 a b0 b1 v : Nat) : Prop :=
  let times := AluOp.flt .mul Lachesis.Float.f32 1 .rn false false
  ∃ p0 q0 p1 q1, times.gives [b0, x0] p0 ∧ times.gives [a, p0] q0 ∧ times.gives [b1, x1] p1 ∧ times.gives [a, p1] q1 ∧
    (AluOp.fcvt (.flt Lachesis.Float.f32) Lachesis.Float.bf16 2 1 .rn false false false).gives [q1, q0] v

/-- The pair's first block, by rank; and its other block. -/
def lead (r : Nat) : Nat := r - r % 2
def mate (r : Nat) : Nat := if r % 2 = 0 then r + 1 else r - 1
/-- The word of the allocators of the pair that block `c` is in. -/
def pool (k : KLaunch) (c : Nat) : Loc := .alloc (bl k c (lead (rk k c))) 2

variable (k : KLaunch) (d : KDecoded)

/-- The unit of a tile's copy into block `c`: it reads bytes of the host's, writes the tile's place, zeros where the tile leaves its array, and arrives at the block's barrier `o'`. -/
def LoadUnit (c o o' : Nat) (a : Arr) (x y z : Nat) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ (s g f : Fp) (v u : Val), U = [⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩, .signal (mb c o') (.mb 0 (-(8192 : Nat))) u] ++ (if f = [] then [] else [⟨f, .write .weak 0⟩]) ∧
    (∀ l ∈ s, Given k d l) ∧ (∀ l, l ∈ g ∨ l ∈ f ↔ l ∈ by_ c o 8192) ∧ (∀ l ∈ g, l ∉ f) ∧ s.length = g.length ∧
    ∀ q1 < 64, ∀ q0 < 128, match a.at k x y z q1 q0 0 with
      | some l => ∃ p : Nat, s[p]? = some l ∧ g[p]? = some (sm c (o + a.spot q1 q0 0)) ∧ ∀ p', g[p']? = some (sm c (o + a.spot q1 q0 0)) → p' = p
      | none => sm c (o + a.spot q1 q0 0) ∈ f

/-- The bytes of a store buffer's quarter that lie in the result, each with its place there, in the copy's order. -/
def outPairs (c o x y z : Nat) : List (Loc × Loc) := (List.range 8192).filterMap fun u =>
  (Arr.out.at k x y z (u / 64) (u / 2 % 32) (u % 2)).map (sm c (o + Arr.out.spot (u / 64) (u / 2 % 32) (u % 2)), ·)

/-- The copy of a store buffer's quarter: what lies in the result goes there. All that make it make the same one. -/
def StoreUnit (c o x y z : Nat) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ v : Val, U = [⟨(outPairs k c o x y z).map (·.1), .read .weak (.feed .src) v⟩, ⟨(outPairs k c o x y z).map (·.2), .copy 0⟩]

theorem StoreUnit.bytes {c o x y z : Nat} {U : List (Access Loc Nat .unit)} (h : StoreUnit k c o x y z U) : ∃ (s g : Fp) (v : Val), U = [⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩] ∧ s.length = g.length ∧ (∀ l ∈ s, l ∈ by_ c o 8192) ∧
    ∀ l ∈ g, ∃ q1 < 128, ∃ q0 < 32, ∃ e < 2, Arr.out.at k x y z q1 q0 e = some l := by
  obtain ⟨v, rfl⟩ := h
  have mem {p : Loc × Loc} (h : p ∈ outPairs k c o x y z) : ∃ u < 8192, p.1 = sm c (o + Arr.out.spot (u / 64) (u / 2 % 32) (u % 2)) ∧ Arr.out.at k x y z (u / 64) (u / 2 % 32) (u % 2) = some p.2 := by
    obtain ⟨u, hu, h⟩ := List.mem_filterMap.1 h
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨u, List.mem_range.1 hu, rfl, hl⟩
  refine ⟨_, _, v, rfl, by simp, fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨u, hu, e, -⟩ := mem hp
    rw [e]
    refine mem_by.2 ⟨_, rfl, by omega, ?_⟩
    suffices Arr.out.spot (u / 64) (u / 2 % 32) (u % 2) < 8192 by omega
    change ((u / 64 * 64 + u / 2 % 32 * 2 + u % 2) ^^^ (u / 64 * 64 + u / 2 % 32 * 2 + u % 2) / 128 % 4 * 16) < 2 ^ 13
    exact Nat.xor_lt_two_pow (by omega) (by omega)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    obtain ⟨u, hu, -, h⟩ := mem hp
    exact ⟨_, by omega, _, Nat.mod_lt _ (by decide), _, Nat.mod_lt _ (by decide), h⟩

/-- What a line does behind a wrong base of Tensor Memory: nothing to the memory that threads share, and to no barrier. -/
def Loose (c w m : Nat) (r : Rec) : Prop :=
  (∀ st ∈ r.own, ∀ y ∈ st, (∃ a, y = .acc a ∧ ∀ l ∈ a.fp, l = .meet c w full m ∨ (∃ p q, l = .cell c p q) ∨ l = pool k c) ∨ (∃ o i, y = .meet (.meet c w full m) o i) ∨ y = .fail ∨ y = .issue .tcLd ∨ (∃ x s ws, y = .issue (.mma x s ws))) ∧
  ∀ u ∈ r.unit, ∀ a ∈ u, a.op.writes = true → ∀ l ∈ a.fp, ∃ c' p q, l = .cell c' p q

/-- `r` is a record of entry `a` at line `p` by lane `l` of warp `w` in block `c`, the thread having made `m` meetings and been told `q`; it has then made `m'` and been told `q'`. -/
inductive Did (c w l p m : Nat) : Act → St → Rec → Nat → St → Prop
  | arr {q told u} : Did c w l p m (.clu true) q ⟨met c w m p 0 false told ++ [[.acc ⟨[.cround (bl k c 0) 0], .rmw (.strong (.relaxed, .relaxed) .cluster) .rendezvousArrive none u⟩]], []⟩ (m + 1) q
  | come {q told u} : Did c w l p m (.clu false) q ⟨met c w m p 0 false told ++ [[.acc ⟨[.cround (bl k c 0) 0], .read (.strong .acquire .cluster) (.wait (.reached 1024)) u⟩]], []⟩ (m + 1) q
  | shfl {q told} : Did c w l p m .shfl q ⟨met c w m p w false told, []⟩ (m + 1) q
  | elect {q told} : Did c w l p m .elect q ⟨met c w m p 0 false told, []⟩ (m + 1) { q with fl := decide (l = chosen k c w) }
  | wbar {q told} : Did c w l p m .wbar q ⟨met c w m p 0 true told, []⟩ (m + 1) q
  | barArr {id n q told u} : Did c w l p m (.barArr id n) q ⟨met c w m p id false told ++ [[.acc ⟨[.bar c id], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none u⟩]], []⟩ (m + 1) q
  | barSync {id n q told u v} : Did c w l p m (.barSync id n) q ⟨met c w m p id false told ++ [[.acc ⟨[.bar c id], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none u⟩],
      [.acc ⟨[.bar c id], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]], []⟩ (m + 1) q
  | tcld {a q told sums} {vs : List Val} (h0 : q.ptr = 0) (hv : vs.length = 32) (hs : ∀ j x, vs[j]? = some (.num x) → sums j = x % 2 ^ 32) :
      Did c w l p m (.tcld a) q ⟨[.issue .tcLd] :: met c w m p a false told, [((ldCells c l a).zip vs).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩]⟩ (m + 1) { q with sums }
  | tcwait {q told} : Did c w l p m .tcwait q ⟨met c w m p 0 false told ++ [[.asyncWait (.tc false)]], []⟩ (m + 1) q
  | allocLane {q told v} (hl : l ≠ 0) : Did c w l p m .alloc q ⟨met c w m p (Nat.pair 512 (adr (rk k c) ptrAt)) false told ++ [allocLast c w m v], []⟩ (m + 1) q
  | allocEven {q told v0 u x v y y'} {b : Nat} {blk : Bool} (hl : l = 0) (hc : rk k c % 2 = 0) (hb : 32 * b % 2 ^ 32 = 0) (hf : (Cond.room 16).eval v0 = some true → v0.fits b 16) : Did c w l p m .alloc q ⟨met c w m p (Nat.pair 512 (adr (rk k c) ptrAt)) false told ++
      ([[.acc ⟨[pool k c], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v0⟩],
        [.acc ⟨cells c ++ cells (bl k c (rk k c + 1)), .rmw .weak (.alloc b 16) none u⟩], handWait c .eq y, handPut c (b + 1), ptrPut c (32 * b)] ++
        (if blk then [handWait c .eq y'] else []) ++ [allocAgain c w m x, allocLast c w m v]), []⟩ (m + 1) q
  | allocOdd {q told b x v y} (hl : l = 0) (hc : rk k c % 2 = 1) (hb : b = y.loaded 1 0 - 1) : Did c w l p m .alloc q ⟨met c w m p (Nat.pair 512 (adr (rk k c) ptrAt)) false told ++
      [handWait (bl k c (rk k c - 1)) .ne y, ptrPut c (32 * b), handPut (bl k c (rk k c - 1)) 0, allocAgain c w m x, allocLast c w m v], []⟩ (m + 1) q
  | relinquish {q told v x} {blk : Bool} : Did c w l p m .relinquish q ⟨met c w m p 0 false told ++ ((if l = 0 then [[.acc ⟨[pool k c], .rmw .weak (.relinquish (rk k c % 2)) none v⟩]] else []) ++
      if blk then [[.acc ⟨[pool k c], .read .weak (.wait (.relinquished (1 - rk k c % 2))) x⟩]] else []), []⟩ (m + 1) q
  | dealloc {q told v u x} {blk : Bool} (h0 : q.ptr = 0) : Did c w l p m .dealloc q ⟨met c w m p (Nat.pair 512 0) false told ++
      ((if l = 0 then [[.acc ⟨[pool k c], .rmw .weak (.dealloc (rk k c % 2) 0 16) none v⟩, .acc ⟨cells c, .rmw .weak (.dealloc (rk k c % 2) 0 16) none u⟩]] else []) ++
        if blk then [[.acc ⟨[pool k c], .read .weak (.wait (.freed (1 - rk k c % 2) 0 16)) x⟩]] else []), []⟩ (m + 1) q
  /-- A meeting whose checks fail: a mate offers another line, or another operand. The thread goes on, but for a barrier of the block, behind which it does nothing more (`does`). -/
  | bad {a q arg ins} {q' : St} (hs : a.isMeet) (hb : ∃ (j : Fin 32) (o : Offer), ins j = some o ∧ (o.site ≠ p ∨ a ≠ .elect ∧ a ≠ .shfl ∧ a ≠ .clu true ∧ a ≠ .clu false ∧ o.arg ≠ arg))
      (hg : ∀ o, a.given k c q = some o → arg = o) (h' : q' = { q with fl := q'.fl, sums := q'.sums }) (hn : ∀ x, a ≠ .tcld x) :
      Did c w l p m a q ⟨[[.meet (.meet c w full m) ⟨p, arg⟩ ins], [.fail]], []⟩ (m + 1) q'
  | badLd {a q ins} {q' : St} {vs : List Val} (h0 : q.ptr = 0) (hb : ∃ (j : Fin 32) (o : Offer), ins j = some o ∧ (o.site ≠ p ∨ o.arg ≠ a)) (hv : vs.length = 32) (h' : q' = { q with sums := q'.sums }) :
      Did c w l p m (.tcld a) q ⟨[.issue .tcLd] :: [[.meet (.meet c w full m) ⟨p, a⟩ ins], [.fail]], [((ldCells c l a).zip vs).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩]⟩ (m + 1) q'
  | loose {a q r m'} {q' : St} (hp : q.ptr ≠ 0) (ha : a = .dealloc ∨ (∃ x, a = .tcld x) ∨ ∃ s t b x, a = .mma s t b x) (h : Loose k c w m r) (hm : m' = m ∧ a.isMeet = false ∧ q'.slip = q.slip ∨ a.isMeet = true ∧ (m' = m + 1 ∧ q'.slip = q.slip ∨ m' = m ∧ q'.slip = q.slip + 1))
      (h' : q' = { q with sums := q'.sums, slip := q'.slip }) : Did c w l p m a q r m' q'
  | init {o cnt q} (n : MbCount) (hn : n.1 = cnt) : Did c w l p m (.init o cnt) q ⟨[[.acc ⟨mb c o, .fresh n⟩]], []⟩ m q
  | fence {f q} : Did c w l p m (.fence f) q ⟨[[.fence f]], []⟩ m q
  | wait {o odd rd s q v u} : Did c w l p m (.wait o odd rd s) q ⟨[[.acc ⟨mb c o, .read (.strong .relaxed s) (.test (.parity odd)) v⟩], [.acc ⟨mb c o, .read (.strong rd s) (.wait (.parity odd)) u⟩]], []⟩ m q
  | query {o odd s q v} : Did c w l p m (.query o odd s) q ⟨[[.acc ⟨mb c o, .read (.strong .relaxed s) (.test (.parity odd)) v⟩]], []⟩ m q
  | arrive {r o tx wr s q v} : Did c w l p m (.arrive r o tx wr s) q ⟨[[.acc ⟨mb (bl k c r) o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩]], []⟩ m q
  | ask {s q n} {u : Nat → Val} : Did c w l p m (.ask s) q ⟨[(List.range 4).map fun _ => .issue (.tryCancel n)], (List.range 4).map fun r => [⟨by_ (bl k c r) (respAt s) 16, .write .weak n⟩, .signal (mb (bl k c r) (ansAt s)) (.mb 0 (-16)) (u r)]⟩ m q
  | answer {s v q u} : Did c w l p m (.answer s v) q ⟨[[.acc ⟨by_ c (respAt s) 16, .read .weak .ret u⟩]], []⟩ m q
  | load {ds o o' a x y z q} {us : List (List (Access Loc Nat .unit))} (hl : us.length = ds.length) (hu : ∀ (i : Nat) r, ds[i]? = some r → ∃ U, us[i]? = some U ∧ LoadUnit k d (bl k c r) o o' a x y z U) :
      Did c w l p m (.load ds o o' a x y z) q ⟨[us.map fun _ => .issue .bulkMb], us⟩ m q
  | store {j x y z q U} (hu : StoreUnit k c (bufAt j) x y z U) : Did c w l p m (.store j x y z) q ⟨[[.issue .bulkGroup]], [U]⟩ m q
  | commitG {q} : Did c w l p m .commitG q ⟨[[.commitGroup true]], []⟩ m q
  | waitRead {q} : Did c w l p m .waitRead q ⟨[[.asyncWait (.groupRead 1)]], []⟩ m q
  | mma {s a acc j q u0 u1} (h0 : q.ptr = 0) (hv0 : MmaSum (bl k c (lead (rk k c))) 0 (bl k c (lead (rk k c))) (bl k c (lead (rk k c) + 1)) s a acc j u0)
      (hv1 : MmaSum (bl k c (lead (rk k c) + 1)) 1 (bl k c (lead (rk k c))) (bl k c (lead (rk k c) + 1)) s a acc j u1) :
      Did c w l p m (.mma s a acc j) q ⟨[[.issue (.mma (128 * a) (256, 128)), .issue (.mma (128 * a) (256, 128))]], [u0, u1]⟩ m q
  | commit {o ds q} {u : Nat → Val} : Did c w l p m (.commit o ds) q ⟨[ds.map fun _ => .issue .commit], ds.zipIdx.map fun (r, i) => [.signal (mb (bl k c r) o) (.mb 1 0) (u i)]⟩ m q
  | ptr {q v} {q' : St} (hq : q' = { q with ptr := q'.ptr }) (hv : ∀ x, v = .num x → q'.ptr = x % 2 ^ 32) : Did c w l p m .ptr q ⟨[[.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩]], []⟩ m q'
  | row {n q v} {q' : St} (hf : gl k (Arr.tokenScale.addr k + 4 * n) 4 ≠ [] ∧ ∀ l ∈ gl k (Arr.tokenScale.addr k + 4 * n) 4, Given k d l) (hq : q' = { q with row := q'.row }) (hv : ∀ x, v = .num x → q'.row = x % 2 ^ 32) : Did c w l p m (.row n) q ⟨[[.acc ⟨gl k (Arr.tokenScale.addr k + 4 * n) 4, .read .weak .ret v⟩]], []⟩ m q'
  | colOne {n q v} {q' : St} (hf : gl k (Arr.weightScale.addr k + 4 * n) 4 ≠ [] ∧ ∀ l ∈ gl k (Arr.weightScale.addr k + 4 * n) 4, Given k d l) (hq : q' = { q with scale := q'.scale, col := fun _ => q'.scale }) (hv : ∀ x, v = .num x → q'.scale = x % 2 ^ 32) : Did c w l p m (.colOne n) q ⟨[[.acc ⟨gl k (Arr.weightScale.addr k + 4 * n) 4, .read .weak .ret v⟩]], []⟩ m q'
  | stage {i own q n} (hn : own = true → n = q.scale % 2 ^ 32) : Did c w l p m (.stage i own) q ⟨[[.acc ⟨by_ c (scaleAt i) 4, .write .weak n⟩]], []⟩ m q
  | cols {i q} {q' : St} {vs : List Val} (hl : vs.length = 4) (hq : q' = { q with col := q'.col }) (ho : ∀ j, j / 4 ≠ i % 8 → q'.col j = q.col j) (hv : ∀ j < 4, ∀ x, vs[j]? = some (.num x) → q'.col (4 * (i % 8) + j) = x % 2 ^ 32) :
      Did c w l p m (.cols i) q ⟨[((List.range 4).zip vs).map fun (j, v) => .acc ⟨by_ c (scaleAt (4 * i + j)) 4, .read .weak .ret v⟩], []⟩ m q'
  | put {o j i own q r} {vs : List Nat} (hl : vs.length = 4) (hr : own = true → r = q.row) (hv : ∀ x < 4, ∀ v, vs[x]? = some v → ∃ u, Two (q.sums (8 * i + 2 * x)) (q.sums (8 * i + 2 * x + 1)) r (q.col (8 * i + 2 * x)) (q.col (8 * i + 2 * x + 1)) u ∧ v = u % 2 ^ 32) :
      Did c w l p m (.put o j i own) q ⟨[((List.range 4).zip vs).map fun (x, v) => .acc ⟨by_ c (o + 4 * x) 4, .write .weak v⟩], []⟩ m q

/-- Only a request's record cancels. -/
theorem Did.cancels {k : KLaunch} {d : KDecoded} {b w l pl m m' n : Nat} {x : Act} {q q' : St} {r : Rec} (h : Did k d b w l pl m x q r m' q') (h0 : q.ptr = 0) {st : List (Ev Loc)} (hst : st ∈ r.own) (hy : Ev.issue (.tryCancel n) ∈ st) : ∃ s, x = .ask s := by
  cases h
  case ask s n z => exact ⟨s, rfl⟩
  case loose => contradiction
  all_goals
    refine ((?_ : ∀ st ∈ _, ∀ y ∈ st, y ≠ Ev.issue (.tryCancel n)) st hst _ hy rfl).elim
    clear hst hy
    simp [met, allocLast, handWait, handPut, ptrPut, allocAgain, or_imp, forall_and]

/-! ## Records that no other thread minds -/

/-- A read of bytes that the host gave and nobody writes, or the exit; a line may read up to four fields of the parameter at once. -/
def QuietEv : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ((∀ l ∈ fp, ∃ j, l = .byte par.name none j) ∨ ∀ l ∈ fp, Given k d l)
  | .exit => True
  | _ => False

def Quiet (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ st, r.own = [st] ∧ ∀ x ∈ st, QuietEv k d x)

/-- What the record read of the parameter is what the host gave. -/
def Heard (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → (∀ l ∈ fp, ∃ j, l = .byte par.name none j) →
  ∀ a, (∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) → ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length

end Lachesis.GemmListener
