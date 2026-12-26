import Kernels.FA4Causal.Host

/-! # What a thread does

`Act` is one action of a thread that others may mind: a meeting, a barrier, a copy, an access. `Did` says which records are the action's, whatever its reads return; `Right`, when all that met there offered what the plan has them offer.
-/

namespace Lachesis.FA4Causal
open Front

abbrev Fp := List Loc
abbrev Rec := StepOut Loc

/-! ## Places in shared memory -/

/-- `n` bytes of block `c` from `o` on. -/
def by_ (c o n : Nat) : Fp := (List.range n).map fun j => sm c (o + j)
/-- The barrier at `o`. -/
abbrev mb (c o : Nat) : Fp := by_ c o 8

theorem mem_by {c o n : Nat} {l : Loc} : l ∈ by_ c o n ↔ ∃ p, l = sm c p ∧ o ≤ p ∧ p < o + n := by
  simp only [by_, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
  · rintro ⟨p, rfl, h1, h2⟩; exact ⟨p - o, by omega, by rw [Nat.add_sub_cancel' h1]⟩

/-- The barriers. A half `u` is 128 of the tile's 256 rows, a stage `s` one of three for keys and values: the queries of a half are there, are used; a stage is filled, is used; a half's scores are there, its probabilities (and its sums are free), their last quarter, its sums are done; its words are read; its rows of the output are laid out, are sent; an answer of the scheduler is there, is read. -/
def qFull (u : Nat) : Nat := 8 * u
def qUsed (u : Nat) : Nat := 16 + 8 * u
def kFull (s : Nat) : Nat := 32 + 8 * s
def kUsed (s : Nat) : Nat := 56 + 8 * s
def scored (u : Nat) : Nat := 80 + 8 * u
def ready (u : Nat) : Nat := 96 + 8 * u
def tail_ (u : Nat) : Nat := 112 + 8 * u
def summed (u : Nat) : Nat := 144 + 8 * u
def heeded (u : Nat) : Nat := 192 + 8 * u
def laid (u : Nat) : Nat := 208 + 8 * u
def sent (u : Nat) : Nat := 224 + 8 * u
def answered : Nat := 2336
def noted : Nat := 2344
/-- The words: the handle of Tensor Memory, a row's scale or sum, its maximum, the scheduler's answer. -/
def handleAt : Nat := 280
def scaleAt (u r : Nat) : Nat := 284 + 4 * (128 * u + r)
def maxAt (u r : Nat) : Nat := 1308 + 4 * (128 * u + r)
def answerAt : Nat := 2352
/-- The staging: rows of the output, queries, keys or values. Each is two tiles of 64 columns, 16 KiB each. -/
def outAt_ (u : Nat) : Nat := 3072 + 32768 * u
def qAt (u : Nat) : Nat := 68608 + 32768 * u
def kAt (s : Nat) : Nat := 134144 + 32768 * s

/-- Where byte `y` of row `r`, column `e` lies in a tile of 128 rows by 64 columns: row by row, swizzled within 128 bytes. -/
def spot (r e y : Nat) : Nat := let b := 128 * r + 2 * e + y; b ^^^ r % 8 * 16
/-- The same in the two tiles of a stage at `o`, a row having 128 columns. -/
def spot2 (o r e y : Nat) : Nat := o + 16384 * (e / 64) + spot r (e % 64) y

/-! ## Cells of Tensor Memory: scores and probabilities in columns 0 to 255, sums in 256 to 511, 128 to a half -/

/-- 128 rows of 128 columns from column `a` on. -/
def plate (c a : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 128).map fun n => .cell c r (a + n)
/-- What the `i`-th of eight products reads: 16 columns of the queries or keys of the stage at `o`, for each of 128 rows; -/
def rowsOf (c o i : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 16).flatMap fun e => (List.range 2).map fun y => sm c (spot2 o r (16 * i + e) y)
/-- 16 rows of the values, for each of 128 columns; -/
def colsOf (c o i : Nat) : Fp := (List.range 128).flatMap fun n => (List.range 16).flatMap fun e => (List.range 2).map fun y => sm c (spot2 o (16 * i + e) n y)
/-- 16 probabilities, two to a cell, of each of 128 rows. -/
def probOf (c u i : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 8).map fun j => .cell c r (64 + 128 * u + 8 * i + j)
/-- The product's shape: 128 rows by 128 columns, 16 numbers of bf16 at a time. -/
def prodOf (tmem : Bool) (acc : Bool) : Mma :=
  { kind := .f16, aTmem := tmem, d := 0, a := 0, b := 0, dtype := 1, atype := 1, btype := 1, transA := false, transB := tmem, n := 128, m := 128, sat := false, accumulate := acc, masks := [], scales := none }

/-- A product: it reads `A` and `B`, the sums if it adds, and writes them. The numbers it writes are the model's where the model has one. -/
def Product (c a : Nat) (A B : Fp) (tmem acc : Bool) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ (vA vB vC : Val) (ws : List Nat) (f : _), (prodOf tmem acc).arith Env.b300 = some f ∧
    U = [⟨A, .read .weak (.feed (if tmem then .tmem else .src)) vA⟩, ⟨B, .read .weak (.feed .src) vB⟩] ++ (if acc then [⟨plate c a, .read .weak (.feed .acc) vC⟩] else []) ++
      [⟨plate c a, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩] ∧
    ws.length = 128 * 128 ∧ let outs := (prodOf tmem acc).outs f ([vA, vB] ++ if acc then [vC] else []) 1 0
    outs.length = 128 * 128 ∧ ∀ p ∈ outs.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)

/-! ## The host's memory -/

/-- Byte `y` of row `r`, column `e` of an input, for head `h` of sequence `b`, if there is such a row and column. -/
def Src_ (k : KLaunch) (q : Call) (x : Input) (h b : Nat) (r : Int) (e y : Nat) (l : Loc) : Prop :=
  0 ≤ r ∧ r < q.rows x ∧ e < q.cols x ∧ y < 2 ∧ k.allocLoc 1 (q.rowAt x r.toNat h b + 2 * e + y) = some l
/-- The output's. -/
def outB (q : Call) (h b r e y : Nat) : Nat := q.out + 2 * (((b * q.queries + r) * q.heads + h) * q.dimV + e) + y
def Dst (k : KLaunch) (q : Call) (h b r e y : Nat) (l : Loc) : Prop := r < q.queries ∧ e < q.dimV ∧ y < 2 ∧ k.allocLoc 1 (outB q h b r e y) = some l

/-! ## Actions -/

inductive Act
  | shfl (site : Nat) (a : Nat → Nat) (src : Fin 32)
  /-- An election: the launch says who. -/
  | elect (site : Nat)
  /-- The block's barrier `b` of `n` threads (0: of all 512): an arrival, and the wait unless it is `bar.arrive`. -/
  | bar (site : Nat) (b : Fin 16) (n : Nat) (waits : Bool)
  | wbar (site : Nat)
  | regs (site : Nat)
  /-- Has any lane a scale below 1? The answer. -/
  | vote (site : Nat) (hot : Bool)
  | alloc (site : Nat)
  | relinq (site : Nat)
  | dealloc (site : Nat)
  /-- `n` numbers of the lane's row, from column `a` on. -/
  | tcld (site a n : Nat)
  | tcst (site a n : Nat)
  | tcwait (site : Nat) (st : Bool)
  | init (o cnt : Nat)
  | fence (f : Fence)
  | wait (o : Nat) (odd : Bool)
  | arrive (o tx : Nat)
  /-- A tile of an input to `o`, told to the barrier `o'`: from its column and row, of head `h` of sequence `b`. -/
  | load (o o' : Nat) (x : Input) (col : Nat) (row : Int) (h b : Nat)
  /-- A tile of the output from `o`. -/
  | store (o col row h b : Nat)
  | commitG
  | waitRead (n : Nat)
  /-- The `i`-th product of the queries of half `u` with the keys in stage `s`; of the probabilities of half `u` with the values in stage `s`. -/
  | scores (u s i : Nat)
  | sums (u s i : Nat) (acc : Bool)
  | commit (o : Nat)
  /-- A request to the scheduler; the answer `r`. -/
  | ask
  | told (r : Nat)
  | handle
  | ld (o : Nat → Nat)
  | st (o : Nat → Nat)
  | stv (o : Nat → Nat)
  /-- A log-sum-exp, of row `r` of head `h` of sequence `b`. -/
  | stl (h b r : Nat)

namespace Act
/-- The line of a meeting. -/
def site : Act → Option Nat
  | .shfl p .. | .elect p | .bar p .. | .wbar p | .regs p | .vote p _ | .alloc p | .relinq p | .dealloc p | .tcld p .. | .tcst p .. | .tcwait p _ => some p
  | _ => none
def meets (a : Act) : Nat := if a.site.isSome then 1 else 0
/-- Whether a meeting orders the lanes' memory. -/
def ord : Act → Bool | .wbar _ => true | _ => false

/-- The address in Tensor Memory of column `a` of warp `w`'s rows. -/
def tcAdr (w a : Nat) : Nat := 2 ^ 21 * (w % 4) + a

/-- What lane `q` of warp `w` offers. -/
def off (w : Nat) : Act → Nat → Option Nat
  | .shfl _ a _, q => some (a q)
  | .bar _ b .., _ => some b.val
  | .tcld _ a _, _ | .tcst _ a _, _ => some (tcAdr w a)
  | .alloc _, _ => some (Nat.pair 512 (adr handleAt))
  | .dealloc _, _ => some (Nat.pair 512 0)
  | .relinq _, _ | .elect _, _ => some 0
  | _, _ => none

/-- What the offers must say for the plan to hold beyond each lane's own: how a vote went. -/
def Says : Act → Offers → Prop
  | .vote _ hot, ins => (voteOf .ballot ins ≠ 0) ↔ hot = true
  | _, _ => True
end Act

/-! ## Records -/

/-- A meeting's two stages. -/
def met (c w m site arg : Nat) (ord : Bool) (told : Told) : List (List (Ev Loc)) :=
  [[.meet (.meet c w full m) ⟨site, arg⟩ told.ins, .acc ⟨[.meet c w full m], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none (told.own 0)⟩],
   [.acc ⟨[.meet c w full m], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) (told.own 1)⟩]]

/-- The cells of a lane's row, `n` from column `a` on. -/
def rowCells (c w l a n : Nat) : List Loc := (List.range n).map fun j => .cell c (32 * (w % 4) + l) (a + j)

/-- All cells of block `c`. -/
def cells (c : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 512).map fun n => .cell c r n
/-- The lane that leads arrives again once Tensor Memory is allocated, and each lane waits for it. -/
def allocAgain (c w m : Nat) (u : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none u⟩]
def allocLast (c w m : Nat) (v : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .read .weak (.wait (.reached 33)) v⟩]

variable (k : KLaunch) (d : KDecoded) (q : Call)

/-- A tile that a copy brings: `s` are bytes of the input, which the host gave, `g` where they go, `z` where zeros go since the tile reaches over the input's end. -/
structure Moved (c o : Nat) (x : Input) (col : Nat) (row : Int) (h b : Nat) (s g z : Fp) : Prop where
  source : ∀ l ∈ s, ∃ (r : Int) (e y : Nat), Src_ k q x h b r e y l
  whole : ∀ l, (l ∈ g ∨ l ∈ z) ↔ l ∈ by_ c o 16384
  apart : ∀ l ∈ g, l ∉ z
  inside : ∀ (r e y : Nat), r < 128 → e < 64 → y < 2 → ∀ l, Src_ k q x h b (row + r) (col + e) y l → ∃ p : Nat, s[p]? = some l ∧ g[p]? = some (sm c (o + spot r e y))
  outside : ∀ (r e y : Nat), r < 128 → e < 64 → y < 2 → ¬(0 ≤ row + r ∧ row + r < q.rows x ∧ col + e < q.cols x) → sm c (o + spot r e y) ∈ z

/-- The bytes of a tile in order, each by row, column and which of a number's two. -/
def idx : List (Nat × Nat × Nat) := (List.range 128).flatMap fun r => (List.range 64).flatMap fun e => (List.range 2).map fun y => (r, e, y)
/-- A tile that a copy stores: `s` in the staging, `g` in the output, each byte there once. -/
structure Laid (c o col row h b : Nat) (s g : Fp) : Prop where
  source : ∀ l ∈ s, l ∈ by_ c o 16384
  place : ∀ l, l ∈ g ↔ ∃ r e y : Nat, r < 128 ∧ e < 64 ∧ y < 2 ∧ Dst k q h b (row + r) (col + e) y l
  length : s.length = g.length
  at_ : ∀ (r e y : Nat), r < 128 → e < 64 → y < 2 → ∀ l, Dst k q h b (row + r) (col + e) y l → ∃ p : Nat, g[p]? = some l ∧ s[p]? = some (sm c (o + spot r e y))
  nodup : g.Nodup
  /-- Which list it is: every lane that stores the tile has the same. -/
  fixed : let J := idx.filter fun i => decide (row + i.1 < q.queries ∧ col + i.2.1 < q.dimV); s = J.map (fun i => sm c (o + spot i.1 i.2.1 i.2.2)) ∧ g.map some = J.map fun i => k.allocLoc 1 (outB q h b (row + i.1) (col + i.2.1) i.2.2)

/-- `r` is a record of action `a` by lane `l` of warp `w` in block `c`, which has made `m` meetings. -/
inductive Did (c w l m : Nat) : Act → Rec → Prop
  | shfl {site a src told} : Did c w l m (.shfl site a src) ⟨met c w m site (a l) false told, []⟩
  | elect {site told} : Did c w l m (.elect site) ⟨met c w m site 0 false told, []⟩
  | bar {site b n waits told u v} : Did c w l m (.bar site b n waits) ⟨met c w m site b.val false told ++ [[.acc ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none u⟩]] ++
      (if waits then [[.acc ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] else []), []⟩
  | wbar {site told} : Did c w l m (.wbar site) ⟨met c w m site 0 true told, []⟩
  | regs {site told v} : Did c w l m (.regs site) ⟨met c w m site 0 false told ++ [[.acc ⟨[.wg c (w / 4)], .rmw .weak (.wg site (32 * (w % 4) + l) (2 ^ 128 - 1)) none v⟩]], []⟩
  | vote {site hot arg told} : Did c w l m (.vote site hot) ⟨met c w m site arg false told, []⟩
  | allocLane {site told v} (hl : l ≠ 0) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr handleAt)) false told ++ [allocLast c w m v], []⟩
  | allocLead {site told v0 u x v} {b : Nat} (hl : l = 0) (hb : 32 * b % 2 ^ 32 = 0) (hf : (Cond.room 16).eval v0 = some true → v0.fits b 16 = true) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr handleAt)) false told ++
      [[.acc ⟨[.alloc c 1], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v0⟩], [.acc ⟨cells c, .rmw .weak (.alloc b 16) none u⟩],
        [.acc ⟨by_ c handleAt 4, .write .weak (32 * b)⟩], allocAgain c w m x, allocLast c w m v], []⟩
  | relinq {site told v} : Did c w l m (.relinq site) ⟨met c w m site 0 false told ++ (if l = 0 then [[.acc ⟨[.alloc c 1], .rmw .weak (.relinquish 0) none v⟩]] else []), []⟩
  | dealloc {site told v u} : Did c w l m (.dealloc site) ⟨met c w m site (Nat.pair 512 0) false told ++
      (if l = 0 then [[.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩, .acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none u⟩]] else []), []⟩
  | tcld {site a n told} {vs : List Val} (hv : vs.length = n) : Did c w l m (.tcld site a n) ⟨[.issue .tcLd] :: met c w m site (Act.tcAdr w a) false told, [((rowCells c w l a n).zip vs).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩]⟩
  | tcst {site a n told} {vs : List Nat} (hv : vs.length = n) : Did c w l m (.tcst site a n) ⟨[.issue .tcSt] :: met c w m site (Act.tcAdr w a) false told, [((rowCells c w l a n).zip vs).map fun (x, v) => ⟨[x], .write .weak v⟩]⟩
  | tcwait {site st told} : Did c w l m (.tcwait site st) ⟨met c w m site 0 false told ++ [[.asyncWait (.tc st)]], []⟩
  | init {o cnt} (n : MbCount) (hn : n.1 = cnt) : Did c w l m (.init o cnt) ⟨[[.acc ⟨mb c o, .fresh n⟩]], []⟩
  | fence {f} : Did c w l m (.fence f) ⟨[[.fence f]], []⟩
  | wait {o odd v u} : Did c w l m (.wait o odd) ⟨[[.acc ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity odd)) v⟩], [.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity odd)) u⟩]], []⟩
  | arrive {o tx v} : Did c w l m (.arrive o tx) ⟨[[.acc ⟨mb c o, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 (tx : Nat)) (some .ret) v⟩]], []⟩
  | load {o o' x col row h b v u} {s g z : Fp} (hm : Moved k q c o x col row h b s g z) :
      Did c w l m (.load o o' x col row h b) ⟨[[.issue .bulkMb]], [[⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩, .signal (mb c o') (.mb 0 (-16384)) u] ++ if z.isEmpty then [] else [⟨z, .write .weak 0⟩]]⟩
  | store {o col row h b v} {s g : Fp} (hm : Laid k q c o col row h b s g) : Did c w l m (.store o col row h b) ⟨[[.issue .bulkGroup]], [[⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩]]⟩
  | commitG : Did c w l m .commitG ⟨[[.commitGroup true]], []⟩
  | waitRead {n} : Did c w l m (.waitRead n) ⟨[[.asyncWait (.groupRead n)]], []⟩
  | scores {u s i U} (hU : Product c (128 * u) (rowsOf c (qAt u) i) (rowsOf c (kAt s) i) false (decide (i ≠ 0)) U) : Did c w l m (.scores u s i) ⟨[[.issue (.mma (128 * u) (128, 128))]], [U]⟩
  | sums {u s i acc U} (hU : Product c (256 + 128 * u) (probOf c u i) (colsOf c (kAt s) i) true acc U) : Did c w l m (.sums u s i acc) ⟨[[.issue (.mma (256 + 128 * u) (128, 128))]], [U]⟩
  | commit {o u} : Did c w l m (.commit o) ⟨[[.issue .commit]], [[.signal (mb c o) (.mb 1 0) u]]⟩
  | ask {r u} : Did c w l m .ask ⟨[[.issue (.tryCancel r)]], [[⟨by_ c answerAt 16, .write .weak r⟩, .signal (mb c answered) (.mb 0 (-16)) u]]⟩
  | told {r v v'} : Did c w l m (.told r) ⟨[[.acc ⟨by_ c answerAt 8, .read .weak .ret v⟩, .acc ⟨by_ c (answerAt + 8) 8, .read .weak .ret v'⟩]], []⟩
  | handle {v} : Did c w l m .handle ⟨[[.acc ⟨by_ c handleAt 4, .read .weak .ret v⟩]], []⟩
  | ld {o v} : Did c w l m (.ld o) ⟨[[.acc ⟨by_ c (o l) 4, .read .weak .ret v⟩]], []⟩
  | st {o} {v : Nat} : Did c w l m (.st o) ⟨[[.acc ⟨by_ c (o l) 4, .write .weak v⟩]], []⟩
  | stv {o} {vs : List Nat} (hv : vs.length = 4) : Did c w l m (.stv o) ⟨[((List.range 4).zip vs).map fun (i, v) => .acc ⟨by_ c (o l + 4 * i) 4, .write .weak v⟩], []⟩
  | stl {h b r} {v : Nat} {g : Fp} (hg : g.length = 4 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (q.lse + 4 * ((b * q.heads + h) * q.queries + r) + j) = some l) :
      Did c w l m (.stl h b r) ⟨[[.acc ⟨g, .write .weak v⟩]], []⟩

/-- All offers that a meeting heard are as the plan has them. -/
def Fine (w : Nat) (a : Act) (ins : Offers) : Prop := (∀ (i : Fin 32) (o' : Offer), ins i = some o' → a.site = some o'.site ∧ ∀ v ∈ a.off w i, o'.arg = v) ∧ a.Says ins
/-- A load or store of Tensor Memory, whose unit is there whatever its meeting heard. -/
def Act.issues : Act → Option (AsyncOp × Nat × Nat) | .tcld _ a n => some (.tcLd, a, n) | .tcst _ a n => some (.tcSt, a, n) | _ => none

/-- What a record of action `a` is whatever was heard at its meeting: of a meeting, that the lane came there with its offer; of any other action, all. -/
inductive Shape (c w l m : Nat) (a : Act) : Rec → Prop
  | plain {r} (hs : a.site = none) (h : Did k q c w l m a r) : Shape c w l m a r
  | bad {site arg ins} (hs : a.site = some site) (ha : ∀ v ∈ a.off w l, arg = v) (hb : ¬Fine w a ins) (hn : a.issues = none) : Shape c w l m a ⟨[[.meet (.meet c w full m) ⟨site, arg⟩ ins], [.fail]], []⟩
  | met {site arg told rest} (hs : a.site = some site) (ha : ∀ v ∈ a.off w l, arg = v) (hn : a.issues = none) : Shape c w l m a ⟨met c w m site arg a.ord told ++ rest, []⟩
  | tcBad {site op x n ins} {u : List (Access Loc Nat .unit)} (hs : a.site = some site) (e : a.issues = some (op, x, n)) (hb : ¬Fine w a ins) (hu : u.flatMap (·.fp) = rowCells c w l x n) :
      Shape c w l m a ⟨[.issue op] :: [[.meet (.meet c w full m) ⟨site, Act.tcAdr w x⟩ ins], [.fail]], [u]⟩
  | tc {site op x n told} {u : List (Access Loc Nat .unit)} (hs : a.site = some site) (e : a.issues = some (op, x, n)) (hu : u.flatMap (·.fp) = rowCells c w l x n) :
      Shape c w l m a ⟨[.issue op] :: FA4Causal.met c w m site (Act.tcAdr w x) false told, [u]⟩

/-- All that met there came to the same line and offered what the plan says, and a vote went as it says. -/
def Right (c w m : Nat) (a : Act) (r : Rec) : Prop :=
  ∀ st ∈ r.own, ∀ o ins, Ev.meet (.meet c w full m) o ins ∈ st → (∀ i : Fin 32, ∃ o', ins i = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off w i, o'.arg = v) ∧ a.Says ins

/-! ## What a thread is told by memory -/

/-- What the record loaded of an answer is `r`, of the handle is 0. -/
def Heeds (a : Act) (r : Rec) : Prop := match a with
  | .told n => ∀ (j : Nat) fp v, (r.own[0]?).bind (·[j]?) = some (.acc ⟨fp, .read .weak .ret v⟩) → ∃ x, v = .num x ∧ x % 2 ^ 64 = n / 2 ^ (64 * j) % 2 ^ 64
  | .handle => ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → ∃ x, v = .num x ∧ x % 2 ^ 32 = 0
  | _ => True

/-- A byte that the host gave and nobody writes: a parameter's. -/
def Fixed (l : Loc) : Prop := ∃ v ∈ pars, ∃ j < v.size, l = .byte v.name none j

/-- A read of fixed bytes, or the exit. -/
def QuietEv : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ∀ l ∈ fp, Fixed l
  | .exit => True
  | _ => False
def Quiet (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ st, r.own = [st] ∧ ∀ x ∈ st, QuietEv x)

/-- What the record read of fixed bytes is what the host gave. -/
def Heard (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → (∀ l ∈ fp, Fixed l) →
  ∀ a, (∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) → ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length

attribute [irreducible] by_ cells plate rowsOf colsOf probOf

end Lachesis.FA4Causal
