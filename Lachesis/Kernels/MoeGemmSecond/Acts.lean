import Kernels.MoeGemmSecond.Host
import Kernels.MoeGemmSecond.Results

/-! # What a thread does

`Act` is one action of a thread that others may mind: a meeting, a barrier, a copy, an access. `Did` says which records are the action's, whatever its reads return; `Right`, when all that met there offered what the plan has them offer.
-/

namespace Lachesis.MoeGemmSecond
open Front

abbrev Fp := List Loc
abbrev Rec := StepOut Loc

/-! ## Places -/

/-- `n` bytes of block `c` from `o` on. -/
def by_ (c o n : Nat) : Fp := (List.range n).map fun j => sm c (o + j)
/-- The barrier at `o`. -/
abbrev mb (c o : Nat) : Fp := by_ c o 8

theorem mem_by {c o n : Nat} {l : Loc} : l ∈ by_ c o n ↔ ∃ p, l = sm c p ∧ o ≤ p ∧ p < o + n := by
  simp only [by_, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨_, rfl, by omega, by omega⟩
  · rintro ⟨p, rfl, h1, h2⟩; exact ⟨p - o, by omega, by rw [Nat.add_sub_cancel' h1]⟩

attribute [irreducible] by_

/-- Stage `s`'s tokens and weights, and its scales. -/
def tokAt (s : Nat) : Nat := 8192 + 8192 * s
def wtAt (s : Nat) : Nat := 73728 + 16384 * s
def sfaAt (s : Nat) : Nat := 204800 + 512 * s
def sfbAt (s : Nat) : Nat := 208896 + 512 * s
/-- The barriers. -/
def fullAt (s : Nat) : Nat := 212992 + 8 * s
def sfAt (s : Nat) : Nat := 213056 + 8 * s
def emptyAt (s : Nat) : Nat := 213120 + 8 * s
def tfullAt (a : Nat) : Nat := 213184 + 8 * a
def temptyAt (a : Nat) : Nat := 213200 + 8 * a
def ptrAt : Nat := 213232

/-- A source byte in a host allocation disjoint from the output. Padding can be unwritten. -/
def Given (k : KLaunch) (d : KDecoded) (l : Loc) : Prop := (∃ i o, l = .heap i o) ∧ ((∃ n, k.init d l = .num n) ∨ k.init d l = .leftover) ∧ ∀ j < Mat.out.size k, k.allocLoc 1 (Mat.out.base k + j) ≠ some l

/-- The bytes of the output that one store writes: 64 numbers of each of 16 rows. -/
def OutBox (k : KLaunch) (x y : Nat) (l : Loc) : Prop :=
  ∃ i < 16, ∃ j < 128, k.allocLoc 1 (Mat.out.base k + (y + i) * 14336 + 2 * x + j) = some l

/-- Where a byte of a tile's row `q1` and element `q0` lies in the packed tile: row by row, swizzled within 128 bytes as the map says. -/
def Mat.spot (a : Mat) (q1 q0 e : Nat) : Nat := let b := q1 * (a.box.1 * a.elem) + q0 * a.elem + e; b ^^^ b / 128 % (a.box.2.2 / 16) * 16

/-- The tile at column `x` and row `y` of a matrix, at `o` in block `c`: each byte has one position in the list `g` of the matrix's places and the list `s` of the block's. -/
def Moved (k : KLaunch) (a : Mat) (x y c o : Nat) (g s : Fp) : Prop :=
  ∀ q1 < a.box.2.1, ∀ q0 < a.box.1, ∀ e < a.elem, ∃ (p : Nat) (l : Loc), g[p]? = some l ∧ s[p]? = some (sm c (o + a.spot q1 q0 e)) ∧ k.allocLoc 1 (a.addr k (y + q1) (x + q0) e) = some l

/-! ## Actions -/

/-- Barrier 8 joins the 128 storing lanes. Barrier 0 joins the entire block, with count omitted. -/
def barId (eight : Bool) : BarId := if eight then 8 else 0
def barCount (eight : Bool) : Nat := if eight then 128 else 0
def barSize (eight : Bool) : Nat := if eight then 128 else 256

inductive Act
  /-- An arrival at the pair's barrier (`some`) or the wait, of round `n`. -/
  | clu (arr : Option Wr) (site n : Nat)
  | shfl (site : Nat) (a : Nat → Nat) (src : Fin 32)
  /-- The election of the lane that the launch says (`Elected`). -/
  | elect (site : Nat)
  | wbar (site : Nat)
  | bar (site : Nat) (eight : Bool)
  /-- A matrix store of rows at the offsets `o`. -/
  | stmat (site : Nat) (o : Nat → Nat)
  | tcld (site a : Nat)
  | tcwait (site : Nat)
  | alloc (site : Nat)
  | dealloc (site : Nat)
  | init (o cnt : Nat)
  | fence (f : Fence)
  | wait (o : Nat) (odd : Bool) (rd : Rd) (s : Scope)
  | arrive (c' o tx : Nat) (wr : Wr) (s : Scope)
  /-- A tile of `n` bytes to `o`, told to the barrier `o'` of block `c'`: the tile of a matrix at a column and a row. -/
  | load (n o c' o' : Nat) (f : Mat × Nat × Nat)
  /-- The stored tile at column `x` and row `y`. -/
  | store (o x y : Nat)
  | commitG
  | waitRead (n : Nat)
  | cp (o col : Nat)
  /-- A product of stage `s` into the accumulator `a`, of the tile's `q`-th 32 numbers of 2,048. -/
  | mma (s a : Nat) (acc : Bool) (q : Nat)
  | commit (o : Nat)
  | ld (o : Nat → Nat)
  | stv (o : Nat → Nat)
  | ptr

namespace Act
/-- The line of a meeting. -/
def site : Act → Option Nat
  | .clu _ p _ | .shfl p .. | .elect p .. | .wbar p | .bar p _ | .stmat p _ | .tcld p _ | .tcwait p | .alloc p | .dealloc p => some p
  | _ => none

/-- Whether a meeting orders the lanes' memory. -/
def ord : Act → Bool | .wbar _ => true | _ => false

/-- What lane `q` of the warp in block `c` offers. -/
def off (c : Nat) : Act → Nat → Option Nat
  | .shfl _ a _, q => some (a q)
  | .bar _ eight, _ => some (barId eight).val
  | .stmat _ o, q => some (adr c (o q))
  | .tcld _ a, _ => some a
  | .alloc _, _ => some (Nat.pair 512 (adr c ptrAt))
  | .dealloc _, _ => some (Nat.pair 512 0)
  | _, _ => none

end Act

/-! ## Records -/

/-- A meeting's two stages. -/
def met (c w m site arg : Nat) (ord : Bool) (told : Told) : List (List (Ev Loc)) :=
  [[.meet (.meet c w full m) ⟨site, arg⟩ told.ins, .acc ⟨[.meet c w full m], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none (told.own 0)⟩],
   [.acc ⟨[.meet c w full m], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) (told.own 1)⟩]]

/-- The rows and halves of lane `l`'s share of a matrix store. -/
def stFps (c l : Nat) (o : Nat → Nat) : List Fp :=
  (List.range 4).flatMap fun m => (List.range 2).map fun h => by_ c (o (8 * m + 2 * (l % 4) + h) + 2 * (l / 4)) 2

/-- The cells of lane `l`'s share of a Tensor Memory load at address `a`. -/
def ldCells (c l a : Nat) : List Loc := (List.range 4).map fun j => .cell c (a / 2 ^ 16 + (l / 4 + 8 * (j / 2))) (a % 2 ^ 16 + (2 * (l % 4) + j % 2))

/-- The cells of one of the two scale operands of a product, in block `c`. -/
def scaleA (c : Nat) : Fp := (List.range 128).map fun r => .cell c r (260 + r / 32)
def scaleB (c : Nat) : Fp := (List.range 4).flatMap fun p => (List.range 128).map fun j => .cell c (32 * p + j % 32) (256 + j / 32)

/-- A product's unit in block `c` of the pair `L`: it reads its stage's numbers in both blocks, the accumulator if it adds, the scales, and writes the accumulator. -/
structure MmaUnit (L c s a : Nat) (acc : Bool) (U : List (Access Loc Nat .unit)) : Prop where
  parts : ∃ rs ds n, U = rs ++ [⟨ds, .write .weak n⟩] ∧ ds ≠ [] ∧ (∀ l, l ∈ ds ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * a + q)) ∧
    (∀ x ∈ rs, ∃ op v, x.op = .read .weak (.feed op) v ∧ x.fp ≠ [] ∧
      ((op = .src ∧ ∃ b, (b = L ∨ b = L + 1) ∧ ∀ l ∈ x.fp, ∃ o, l = sm b o ∧ (tokAt s ≤ o ∧ o < tokAt s + 8192 ∨ wtAt s ≤ o ∧ o < wtAt s + 16384)) ∨
       (op = .acc ∧ acc = true ∧ ∀ l, l ∈ x.fp ↔ l ∈ ds) ∨ (op = .tmem ∧ (x.fp = scaleA c ∨ x.fp = scaleB c)))) ∧
    (∃ v, ⟨scaleA c, .read .weak (.feed .tmem) v⟩ ∈ rs) ∧ ∃ v, ⟨scaleB c, .read .weak (.feed .tmem) v⟩ ∈ rs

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

/-- The reads of a product's unit. -/
def readList (A B0 B1 : Fp) (c a : Nat) (acc : Bool) : List (Fp × AsyncOperand) := (A, .src) :: [(B0, .src), (B1, .src)] ++ (if acc then [(accFp c a, .acc)] else []) ++ [(scaleA c, .tmem), (scaleB c, .tmem)]

/-- The descriptors' upper half: rows of 128 bytes, eight of them 1,024 bytes apart, swizzled. -/
def hiDesc : Nat := 1073758272

/-- The product of 32 of the 128 numbers of stage `s`, the `i`-th 32, with the scales in byte `u`. -/
def prodOf (s i u a : Nat) (acc : Bool) : Mma :=
  { kind := .mxf8f6f4, aTmem := false, d := 128 * a, a := (4672 + 1024 * s + 2 * i) + 2 ^ 32 * hiDesc, b := (576 + 512 * s + 2 * i) + 2 ^ 32 * hiDesc,
    dtype := 1, atype := 0, btype := 0, transA := false, transB := false, n := 128, m := 256, sat := false, accumulate := acc, masks := [], scales := some ⟨260, 256, 1, u, u⟩ }

/-- What the unit in the pair's block `c = L + h` computes: its reads, by position, and its write, a number for each cell that is the model's where the model has one. -/
def MmaSum (L c h s a : Nat) (acc : Bool) (q : Nat) (U : List (Access Loc Nat .unit)) : Prop :=
  ∃ (A B0 B1 : Fp) (vs : List Val) (ws : List Nat) (f : _), (prodOf s (q % 4) (q / 4 % 4) a acc).arith Env.b300 = some f ∧
    U = ((readList A B0 B1 c a acc).zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access Loc Nat .unit)) ++ [⟨accFp c a, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩] ∧
    vs.length = (readList A B0 B1 c a acc).length ∧ ws.length = ((prodOf s (q % 4) (q / 4 % 4) a acc).outs f vs 2 h).length ∧
    (∀ p ∈ ((prodOf s (q % 4) (q / 4 % 4) a acc).outs f vs 2 h).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)) ∧
    (∀ r < 128, ∀ i < 32, A[32 * r + i]? = some (sm c (wtAt s + Mat.weights.spot r (32 * (q % 4) + i) 0))) ∧
    (∀ r < 64, ∀ i < 32, B0[32 * r + i]? = some (sm L (tokAt s + Mat.tokens.spot r (32 * (q % 4) + i) 0))) ∧
    ∀ r < 64, ∀ i < 32, B1[32 * r + i]? = some (sm (L + 1) (tokAt s + Mat.tokens.spot r (32 * (q % 4) + i) 0))

/-- A copy of 512 bytes of scales into rows `32 q …` of block `c`. -/
def cpUnit (c o col q : Nat) (v : Val) (s : Fp) : List (Access Loc Nat .unit) :=
  [⟨s, .read .weak (.feed .src) v⟩, ⟨(List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * q + r) (col + j), .copy 0⟩]

/-- The word of the allocators of block `c` and its mate. -/
abbrev pairAlloc (c : Nat) : Loc := .alloc (ld c) 2
/-- All cells of block `c`. -/
def cells (c : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 512).map fun q => .cell c r q
/-- A wait for the byte through which a pair hands an address on, and a store to it. -/
def handWait (L : Nat) (c : Cmp) (v : Val) : List (Ev Loc) := [.acc ⟨[.hand L], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) v⟩]
def handPut (L n : Nat) : List (Ev Loc) := [.acc ⟨[.hand L], .write (.strong .relaxed .cluster) n⟩]
/-- The lane that leads arrives again once the allocation is made, and each lane waits for it. -/
def allocAgain (c w m : Nat) (u : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none u⟩]
def allocLast (c w m : Nat) (v : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .read .weak (.wait (.reached 33)) v⟩]
def ptrPut (c n : Nat) : List (Ev Loc) := [.acc ⟨by_ c ptrAt 4, .write .weak n⟩]

attribute [irreducible] cells scaleA scaleB accFp

variable (k : KLaunch) (d : KDecoded)

/-- `r` is a record of action `a` by lane `l` of warp `w` in block `c`, which has made `m` meetings. -/
inductive Did (c w l m : Nat) : Act → Rec → Prop
  | arr {o site n told u} : Did c w l m (.clu (some o) site n) ⟨met c w m site 0 false told ++ [[.acc ⟨[.cround (ld c) n], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none u⟩]], []⟩
  | come {site n told u} : Did c w l m (.clu none site n) ⟨met c w m site 0 false told ++ [[.acc ⟨[.cround (ld c) n], .read (.strong .acquire .cluster) (.wait (.reached 512)) u⟩]], []⟩
  | shfl {site a src told} : Did c w l m (.shfl site a src) ⟨met c w m site (a l) false told, []⟩
  | elect {site told} : Did c w l m (.elect site) ⟨met c w m site 0 false told, []⟩
  | wbar {site told} : Did c w l m (.wbar site) ⟨met c w m site 0 true told, []⟩
  | bar {site eight told u v} : Did c w l m (.bar site eight) ⟨met c w m site (barId eight).val false told ++ [[.acc ⟨[.bar c (barId eight)], .rmw (.strong (.relaxed, .release) .cta) (.bar (barCount eight, none) 0 (barSize eight) 1) none u⟩],
      [.acc ⟨[.bar c (barId eight)], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]], []⟩
  | stmat {site o told} {vs : List Nat} (hv : vs.length = 8) : Did c w l m (.stmat site o) ⟨met c w m site (adr c (o l)) false told ++ [((stFps c l o).zip vs).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩], []⟩
  | tcld {site a told} {vs : List Val} (hv : vs.length = 4) : Did c w l m (.tcld site a) ⟨[.issue .tcLd] :: met c w m site a false told, [((ldCells c l a).zip vs).map fun (q, v) => ⟨[q], .read .weak (.feed .tmem) v⟩]⟩
  | tcwait {site told} : Did c w l m (.tcwait site) ⟨met c w m site 0 false told ++ [[.asyncWait (.tc false)]], []⟩
  | allocLane {site told v} (hl : l ≠ 0) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr c ptrAt)) false told ++ [allocLast c w m v], []⟩
  | allocEven {site told v0 u x v y y'} {b : Nat} {blk : Bool} (hl : l = 0) (hc : c % 2 = 0) (hb : 32 * b % 2 ^ 32 = 0) (hf : (Cond.room 16).eval v0 = some true → v0.fits b 16 = true) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr c ptrAt)) false told ++
      ([[.acc ⟨[pairAlloc c], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v0⟩],
        [.acc ⟨cells c ++ cells (c + 1), .rmw .weak (.alloc b 16) none u⟩], handWait (ld c) .eq y, handPut (ld c) (b + 1), ptrPut c (32 * b)] ++
        (if blk then [handWait (ld c) .eq y'] else []) ++ [allocAgain c w m x, allocLast c w m v]), []⟩
  | allocOdd {site told b x v y} (hl : l = 0) (hc : c % 2 = 1) (hb : b = y.loaded 1 0 - 1) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr c ptrAt)) false told ++
      [handWait (ld c) .ne y, ptrPut c (32 * b), handPut (ld c) 0, allocAgain c w m x, allocLast c w m v], []⟩
  | dealloc {site told v u x} {blk : Bool} : Did c w l m (.dealloc site) ⟨met c w m site (Nat.pair 512 0) false told ++
      ((if l = 0 then [[.acc ⟨[pairAlloc c], .rmw .weak (.dealloc (c % 2) 0 16) none v⟩, .acc ⟨cells c, .rmw .weak (.dealloc (c % 2) 0 16) none u⟩]] else []) ++
        if blk then [[.acc ⟨[pairAlloc c], .read .weak (.wait (.freed (1 - c % 2) 0 16)) x⟩]] else []), []⟩
  | init {o cnt} (n : MbCount) (hn : n.1 = cnt) : Did c w l m (.init o cnt) ⟨[[.acc ⟨mb c o, .fresh n⟩]], []⟩
  | fence {f} : Did c w l m (.fence f) ⟨[[.fence f]], []⟩
  | wait {o odd rd s v u} : Did c w l m (.wait o odd rd s) ⟨[[.acc ⟨mb c o, .read (.strong .relaxed s) (.test (.parity odd)) v⟩], [.acc ⟨mb c o, .read (.strong rd s) (.wait (.parity odd)) u⟩]], []⟩
  | arrive {c' o tx wr s v} : Did c w l m (.arrive c' o tx wr s) ⟨[[.acc ⟨mb c' o, .rmw (.strong (.relaxed, wr) s) (.mb 1 (tx : Nat)) (some .ret) v⟩]], []⟩
  | load {n o c' o' a x y v u} {s g : Fp} (hs : s ≠ [] ∧ ∀ l ∈ s, Given k d l) (hg : ∀ l, l ∈ g ↔ l ∈ by_ c o n) (hf : Moved k a x y c o s g) :
      Did c w l m (.load n o c' o' (a, x, y)) ⟨[[.issue .bulkMb]], [[⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩, .signal (mb c' o') (.mb 0 (-(n : Nat))) u]]⟩
  | store {o x y v} {s g : Fp} (hs : ∀ l, l ∈ s ↔ l ∈ by_ c o 2048) (hg : ∀ l, l ∈ g ↔ OutBox k x y l) (hf : Moved k .out x y c o g s) (hn : g.length = 2048) :
      Did c w l m (.store o x y) ⟨[[.issue .bulkGroup]], [[⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩]]⟩
  | commitG : Did c w l m .commitG ⟨[[.commitGroup true]], []⟩
  | waitRead {n} : Did c w l m (.waitRead n) ⟨[[.asyncWait (.groupRead n)]], []⟩
  | cp {o col} {us : List (List (Access Loc Nat .unit))} (hl : us.length = 8)
      (hu : ∀ h < 2, ∀ q < 4, ∃ v s, us[4 * h + q]? = some (cpUnit (ld c + h) o col q v s) ∧ s ≠ [] ∧ (∀ l ∈ s, l ∈ by_ (ld c + h) o 512) ∧ ∀ p < 512, s[p]? = some (sm (ld c + h) (o + p))) :
      Did c w l m (.cp o col) ⟨[us.map fun _ => .issue (.tcCp true)], us⟩
  | mma {s a acc q u0 u1} (h0 : MmaUnit (ld c) (ld c) s a acc u0) (h1 : MmaUnit (ld c) (ld c + 1) s a acc u1) (hv0 : MmaSum (ld c) (ld c) 0 s a acc q u0) (hv1 : MmaSum (ld c) (ld c + 1) 1 s a acc q u1) :
      Did c w l m (.mma s a acc q) ⟨[[.issue (.mma (128 * a) (256, 128)), .issue (.mma (128 * a) (256, 128))]], [u0, u1]⟩
  | commit {o u0 u1} : Did c w l m (.commit o) ⟨[[.issue .commit, .issue .commit]], [[.signal (mb (ld c) o) (.mb 1 0) u0], [.signal (mb (ld c + 1) o) (.mb 1 0) u1]]⟩
  | ld {o v} : Did c w l m (.ld o) ⟨[[.acc ⟨by_ c (o l) 4, .read .weak .ret v⟩]], []⟩
  | stv {o} {vs : List Nat} (hv : vs.length = 4) : Did c w l m (.stv o) ⟨[((List.range 4).zip vs).map fun (i, v) => .acc ⟨by_ c (o l + 4 * i) 4, .write .weak v⟩], []⟩
  | ptr {v} : Did c w l m .ptr ⟨[[.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩]], []⟩

/-- All offers that a meeting heard are as the plan has them. -/
def Fine (c : Nat) (a : Act) (ins : Offers) : Prop := ∀ (q : Fin 32) (o' : Offer), ins q = some o' → a.site = some o'.site ∧ ∀ v ∈ a.off c q, o'.arg = v

/-- What a record of action `a` is whatever was heard at its meeting: of a meeting, that the lane came there with its offer; of any other action, all. -/
inductive Shape (c w l m : Nat) (a : Act) : Rec → Prop
  | plain {r} (hs : a.site = none) (h : Did k d c w l m a r) : Shape c w l m a r
  | bad {site arg ins} (hs : a.site = some site) (ha : ∀ v ∈ a.off c l, arg = v) (hb : ¬Fine c a ins) (hn : ∀ p q, a ≠ .tcld p q) : Shape c w l m a ⟨[[.meet (.meet c w full m) ⟨site, arg⟩ ins], [.fail]], []⟩
  | met {site arg told rest} (hs : a.site = some site) (ha : ∀ v ∈ a.off c l, arg = v) (hn : ∀ p q, a ≠ .tcld p q) : Shape c w l m a ⟨met c w m site arg a.ord told ++ rest, []⟩
  | tcldBad {site q ins} {vs : List Val} (e : a = .tcld site q) (hb : ¬Fine c a ins) (hv : vs.length = 4) : Shape c w l m a ⟨[.issue .tcLd] :: [[.meet (.meet c w full m) ⟨site, q⟩ ins], [.fail]], [((ldCells c l q).zip vs).map fun (q, v) => ⟨[q], .read .weak (.feed .tmem) v⟩]⟩
  | tcld {site q told} {vs : List Val} (e : a = .tcld site q) (hv : vs.length = 4) : Shape c w l m a ⟨[.issue .tcLd] :: MoeGemmSecond.met c w m site q false told, [((ldCells c l q).zip vs).map fun (q, v) => ⟨[q], .read .weak (.feed .tmem) v⟩]⟩

/-- All that met there came to the same line and offered what the plan says. -/
def Right (c w m : Nat) (a : Act) (r : Rec) : Prop :=
  ∀ st ∈ r.own, ∀ o ins, Ev.meet (.meet c w full m) o ins ∈ st → ∀ q : Fin 32, ∃ o', ins q = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off c q, o'.arg = v

/-- What the record loaded is 0. -/
def Zero (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → ∃ x, v = .num x ∧ x % 2 ^ 32 = 0

/-! ## Records that no other thread minds -/

/-- A byte that the host gave and nobody writes: a parameter's, or a count's. -/
def Fixed (l : Loc) : Prop := (∃ v ∈ pars, ∃ j < v.size, l = .byte v.name none j) ∨ ∃ j < 128, k.allocLoc 1 (k.arg 0 + j) = some l

/-- A read of fixed bytes, or the exit. -/
def QuietEv : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ∀ l ∈ fp, Fixed k l
  | .exit => True
  | _ => False

def Quiet (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ x, r.own = [[x]] ∧ QuietEv k x)

/-- What the record read of fixed bytes is what the host gave. -/
def Heard (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → (∀ l ∈ fp, Fixed k l) →
  ∀ a, (∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) → ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length

end Lachesis.MoeGemmSecond
