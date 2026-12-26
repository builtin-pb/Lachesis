import Kernels.SparseScores.Host

/-! # What a thread does

`Act` is one action of a thread that others may mind: a meeting, a barrier, a copy, an access. `Did` says which records are the action's, whatever its reads return; `Right`, when all that met there offered what the plan has them offer.
-/

namespace Lachesis.SparseScores.Pf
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

/-- Stage `s` of the queries, their scales and weights; of the keys and their scales. -/
def qAt (s : Nat) : Nat := 16384 * s
def kvAt (s : Nat) : Nat := 49152 + 49152 * s
def sfqAt (s : Nat) : Nat := 196608 + 512 * s
def sfkAt (s : Nat) : Nat := 198144 + 1536 * s
def wtAt (s : Nat) : Nat := 202752 + 256 * s
/-- The barriers: the queries of a stage are there (their scales, turned, too), their scales have landed, the stage is free; the same of the keys; the sums of a third are there, are read. -/
def qF (s : Nat) : Nat := 203520 + 8 * s
def sfqF (s : Nat) : Nat := 203544 + 8 * s
def qE (s : Nat) : Nat := 203568 + 8 * s
def kvF (s : Nat) : Nat := 203592 + 8 * s
def sfkF (s : Nat) : Nat := 203616 + 8 * s
def kvE (s : Nat) : Nat := 203640 + 8 * s
def tF (g : Nat) : Nat := 203664 + 8 * g
def tE (g : Nat) : Nat := 203688 + 8 * g
def ptrAt : Nat := 203712

/-- A byte of the output. -/
def OutByte (k : KLaunch) (l : Loc) : Prop := ∃ j < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + j) = some l

/-! ## Actions -/

inductive Act
  | shfl (site : Nat) (a : Nat → Nat) (src : Fin 32)
  /-- The election of the lane that the launch says (`Elected`). -/
  | elect (site : Nat)
  /-- The block's barrier `b` of `n` threads (0: of all 512). -/
  | bar (site : Nat) (b : Fin 16) (n : Nat)
  | wbar (site : Nat)
  | regs (site : Nat)
  /-- 16 numbers of the lane's row, from column `a` on. -/
  | tcld (site a : Nat)
  | tcwait (site : Nat)
  | alloc (site : Nat)
  | dealloc (site : Nat)
  | init (o cnt : Nat)
  | fence (f : Fence)
  | wait (o : Nat) (odd : Bool)
  /-- `n` arrivals at once, `tx` bytes to come. -/
  | arrive (o n tx : Nat)
  /-- A tile of `n` bytes to `o`, told to the barrier `o'`. -/
  | load (n o o' : Nat)
  | cp (o col : Nat)
  /-- A product of the queries in stage `sq` with the `g`-th 128 keys in stage `sk`. -/
  | mma (sq sk g : Nat) (acc : Bool)
  | commit (o : Nat)
  | ld (o : Nat → Nat)
  | stv (o : Nat → Nat)
  | ptr
  /-- The lane's score, to address `x`. -/
  | put (x : Nat)

namespace Act
/-- The line of a meeting. -/
def site : Act → Option Nat
  | .shfl p .. | .elect p | .bar p .. | .wbar p | .regs p | .tcld p _ | .tcwait p | .alloc p | .dealloc p => some p
  | _ => none

/-- Whether a meeting orders the lanes' memory. -/
def ord : Act → Bool | .wbar _ => true | _ => false

/-- The address in Tensor Memory of column `a` of warp `w`'s rows. -/
def tcAdr (w a : Nat) : Nat := 2 ^ 21 * (w % 4) + a

/-- What lane `q` of warp `w` offers. -/
def off (w : Nat) : Act → Nat → Option Nat
  | .shfl _ a _, q => some (a q)
  | .bar _ b _, _ => some b.val
  | .tcld _ a, _ => some (tcAdr w a)
  | .alloc _, _ => some (Nat.pair 512 (adr ptrAt))
  | .dealloc _, _ => some (Nat.pair 512 0)
  | _, _ => none

end Act

/-! ## Records -/

/-- A meeting's two stages. -/
def met (c w m site arg : Nat) (ord : Bool) (told : Told) : List (List (Ev Loc)) :=
  [[.meet (.meet c w full m) ⟨site, arg⟩ told.ins, .acc ⟨[.meet c w full m], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none (told.own 0)⟩],
   [.acc ⟨[.meet c w full m], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached 32)) (told.own 1)⟩]]

/-- The cells of a lane's row, 16 from column `a` on. -/
def rowCells (c w l a : Nat) : List Loc := (List.range 16).map fun j => .cell c (32 * (w % 4) + l) (a + j)

/-- The cells of the two scale operands of a product. -/
def scaleA (c sk g : Nat) : Fp := (List.range 128).map fun r => .cell c r (396 + 12 * sk + 4 * g + r / 32)
def scaleB (c sq : Nat) : Fp := (List.range 4).flatMap fun p => (List.range 128).map fun j => .cell c (32 * p + j % 32) (384 + 4 * sq + j / 32)

/-- A product's unit: it reads its stages' numbers, the sums if it adds, the scales, and writes the sums. -/
structure MmaUnit (c sq sk g : Nat) (acc : Bool) (U : List (Access Loc Nat .unit)) : Prop where
  parts : ∃ rs ds n, U = rs ++ [⟨ds, .write .weak n⟩] ∧ ds ≠ [] ∧ (∀ l, l ∈ ds ↔ ∃ r < 128, ∃ q < 128, l = .cell c r (128 * g + q)) ∧
    (∀ x ∈ rs, ∃ op v, x.op = .read .weak (.feed op) v ∧ x.fp ≠ [] ∧
      ((op = .src ∧ ∀ l ∈ x.fp, ∃ o, l = sm c o ∧ (qAt sq ≤ o ∧ o < qAt sq + 16384 ∨ kvAt sk + 16384 * g ≤ o ∧ o < kvAt sk + 16384 * g + 16384)) ∨
       (op = .acc ∧ acc = true ∧ ∀ l, l ∈ x.fp ↔ l ∈ ds) ∨ (op = .tmem ∧ (x.fp = scaleA c sk g ∨ x.fp = scaleB c sq))))

/-- A copy of 512 bytes of scales into rows `32 q …`. -/
def cpUnit (c col q : Nat) (v : Val) (s : Fp) : List (Access Loc Nat .unit) :=
  [⟨s, .read .weak (.feed .src) v⟩, ⟨(List.range 32).flatMap fun r => (List.range 4).map fun j => .cell c (32 * q + r) (col + j), .copy 0⟩]

/-- All cells of block `c`. -/
def cells (c : Nat) : Fp := (List.range 128).flatMap fun r => (List.range 512).map fun n => .cell c r n
/-- The lane that leads arrives again once Tensor Memory is allocated, and each lane waits for it. -/
def allocAgain (c w m : Nat) (u : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .rmw .weak .rendezvousArrive none u⟩]
def allocLast (c w m : Nat) (v : Val) : List (Ev Loc) := [.acc ⟨[.meet c w full m], .read .weak (.wait (.reached 33)) v⟩]

attribute [irreducible] cells scaleA scaleB

variable (k : KLaunch) (d : KDecoded)

/-- `r` is a record of action `a` by lane `l` of warp `w` in block `c`, which has made `m` meetings. -/
inductive Did (c w l m : Nat) : Act → Rec → Prop
  | shfl {site a src told} : Did c w l m (.shfl site a src) ⟨met c w m site (a l) false told, []⟩
  | elect {site told} : Did c w l m (.elect site) ⟨met c w m site 0 false told, []⟩
  | bar {site b n told u v} : Did c w l m (.bar site b n) ⟨met c w m site b.val false told ++ [[.acc ⟨[.bar c b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 (if n = 0 then 512 else n) 1) none u⟩],
      [.acc ⟨[.bar c b], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]], []⟩
  | wbar {site told} : Did c w l m (.wbar site) ⟨met c w m site 0 true told, []⟩
  | regs {site told v} : Did c w l m (.regs site) ⟨met c w m site 0 false told ++ [[.acc ⟨[.wg c (w / 4)], .rmw .weak (.wg site (32 * (w % 4) + l) (2 ^ 128 - 1)) none v⟩]], []⟩
  | tcld {site a told} {vs : List Val} (hv : vs.length = 16) : Did c w l m (.tcld site a) ⟨[.issue .tcLd] :: met c w m site (Act.tcAdr w a) false told, [((rowCells c w l a).zip vs).map fun (x, v) => ⟨[x], .read .weak (.feed .tmem) v⟩]⟩
  | tcwait {site told} : Did c w l m (.tcwait site) ⟨met c w m site 0 false told ++ [[.asyncWait (.tc false)]], []⟩
  | allocLane {site told v} (hl : l ≠ 0) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr ptrAt)) false told ++ [allocLast c w m v], []⟩
  | allocLead {site told v0 u x v} {b : Nat} (hl : l = 0) (hb : 32 * b % 2 ^ 32 = 0) (hf : (Cond.room 16).eval v0 = some true → v0.fits b 16 = true) : Did c w l m (.alloc site) ⟨met c w m site (Nat.pair 512 (adr ptrAt)) false told ++
      [[.acc ⟨[.alloc c 1], .rmw .weak (.alloc b 16) (some (.wait (.room 16))) v0⟩], [.acc ⟨cells c, .rmw .weak (.alloc b 16) none u⟩],
        [.acc ⟨by_ c ptrAt 4, .write .weak (32 * b)⟩], allocAgain c w m x, allocLast c w m v], []⟩
  | dealloc {site told v u} : Did c w l m (.dealloc site) ⟨met c w m site (Nat.pair 512 0) false told ++
      (if l = 0 then [[.acc ⟨[.alloc c 1], .rmw .weak (.dealloc 0 0 16) none v⟩, .acc ⟨cells c, .rmw .weak (.dealloc 0 0 16) none u⟩]] else []), []⟩
  | init {o cnt} (n : MbCount) (hn : n.1 = cnt) : Did c w l m (.init o cnt) ⟨[[.acc ⟨mb c o, .fresh n⟩]], []⟩
  | fence {f} : Did c w l m (.fence f) ⟨[[.fence f]], []⟩
  | wait {o odd v u} : Did c w l m (.wait o odd) ⟨[[.acc ⟨mb c o, .read (.strong .relaxed .cta) (.test (.parity odd)) v⟩], [.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait (.parity odd)) u⟩]], []⟩
  | arrive {o n tx v} : Did c w l m (.arrive o n tx) ⟨[[.acc ⟨mb c o, .rmw (.strong (.relaxed, .release) .cta) (.mb n (tx : Nat)) (some .ret) v⟩]], []⟩
  /-- `s` are bytes of the host's, `g` where they go, `z` where zeros go since the tile reaches over the keys' end. -/
  | load {n o o' v u} {s g z : Fp} (hs : ∀ l ∈ s, (∃ i b, l = .heap i b) ∧ ¬OutByte k l) (hw : ∀ l, (l ∈ g ∨ l ∈ z) ↔ l ∈ by_ c o n) (ha : ∀ l ∈ g, l ∉ z) :
      Did c w l m (.load n o o') ⟨[[.issue .bulkMb]], [[⟨s, .read .weak (.feed .src) v⟩, ⟨g, .copy 0⟩, .signal (mb c o') (.mb 0 (-(n : Nat))) u] ++ if z.isEmpty then [] else [⟨z, .write .weak 0⟩]]⟩
  | cp {o col} {us : List (List (Access Loc Nat .unit))} (hl : us.length = 4) (hu : ∀ q < 4, ∃ v s, us[q]? = some (cpUnit c col q v s) ∧ s ≠ [] ∧ ∀ l ∈ s, l ∈ by_ c o 512) :
      Did c w l m (.cp o col) ⟨[us.map fun _ => .issue (.tcCp true)], us⟩
  | mma {sq sk g acc U} (hU : MmaUnit c sq sk g acc U) : Did c w l m (.mma sq sk g acc) ⟨[[.issue (.mma (128 * g) (128, 128))]], [U]⟩
  | commit {o u} : Did c w l m (.commit o) ⟨[[.issue .commit]], [[.signal (mb c o) (.mb 1 0) u]]⟩
  | ld {o v} : Did c w l m (.ld o) ⟨[[.acc ⟨by_ c (o l) 4, .read .weak .ret v⟩]], []⟩
  | stv {o} {vs : List Nat} (hv : vs.length = 4) : Did c w l m (.stv o) ⟨[((List.range 4).zip vs).map fun (i, v) => .acc ⟨by_ c (o l + 4 * i) 4, .write .weak v⟩], []⟩
  | ptr {v} : Did c w l m .ptr ⟨[[.acc ⟨by_ c ptrAt 4, .read .weak .ret v⟩]], []⟩
  | put {x} {v : Nat} {g : Fp} (hg : g.length = 2 ∧ ∀ (j : Nat) l, g[j]? = some l → k.allocLoc 1 (x + j) = some l) : Did c w l m (.put x) ⟨[[.acc ⟨g, .write .weak v⟩]], []⟩

/-- All offers that a meeting heard are as the plan has them. -/
def Fine (w : Nat) (a : Act) (ins : Offers) : Prop := ∀ (q : Fin 32) (o' : Offer), ins q = some o' → a.site = some o'.site ∧ ∀ v ∈ a.off w q, o'.arg = v

/-- What a record of action `a` is whatever was heard at its meeting: of a meeting, that the lane came there with its offer; of any other action, all. -/
inductive Shape (c w l m : Nat) (a : Act) : Rec → Prop
  | plain {r} (hs : a.site = none) (h : Did k c w l m a r) : Shape c w l m a r
  | bad {site arg ins} (hs : a.site = some site) (ha : ∀ v ∈ a.off w l, arg = v) (hb : ¬Fine w a ins) (hn : ∀ p q, a ≠ .tcld p q) : Shape c w l m a ⟨[[.meet (.meet c w full m) ⟨site, arg⟩ ins], [.fail]], []⟩
  | met {site arg told rest} (hs : a.site = some site) (ha : ∀ v ∈ a.off w l, arg = v) (hn : ∀ p q, a ≠ .tcld p q) : Shape c w l m a ⟨met c w m site arg a.ord told ++ rest, []⟩
  | tcldBad {site x ins} {vs : List Val} (e : a = .tcld site x) (hb : ¬Fine w a ins) (hv : vs.length = 16) : Shape c w l m a ⟨[.issue .tcLd] :: [[.meet (.meet c w full m) ⟨site, Act.tcAdr w x⟩ ins], [.fail]], [((rowCells c w l x).zip vs).map fun (q, v) => ⟨[q], .read .weak (.feed .tmem) v⟩]⟩
  | tcld {site x told} {vs : List Val} (e : a = .tcld site x) (hv : vs.length = 16) : Shape c w l m a ⟨[.issue .tcLd] :: Pf.met c w m site (Act.tcAdr w x) false told, [((rowCells c w l x).zip vs).map fun (q, v) => ⟨[q], .read .weak (.feed .tmem) v⟩]⟩

/-- All that met there came to the same line and offered what the plan says. -/
def Right (c w m : Nat) (a : Act) (r : Rec) : Prop :=
  ∀ st ∈ r.own, ∀ o ins, Ev.meet (.meet c w full m) o ins ∈ st → ∀ q : Fin 32, ∃ o', ins q = some o' ∧ a.site = some o'.site ∧ ∀ v ∈ a.off w q, o'.arg = v

/-- What the record loaded is 0. -/
def Zero (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → ∃ x, v = .num x ∧ x % 2 ^ 32 = 0

/-! ## Records that no other thread minds -/

/-- A byte that the host gave and nobody writes: a parameter's, or a span's. -/
def Fixed (l : Loc) : Prop := (∃ v ∈ pars, ∃ j < v.size, l = .byte v.name none j) ∨ ∃ x : Arr, (x = .first ∨ x = .last) ∧ ∃ j < x.size k, k.allocLoc 1 (x.addr k + j) = some l

/-- A read of fixed bytes, or the exit. -/
def QuietEv : Ev Loc → Prop
  | .acc ⟨fp, .read .weak .ret _⟩ => fp ≠ [] ∧ ∀ l ∈ fp, Fixed k l
  | .exit => True
  | _ => False

def Quiet (r : Rec) : Prop := r.unit = [] ∧ (r.own = [] ∨ ∃ x, r.own = [[x]] ∧ QuietEv k x)

/-- What the record read of fixed bytes is what the host gave. -/
def Heard (r : Rec) : Prop := ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .read .weak .ret v⟩ ∈ st → (∀ l ∈ fp, Fixed k l) →
  ∀ a, (∀ (j : Nat) l, fp[j]? = some l → k.init d l = .num (a / 256 ^ j % 256)) → ∃ y, v = .num y ∧ y % 256 ^ fp.length = a % 256 ^ fp.length

end Lachesis.SparseScores.Pf
