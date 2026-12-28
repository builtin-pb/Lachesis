import Kernels.TopK.Tree
import Kernels.TopK.Host

/-! # What a tree does, by itself: phases between barriers

The memory at the start of a phase is known byte by byte (`Mem`). In a phase every thread goes along its tree to a barrier: its loads are of places that no other thread may write in the phase, and are answered by the memory; its stores and atomics are its log. `Cta` is a block's phases up to a barrier of the cluster or its end, `Clu` the cluster's. Every claim is about trees and logs alone: `Engine` turns them into the launch's safety.
-/

namespace Lachesis.TopK
open Front

/-! ## Memory -/

/-- What is known of a byte: nothing, but that no object is there; its number; the mbarrier at `fp`, of `n` arrivals, that nothing has come to; one whose one phase all has been asked for; a byte that a copy brings, signalled at the mbarrier `mb`; nothing at all. -/
inductive Cell
  | any
  | num (b : Nat)
  | mb (fp : Fp) (n : Nat)
  | armed (fp : Fp)
  | pend (mb : Fp) (b : Nat)
  | obj

def Cell.plain : Cell → Prop | .any | .num _ => True | _ => False

abbrev Mem := Loc → Cell

/-- The byte, for a thread that has waited at the mbarriers `ps`. -/
def Cell.get (ps : List Fp) : Cell → Option Nat
  | .num b => some b
  | .pend w b => if w ∈ ps then some b else none
  | _ => none

/-- The number at `fp`, its low byte first. -/
def Mem.word (M : Mem) (ps : List Fp) (fp : Fp) : Option Nat := (fp.mapM fun l => (M l).get ps).map (List.foldr (fun b n => b + 256 * n) 0)

/-! ## Logs -/

/-- What a thread did to memory: a word stored; an atomic with its operand and its answer; an mbarrier begun; its arrival, with bytes to come; a copy; a wait at an mbarrier. -/
inductive Eff
  | put (fp : Fp) (v : Nat)
  | tick (fp : Fp) (op : AtomOp) (a x : Nat)
  | mbI (fp : Fp) (n : Nat)
  | exp (fp : Fp) (tx : Nat)
  | cpy (src dst mb : Fp)
  | pol (fp : Fp)

/-- The places it may change. -/
def Eff.locs : Eff → Fp
  | .put fp _ | .tick fp .. | .mbI fp _ | .exp fp _ => fp
  | .cpy _ dst mb => dst ++ mb
  | .pol _ => []

def polled (es : List Eff) : List Fp := es.filterMap fun | .pol fp => some fp | _ => none

abbrev Disj (a b : Fp) : Prop := ∀ l ∈ a, l ∉ b

/-- What two threads do in one phase goes together. -/
def Together : Eff → Eff → Prop
  | .tick fp .., .tick fp' .. => fp = fp' ∨ Disj fp fp'
  | .put fp v, .put fp' v' => Disj fp fp' ∨ fp = fp' ∧ v = v'
  | x, y => Disj x.locs y.locs

/-- What one thread does in a phase, one after the other. -/
def Follow : Eff → Eff → Prop
  | .tick fp .., .tick fp' .. => fp = fp' ∨ Disj fp fp'
  | .put .., .put .. => True
  | .exp fp tx, .cpy _ dst mb | .cpy _ dst mb, .exp fp tx => Disj fp dst ∧ (fp = mb ∧ tx = dst.length ∨ Disj fp mb)
  | x, y => Disj x.locs y.locs

/-- The logs of a block's threads go together. -/
def Compat (es : Nat → List Eff) : Prop := (∀ t < 1024, ∀ t' < 1024, t ≠ t' → ∀ x ∈ es t, ∀ y ∈ es t', Together x y) ∧ ∀ t < 1024, (es t).Pairwise Follow

/-- From `v`, atomics with their operands and answers, one after another. -/
def Chain : Nat → List (AtomOp × Nat × Nat) → Nat → Prop
  | v, [], z => z = v
  | v, (op, a, x) :: L, z => x = v ∧ Chain (op.apply v [a] % 2 ^ 32) L z

open Classical in
noncomputable def ticksAt (fp : Fp) (es : List Eff) : List (AtomOp × Nat × Nat) := es.filterMap fun
  | .tick fp' op a x => if fp' = fp then some (op, a, x) else none
  | _ => none

/-- At each word the atomics stand in one line, the last leaving `fin`. -/
def Linear (M : Mem) (es : Nat → List Eff) (fin : Fp → Nat) : Prop :=
  ∀ fp v, fp.length = 4 → M.word [] fp = some v → ∃ L, L.Perm ((List.range 1024).flatMap fun t => ticksAt fp (es t)) ∧ Chain v L (fin fp)

def Wrote (es : Nat → List Eff) (l : Loc) : Prop := ∃ t < 1024, ∃ x ∈ es t, l ∈ x.locs

/-- What the byte `l` may be said to be after the phase: `fin` tells where the atomics leave a word, and what number a copy brought, of which a byte that nobody wrote gives its part. -/
inductive Known (M : Mem) (es : Nat → List Eff) (fin : Fp → Nat) (l : Loc) : Cell → Prop
  | obj : Known M es fin l .obj
  | same (h : ¬Wrote es l) : Known M es fin l (M l)
  | any (h : (M l).plain) (h' : ∀ t < 1024, ∀ x ∈ es t, l ∈ x.locs → (∃ fp v, x = .put fp v) ∨ ∃ fp op a v, x = .tick fp op a v) : Known M es fin l .any
  | put {b} (h : Wrote es l) (h' : ∀ t < 1024, ∀ x ∈ es t, l ∈ x.locs → ∃ fp v i : _, x = .put fp v ∧ fp[(i : Nat)]? = some l ∧ b = v / 256 ^ i % 256) : Known M es fin l (.num b)
  | tick {fp : Fp} {i : Nat} (h : Wrote es l) (hi : fp[i]? = some l) (h' : ∀ t < 1024, ∀ x ∈ es t, l ∈ x.locs → ∃ op a v, x = .tick fp op a v) : Known M es fin l (.num (fin fp / 256 ^ i % 256))
  | got {mb b t} (h : ¬Wrote es l) (hp : M l = .pend mb b) (ht : t < 1024) (hm : .pol mb ∈ es t) : Known M es fin l (.num b)
  | copied {src dst mb : Fp} {i b t : Nat} {s : Loc} (ht : t < 1024) (hc : .cpy src dst mb ∈ es t) (hi : dst[i]? = some l) (hs : src[i]? = some s) (hb : M s = .num b ∨ M s = .any ∧ b = fin dst / 256 ^ i % 256)
      (h' : ∀ t' < 1024, ∀ x ∈ es t', l ∈ x.locs → x = .cpy src dst mb ∧ t' = t) : Known M es fin l (.pend mb b)
  | mbar {fp n} (h : Wrote es l) (h' : ∀ t < 1024, ∀ x ∈ es t, l ∈ x.locs → x = .mbI fp n) : Known M es fin l (.mb fp n)
  | arm {fp tx t} (hm : M l = .mb fp 1) (hl : l ∈ fp) (ht : t < 1024) (he : .exp fp tx ∈ es t)
      (hc : tx = 0 ∧ (∀ t' < 1024, ∀ s dst, .cpy s dst fp ∉ es t') ∨ ∃ s dst, .cpy s dst fp ∈ es t ∧ tx = dst.length) : Known M es fin l (.armed fp)

def Next (M : Mem) (es : Nat → List Eff) (fin : Fp → Nat) (M' : Mem) : Prop := ∀ l, Known M es fin l (M' l)

/-! ## A lane, a warp -/

def Act.isBar : Act → Bool | .bar _ => true | _ => false
def Act.isAtom : Act → Bool | .atom .. => true | _ => false
/-- A barrier's line. -/
def Act.ends : Act → Bool | .bar _ | .arr _ | .await _ => true | _ => false
def Act.isCopy : Act → Bool | .copy .. => true | _ => false

section
variable (e : Nat → Env Reg Loc) (M : Mem) (rd : Nat → Loc → Prop)

def Mem.all (M : Mem) (P : Cell → Prop) (fp : Fp) : Prop := ∀ l ∈ fp, P (M l)

/-- The thread is at its end or at a meeting. -/
def Tree.rests : Tree → Prop
  | .done => True
  | .act a _ => a.meets = 1
  | _ => False

/-- The thread is at its end or at a barrier. -/
def Tree.halts : Tree → Prop
  | .done => True
  | .act a _ => a.ends = true
  | _ => False

/-- Thread `t`, with the log `es` so far, goes along its tree at most `n` nodes to where `Q` holds; whatever it is told by atomics and open results. -/
inductive Lw (t : Nat) (Q : List Eff → Tree → Prop) : Nat → List Eff → Tree → Prop
  | stop {n es T} (h : Q es T) (hr : T.rests) : Lw t Q n es T
  | tau {n es T} (h : Lw t Q n es T) : Lw t Q (n + 1) es (.tau T)
  | ld {n es sp w m a K fps} {vs : List Nat} (he : (e t).elems sp w m a = some fps) (hv : fps.mapM (M.word (polled es)) = some vs)
      (hr : ∀ fp ∈ fps, ∀ l ∈ fp, rd t l ∧ ∀ x ∈ es, l ∉ x.locs) (h : Lw t Q n es (K vs)) : Lw t Q (n + 1) es (.act (.ld sp w m a) K)
  | st {n es sp w a vs K fps} (he : (e t).elems sp w vs.length a = some fps) (hd : fps.Pairwise Disj)
      (h : Lw t Q n (es ++ (fps.zip vs).map fun (fp, v) => .put fp (v % 2 ^ (8 * w))) (K [])) : Lw t Q (n + 1) es (.act (.st sp w a vs) K)
  | atom {n es op a v K fp} (he : (e t).bytes (.sp .shared) 4 4 a = some fp) (hv : (M.word [] fp).isSome) (h : ∀ x < 2 ^ 32, Lw t Q n (es ++ [.tick fp op (v % 2 ^ 32) x]) (K [x])) :
      Lw t Q (n + 1) es (.act (.atom op a v) K)
  | pick {n es o vs K} (hn : ∃ x, o.gives vs x = true) (h : ∀ x, o.gives vs x = true → Lw t Q n es (K [x])) : Lw t Q (n + 1) es (.act (.pick o vs) K)
  | mapa {n es a r x K} (hx : (e t).mapa a r = some x) (h : Lw t Q n es (K [x])) : Lw t Q (n + 1) es (.act (.mapa a r) K)
  | mbInit {n es a m fp K} (he : (e t).mbar (.sp .shared) a = some fp) (hm : 0 < m ∧ m < 2 ^ 20) (hp : M.all Cell.plain fp) (h : Lw t Q n (es ++ [.mbI fp m]) (K [])) : Lw t Q (n + 1) es (.act (.mbInit a m) K)
  | expect {n es a tx fp K} (he : (e t).mbar (.sp .shared) a = some fp) (hm : M.all (· = .mb fp 1) fp) (hx : tx < 2 ^ 20) (h : ∀ x, Lw t Q n (es ++ [.exp fp tx]) (K [x])) :
      Lw t Q (n + 1) es (.act (.expect a 1 tx) K)
  | copy {n es dst src m a ls ld fp K} (hls : (e t).bytes (.sp .global) 16 m src = some ls) (hld : (e t).bytes (.sp .shared) 16 m dst = some ld) (he : (e t).bytes (.sp .shared) 8 8 a = some fp)
      (hm : m % 16 = 0 ∧ 0 < m ∧ m < 2 ^ 20) (hb : M.all (· = .mb fp 1) fp) (hv : M.all Cell.plain ls) (hr : ∀ l ∈ ls, rd t l) (hp : M.all Cell.plain ld)
      (h : Lw t Q n (es ++ [.cpy ls ld fp]) (K [])) : Lw t Q (n + 1) es (.act (.copy dst src m a) K)
  | poll {n es a fp K} (he : (e t).mbar (.sp .shared) a = some fp) (hm : M.all (· = .armed fp) fp) (hr : ∀ l ∈ fp, rd t l ∧ ∀ x ∈ es, l ∉ x.locs) (h : Lw t Q n (es ++ [.pol fp]) (K [])) : Lw t Q (n + 1) es (.act (.poll a 0) K)

/-- What a warp is offered where all its lanes are at line `s`. -/
def offers (s w : Nat) (arg : Nat → Nat) : Offers := fun q => some { site := s, arg := arg (32 * w + q) }

/-- The lanes of warp `w` go along their trees and meet, to where `Q` holds of them all. -/
inductive Ww (w : Nat) (Q : (Nat → List Eff) → (Nat → Tree) → Prop) : Nat → (Nat → List Eff) → (Nat → Tree) → Prop
  | stop {n es Ts} (h : Q es Ts) (hr : ∀ q < 32, (Ts (32 * w + q)).halts) : Ww w Q n es Ts
  | run {n es Ts} (P : Nat → List Eff → Tree → Prop) (h : ∀ q < 32, Lw e M rd (32 * w + q) (P q) n (es (32 * w + q)) (Ts (32 * w + q)))
      (h' : ∀ es' Ts', (∀ q < 32, P q (es' (32 * w + q)) (Ts' (32 * w + q))) → Ww w Q n es' Ts') : Ww w Q (n + 1) es Ts
  | coll {n es Ts} {s : Nat} {arg : Nat → Nat} {f : Nat → Offers → Option Nat} {K : Nat → List Nat → Tree} {x : Nat → Nat} (hT : ∀ q < 32, Ts (32 * w + q) = .act (.coll s (arg (32 * w + q)) (f q)) (K (32 * w + q))) (hx : ∀ q < 32, f q (offers s w arg) = some (x (32 * w + q)))
      (h : ∀ Ts', (∀ q < 32, Ts' (32 * w + q) = K (32 * w + q) [x (32 * w + q)]) → Ww w Q n es Ts') : Ww w Q (n + 1) es Ts
end

/-! ## Whatever a thread is told -/

/-- What follows an action on the answer `as`. -/
def Tree.next : Tree → List Nat → Tree
  | .act _ K, as => K as
  | T, _ => T

/-- The places that a store, an atomic or a copy may change. -/
def Act.into (e : Env Reg Loc) (R : Loc → Prop) : Act → Prop
  | .st sp w a vs => ∀ fps, e.elems sp w vs.length a = some fps → ∀ fp ∈ fps, ∀ l ∈ fp, R l
  | .atom _ a _ => ∀ fp, e.bytes (.sp .shared) 4 4 a = some fp → ∀ l ∈ fp, R l
  | .copy dst _ n mb => (∀ fp, e.bytes (.sp .shared) 16 (n % 2 ^ 32) dst = some fp → ∀ l ∈ fp, R l) ∧ ∀ fp, e.bytes (.sp .shared) 8 8 mb = some fp → ∀ l ∈ fp, R l
  | .mbInit a _ | .expect a .. => ∀ fp, e.mbar (.sp .shared) a = some fp → ∀ l ∈ fp, R l
  | _ => True

/-- The words of its answer. -/
def Act.answers : Act → Nat
  | .ld _ _ n _ => n
  | .atom .. | .coll .. | .expect .. | .pick .. | .mapa .. => 1
  | _ => 0


/-- A load is not of Tensor Memory. -/
def Act.low : Act → Prop | .ld sp .. => sp ≠ .sp .tmem | _ => True

/-- All its stores and atomics stay within `R`, and its loads out of Tensor Memory. -/
def Whole (e : Env Reg Loc) (R : Loc → Prop) : Tree → Prop
  | .done | .more => True
  | .tau T => Whole e R T
  | .act a K => a.low ∧ a.into e R ∧ ∀ as : List Nat, as.length = a.answers → Whole e R (K as)

/-- An answer that may be: a load of the input, which nothing writes, is told what it holds where that is known, and an address in another block's memory, or the open result of a conversion, is one that may be. -/
def Act.told (e : Env Reg Loc) (M0 : Mem) (Inp : Loc → Prop) (a : Act) (as : List Nat) : Prop := as.length = a.answers ∧
  match a with
  | .ld sp w n p => ∀ fps, e.elems sp w n p = some fps → (∀ fp ∈ fps, ∀ l ∈ fp, Inp l) → ∀ vs, fps.mapM (M0.word []) = some vs → as = vs
  | .mapa n r => ∀ x, e.mapa n r = some x → as = [x]
  | .pick o vs => ∃ x, as = [x] ∧ o.gives vs x = true
  | _ => True

section
variable (e : Env Reg Loc) (M0 : Mem) (Inp : Loc → Prop)

/-- Copies are issued only after the block's first barrier and before its second and the cluster's first; they go to `D`. -/
def Once (D : Loc → Prop) : Nat → Nat → Tree → Prop
  | _, _, .done | _, _, .more => True
  | b, c, .tau T => Once D b c T
  | b, c, .act a K => (a.isCopy = true → b = 1 ∧ c = 0 ∧ a.into e D) ∧
      ∀ as, a.told e M0 Inp as → Once D (b + if a.isBar = true then 1 else 0) (c + a.clus) (K as)

/-- Up to the next barrier, the thread's stores stay within `R` and its atomics within `A`; but for the word `x`, which it only adds 1 to, at most `r` times, and it may be thought that it is told less than `B` there. -/
def Free (R A : Loc → Prop) (x : Fp) (B : Nat) : Nat → Tree → Prop
  | _, .done | _, .more => True
  | r, .tau T => Free R A x B r T
  | r, .act a K => a.ends = true ∨ (a.into e (if a.isAtom then fun l => A l ∧ l ∉ x else R) ∧ ∀ as, a.told e M0 Inp as → Free R A x B r (K as)) ∨
      ∃ p, a = .atom (.alu (.add 32)) p 1 ∧ e.bytes (.sp .shared) 4 4 p = some x ∧ 0 < r ∧ ∀ y < B, Free R A x B (r - 1) (K [y])

/-- Up to the cluster's next barrier, the thread's stores and atomics stay within `R`; and the lines where its warp meets are fixed from each barrier on where they lead to the cluster's: `L` those to come, the cluster's last (none: another barrier comes first), `G s` those after the barrier at line `s`. -/
def Stay (R : Loc → Prop) (G : Nat → Option (List Nat)) : List Nat → Tree → Prop
  | _, .done | _, .more => True
  | L, .tau T => Stay R G L T
  | L, .act a K => match a with
    | .bar s => L = [] ∧ ∃ L', G s = some L' ∧ Stay R G L' (K [])
    | .arr s => L = [s] ∧ G s = none ∧ ∃ K', K [] = .act (.await (s + 1)) K'
    | .await _ => False
    | .coll s _ _ => G s = none ∧ ∃ L', (L = s :: L' ∧ L' ≠ [] ∨ L' = [] ∧ L = []) ∧ ∀ x, Stay R G L' (K [x])
    | a => a.into e R ∧ ∀ as, a.told e M0 Inp as → Stay R G L (K as)
end

/-- `Q` holds of what the lanes of warp `w` did and where they are. -/
def OnWarp (Q : Nat → (Nat → List Eff) → (Nat → Tree) → Prop) (es : Nat → List Eff) (Ts : Nat → Tree) (w : Nat) : Prop := ∃ es1 T1, Q w es1 T1 ∧ ∀ q < 32, es1 (32 * w + q) = es (32 * w + q) ∧ T1 (32 * w + q) = Ts (32 * w + q)

/-! ## A block's phases, a cluster's -/

/-- All threads at the cluster's barrier, or all at their end. -/
def Halt (Ts : Nat → Tree) : Prop := (∀ t < 1024, Ts t = .done) ∨ ∃ s, ∀ t < 1024, ∃ K K', Ts t = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K'

/-- What the threads' loads are known to give: the input's numbers; or the memory's, at places out of the word `x`, which they only add ones to, and of a `W` that holds all else they may write in the phase whatever they are told. -/
def Shown (e : Nat → Env Reg Loc) (M0 : Mem) (Inp : Loc → Prop) (M : Mem) (rd D : Loc → Prop) (first : Bool) (b : Nat) (Ts : Nat → Tree) (x : Fp) (v r : Nat) (M1 : Mem) (I1 : Loc → Prop) : Prop :=
  (M1 = M0 ∧ I1 = Inp) ∨ (M1 = M ∧ ∃ W : Loc → Prop, (∀ l ∈ x, ¬W l) ∧ (∀ t < 1024, Free (e t) M0 Inp W W x (v + 1024 * r) r (Ts t)) ∧ ∀ l, I1 l → ¬W l ∧ l ∉ x ∧ rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∃ y, M l = .num y)

/-- What bounds the answers: nothing; or, at the word `x`, its start `v` and the sum of what each thread may add there by what it loads of the places `Ix`, which nobody writes in the phase. -/
def Tight (e : Nat → Env Reg Loc) (M : Mem) (rd D : Loc → Prop) (first : Bool) (b : Nat) (Ts : Nat → Tree) (R : Nat → Loc → Prop) (A : Loc → Prop) (x : Fp) (v : Nat) (bd : Fp → Nat → Prop) : Prop :=
  (∀ fp y, bd fp y) ∨ ∃ (N : Nat) (Ix : Loc → Prop) (r' : Nat → Nat), M.word [] x = some v ∧ v + N < 2 ^ 32 ∧ (∀ fp y, (fp = x → y < v + N) → bd fp y) ∧ (∀ l, Ix l → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ x ∧ (∀ t < 1024, ¬R t l) ∧ ∃ y, M l = .num y) ∧
    (∀ t < 1024, Free (e t) M Ix (fun _ => True) (fun _ => True) x (v + N) (r' t) (Ts t)) ∧ ((List.range 1024).map r').sum ≤ N

section
variable (e : Nat → Env Reg Loc) (M0 : Mem) (Inp : Loc → Prop) (rd O D : Loc → Prop) (first : Bool) (B : Nat) (Fin : Mem → (Nat → Tree) → Prop)

/-- A tree bent where an atomic's answer is out of its bound `bd`: up to a barrier it is as it was, but that such an answer may be followed by anything. -/
structure Bend (e : Env Reg Loc) (bd : Fp → Nat → Prop) (cp : Tree → Tree) : Prop where
  done : cp .done = .done
  more : cp .more = .more
  tau : ∀ T, cp (.tau T) = .tau (cp T)
  act : ∀ a K, ∃ K', cp (.act a K) = .act a K' ∧ (a.ends = true → K' = K) ∧ (a.ends = false → ∀ as, (∀ op p v fp y, a = .atom op p v → e.bytes (.sp .shared) 4 4 p = some fp → as = [y] → bd fp y) → K' as = cp (K as))

theorem Bend.id {e : Env Reg Loc} : Bend e (fun _ _ => True) fun T => T := ⟨rfl, rfl, fun _ => rfl, fun _ K => ⟨K, rfl, fun _ => rfl, fun _ _ _ => rfl⟩⟩

/-- One phase of a block with threads `e`, the `b`-th of its step, from the memory `M` and the trees `Ts`, each warp of at most `B` nodes: it loads only where `rd` holds, and changes only what `O` holds of; stores go to `R`, atomics to `A`, and those to the word `x`, at `v` before, are at most `r` for each thread. Where copies may still come (`D`), it does nothing before they are issued. At its end `Fin` holds, or all threads are at one barrier and `After` holds of what follows. -/
structure Phase (After : Mem → (Nat → Tree) → Prop) (b : Nat) (M : Mem) (Ts : Nat → Tree) (R : Nat → Loc → Prop) (A : Loc → Prop) (x : Fp) (v r : Nat) (Q : Nat → (Nat → List Eff) → (Nat → Tree) → Prop) : Prop where
  word : x = [] ∨ M.word [] x = some v ∧ v + 1024 * r < 2 ^ 32
  atoms : ∀ l, (A l ∨ l ∈ x) → rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ∀ t < 1024, ¬R t l
  free : ∃ (M1 : Mem) (I1 : Loc → Prop), Shown e M0 Inp M rd D first b Ts x v r M1 I1 ∧ ∀ t < 1024, Free (e t) M1 I1 (R t) A x (v + 1024 * r) r (Ts t)
  run : ∃ (bd : Fp → Nat → Prop) (cp : Nat → Tree → Tree), (∀ t < 1024, Bend (e t) bd (cp t)) ∧ Tight e M rd D first b Ts R A x v bd ∧ ∀ w < 32, Ww e M (fun t l => rd l ∧ (first = true → b ≤ 1 → ¬D l) ∧ ¬A l ∧ l ∉ x ∧ ∀ t' < 1024, t' ≠ t → ¬R t' l) w (Q w) B (fun _ => []) fun t => cp t (Ts t)
  fits : ∀ es fin Ts', (∀ w < 32, OnWarp Q es Ts' w) → Linear M es fin → Compat es ∧ (∀ l, Wrote es l → O l) ∧
    (∀ t < 1024, ∀ fp v, .put fp v ∈ es t → M.all Cell.plain fp ∧ (first = true → b ≤ 1 → ∀ l ∈ fp, ¬D l)) ∧ (∀ t < 1024, ∀ ls ld mb, .cpy ls ld mb ∈ es t → ∀ l ∈ ls, Inp l) ∧
    (∀ t < 1024, ∀ fp m, .mbI fp m ∈ es t → first = true ∧ b = 0) ∧ ∀ t < 1024, ∀ fp tx, .exp fp tx ∈ es t → ∀ l ∈ fp, rd l
  next : ∀ es fin Ts', (∀ w < 32, OnWarp Q es Ts' w) → Linear M es fin → ∃ M', Next M es fin M' ∧
    (Halt Ts' ∧ Fin M' Ts' ∨ (∃ s, ∀ t < 1024, ∃ K, Ts' t = .act (.bar s) K) ∧ ∀ Ts'', (∀ t < 1024, Ts'' t = (Ts' t).next []) → After M' Ts'')

/-- A block's phases, at most `n`. -/
def Cta : Nat → Nat → Mem → (Nat → Tree) → Prop
  | 0, _, M, Ts => Halt Ts ∧ Fin M Ts
  | n + 1, b, M, Ts => Halt Ts ∧ Fin M Ts ∨ ∃ R A x v r Q, Phase e M0 Inp rd O D first B Fin (Cta n (b + 1)) b M Ts R A x v r Q

/-- A block's phases, at most `n`, to a point from which its threads store within `X` up to the cluster's next barrier, whatever they are told. -/
def Cut (X : Loc → Prop) : Nat → Nat → Mem → (Nat → Tree) → Prop
  | 0, _, _, Ts => ∃ (G : Nat → Nat → Option (List Nat)) (L : Nat → List Nat), ∀ t < 1024, Stay (e t) M0 Inp X (G (t / 32)) (L (t / 32)) (Ts t)
  | n + 1, b, M, Ts => (∃ (G : Nat → Nat → Option (List Nat)) (L : Nat → List Nat), ∀ t < 1024, Stay (e t) M0 Inp X (G (t / 32)) (L (t / 32)) (Ts t)) ∨
      ∃ R A x v r Q, Phase e M0 Inp rd O D first B (fun _ _ => False) (Cut X n (b + 1)) b M Ts R A x v r Q
end

/-- Less may be said of a byte. -/
def Cell.le : Cell → Cell → Prop := fun a b => a = .obj ∨ b.plain ∧ (a = b ∨ a = .any)

section
variable (e : Nat → Nat → Env Reg Loc) (M0 : Mem) (Inp away : Loc → Prop) (D home : Nat → Loc → Prop) (End : Mem → Prop) (N B : Nat)

/-- After a step the memory `M'` says no more of a byte than the block's that may change it, or else than `M` before. -/
def Joined (O : Nat → Loc → Prop) (Ms : Nat → Mem) (M M' : Mem) : Prop := ∀ l, (∃ r < 8, O r l ∧ (M' l).le (Ms r l)) ∨ (∀ r < 8, ¬O r l) ∧ (M' l).le (M l)

/-- What a cluster does between two of its barriers: `e r` are the threads of the block of rank `r`, `away` what other clusters may change, `home r l` that `l` is not another block's. Blocks reach into one another's shared memory only between two barriers of the cluster.

Where all threads are at their ends, `End` holds of the memory.

What a block may store is told whatever its threads are told (`X0`); where that is too much for what the others load, its phases are followed, by loads that are safe from `X0`, to a point from which it is less (`X`). -/
structure Step (After : Mem → (Nat → Nat → Tree) → Prop) (first : Bool) (M : Mem) (Ts : Nat → Nat → Tree)
    (X O : Nat → Loc → Prop) (G : Nat → Nat → Nat → Option (List Nat)) (L : Nat → Nat → List Nat) (rem : Bool) (Fn : Nat → Mem → (Nat → Tree) → Prop) : Prop where
  stay : ∃ X0 : Nat → Loc → Prop, (∀ r < 8, ∀ t < 1024, Stay (e r t) M0 Inp (X0 r) (G r (t / 32)) (L r (t / 32)) (Ts r t)) ∧ ((∀ r < 8, ∀ l, X0 r l → X r l) ∨
    ∀ r < 8, (∀ l, O r l → X r l) ∧ Cut (e r) M0 Inp (fun l => ¬away l ∧ (∀ r' < 8, r' ≠ r → ¬X0 r' l) ∧ (rem = true ∨ home r l)) (O r) (D r) first B (X r) N 0 M (Ts r))
  own : rem = true ∨ ∀ r < 8, ∀ l, O r l → home r l
  run : ∀ r < 8, Cta (e r) M0 Inp (fun l => ¬away l ∧ (∀ r' < 8, r' ≠ r → ¬X r' l) ∧ (rem = true ∨ home r l)) (O r) (D r) first B (Fn r) N 0 M (Ts r)
  apart : ∀ r < 8, ∀ r' < 8, r' ≠ r → ∀ l, O r l → ¬O r' l
  next : ∀ (Ms : Nat → Mem) (Ts' : Nat → Nat → Tree), (∀ r < 8, Fn r (Ms r) (Ts' r)) → (rem = false ∧ (∀ r < 8, ∀ t < 1024, Ts' r t = .done) ∧ ∃ M', Joined O Ms M M' ∧ End M') ∨
    (rem = true → first = false) ∧ (∀ r < 8, ∃ s, ∀ t < 1024, ∃ K K', Ts' r t = .act (.arr s) K ∧ K [] = .act (.await (s + 1)) K') ∧
      ∃ M', Joined O Ms M M' ∧
        ∀ Ts'' : Nat → Nat → Tree, (∀ r < 8, ∀ t < 1024, Ts'' r t = ((Ts' r t).next []).next []) → After M' Ts''

/-- A cluster's steps, at most `n`. -/
def Clu : Bool → Nat → Mem → (Nat → Nat → Tree) → Prop
  | _, 0, _, _ => False
  | first, n + 1, M, Ts => ∃ X O G L rem Fn, Step e M0 Inp away D home End N B (Clu false n) first M Ts X O G L rem Fn
end
end Lachesis.TopK
