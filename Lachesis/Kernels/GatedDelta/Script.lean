import Kernels.GatedDelta.Paths
import Kernels.GatedDelta.Own
import Kernels.GatedDelta.ProductShape
import Kernels.GatedDelta.MeetCells
import Kernels.GatedDelta.Bars

/-! # Scripts: what a thread does to the buffers, and between which waits

A script is a list of cues. A cue is a wait, an arrival, a fence, a
completion wait or a barrier, and the uses it makes of a buffer: which
part, by which kind of operation, read or written. The numbers in a cue
are relative to the chunk, so that a chunk's script is one closed list
for all threads of a role, tasks and chunks. A tree spells a script if
its actions, in order, are the script's cues; reads of one part may take
any number of actions. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch}

/-! ## Buffers -/

/-- The buffers, in shared memory and in Tensor Memory. `mixed` holds QS and then the output, `solved` KS and then the
correction, `rest` the residual and then the correction. -/
inductive Zone
  | key | query | value | gate | prod | beta | inverse | weights | output
  | state | mixed | rounded | kk | solved | rest | decayed
  deriving DecidableEq, Repr

namespace Zone

/-- The first byte or column, the size of a stage and the number of stages. -/
def place : Zone → Nat × Nat × Nat
  | .query => (1024,16384,2) | .key => (33792,16384,4) | .value => (99328,16384,3)
  | .inverse => (148480,8192,3) | .weights => (173056,8192,2) | .output => (189440,16384,2)
  | .gate => (222208,256,5) | .prod => (223488,256,5) | .beta => (224768,256,5)
  | .state => (0,128,1) | .mixed => (128,64,1) | .rounded => (192,64,1) | .kk => (256,64,2)
  | .solved => (384,64,1) | .rest => (448,32,1) | .decayed => (480,32,1)

def tensor : Zone → Bool
  | .state | .mixed | .rounded | .kk | .solved | .rest | .decayed => true
  | _ => false

def base (z : Zone) := z.place.1
def size (z : Zone) := z.place.2.1
def depth (z : Zone) := z.place.2.2

/-- Byte or column `o` belongs to the zone's stage for chunk `n`. -/
def Has (z : Zone) (n o : Nat) : Prop :=
  z.base + z.size * (n % z.depth) ≤ o ∧ o < z.base + z.size * (n % z.depth) + z.size

end Zone

/-- A location of the buffers. -/
def Data : Loc → Prop
  | .byte v (some (_, none)) o => v = smem ∧ 1024 ≤ o
  | .cell .. => True
  | _ => False

/-- What a script gives account of: the buffers, and the barriers behind the first. -/
def Seen : Loc → Prop
  | .byte v (some (_, none)) o => v = smem ∧ 1024 ≤ o
  | .cell .. => True
  | .bar _ z => z ≠ 0
  | _ => False

theorem Data.seen {l : Loc} (h : Data l) : Seen l := by
  unfold Data at h; split at h <;> first | exact h | exact h.elim

/-- A stage's part. `own` is what the thread's line `pc` reaches, `span` a lane's transfer, and `lanes` the entries of
the lane in the half `q` of 64 numbers. `region` is all of the Tensor Memory that the block has. -/
inductive Part
  | all
  | half (h : Nat)
  | lanes (q : Nat)
  | own (pc : Nat)
  | span (sh : TcShape) (n half row col : Nat)
  | rows (m : Nat) (n col : Nat)
  | region
  deriving DecidableEq

structure Use where
  zone : Zone
  j : Nat := 0
  part : Part := .all
  how : Option AsyncOp := none
  operand : Option AsyncOperand := none
  write : Bool := false
  /-- By the allocator, which gives the columns or takes them back. -/
  alloc : Bool := false
  deriving DecidableEq

/-! ## Cues -/

/-- Who arrives: a fixed seat, the lane, the thread (from the block's first or from the state's first, behind the inverse's
threads at the gates), or the state's warp. -/
inductive Seat
  | fixed (p : Nat) | lane | thread | row | gate | warp
  deriving DecidableEq

def Seat.of (t : Thread k) : Seat → Nat
  | .fixed p => p
  | .lane => ln t
  | .thread => 32 * wp t + ln t
  | .row => 32 * wp t + ln t - 128
  | .gate => 32 * wp t + ln t
  | .warp => wp t - 4

inductive Sync
  | none
  | wait (x : Channel) (back : Bool) (j : Nat) (u : Nat := 0)
  /-- An arrival, the thread's own or by the signal of the operation that the record issues. -/
  | tell (x : Channel) (back : Bool) (j : Nat) (u : Nat := 0) (seat : Seat := .fixed 0) (via : Option AsyncOp := .none)
  | fence (f : Fence)
  | join (w : AsyncWait)
  | group
  /-- The warp's own barrier, at this line. -/
  | warp (pc : Nat)
  | bar (x : Bar)
  deriving DecidableEq

/-- The number `pos` grows along a chunk's cues; it is the line of the text, but for the cues around the loop. -/
structure Cue where
  pos : Nat
  sync : Sync := .none
  uses : List Use := []
  deriving DecidableEq

/-- What a record does to memory, thread's events and unit's alike. -/
structure Touch where
  how : Option AsyncOp
  fp : List Loc
  operand : Option AsyncOperand
  write : Bool
  usual : Bool

/-- An ordinary load, store or copy. -/
def usual {R : Type} {p : Perf} : _root_.Lachesis.Op R p → Bool
  | .read .weak .ret _ | .read .weak (.feed _) _ | .write .weak _ | .copy _ => true
  | _ => false

/-- The operation that starts unit `u`. No unit here is started by anything but an issue. -/
def Rec.starts (r : Rec) (u : Nat) : AsyncOp := match ((r.own[0]?).bind (·[u]?) : Option (Ev Loc)) with
  | some (.issue c) => c
  | _ => .elem

def Rec.touches (r : Rec) : List Touch :=
  (r.own.flatten.filterMap fun | .acc a => some ⟨none, a.fp, none, a.op.writes, usual a.op⟩ | _ => none) ++
  r.unit.zipIdx.flatMap fun (b,u) => b.map fun a => ⟨some (r.starts u), a.fp, a.op.operand?, a.op.writes, usual a.op⟩

/-! ## What a cue means for a thread -/

namespace Use
variable (u : Use) (t : Thread k) (n : Nat)

/-- The locations that the use names, `n` being the chunk that its cue counts from. -/
def Cells (l : Loc) : Prop :=
  let start := u.zone.base + u.zone.size * ((n+u.j) % u.zone.depth)
  match u.part with
  | .all => if u.zone.tensor then ∃ r < 128, ∃ o, u.zone.Has (n+u.j) o ∧ l = .cell t.1 r o else ∃ o, u.zone.Has (n+u.j) o ∧ l = sm t.1 o
  | .half h => ∃ o < 8192, l = sm t.1 (start + 8192*h + o)
  | .lanes q => ∃ b < 4, l = sm t.1 (start + 128*q + 4*ln t + b)
  | .own pc => ∃ s ∈ Own.spans t.2 n pc, ∃ b < s.2, l = sm t.1 (s.1 + b)
  | .span sh m half row col => l ∈ tcSpan t sh m half row col
  | .rows m w col => ∃ r < 128, r % 32 < m ∧ ∃ o, col ≤ o ∧ o < col + w ∧ l = .cell t.1 r o
  | .region => ∃ r < 128, ∃ o < 512, l = .cell t.1 r o

end Use

/-- A touch is one that the cue names. -/
def Use.Names (t : Thread k) (n : Nat) (u : Use) (τ : Touch) : Prop :=
  τ.usual = !u.alloc ∧ τ.how = u.how ∧ τ.operand = u.operand ∧ (τ.write = true → u.write = true) ∧ ∀ l ∈ τ.fp, u.Cells t n l

/-- Two touches of one record that share a byte of the buffers only read it, or one reads the operand that the other
adds to. -/
def Touch.Apart (τ τ' : Touch) : Prop := ∀ l, Data l → l ∈ τ.fp → l ∈ τ'.fp →
  τ.write = false ∧ τ'.write = false ∨ τ.operand = some .acc ∨ τ'.operand = some .acc

/-- The uses account for a record's touches of the buffers, and what they write is written whole. -/
structure Uses (t : Thread k) (n : Nat) (us : List Use) (r : Rec) (S : Loc → Prop := Seen) : Prop where
  named : ∀ τ ∈ r.touches, (∀ l ∈ τ.fp, ¬S l) ∨ ∃ u ∈ us, u.Names t n τ
  whole : ∀ u ∈ us, u.write = true → ∀ l, u.Cells t n l → ∃ τ ∈ r.touches, τ.write = true ∧ l ∈ τ.fp
  apart : r.touches.Pairwise Touch.Apart
  one : r.unit.length ≤ 1

/-- An event of the thread's own in a record. -/
def Rec.Makes (r : Rec) (e : Ev Loc) : Prop := ∃ i j : Nat, (r.own[i]?).bind (·[j]?) = some e

/-- The cue's contribution to the mbarriers. -/
def Sync.tick (t : Thread k) (i n : Nat) : Sync → Option MbOp
  | .wait x b j u => some (x.take b i (n+j) u)
  | .tell x b j u s _ => some (x.give b i (n+j) u (s.of t))
  | _ => Option.none

def Sync.Fits (t : Thread k) (i n : Nat) (s : Sync) (x : Tree.Item) : Prop := x.act.tick = s.tick t i n ∧ match s with
  | .tell _ _ _ _ _ (some op) => x.recd.own[0]? = some [.issue op]
  | .tell _ _ _ _ _ .none => x.recd.unit = []
  | .fence f => x.recd.Makes (.fence f)
  | .join w => x.recd.Makes (.asyncWait w)
  | .group => x.recd.Makes (.commitGroup true)
  | .warp pc => ∃ q next, Tree.barWarp t pc q = .ask x.act next
  | .bar b => ∃ pc q next, Tree.bar t pc b q = .ask x.act next
  | _ => True

/-- A cue with the task and the chunk it counts from. -/
abbrev Line := Nat × Nat × Cue

def Line.tick (t : Thread k) (s : Line) : Option MbOp := s.2.2.sync.tick t s.1 s.2.1

/-- What a cue's action must give account of: a barrier's word is named by the barrier's cue. -/
def Sync.sees : Sync → Loc → Prop
  | .bar _ => Data
  | _ => Seen

theorem Sync.sees_data {s : Sync} {l : Loc} (h : Data l) : s.sees l := by cases s <;> first | exact h | exact h.seen

structure Line.Fits (t : Thread k) (s : Line) (x : Tree.Item) : Prop where
  sync : s.2.2.sync.Fits t s.1 s.2.1 x
  uses : Uses t s.2.1 s.2.2.uses x.recd s.2.2.sync.sees

/-- An action that touches no mbarrier and no buffer. -/
def Idle (x : Tree.Item) : Prop := x.act.tick = none ∧ ∀ τ ∈ x.recd.touches, ∀ l ∈ τ.fp, ¬Seen l

/-- A cue that may name many actions, or none: reads. -/
def Line.Loose (s : Line) : Prop := s.2.2.sync = .none ∧ ∀ u ∈ s.2.2.uses, (u.write || u.alloc) = false

/-- A meeting of the warp in the body that matters, by task, chunk and line: the warp's own barrier, or a line at which each
lane names a row. -/
abbrev Label := Option (Bool × Nat × Nat × Nat)

/-- What the lane `q` of the warp `w` names at a meeting. -/
def Label.Says (w : Nat) (x : Label) (q : Fin 32) (o : Offer) : Prop := ∀ i n pc, x = some (false,i,n,pc) → o.arg = adr (Own.addr (32*w+q) n pc)

namespace Tree

/-- A meeting is labelled the warp's barrier if and only if the action is at such a cue. -/
def Marks (a : Action) (M : List Label) (s : Option Line) : Prop := a.meets = 1 →
  (∀ i n pc, M.head? = some (some (true,i,n,pc)) → s = some (i,n,⟨pc,.warp pc,[]⟩)) ∧ ∀ i n c pc, s = some (i,n,c) → c.sync = .warp pc → M.head? = some (some (true,i,n,pc))

/-- The labels before an action, at a cue or at none, and after it. A tree that keeps none has the empty list. -/
def Meeting (t : Thread k) (a : Action) (M M' : List Label) (s : Option Line) : Prop := Marks a M s ∧ (
  (a.meets = 0 ∨ M = []) ∧ M' = M ∨ a.meets = 1 ∧ ∃ x, M = x :: M' ∧
    ∀ {m : Nat} {u : Told} {p : Pick} {r : Rec}, a.effect m u p r → (∃ l o, Ev.meet l o u.ins ∈ r.own.flatten) ∧
      ∀ {l : Loc} {o : Offer} {ins : Offers}, Ev.meet l o ins ∈ r.own.flatten → x.Says (wp t) ⟨ln t,Nat.mod_lt _ (by decide)⟩ o)

/-- What the lanes named is what they should. -/
def Known (t : Thread k) (a : Action) (M : List Label) (u : Told) : Prop :=
  a.meets = 1 → ∀ x ∈ M.head?, ∀ q o, u.ins q = some o → x.Says (wp t) q o

/-- Whatever the action is told, if it goes well and the lanes named what they should, it satisfies `P`. -/
def Always (t : Thread k) (M : List Label) (a : Action) (P : Item → Prop) : Prop :=
  ∀ m u p r, a.effect m u p r → r.fails = false → a.check u p → Known t a M u → P ⟨m,a,u,p,r⟩

inductive Spells (t : Thread k) : List Label → List Line → Tree → Prop
  | done {M : List Label} : Spells t M [] .done
  | idle {M M' : List Label} {a : Action} {next : Told → Pick → Tree} {S : List Line} (meet : Meeting t a M M' .none) (h : Always t M a Idle)
      (sub : ∀ u p, a.check u p → Spells t M' S (next u p)) : Spells t M S (.ask a next)
  | cue {M M' : List Label} {a : Action} {next : Told → Pick → Tree} {s : Line} {S : List Line} (meet : Meeting t a M M' (some s)) (h : Always t M a (s.Fits t))
      (sub : ∀ u p, a.check u p → Spells t M' S (next u p)) : Spells t M (s::S) (.ask a next)
  | stay {M M' : List Label} {a : Action} {next : Told → Pick → Tree} {s : Line} {S : List Line} (loose : s.Loose) (meet : Meeting t a M M' (some s)) (h : Always t M a (s.Fits t))
      (sub : ∀ u p, a.check u p → Spells t M' (s::S) (next u p)) : Spells t M (s::S) (.ask a next)
  | skip {M : List Label} {q : Tree} {s : Line} {S : List Line} (loose : s.Loose) (sub : Spells t M S q) : Spells t M (s::S) q

/-- What a thread names at the meetings of its path is what the labels say. -/
theorem Spells.names {t : Thread k} {e : Env Nat Loc} {q q' : Tree} {m n : Nat} {rs : List Rec} {ts : List (Option Item)} {M : List Label} {S : List Line}
    (p : (plan e).Path m q rs ts n q') (sp : Spells t M S q) : ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → x.act.meets = 1 → m ≤ x.m ∧
      ∀ y, M[x.m-m]? = some y → (∃ l o, Ev.meet l o x.told.ins ∈ x.recd.own.flatten) ∧
        ∀ {l : Loc} {o : Offer} {ins : Offers}, Ev.meet l o ins ∈ x.recd.own.flatten → y.Says (wp t) ⟨ln t,Nat.mod_lt _ (by decide)⟩ o := by
  induction p generalizing M S with
  | nil => simp
  | skip h _ _ => exact h.elim
  | @does m q r tg _ _ rs ts _ _ h _ ih =>
    cases tg with
    | none =>
      obtain ⟨-,rfl,rfl⟩ := h
      rintro (_|i) x hx one
      · cases hx
      · exact ih sp (i := i) hx one
    | some x =>
      obtain ⟨a,next,rfl,hx,good,rfl,rfl⟩ := h
      obtain ⟨xm,xa,xt,xp,xr⟩ := x
      obtain ⟨rfl,rfl,rfl,eff⟩ := hx
      obtain ⟨M',S',_,⟨-,mt⟩,sub⟩ : ∃ M' S' s, Meeting t xa M M' s ∧ Spells t M' S' (next xt xp) := by
        generalize hq : Tree.ask xa next = q0 at sp
        induction sp with
        | done => cases hq
        | idle mt _ sub => cases hq; exact ⟨_,_,_,mt,sub _ _ good.2⟩
        | cue mt _ sub => cases hq; exact ⟨_,_,_,mt,sub _ _ good.2⟩
        | stay _ mt _ sub => cases hq; exact ⟨_,_,_,mt,sub _ _ good.2⟩
        | skip _ _ ih' => exact ih' hq
      rintro (_|i) x hx one
      · cases hx
        refine ⟨le_rfl,fun y hy => ?_⟩
        rcases mt with ⟨h | rfl,rfl⟩ | ⟨-,z,rfl,own⟩
        · exact absurd (h.symm.trans one) (by decide)
        · simp at hy
        · simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at hy
          subst hy
          exact own eff
      · obtain ⟨le,h⟩ := ih sub (i := i) hx one
        refine ⟨by omega,fun y hy => h y ?_⟩
        rcases mt with ⟨h | rfl,rfl⟩ | ⟨h,z,rfl,-⟩
        · rwa [h,Nat.add_zero]
        · simp at hy
        · dsimp only at le hy ⊢
          rw [h] at le ⊢
          rwa [show x.m-xm = x.m-(xm+1)+1 by omega,List.getElem?_cons_succ] at hy

/-- The actions of a path at their places in the script. -/
structure Placed (t : Thread k) (S : List Line) (ts : List (Option Item)) (f : Nat → Nat) : Prop where
  mono : Monotone f
  fits : ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → Idle x ∨ ∃ s, S[f i]? = some s ∧ s.Fits t x
  /-- A cue that is no mere read has one action. -/
  full : ∀ {r s}, S[r]? = some s → ¬s.Loose → r < f ts.length →
    ∃ i x, i < ts.length ∧ ts[i]? = some (some x) ∧ f i = r ∧ s.Fits t x ∧ r < f (i+1)
  /-- What is done at such a cue goes past it. -/
  moves : ∀ {i : Nat} {x : Item} {s}, ts[i]? = some (some x) → S[f i]? = some s → ¬s.Loose → Idle x ∨ f i < f (i+1)

private def ahead (c : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => f i + c

theorem later {e : Env Nat Loc} {q q' : Tree} {m n : Nat} {rs : List Rec} {ts : List (Option Item)} (p : (plan e).Path m q rs ts n q') :
    ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → m ≤ x.m := by
  induction p with
  | nil => simp
  | skip h _ _ => exact h.elim
  | @does m q r tg _ _ rs ts _ _ h _ ih =>
    cases tg with
    | none =>
      obtain ⟨-,rfl,rfl⟩ := h
      rintro (_|i) x hx
      · cases hx
      · exact ih (i := i) hx
    | some x =>
      obtain ⟨a,next,rfl,⟨e1,-⟩,-,rfl,rfl⟩ := h
      rintro (_|i) y hx
      · cases hx; exact e1.ge
      · exact (Nat.le_add_right _ _).trans (ih (i := i) hx)

/-- The labels of the warp's barriers are at the cues of these, and each such cue's action has its label. -/
structure Labelled (M : List Label) (S : List Line) (ts : List (Option Item)) (f : Nat → Nat) (m : Nat) : Prop where
  start : ∀ s, S[0]? = some s → ¬s.Loose → f 0 = 0
  cue : ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → x.act.meets = 1 → ∀ {j n pc}, M[x.m-m]? = some (some (true,j,n,pc)) → S[f i]? = some (j,n,⟨pc,.warp pc,[]⟩)
  label : ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → x.act.meets = 1 → f i < f (i+1) → ∀ {j n c pc}, S[f i]? = some (j,n,c) → c.sync = .warp pc →
    M[x.m-m]? = some (some (true,j,n,pc))

theorem placed {t : Thread k} {e : Env Nat Loc} {q q' : Tree} {m n : Nat} {rs : List Rec} {ts : List (Option Item)} {M : List Label} {S : List Line}
    (p : (plan e).Path m q rs ts n q') (sp : Spells t M S q)
    (known : ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → x.act.meets = 1 → ∀ y, M[x.m-m]? = some y → ∀ q o, x.told.ins q = some o → y.Says (wp t) q o) :
    ∃ f, Placed t S ts f ∧ Labelled M S ts f m ∧ (q' = .done → ∀ {r s}, S[r]? = some s → ¬s.Loose → r < f ts.length) := by
  induction p generalizing M S with
  | nil =>
    refine ⟨fun _ => 0, ⟨fun _ _ _ => le_rfl, by simp, by simp, by simp⟩, ⟨by simp, by simp, by simp⟩, ?_⟩
    rintro rfl r s hs loose
    exfalso
    generalize hq : Tree.done = q at sp
    induction sp generalizing r with
    | done => simp at hs
    | skip h _ ih =>
      cases r with
      | zero => cases hs; exact loose h
      | succ r => exact ih known (r := r) hs hq
    | _ => cases hq
  | skip h _ _ => exact h.elim
  | @does m q r tg _ _ rs ts _ _ h path ih =>
    cases tg with
    | none =>
      obtain ⟨-,rfl,rfl⟩ := h
      obtain ⟨f,pf,lf,fin⟩ := ih sp fun {i} _ hx => known (i := i+1) hx
      refine ⟨ahead 0 f,⟨?_,?_,?_,?_⟩,⟨fun _ _ _ => rfl,?_,?_⟩,fun hd r s hs hl => fin hd hs hl⟩
      · refine monotone_nat_of_le_succ fun i => ?_
        cases i with
        | zero => exact Nat.zero_le _
        | succ i => exact pf.mono (Nat.le_succ i)
      · rintro (_|i) x hx
        · cases hx
        · exact pf.fits (i := i) hx
      · intro r s hs hl lt
        obtain ⟨i,x,hi,hx,hf,fit,nx⟩ := pf.full hs hl lt
        exact ⟨i+1,x,Nat.succ_lt_succ hi,hx,hf,fit,nx⟩
      · rintro (_|i) x s hx hs hl
        · cases hx
        · exact pf.moves (i := i) hx hs hl
      · rintro (_|i) x hx
        · cases hx
        · exact lf.cue (i := i) hx
      · rintro (_|i) x hx
        · cases hx
        · exact lf.label (i := i) hx
    | some x =>
      obtain ⟨a,next,rfl,hx,good,rfl,rfl⟩ := h
      obtain ⟨xm,xa,xt,xp,xr⟩ := x
      obtain ⟨rfl,rfl,rfl,eff⟩ := hx
      have same {M M' s} (mt : Meeting t xa M M' s) {i : Nat} {x : Item} (hx : ts[i]? = some (some x)) : M[x.m-xm]? = M'[x.m-(xm+xa.meets)]? := by
        have le := later path hx
        rcases mt.2 with ⟨h | rfl,rfl⟩ | ⟨h,z,rfl,-⟩
        · rw [h,Nat.add_zero]
        · simp
        · dsimp only at le ⊢; rw [h] at le ⊢
          rw [show x.m-xm = x.m-(xm+1)+1 by omega,List.getElem?_cons_succ]
      have onward {M M' s} (mt : Meeting t xa M M' s) (known : ∀ {i : Nat} {x : Item}, (some ⟨xm,xa,xt,xp,xr⟩ :: ts)[i]? = some (some x) → x.act.meets = 1 → ∀ y, M[x.m-xm]? = some y → ∀ q o, x.told.ins q = some o → y.Says (wp t) q o) :
          ∀ {i : Nat} {x : Item}, ts[i]? = some (some x) → x.act.meets = 1 → ∀ y, M'[x.m-(xm+xa.meets)]? = some y → ∀ q o, x.told.ins q = some o → y.Says (wp t) q o :=
        fun {i} _ hx one y hy => known (i := i+1) hx one y ((same mt hx).trans hy)
      have hears {M} (known : ∀ {i : Nat} {x : Item}, (some ⟨xm,xa,xt,xp,xr⟩ :: ts)[i]? = some (some x) → x.act.meets = 1 → ∀ y, M[x.m-xm]? = some y → ∀ q o, x.told.ins q = some o → y.Says (wp t) q o) : Known t xa M xt :=
        fun one y hy q o ho => known (i := 0) rfl one y (by simpa [List.head?_eq_getElem?] using hy) q o ho
      generalize hq : Tree.ask xa next = q0 at sp
      induction sp with
      | done => cases hq
      | idle mt hid sub =>
        cases hq
        obtain ⟨f,pf,lf,fin⟩ := ih (sub _ _ good.2) (onward mt known)
        refine ⟨ahead 0 f,⟨?_,?_,?_,?_⟩,⟨fun _ _ _ => rfl,?_,?_⟩,fun hd r s hs hl => fin hd hs hl⟩
        · refine monotone_nat_of_le_succ fun i => ?_
          cases i with
          | zero => exact Nat.zero_le _
          | succ i => exact pf.mono (Nat.le_succ i)
        · rintro (_|i) x hx
          · cases hx; exact .inl (hid _ _ _ _ eff good.1 good.2 (hears known))
          · exact pf.fits (i := i) hx
        · intro r s hs hl lt
          obtain ⟨i,x,hi,hx,hf,fit,nx⟩ := pf.full hs hl lt
          exact ⟨i+1,x,Nat.succ_lt_succ hi,hx,hf,fit,nx⟩
        · rintro (_|i) x s hx hs hl
          · cases hx; exact .inl (hid _ _ _ _ eff good.1 good.2 (hears known))
          · exact pf.moves (i := i) hx hs hl
        · rintro (_|i) x hx one j n pc hy
          · cases hx; simp only [Nat.sub_self,← List.head?_eq_getElem?] at hy; cases (mt.1 one).1 _ _ _ hy
          · exact lf.cue (i := i) hx one ((same mt hx).symm.trans hy)
        · rintro (_|i) x hx one lt j n c pc hs way
          · cases hx; rw [show ahead 0 f 1 = 0 from lf.start _ hs fun h => by cases way.symm.trans h.1] at lt; exact absurd lt (Nat.lt_irrefl _)
          · exact (same mt hx).trans (lf.label (i := i) hx one lt hs way)
      | @cue _ _ _ _ c S mt hc sub =>
        cases hq
        obtain ⟨f,pf,lf,fin⟩ := ih (sub _ _ good.2) (onward mt known)
        have hc := hc _ _ _ _ eff good.1 good.2 (hears known)
        refine ⟨ahead 1 f,⟨?_,?_,?_,?_⟩,⟨fun _ _ _ => rfl,?_,?_⟩,?_⟩
        · refine monotone_nat_of_le_succ fun i => ?_
          cases i with
          | zero => exact Nat.zero_le _
          | succ i => exact Nat.succ_le_succ (pf.mono (Nat.le_succ i))
        · rintro (_|i) x hx
          · cases hx; exact .inr ⟨_,rfl,hc⟩
          · exact pf.fits (i := i) hx
        · rintro (_|r) s hs hl lt
          · cases hs
            exact ⟨0,_,Nat.succ_pos _,rfl,rfl,hc,Nat.succ_pos _⟩
          · obtain ⟨i,x,hi,hx,hf,fit,nx⟩ := pf.full (r := r) hs hl (Nat.lt_of_succ_lt_succ lt)
            exact ⟨i+1,x,Nat.succ_lt_succ hi,hx,congrArg (·+1) hf,fit,Nat.succ_lt_succ nx⟩
        · rintro (_|i) x s hx hs hl
          · exact .inr (Nat.succ_pos _)
          · exact (pf.moves (i := i) hx (by simpa [ahead] using hs) hl).imp id Nat.succ_lt_succ
        · rintro (_|i) x hx one j n pc hy
          · cases hx; simp only [Nat.sub_self,← List.head?_eq_getElem?] at hy; exact (mt.1 one).1 _ _ _ hy
          · exact lf.cue (i := i) hx one ((same mt hx).symm.trans hy)
        · rintro (_|i) x hx one lt j n c pc hs way
          · cases hx; cases hs; simpa only [Nat.sub_self,← List.head?_eq_getElem?] using (mt.1 one).2 _ _ _ _ rfl way
          · exact (same mt hx).trans (lf.label (i := i) hx one (Nat.lt_of_succ_lt_succ lt) hs way)
        · rintro hd (_|r) s hs hl
          · exact Nat.succ_pos _
          · exact Nat.succ_lt_succ (fin hd (r := r) hs hl)
      | @stay _ _ _ _ c S loose mt hc sub =>
        cases hq
        obtain ⟨f,pf,lf,fin⟩ := ih (sub _ _ good.2) (onward mt known)
        have hc := hc _ _ _ _ eff good.1 good.2 (hears known)
        refine ⟨ahead 0 f,⟨?_,?_,?_,?_⟩,⟨fun _ _ _ => rfl,?_,?_⟩,fun hd r s hs hl => fin hd hs hl⟩
        · refine monotone_nat_of_le_succ fun i => ?_
          cases i with
          | zero => exact Nat.zero_le _
          | succ i => exact pf.mono (Nat.le_succ i)
        · rintro (_|i) x hx
          · cases hx; exact .inr ⟨_,rfl,hc⟩
          · exact pf.fits (i := i) hx
        · intro r s hs hl lt
          obtain ⟨i,x,hi,hx,hf,fit,nx⟩ := pf.full hs hl lt
          exact ⟨i+1,x,Nat.succ_lt_succ hi,hx,hf,fit,nx⟩
        · rintro (_|i) x s hx hs hl
          · cases hs; exact (hl loose).elim
          · exact pf.moves (i := i) hx hs hl
        · rintro (_|i) x hx one j n pc hy
          · cases hx; simp only [Nat.sub_self,← List.head?_eq_getElem?] at hy; exact (mt.1 one).1 _ _ _ hy
          · exact lf.cue (i := i) hx one ((same mt hx).symm.trans hy)
        · rintro (_|i) x hx one lt j n c pc hs way
          · cases hx; cases hs; cases way.symm.trans loose.1
          · exact (same mt hx).trans (lf.label (i := i) hx one lt hs way)
      | @skip _ _ c S loose _ ih' =>
        obtain ⟨f,pf,lf,fin⟩ := ih' known hq
        refine ⟨fun i => f i + 1,⟨fun _ _ h => Nat.succ_le_succ (pf.mono h),fun hx => pf.fits hx,?_,fun hx hs hl => (pf.moves hx hs hl).imp id Nat.succ_lt_succ⟩,⟨fun _ hs hl => by cases hs; exact (hl loose).elim,lf.cue,fun hx one lt _ _ _ _ hs => lf.label hx one (Nat.lt_of_succ_lt_succ lt) hs⟩,?_⟩
        · rintro (_|r) s hs hl lt
          · cases hs; exact (hl loose).elim
          · obtain ⟨i,x,hi,hx,hf,fit,nx⟩ := pf.full (r := r) hs hl (Nat.lt_of_succ_lt_succ lt)
            exact ⟨i,x,hi,hx,congrArg (·+1) hf,fit,Nat.succ_lt_succ nx⟩
        · rintro hd (_|r) s hs hl
          · exact Nat.succ_pos _
          · exact Nat.succ_lt_succ (fin hd (r := r) hs hl)

end Tree
end Lachesis.GatedDelta
#print axioms Lachesis.GatedDelta.Tree.placed
#print axioms Lachesis.GatedDelta.Tree.Spells.names
