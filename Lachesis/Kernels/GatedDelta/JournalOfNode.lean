import Kernels.GatedDelta.Fair
import Kernels.GatedDelta.ProtocolJoined
import Kernels.GatedDelta.MeetExchange

/-! # What a path does to the mbarriers

A thread's path keeps off the first 560 bytes of its block's shared
memory, but for the initialization, the waits and the arrivals. This is
asked also of a record that waits, whose checks have not been shown, so
that it holds at a stall. A path also says in which order its waits and its meetings come: this
order is the same for all the lanes of a warp. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded}

/-- Not a byte of an mbarrier, nor the word of the barrier behind which they are ready. -/
def Clean : Loc → Prop
  | .byte v (some (_, none)) o => v = smem → 560 ≤ o
  | .bar _ i => i ≠ Bar.start.id
  | _ => True

/-- A place of the buffers or of the arguments. The arguments are only read. -/
def Calm (write : Bool) : Loc → Prop
  | .byte v none _ => write = false ∧ ∃ i < 31, v = parName i
  | .byte v (some (_, none)) o => v = smem ∧ 1024 ≤ o
  | .cell .. => True
  | _ => False

/-- The exchange of a map's 128 bits. -/
def swaps : Upd → Bool
  | .atom .exch [_] 128 => true
  | _ => false

/-- An ordinary access, or the exchange that puts an edited map in its place. -/
def mild {R : Type} {p : Perf} : _root_.Lachesis.Op R p → Bool
  | .read .weak .ret _ | .read .weak (.feed _) _ | .write .weak _ | .copy _ => true
  | .rmw .weak u none _ => swaps u
  | _ => false

/-- The address of the map that a unit reads. -/
def boxed {R : Type} {p : Perf} : _root_.Lachesis.Op R p → Option Nat
  | .read .weak (.feed (.map a)) _ => some a
  | _ => none

/-- What a thread does to the host's memory. Warp 9 keeps the maps of the inputs, and warp 11 that of the output. -/
inductive Host (t : Thread k) {R : Type} {p : Perf} (op : _root_.Lachesis.Op R p) (fp : List Loc) : Prop
  | input {x : Arr} (h : op.writes = false) (hx : x ∉ [Arr.out, .pool, .work]) (hl : ∀ l ∈ fp, ∃ j < x.size k, k.allocLoc 1 (x.addr k + j) = some l)
  /-- Two words of the thread's row, in a task of its block: those that are resumed, or those that it leaves. -/
  | state {i q slot : Nat} (hp : p = .thread) (hw : 4 ≤ wp t ∧ wp t < 8) (hi : i < tasks k t.1) (hq : q < 64)
      (hs : slot = readSlot k (seqNo k t.1 i) ∧ readSlot k (seqNo k t.1 i) ≠ 0xffffffff ∨ op.writes = true ∧ slot = writeSlot k (seqNo k t.1 i))
      (hf : fp = gl k (stateAt k slot (headNo k t.1 i) (t.2 - 128) (2*q)) 8)
  | edit {q : Fin 4} (h : op.writes = true) (hw : wp t = if q = 3 then 11 else 9) (hl : ∀ l ∈ fp, l ∈ gl k (work k t.1 q) 128)
  | box {q : Fin 4} (h : boxed op = some (work k t.1 q)) (hw : wp t = if q = 3 then 11 else 9) (hf : fp = gl k (work k t.1 q) 128)
  /-- Half a tile of the output, of a task of the block. -/
  | tile {i r u : Nat} (h : op.writes = true ∧ op.reads = false) (hw : wp t = 11) (hi : i < tasks k t.1) (hu : u < 2)
      (hf : fp = tileGlobal k 3 (start k (seqNo k t.1 i + 1)) (headNo k t.1 i) (start k (seqNo k t.1 i) + 64*r) u) (hl : ∀ l ∈ fp, ∃ a, k.allocLoc 1 a = some l)

/-- An access with no part in the synchronization: a read or a write within the block and the arguments, or an access to the host's memory. -/
def Aside {R : Type} {p : Perf} (t : Thread k) (op : _root_.Lachesis.Op R p) (fp : List Loc) : Prop :=
  (op.reads && op.writes) = false ∧ (∀ l ∈ fp, Calm op.writes l) ∨ Host t op fp

/-- A unit's access with no part in the synchronization. -/
def Quiet (t : Thread k) (b : Access Loc Nat .unit) : Prop := mild b.op = true ∧ Aside t b.op b.fp

/-- An event with no part in the synchronization. -/
def Mild (t : Thread k) : Ev Loc → Prop
  | .acc a => mild a.op = true ∧ Aside t a.op a.fp
  | .meet .. => False
  | _ => True

/-- What a lane offers where rows of matrices are loaded or stored. -/
def Rows (q : Nat) (o : Offer) : Prop :=
  q < 8 * Site.matrices o.site → ∃ x, o.arg = adr x ∧ x % 16 = 0 ∧ x + 16 ≤ smBytes ∧ 1024 ≤ x

/-- What lies ahead of a warp, in order: its waits (`op`) and its meetings, by what they do beside meeting. -/
inductive Beat
  | meet
  | bar (x : Bar)
  /-- The warp gives registers back, at this line. -/
  | regs (pc : Nat)
  /-- It takes the Tensor Memory, gives up the right to take more, and frees it. -/
  | take | give | free
  /-- Each lane returns the state for the last time in a task, in this phase. -/
  | back (m : Nat)
  | op (o : MbOp)
  deriving DecidableEq

namespace Beat

def meets : Beat → Bool
  | .op _ | .back _ => false
  | _ => true

/-- What a lane does behind the meeting. -/
def tail (t : Thread k) (m : Nat) (u : Told) (v : Pick) : Beat → List (List (Ev Loc))
  | .bar x => barEvs (.bar t.1 x.id) (x.count,none) 0 x.size 1 true (u.own 2) (u.own 3)
  | .regs pc => [[.acc ⟨[.wg t.1 (wp t / 4)], .rmw .weak (.wg pc (32 * (wp t % 4) + ln t) (2^128 - 1)) none (u.own 2)⟩]]
  | .take => Tree.allocTail t m u v (rectangle t.1 0 128 512)
  | .give => if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.relinquish 0) none (u.own 2)⟩]] else []
  | .free => if ln t = 0 then [[.acc ⟨[.alloc t.1 1], .rmw .weak (.dealloc 0 0 16) none (u.own 2)⟩,
      .acc ⟨rectangle t.1 0 128 512, .rmw .weak (.dealloc 0 0 16) none (u.own 3)⟩]] else []
  | _ => []

/-- The base that the first lane chooses is column 0, and there is room. -/
def chosen (t : Thread k) (u : Told) (v : Pick) : Beat → Prop
  | .take => ln t = 0 → (32 * v.num 0) % 2^32 = 0 ∧ ((Cond.room 16).eval (u.own 2) = some true → (u.own 2).fits (v.num 0) 16)
  | _ => True

/-- The meeting's own events. -/
def Own (t : Thread k) (e : Ev Loc) : Prop := ∃ m, (∃ o ins, e = .meet (.meet t.1 (wp t) full m) o ins) ∨
  (∃ s v, e = .acc ⟨[.meet t.1 (wp t) full m], .rmw s .rendezvousArrive none v⟩) ∨ ∃ s v, e = .acc ⟨[.meet t.1 (wp t) full m], .read s (.wait (.reached 32)) v⟩

/-- What the events of the meeting's record may be. -/
def Grade (t : Thread k) (e : Ev Loc) : Beat → Prop
  | .meet => Own t e ∨ Mild t e
  | _ => ∀ l ∈ e.fp, Clean l

end Beat

/-- What a path has still to do: the words to initialize before the barrier of all threads, if that is ahead, and the
waits and meetings. It has met its warp since its last wait (`met`), and has had a `tcgen05` fence since the barrier
(`fenced`). -/
structure Due where
  seeds : Option (List MbWord)
  beats : List Beat
  met : Bool := false
  fenced : Bool := false

namespace Action
variable (t : Thread k) (a : Action)

/-- The records of the action of which an execution can have an event: those that are good, and those that wait, which it can have in part. -/
def Does (m : Nat) (u : Told) (r : Rec) : Prop :=
  ∃ p, a.effect m u p r ∧ (r.fails = false ∧ a.check u p ∨ ∃ x, Ev.acc x ∈ r.own.flatten ∧ x.op.blocks = true)

/-- An action with no part in the synchronization. -/
def Quiet : Prop := a.tick = none ∧ a.meets = 0 ∧ ∀ {m u r}, a.Does m u r →
  (∀ e ∈ r.own.flatten, Mild t e) ∧ ∀ b ∈ r.unit.flatten, GatedDelta.Quiet t b

/-- What a meeting does beside meeting. -/
def Shape : Beat → Prop
  | .meet => True
  | .op _ | .back _ => False
  | b => ∃ (pc arg : Nat) (ok : Offers → Bool), ∀ {m u r}, a.Does m u r → ∃ v, b.chosen t u v ∧
      r = Tree.meetRecord t m pc arg false (ok u.ins) (b.tail t m u v) true u

/-- A meeting of the warp. What follows it may rest on what the other lanes offered. A lane waits for nothing before it
has come, and then for the others first. -/
structure Gathers (b : Beat) : Prop where
  tick : a.tick = none
  one : a.meets = 1
  offer : ∀ {m u r l o ins}, a.Does m u r → Ev.meet l o ins ∈ r.own.flatten → l = .meet t.1 (wp t) full m ∧ ins = u.ins ∧ Rows (ln t) o
  clean : ∀ {m n j : Nat} {u : Told} {r : Rec} {e : Ev Loc}, a.Does m u r → (r.own[n]?).bind (·[j]?) = some e → b.Grade t e ∨
    (∃ i < n, ∃ s v, (r.own[i]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet t.1 (wp t) full m], .read s (.wait (.reached 32)) v⟩)) ∧
    (∃ (i : Nat) (o : Offer), (r.own[i]?).bind (·[0]?) = some (Ev.meet (Loc.meet t.1 (wp t) full m) o u.ins)) ∧
    ((∀ q o, u.ins q = some o → Rows q o) → b.Grade t e)
  unit : ∀ {m u r}, a.Does m u r → ∀ b ∈ r.unit.flatten, GatedDelta.Quiet t b
  comes : ∀ {m u r}, a.Does m u r → (r.fails = false ∨ ∃ x, Ev.acc x ∈ r.own.flatten ∧ x.op.blocks = true) → ∃ i ≤ 1,
    (∃ s v, (r.own[i]?).bind (·[1]?) = some (Ev.acc ⟨[Loc.meet t.1 (wp t) full m], .rmw s .rendezvousArrive none v⟩)) ∧
    (∃ s v, (r.own[i+1]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet t.1 (wp t) full m], .read s (.wait (.reached 32)) v⟩)) ∧
    ∀ {n j x}, (r.own[n]?).bind (·[j]?) = some (Ev.acc x) → x.op.blocks = true → n = i+1 ∧ j = 0 ∨ i+1 < n ∧ b ≠ .meet

structure Meets (b : Beat) : Prop extends a.Gathers t b where
  shape : a.Shape t b

/-- An arrival: the thread's exchange, or a signal of the unit it issues. A `tcgen05` unit starts behind a fence. -/
def Arrives (fenced : Bool) (x : MbWord) (m p : Nat) : Prop :=
  a.tick = some (.arrive x m p) ∧ a.meets = 0 ∧ ∀ {n u r}, a.Does n u r → match Protocol.signal (wp t) x p with
    | none => ∃ v, r = ⟨[[.acc ⟨mb t.1 x.off, .rmw (.strong (.relaxed, .release) .cta) (x.mode.upd p) (some .ret) v⟩]], []⟩
    | some j => ∃ op v, r.own = [[.issue op]] ∧ (op.tcgen05 = true → fenced = true) ∧
        (r.unit[0]?).bind (·[j]?) = some (.signal (mb t.1 x.off) (x.mode.upd p) v) ∧
        ∀ i n b, (r.unit[i]?).bind (·[n]?) = some b → (i = 0 ∧ n = j) ∨ GatedDelta.Quiet t b

/-- One action, from what is due before it to what is due after it. -/
inductive Keeps (t : Thread k) : Due → Action → Due → Prop
  | quiet {s : Due} {a : Action} (h : a.Quiet t) : Keeps t s a s
  | fence {bs : List Beat} {b f : Bool} : Keeps t ⟨none, bs, b, f⟩
      { effect := fun _ _ _ r => r = ⟨[[.fence .tcAfter]], []⟩ } ⟨none, bs, b, true⟩
  | meet {ws : Option (List MbWord)} {bs : List Beat} {b f : Bool} {a : Action} {x : Beat} (h : a.Meets t x) :
      Keeps t ⟨ws, x :: bs, b, f⟩ a ⟨ws, bs, true, f⟩
  | init {w : MbWord} {ws : List MbWord} {bs : List Beat} {b f : Bool} (h : wp t = 0 ∧ elected t) :
      Keeps t ⟨some (w :: ws), bs, b, f⟩ { effect := fun _ _ _ r => r = ⟨[[.acc ⟨mb t.1 w.off, .fresh w.initial⟩]], []⟩ } ⟨some ws, bs, b, f⟩
  | start {bs : List Beat} {b f : Bool} : Keeps t ⟨some [], .bar .start :: bs, b, f⟩
      (Tree.meeting t 356 0 false (ArgOk 0) (fun u _ => barEvs (.bar t.1 0) (0, none) 0 384 1 true (u.own 2) (u.own 3))
        (fun _ _ => true) (fun _ _ => True)) ⟨none, bs, false, false⟩
  | wait {x : MbWord} {m : Nat} {bs : List Beat} {b f : Bool} : Keeps t ⟨none, (.op (.wait x m)) :: bs, b, f⟩
      { tick := some (.wait x m), effect := fun _ u _ r => r =
        ⟨[[.acc ⟨mb t.1 x.off, .read (.strong .relaxed .cta) (.test (.parity (m % 2 == 0))) (u.own 0)⟩],
          [.acc ⟨mb t.1 x.off, .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) (u.own 1)⟩]], []⟩ }
      ⟨none, bs, false, f⟩
  /-- A read of the word that holds the base of the Tensor Memory, behind the barrier of all who use it. -/
  | handle {s : Due} {check : Told → Pick → Prop} (who : wp t ≤ 8 ∨ wp t = 10) (past : .bar .alloc ∉ s.beats) (start : s.seeds = none) :
      Keeps t s (Tree.read [GatedDelta.handle t.1] check) s
  /-- Warps 0 to 7 arrive for the last time before the barrier at which they finish. -/
  | arrive {x : MbWord} {m p : Nat} {bs bs' : List Beat} {b f : Bool} {a : Action} (h : a.Arrives t f x m p)
      (joined : Protocol.across (wp t) x.channel x.back p → b = true) (live : wp t < 8 → .bar .finish ∈ bs')
      (last : bs = bs' ∨ x = Protocol.returned ∧ bs = .back m :: bs') : Keeps t ⟨none, bs, b, f⟩ a ⟨none, bs', b, f⟩

end Action

/-- Each action of the tree keeps to what is due, and at its end nothing is. -/
inductive Tree.Keeps (t : Thread k) : Due → Tree → Prop
  | done {s : Due} (h : s.beats = []) : Keeps t s .done
  | ask {s s' : Due} {a : Action} {next : Told → Pick → Tree} (h : a.Keeps t s s')
      (sub : ∀ u p, a.check u p → Keeps t s' (next u p)) : Keeps t s (.ask a next)

/-- Every lane of warp `w` of block `c` keeps to the order `bs c w` of waits and meetings. -/
def Paths.Kept (P : Paths k d) (bs : Nat → Nat → List Beat) : Prop :=
  ∀ t : Thread k, (P.body t).Keeps t ⟨none, bs t.1 (wp t), false, false⟩

end Lachesis.GatedDelta
