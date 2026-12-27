import Kernels.SparseAttention.SharedOStep
import Kernels.SparseAttention.MemoryRegion

/-! # Identifying a transfer by the instruction's record -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {s z : Frame} {r : Rec} {a : Action} {next : Told → Pick → Tree}

def Spot (r : Rec) (a : Access Loc Empty .thread) :=
  ∃ xs, r.own[0]? = some xs ∧ Ev.acc a ∈ xs

inductive Scratch (t : Thread k) (s : Frame) (c z : Nat) (r : Rec) :
    Access Loc Empty .thread → Prop
  | store {fp n} (single : r.own[0]? = some [Ev.acc ⟨fp,.write .weak n⟩])
      (slot : ∃ a : Soft.Slot, a.Fits t (sm c z) ∧ match a with
        | .score _ => s.x%2 = 1
        | .scalar b => (s.x/2 + (if b = 229664 then 4 else 0))%5 = s.y%5) :
      Scratch t s c z r ⟨fp,.write .weak n⟩
  | load {fp val} (cta : t.1.val = c)
      (slot : (∃ j < 8, ∃ u < 16, z = Soft.exchange (wp t) (ln t) j + u ∧ s.x%2 = 0) ∨
        (∃ b, (b = 229664 ∨ b = 230176) ∧ ∃ u < 4, z = b + Soft.other t + u ∧
          (s.x/2 + (if b = 229664 then 0 else 1))%5 = s.y%5)) :
      Scratch t s c z r ⟨fp,.read .weak .ret val⟩

def AtRow (H : History k d) (t : Thread k) (w p I : Nat) :=
  Visit k t.1 0 0 (tasks k H.runs t.1) w p I

def Pack (H : History k d) (t : Thread k) (s : Frame) (r : Rec) :=
  ∃ w p I a v n, AtRow H t w p I ∧ a < 4 ∧ v < 8 ∧
    (∃ clear, s = batch (I+tiles k w-1) p a v clear) ∧
    r.own[0]? = some [Ev.acc ⟨smBytesAt t.1 (Output.dest ((I+tiles k w-1)%3) t.2 a v) 16,
      .write .weak n⟩]

def Send (H : History k d) (t : Thread k) (s : Frame) (r : Rec) :=
  ∃ w p I a v, AtRow H t w p I ∧ a < 4 ∧ wp t < 2 ∧ elected t ∧
    s = batch (I+tiles k w-1) p (a+1) 0 true ∧
    r = storeRec (Box.Head.out.bank t.1 ((I+tiles k w-1)%3) (Output.strip (wp t) a))
      (Box.Head.out.host k w (Output.strip (wp t) a)) v

def OutputBell (H : History k d) (t : Thread k) (s : Frame) :=
  ∃ w p I, AtRow H t w p I ∧
    I+tiles k w+5*p < s.y ∧ s.y ≤ I+tiles k w+5*p+4

def Weak (a : Access Loc Empty .thread) :=
  (∃ n, a.op = .write .weak n) ∨ ∃ v, a.op = .read .weak .ret v

def Bell (t : Thread k) (r : Rec) :=
  ∃ st v, r.own[2]? = some st ∧ Named.arrival t.1 .all v ∈ st

def Accesses (t : Thread k) (s : Frame) (r : Rec) :=
  ∀ a, Spot r a → Weak a → ∀ c z, Soft.PeerByte z → sm c z ∈ a.fp → Scratch t s c z r a

structure Report (H : History k d) (t : Thread k) (s : Frame) (tick : Option MbOp) (r : Rec) : Prop where
  peer : Accesses t s r
  chunk : Chunk r → Pack H t s r
  bulk : Bulk r → Send H t s r
  bell : Bell t r → s.clear = true ∧ (s.sends = .drained ∨ OutputBell H t s)
  reset : ∀ p, tick = some (.arrive 229560 p t.2) → s.clear = true ∧ s.sends = .drained

inductive Checks (H : History k d) (t : Thread k) : Frame → Tree → Prop
  | done {frame : Frame} : Checks H t frame .done
  | ask {start stop : Frame} {act : Action} {next : Told → Pick → Tree}
      (site : ∀ m u v r, act.effect m u v r →
        Report H t start act.tick r ∧ (r.fails = false → Step H t start stop act.tick r))
      (more : ∀ u v, Checks H t stop (next u v)) : Checks H t start (.ask act next)

structure Simple (t : Thread k) (r : Rec) : Prop where
  small : ¬Chunk r
  one : ¬Bulk r
  quiet : Quiet t r
  silent : ¬Bell t r

theorem nonstore (s : Frame) (hr : ¬Door r) (no : Cursor.isStore r = false) :
    Opens s s none r := by
  unfold Opens
  split
  · trivial
  · exact .inr ⟨by assumption,rfl,no⟩
  · exact ⟨rfl,hr,.inr ⟨_,by assumption,by simp [no]⟩⟩

theorem simple {tick : Option MbOp} (h : Simple t r) (peer : Accesses t s r)
    (off : ∀ p, tick ≠ some (.arrive 229560 p t.2))
    (win : Opens s s tick r) :
    Report H t s tick r ∧ (r.fails = false → Step H t s s tick r) :=
  ⟨⟨peer,fun y => (h.small y).elim,fun y => (h.one y).elim,fun y => (h.silent y).elim,
    fun _ y => (off _ y).elim⟩,fun _ => idle h.quiet h.small h.one win⟩

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.simple
