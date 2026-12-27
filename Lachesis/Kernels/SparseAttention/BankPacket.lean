import Kernels.SparseAttention.PeerByte
import Kernels.SparseAttention.Notices
import Kernels.SparseAttention.ShieldLetters
import Proofs.Kit.Copy

/-! # Every record relative to the barrier bank

An input transfer may write its data and signal a barrier in the
same unit. The packet retains both effects and separates their
footprints. Softmax and mask stores are also distinguished so their
writer and stage can be recovered. -/

namespace Lachesis.SparseAttention.Bank
open Front

def Cell (o : Nat) : Prop := 229400 ≤ o ∧ o < 229624
def Mask (o : Nat) : Prop := 229376 ≤ o ∧ o < 229400
def Slot (o : Nat) : Prop := Soft.PeerByte o ∨ Mask o

def Safe (l : Loc) (wr : Bool) (boot : Prop := False) : Prop :=
  ∀ c o, l = sm c o → ¬Cell o ∧ (wr = true → ¬Slot o) ∧
    (o < 204800 ∨ 221184 ≤ o ∧ o < 229376 ∨ boot ∧ 229648 ≤ o ∧ o < 229652 ∨
      wr = false ∧ 230688 ≤ o ∧ o < 230704)

def Clean (ls : List Loc) : Prop := ∀ l ∈ ls, Safe l true

def Word (o : Nat) : Prop := 229400 ≤ o ∧ o+8 ≤ 229640 ∧ o%8 = 0

def pledge (o : Nat) : Nat :=
  if o = 229400 then 65536 else if o = 229408 then 8192 else
  if 229488 ≤ o ∧ o < 229536 then 32768 else if o = 229624 then 16 else 0

def payment (o : Nat) : Nat :=
  if o = 229400 then 8192 else if o = 229408 then 4096 else 512

def Stages (boot : Prop) (xs : List (List (Ev Loc))) : Prop :=
  ∀ st ∈ xs, ∀ a : Access Loc Empty .thread, .acc a ∈ st → ∀ l ∈ a.fp, Safe l a.op.writes boot

structure Quiet (boot : Prop) (r : Rec) : Prop where
  own : Stages boot r.own
  unit : ∀ st ∈ r.unit, ∀ a ∈ st, ∀ l ∈ a.fp, Safe l true

def Touch (r : Rec) (l : Loc) : Prop :=
  (∃ st ∈ r.own, ∃ a : Access Loc Empty .thread, .acc a ∈ st ∧ l ∈ a.fp) ∨
  (∃ st ∈ r.unit, ∃ a ∈ st, l ∈ a.fp)

/-- All actions with a barrier word. A tile's additional zero-fill
does not contribute another arrival. -/
inductive Tag (c : Nat) : MbOp → Rec → Prop
  | wait {o n u v} (range : Word o) :
      Tag c (.wait o n) (Shield.waitRec c o n u v)
  | arrive {o n i v} (range : Word o) (seat : pledge o ≠ 0 → i = 0) :
      Tag c (.arrive o n i) (Shield.arriveRec c o (pledge o) v)
  | complete {o n i v} (range : Word o) (box : 229488 ≤ o ∧ o < 229536) (seat : i > 0) :
      Tag c (.arrive o n i)
        ⟨[[.acc ⟨mb c o,.rmw (.strong (.relaxed,.relaxed) .cluster)
          (.mb 0 (-8192)) none v⟩]],[]⟩
  | tile {o n i src dst pad u v} (range : Word o)
      (box : o = 229400 ∨ o = 229408 ∨ 229488 ≤ o ∧ o < 229536) (seat : i > 0)
      (read : Clean src) (write : Clean dst) (zero : Clean pad) :
      Tag c (.arrive o n i) (tileRec src dst (mb c o) pad (payment o) u v)
  | commit {o n v} (range : Word o) (box : 229416 ≤ o ∧ o < 229488) :
      Tag c (.arrive o n 0) ⟨[[.issue .commit]],[[.signal (mb c o) (.mb 1 0) v]]⟩
  | rotary {n i v} : Tag c (.arrive 229536 n i)
      ⟨[[.issue .cpArrive]],[[.signal (mb c 229536) (.mb 1 0) v]]⟩
  | request {n raw v} : Tag c (.arrive 229624 n 1) (Shield.askRec c raw v)

variable {k : KLaunch}

inductive Packet (boot : Prop) (t : Thread k) : Option MbOp → Rec → Prop
  | idle {r} (quiet : Quiet boot r) : Packet boot t none r
  | fetch {ls : List (List Loc)} {u : Told} (hw : wp t < 4)
      (slots : ∀ fp ∈ ls, ∀ l ∈ fp, ∃ o, l = sm t.1 o ∧ Slot o) :
      Packet boot t none ⟨[ls.zipIdx.map fun (l,j) => .acc ⟨l,.read .weak .ret (u.own j)⟩],[]⟩
  | soft {fp : List Loc} {n : Nat} (hw : wp t < 4)
      (away : ∀ l ∈ fp, ∀ c o, l = sm c o → Soft.PeerByte o) :
      Packet boot t none ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩
  | mask {stage n} (hw : wp t = 9) (hl : ln t < 8) (hs : stage < 3) :
      Packet boot t none ⟨[[.acc ⟨[sm t.1 (229376+8*stage+ln t)],.write .weak n⟩]],[]⟩
  | fresh {w : Nat × MbCount} (range : Word w.1) : Packet boot t none (History.fresh t.1 w)
  | tick {a r} (tag : Tag t.1 a r) : Packet boot t (some a) r

end Lachesis.SparseAttention.Bank
