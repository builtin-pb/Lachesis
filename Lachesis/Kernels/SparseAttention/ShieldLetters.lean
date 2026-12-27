import Kernels.SparseAttention.ShieldStep
import Proofs.Kit.StepFacts

/-! # Scheduler records in arbitrary execution prefixes

As in FA4Causal.TableDefs, the invariant includes records past failure.
Only the gather shuffle and the election of the issuing lane require
what their meetings say to determine a role or an address. -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

variable {k : KLaunch}

def Out (e : Env Reg Loc) (t : Thread k) (s : State) (r : Rec) (z : State) : Prop :=
  Step e t s r z ∧ (s.pc = 2430 → z.regs 2700 = some (if elected t then 1 else 0))

def Protected (o : Nat) : Prop := (229624 ≤ o ∧ o < 229640) ∨ (230688 ≤ o ∧ o < 230704)

/-- No other thread record accesses the two scheduler barriers, response,
or CTA barrier zero. A unit reading a matrix may read arbitrary shared
bytes until its descriptor is known. Only unit writes count here. -/
def Mild (l : Loc) (wr : Bool) : Prop :=
  (∀ c p, l = sm c p → ¬Protected p ∧ (wr = true → ¬(229648 ≤ p ∧ p < 229652))) ∧
    ∀ c, l ≠ .bar c 0

def MildU (l : Loc) (wr : Bool) : Prop :=
  (∀ c b, l ≠ .bar c b) ∧
    (wr = true → ∀ c p, l = sm c p → ¬Protected p ∧ ¬(229648 ≤ p ∧ p < 229652))

structure Clear (r : Rec) : Prop where
  own : ∀ st ∈ r.own, ∀ a, Ev.acc a ∈ st → ∀ l ∈ a.fp, Mild l a.op.writes
  unit : ∀ u ∈ r.unit, ∀ a ∈ u, ∀ l ∈ a.fp, MildU l a.op.writes

def waitRec (c o n : Nat) (u v : Val) : Rec :=
  let cond := Cond.parity (n%2 == 0)
  ⟨[[.acc ⟨mb c o, .read (.strong .relaxed .cta) (.test cond) u⟩],
    [.acc ⟨mb c o, .read (.strong .acquire .cta) (.wait cond) v⟩]], []⟩

def arriveRec (c o tx : Nat) (v : Val) : Rec :=
  ⟨[[.acc ⟨mb c o, .rmw (.strong (.relaxed,.release) .cta)
    (.mb 1 (tx : Nat)) (some .ret) v⟩]], []⟩

def askRec (c raw : Nat) (u : Val) : Rec :=
  ⟨[[.issue (.tryCancel raw)]], [[⟨smBytesAt c 230688 16, .write .weak raw⟩,
    .signal (mb c 229624) (.mb 0 (-16)) u]]⟩

def toldRec (c : Nat) (v : Val) : Rec :=
  ⟨[[.acc ⟨smBytesAt c 230688 16, .read .weak .ret v⟩]], []⟩

def fenceRec : Rec := ⟨[[.fence (.proxy (.sp .shared))]], []⟩

def Reader (t : Thread k) : Prop :=
  wp t < 8 ∨ wp t = 8 ∧ elected t ∨ wp t = 9 ∧ ln t ≤ 8 ∨ 10 ≤ wp t ∧ wp t < 12

/-- The scheduler first waits, fences, issues and declares the 16-byte
transaction. Each reader, including that scheduler, waits, reads and
acknowledges. Count a round only on the acknowledgment. -/
inductive Letter (t : Thread k) : Nat → Nat → Rec → Nat → Nat → Prop
  | ready {n u v} (hw : t.2.val = 296) : Letter t n 0 (waitRec t.1 229632 n u v) n 1
  | fence {n} (hw : t.2.val = 296) : Letter t n 1 fenceRec n 2
  | ask {n raw u} (hw : t.2.val = 296) : Letter t n 2 (askRec t.1 raw u) n 3
  | pledge {n v} (hw : t.2.val = 296) : Letter t n 3 (arriveRec t.1 229624 16 v) n 4
  | wait {n p u v} (ht : Reader t) (hp : p = if t.2.val = 296 then 4 else 0) :
      Letter t n p (waitRec t.1 229624 (n+1) u v) n 5
  | told {n v} (ht : Reader t) : Letter t n 5 (toldRec t.1 v) n 6
  | note {n v} (ht : Reader t) : Letter t n 6 (arriveRec t.1 229632 0 v) (n+1) 0
  | other {n p r} (h : Clear r) (hc : r.NoCancel) : Letter t n p r n p

inductive Letters (t : Thread k) : Nat → Nat → List Rec → Prop
  | nil {n p} : Letters t n p []
  | cons {n p r n' p' rs} (h : Letter t n p r n' p') (hs : Letters t n' p' rs) :
      Letters t n p (r::rs)

end Lachesis.SparseAttention.Shield
