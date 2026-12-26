import Kernels.MegaMoeEightGpus.Layer
import Kernels.MegaMoeEightGpus.Between
import Kernels.MegaMoeEightGpus.TotalDef
import Kernels.MegaMoeEightGpus.PartsJob
import Kernels.MegaMoeEightGpus.Give
import Kernels.MegaMoeEightGpus.Tasks

/-! # The numbers, part by part: the notions

What the layer computes goes through the rank's buffer by places that its kernel writes once a call: a row's place in the ring, its place between the products, and, in its owner's buffer, its place among the results. So of each byte there it is enough to say what every write of the launch leaves in it (`Wrote`); whoever reads it behind the write, and the end of the run, find that number. Shared memory and Tensor Memory, which are used again and again, stand inside the proofs of the steps from one place to the next. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec World

variable {k : Job} {C : Calls} {W : World k C}

/-! ## A run that has ended -/

/-- What the numbers rest on: the run is whole, no thread was told anything wrong, and memory is safe. -/
structure Finished (W : World k C) : Prop where
  runs : k.prog.Executes W.X.all W.H
  complete : k.prog.Complete W.X.all
  /-- Every thread of the whole program has come to its exit (`Run.exits`). -/
  ended : ∀ t : Threads k.S, ∃ e n q, W.H.ev e = .own t (t, n) q .exit
  /-- No line of it has failed. -/
  sound : ¬W.H.Failed
  uses : W.X.Each Uses
  lone : W.X.Lone
  fenced : W.X.Fenced
  counted : Counted W.X
  begins : W.X.Each Begins
  slots : W.X.Posted (Run.slots C)
  opened : Opened W
  totals : Totals W
  rooms : Rooms W
  /-- What any read of the program gets as data is a number (`Run.all_right`). -/
  fed : W.H.Fed

/-- So a read of data has a number. -/
theorem Finished.num (F : Finished W) {r : W.E} (hr : W.H.Reads r) (ho : W.H.obj r = false) : ∃ n, W.H.rv r = .num n :=
  (W.ha.wf.rv_wf r hr).number fun w l h => by obtain ⟨n, h⟩ := F.fed.source W.ha ho h; rw [h]; rfl

namespace World
/-- **The launch writes byte `l`, and whoever of its threads does leaves `v` there.** -/
def Wrote (W : World k C) (l : Loc) (v : Nat) : Prop := (∃ w, W.Mine w ∧ W.H.Writes w ∧ W.H.In w l) ∧ ∀ w, W.Mine w → W.H.Writes w → W.H.In w l → LeavesAt W.X w l v
/-- Read `r` gets the number `v` at place `l`. -/
def Gets (W : World k C) (r : W.E) (l : Loc) (v : Nat) : Prop := ∃ q : Nat, (W.H.fp r)[q]? = some l ∧ (W.H.rv r).part (W.H.space l).bits q = some v
/-- Whatever read `r` has at place `l` is the byte `v`. -/
def Finds (W : World k C) (r : W.E) (l : Loc) (v : Nat) : Prop := ∀ p, (W.H.fp r)[p]? = some l → (W.H.rv r).part 8 p = some v
/-- **What a loader finds at byte `l` of the rank's buffer is `v`**: the launch writes it so; or it is of the rank's own rows, as its writer has it from the host. -/
def Lies (W : World k C) (l : Loc) (v : Nat) : Prop := W.Wrote l v ∨ ∃ o < At.sharedInner - At.token, l = buf k (At.token + o) ∧ v = given k.S (MegaMoeEightGpus.source k.j k.r) o
end World

/-! ## Where the rows stand -/

/-- The places of rows in a rank's buffer: their numbers, 7,168 a row; their scales, a word to each 128 numbers, the words of `column` places together; and the same for the 3,072 numbers between the products. -/
structure Field where
  (row scale column inner innerScale : Nat)
/-- The ring, for the rows that the rank's experts get; and the rank's own rows, for the shared expert. -/
def ring : Field := ⟨At.row, At.rowScale, 983040, At.inner, At.innerScale⟩
def home : Field := ⟨At.token, At.sharedScale, 138240, At.sharedInner, At.sharedInnerScale⟩
def fieldOf (own : Bool) : Field := if own then home else ring
/-- The kind of the tasks of the first product with the rows of a field, and of the second. -/
def kindOf (own second : Bool) : Nat := (if own then 3 else 1) + if second then 1 else 0
/-- Where the scale of the `c`th 32 numbers of the row at place `p` is, among scales that begin at `a`. -/
def Field.scaleAt (F : Field) (a p c : Nat) : Nat := a + (4 * (F.column * (c / 4) + (256 * (p / 192) + turn (p % 192))) + c % 4)

/-- **At place `p` stands row `x` of rank `q`, for the result's copy `c`**: in the ring as the lane has it that adds it to its tile (776); among the rank's own rows the place is the row's number, and the copy the shared expert's. -/
def Sits (W : World k C) (own : Bool) (p q x c : Nat) : Prop :=
  if own then q = k.r ∧ p = x ∧ c = 6 ∧ x < k.rows else ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ W.pc u i = 776 ∧ W.place u i = p ∧ rankT.eval (W.ρ u i) = q ∧ W.ρ u i (ans 623 0) = 6 * x + c + 1 ∧ c < 6

/-- The expert's work on it (`Results.lean`). -/
def workOf (k : Job) (C : Calls) (q x c : Nat) : Work := if c = 6 then shared k.S k.j q x else routed k.S k.j q x c (C.expert k.j q x c)

/-! ## The steps -/

/-- **What stands between the products for the row at place `p`**: 96 groups of 32 numbers, with their scales. -/
def Middle (W : World k C) (own : Bool) (p : Nat) (mid : Nat → List Nat × Nat) : Prop :=
  ∀ c < 96, (mid c).1.length = 32 ∧ (∀ i < 32, W.Wrote (buf k ((fieldOf own).inner + 3072 * p + (32 * c + i))) ((mid c).1.getD i 0)) ∧ W.Wrote (buf k ((fieldOf own).scaleAt (fieldOf own).innerScale p c)) (mid c).2

/-- **What the epilogue loads of the products for the row at place `p`**, in tasks of kind `kd`: in the task for slice `s` the block of rank `r` has 128 numbers of the row, from number `128 (2 s + r)` on, in the row's column of the round's accumulator. A load gets the number that `sum` says, where it says one. -/
def Shows (W : World k C) (kd p : Nat) (sum : Nat → Option Nat) : Prop :=
  ∀ {r i0 : W.E} {t : Thread k} {i j n s R : Nat} {y : Ev Loc} {b : Access Loc W.E .unit}, W.H.ev i0 = .own t (t, i) j y → W.H.ev r = .unit i0 b → 8 ≤ wp t → W.rnd t i = n + 1 → W.Tasked t.1 n kd (p / 192) s → R < 128 →
    W.H.In r (k.own (.cell t.1 R (192 * (n % 2) + p % 192))) → ∀ v, sum (128 * (2 * s + rk t) + R) = some v → W.Gets r (k.own (.cell t.1 R (192 * (n % 2) + p % 192))) v

/-- What `Middle` has to be for the row's work: as `Work.Gives` asks it. -/
def Allowed (w : Work) (mid : Nat → List Nat × Nat) : Prop :=
  ∀ c < 96, ∀ g u : List Nat, (List.range 32).mapM (fun i => w.firstSum (Work.gate (32 * c + i))) = some g → (List.range 32).mapM (fun i => w.firstSum (Work.gate (32 * c + i) + 8)) = some u → Inner g u w.weight (mid c).1 (mid c).2
end Lachesis.MegaMoeEightGpus
