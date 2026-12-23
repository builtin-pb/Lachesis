import Proofs.Snapshot.Sampling.Lockstep.Phase
import Proofs.Snapshot.Shared.Decode.Parse

/-!
# A kernel's code, checked once

`kernel_code text program n shared` declares what `Lockstep` asks of a kernel's code, proposed by a pass over the decoded text and
checked by reduction. `text` is the kernel's, `program` its decode, `n` the number of its lines, and `shared` says what shared memory it
has: `Shared.hosted`, `Shared.declared` or `Shared.none` with the array's name, alignment and first address, all but the last argument.

* `line p`: line `p`, found in a balanced decision tree, a dozen comparisons where `program.body[p]?` walks the list, so that
  `line 1234 = some (…)` closes by `rfl`; `size : program.body.length = n`; `code_at : program.body[p]? = line p`;
* `table : Table program`: the lines for lookup, with the lines writing each register, the branches, the barriers and the stores;
* `written : Written table`: every register the kernel reads is written;
* `fixed : Fixed table`: the registers the launch fixes, what comes of the thread's place, constants and the parameters;
* `reach : Reach table`: the lines that write memory reachable from each line, past no barrier.
-/

namespace Lachesis.Lockstep.Setup
open Lean Meta Front

/-- The lines and the number of special registers of a text's decode. -/
def code (text : String) : MetaM (List Flow.Line × Nat) := do
  let .ok d := decodeKernelText text | throwError "the text does not decode"
  return (d.body, d.sregs.length)

/-- **What each check refuses of a kernel**, by line: the lines the machine does not read (`Plain`); those with an operand some way there
leaves unwritten, or an operation that may have no result (`Written`); the stores, atomics and loads of the array whose address the launch
does not fix (`Fixed`). To run before `kernel_code`, which needs all three empty. -/
def refused (d : KDecoded) : List (String × List Nat) :=
  let known := readKnown d.body (2 ^ d.sregs.length - 1)
  let (held, order, before) := readFixed d.body d.sregs.length
  let lines := fun (bad : Flow.Line → Nat → Bool) => (d.body.zipIdx.filter fun l => bad l.1 l.2).map (·.2)
  [("not read", lines fun l _ => !lineOk l.2),
    ("not written", lines fun l p => !settled d.body.length (known.getD · 0) l p),
    ("not fixed", lines fun l p => !steady d held before order l p)]

/-- A function of a number, from its values. -/
def lookup {A : Type} [ToExpr A] (xs : Array A) (none' : A) : MetaM Expr :=
  withLocalDeclD `p (mkConst ``Nat) fun p => mkLambdaFVars #[p] (Table.tree xs none' p 0 xs.size)

theorem at_line {body : List Flow.Line} {n : Nat} {within : Nat → Flow.Line} (h : body = (List.range n).map within) (p : Nat) :
    body[p]? = bif Nat.ble n p then none else some (within p) := by
  rw [h, List.getElem?_map]
  cases h : Nat.ble n p with
  | true => rw [List.getElem?_eq_none (by simpa using Nat.ble_eq.mp h)]; rfl
  | false => rw [List.getElem?_range (Nat.lt_of_not_le fun le => by simp [Nat.ble_eq.mpr le] at h)]; rfl

end Lachesis.Lockstep.Setup

set_option hygiene false in
macro "kernel_code " text:ident program:ident n:num shared:term:max : command => `(
  section
  set_option maxRecDepth 24000

  private noncomputable def within : Nat → Lachesis.Flow.Line := by_elab do Lachesis.Lockstep.Setup.lookup (← Lachesis.Lockstep.Setup.code $text).1.toArray (none, .exit)
  private noncomputable def defs : Nat → List Nat := by_elab do Lachesis.Lockstep.Table.quoteDefs (← Lachesis.Lockstep.Setup.code $text).1
  private noncomputable def known : Nat → Nat := by_elab do
    let (body, sregs) ← Lachesis.Lockstep.Setup.code $text
    Lachesis.Lockstep.Setup.lookup (Lachesis.Lockstep.readKnown body (2 ^ sregs - 1)) 0
  private noncomputable def near : Nat → List Nat := by_elab do Lachesis.Lockstep.Setup.lookup (Lachesis.Lockstep.readNear (← Lachesis.Lockstep.Setup.code $text).1) []

  /-- Line `p` of the kernel; none past the last. -/
  noncomputable def line (p : Nat) : Option Lachesis.Flow.Line := bif Nat.ble $n p then none else some (within p)

  private theorem body : Lachesis.Front.KDecoded.body $program = (List.range $n).map within := by by_reduction

  theorem size : (Lachesis.Front.KDecoded.body $program).length = $n := by rw [body, List.length_map, List.length_range]

  theorem code_at (p : Nat) : (Lachesis.Front.KDecoded.body $program)[p]? = line p := Lachesis.Lockstep.Setup.at_line body p

  /-- The kernel's code, for lookup. -/
  noncomputable def table : Lachesis.Lockstep.Table $program where
    line := line
    at_ := code_at
    defs := defs
    jumps := by_elab do return Lean.toExpr (Lachesis.Lockstep.Table.readJumps (← Lachesis.Lockstep.Setup.code $text).1)
    bars := by_elab do return Lean.toExpr (Lachesis.Lockstep.Table.readLines (← Lachesis.Lockstep.Setup.code $text).1 Lachesis.Lockstep.ends)
    writers := by_elab do return Lean.toExpr (Lachesis.Lockstep.Table.readLines (← Lachesis.Lockstep.Setup.code $text).1 Lachesis.Lockstep.stores)
    ok := by by_reduction
    plain := ⟨by by_reduction, of_decide_eq_true (by by_reduction), by by_reduction⟩
    array := _
    align := _
    base := _
    size := _
    shared := $shared (by by_reduction)

  /-- Every register the kernel reads is written. -/
  noncomputable def written : Lachesis.Lockstep.Written table where
    known := known
    ok := by by_reduction
    first := by by_reduction

  /-- The registers the launch fixes: what comes of the thread's place, constants and the parameters. -/
  noncomputable def fixed : Lachesis.Lockstep.Fixed table where
    written := written
    set := by_elab do let (body, sregs) ← Lachesis.Lockstep.Setup.code $text; return Lean.toExpr (Lachesis.Lockstep.readFixed body sregs).1
    order := by_elab do let (body, sregs) ← Lachesis.Lockstep.Setup.code $text; return Lean.toExpr (Lachesis.Lockstep.readFixed body sregs).2.1
    before := by_elab do let (body, sregs) ← Lachesis.Lockstep.Setup.code $text; return Lean.toExpr (Lachesis.Lockstep.readFixed body sregs).2.2
    ok := by by_reduction
    sorted := by by_reduction
    given := by by_reduction

  /-- The lines that write memory reachable from each line, past no barrier. -/
  noncomputable def reach : Lachesis.Lockstep.Reach table where
    near := near
    ok := by by_reduction
  end)
