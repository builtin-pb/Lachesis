import Kernels.GemmFp4.Entrance

/-! # Reachable register values after the first barrier 2

The proposal is computed once. Kernel reduction checks closure, exclusion
of re-entry and the address of every subsequent shared write. -/
namespace Lachesis.GemmFp4
open Lean Front Static Warp
open Flow (Term Valuation State)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def Role.setting (r : Role) : Setting := ⟨892,r.rank * PTX.ctaSharedWindow,mapaOf 2⟩

/-- The registers followed. -/
def Role.followed (r : Role) : List Nat :=
  if r.w = 4 then [35,50,76,87,357,409,410,419,420,566,567,572,576,577,592]
  else [35,46,47,74,76,93,98,598,599,600,601,602,603,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,652,653,677,803,804,805,806,807,816,817,845,846]

/-- Run the exploration as a compiled program and write each kind's table down, after its barrier. -/
def explored (r : Role) : Elab.Term.TermElabM (List (List World)) := do
  let .ok d := decodeKernelText text | throwError "the text does not decode"
  let code := d.body.toArray
  -- The parity that starts as the ring's place is followed no further than that.
  let alive := (live code).mapIdx fun p l => if 442 < p then l.erase 409 else l
  return (explore r.setting code r.followed alive (r.gate+1) r.stands).toList.drop (r.gate+1)

set_option maxRecDepth 100000 in
/-- The tables of warp 0, of the epilogue's other warps and of the MMA warp, by rank, with both ranks. -/
noncomputable def tables : List (List (List World)) := by_elab do
  return toExpr (← [⟨0,0,true⟩,⟨0,1,true⟩,⟨0,4,true⟩,⟨1,0,true⟩,⟨1,1,true⟩,⟨1,4,true⟩].mapM explored)

/-- The worlds of a line. -/
noncomputable def Role.worlds (r : Role) (p : Nat) : List World :=
  if p ≤ r.gate then [] else (tables.getD (3 * r.rank + min r.w 2) []).getD (p - (r.gate+1)) []

/-- Where an instruction writes shared memory: the window, the address, how many bytes. -/
def aims : Instr Nat → Option (Win × Src Nat × Nat)
  | .st _ (.sp .shared) 4 a xs => some (.sp .shared,a,4*xs.length)
  | .mbInit a _ => some (.sp .shared,a,8)
  | .arrive _ w _ a _ _ => some (w,a,8)
  | .commit a _ => some (.cluster,a,8)
  | _ => none

/-- `len` bytes from `o`, where a barrier may stand, beside the word. -/
def clear (o len : Nat) : Bool := o + len ≤ 228352 && (o + len ≤ 104 || 108 ≤ o) && o % 8 == 0

/-- The numbers the terms of the tables stand for. -/
def index' (tid : Nat) : Valuation := fun | 0 => tid | 1 => tid / 32 | _ => 0

/-- An address of the pair's arrays beside the word; through a CTA's own window, one of its staging area. -/
def fine (r : Role) (w : Win) (len n : Nat) : Bool :=
  let q := n / 16777216; let o := n % 16777216
  1024 ≤ o && clear (o - 1024) len && (w == .cluster && decide (q < 2) || w == .sp .shared && q == r.rank && decide (2048 ≤ o ∧ o + len ≤ 34816))

def Role.tids (r : Role) : List Nat := if r.w = 0 then List.range 32 else if r.w = 1 then List.range' 32 96 else List.range' 128 32

/-- A line's writes miss the word in a world. -/
def Role.misses (r : Role) (l : Flow.Line) (w : World) : Bool :=
  match aims l.2 with
  | some (win,a,len) => match Static.read id (r.rank * PTX.ctaSharedWindow) (initial w) a with
    | some (some t) => r.tids.all fun tid => fine r win len (t.eval (index' tid))
    | _ => false
  | none => false


noncomputable def Role.passes (r : Role) : Bool :=
  Static.lines (fun p l => (r.worlds p).isEmpty ||
    p != 366 && p != 647 && p != 646 && (mute l.2 || (r.worlds p).all (r.misses l))) 0 text.program.body

noncomputable def Role.sure (r : Role) : Bool :=
  closed r.setting text.program.body r.worlds && r.passes && (r.worlds (r.gate+1)).contains r.stands && (r.worlds 892).contains []

theorem supported_all : text.program.body.all (fun l => supported l.2) = true := by by_reduction
theorem mma_sure : ([⟨0,4,true⟩,⟨1,4,true⟩].all Role.sure) = true := by by_reduction
theorem epilogue_sure : ([⟨0,0,true⟩,⟨0,1,true⟩,⟨1,0,true⟩,⟨1,1,true⟩].all Role.sure) = true := by by_reduction

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.epilogue_sure
