import Proofs.Kit.Value.Registers.Trace

/-!
# Checking an arithmetic dependency against the decoded path

The table for each instruction is its input table. An equation exposes the
actual operands, the operation's result, and where to find them on the tape.
All operations are checked on syntax alone.
-/

namespace Lachesis.Flow.Origin

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base i d : Nat} {code : List Line} {cut : Nat → Bool} {o : AluOp} {args : List Origin}

def tables (cut : Nat → Bool) (code : List Line) : Array Table :=
  (code.zipIdx.scanl (advance cut) ∅).toArray

/-- The register immediately after a line writing it. -/
def result (code : List Line) (i : Nat) : Origin :=
  .source (i+1) (.reg ((((code[i]?).map (Instr.dsts ·.2)).getD []).headD 0))

/-- Relative positions of an operation in the decoded segment. The dependency
check still verifies the selected instruction and its operands. -/
def occurrences (cs : List Line) (op : AluOp) : List Nat :=
  cs.zipIdx.filterMap fun (l,i) => match l.2 with
    | .alu o .. => if o == op then some i else none
    | _ => none

def computes (code : List Line) (t : Array Table) (i : Nat) (o : AluOp) (args : List Origin) : Bool :=
  match code[i]?, t[i]? with
  | some (none, .alu o' _ as), some b => o' == o && as.map (read b i) == args
  | _, _ => false

theorem Segment.inputs (h : Segment x base code) (cut : Nat → Bool) (hi : i ≤ code.length) :
    ∃ b, (tables cut code)[i]? = some b ∧ Tracked x base b (x.st (base+i)) := by
  have hz : code.zipIdx.take i = (code.take i).zipIdx := by
    apply List.ext_getElem?
    intro j
    simp only [List.getElem?_take,List.getElem?_zipIdx]; split <;> rfl
  have hs := (h.take i).sound cut
  rw [List.length_take,min_eq_left hi] at hs
  refine ⟨_,?_,hs⟩
  rw [tables,List.getElem?_toArray,List.getElem?_scanl,ite_eq_left (by simpa),hz]
  rfl

/-- Reading the operands of an actual arithmetic instruction. In particular,
two inputs of `fcvt` are the two words consumed by that conversion. -/
theorem Segment.operands (h : Segment x base code)
    (hc : computes code (tables cut code) i o args) :
    ∃ as d ns y, code[i]? = some (none,.alu o d as) ∧
      as.mapM ((x.st (base+i)).val e) = some ns ∧ List.Forall₂ (Gives x base) args ns ∧
      (x.st (base+i+1)).regs d = some y ∧ o.gives ns y := by
  unfold computes at hc
  split at hc
  · rename_i o' d as b hl hb
    have hi := (List.getElem?_eq_some_iff.mp hl).1
    obtain ⟨b',hb',ht⟩ := h.inputs cut hi.le
    cases hb'.symm.trans hb
    simp only [Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    have htape := x.step (List.getElem?_eq_getElem (show base+i < rs.length from
      lt_of_lt_of_le (Nat.add_lt_add_left hi _) h.live.1))
    obtain ⟨y,hy⟩ := took (h.line hl) rfl htape.fault htape
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hy
    obtain ⟨ns,hn,⟨⟩,hg,_,hs⟩ := hy
    refine ⟨as,d,ns,y,hl,hn,ht.reads hn,?_,((Option.guard_eq_some' _).mp hg).2⟩
    rw [← hs]
    simp [TState.adv]
  · contradiction

theorem Segment.result (h : Segment x base code)
    (hc : computes code (tables cut code) i o args) :
    ∃ n, (∀ m, Gives x base (result code i) m ↔ m = n) ∧ Gives x base (.alu o args) n := by
  obtain ⟨_,_,_,n,hl,_,ha,hn,hg⟩ := h.operands hc
  refine ⟨n,?_,.alu ha hg⟩
  intro m
  simp [Origin.result,hl,Instr.dsts,TState.val,← Nat.add_assoc,hn,eq_comm]

#print axioms Segment.operands
#print axioms Segment.result

end Lachesis.Flow.Origin
