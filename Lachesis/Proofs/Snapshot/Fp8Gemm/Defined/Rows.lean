import Proofs.Snapshot.Shared.Project.Derive
import Proofs.Snapshot.Shared.Project.Observe
import Proofs.Snapshot.Shared.Project.Unmasked
import Proofs.Snapshot.Fp8Gemm.Program
import Proofs.Kit.Warp.Slots

/-! # Where a warp computes its tile's coordinates, checked on the code -/
namespace Lachesis.Gemm.Defined.Tile
open Front Project Flow

set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

/-- Every way of at most `n` lines from `p` leaves the registers of `ds` alone. -/
def leaves (code : List Flow.Line) (ds : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, p => code[p]?.any fun (g,o) =>
      ds.all (fun d => !(Instr.dsts o).contains d) && edges (leaves code ds n) code.length p g o

/-- A register no way from here writes keeps its value on the way taken. -/
theorem leaves.keep {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs} {ds : List Nat} :
    ∀ {n p i : Nat}, leaves e.code ds n p → (x.st i).pc = p → i+n ≤ rs.length → ∀ d ∈ ds, (x.st (i+n)).regs d = (x.st i).regs d := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro p i ok pc live d hd
    obtain ⟨⟨g,o⟩,line,ok⟩ := (Option.any_eq_true _ _).mp ok
    obtain ⟨free,go⟩ := Bool.and_eq_true_iff.mp ok
    have step := x.step (List.getElem?_eq_getElem (by omega : i < rs.length))
    rw [← pc] at line go
    obtain ⟨_,_,site,_,same⟩ := step.frame
    cases site.symm.trans line
    have rest := ih (step.edge line (test := leaves e.code ds n) go) rfl (by omega) d hd
    rw [show i+(n+1) = i+1+n by omega,rest]
    exact same d (by simpa using List.all_eq_true.mp free d hd)

theorem early : intact 0 252 [2,6,7] program.body := by by_reduction
trace_registers launch from text in program.body at 252 => 299 with [2,6,7] => [234,193,235]
theorem plainly : program.body[299]? = some (some (237,true),.bra 351) := by by_reduction
trace_registers on from text in program.body at 351 => 353 with [234,193,235] => [234,193,235]
theorem kept : program.body[353]? = some (some (291,true),.bra 369) := by by_reduction
theorem fetch : intact 354 357 [234,193,235] program.body := by by_reduction
trace_registers swap from text in program.body at 357 => 369 with [234,193,235,292,293,294,295,296,297] => [234,193,235]
theorem onward : intact 369 372 [234,193,235] program.body := by by_reduction
theorem away : ∀ n ∈ [1,9], leaves program.body [234,193,235] n 372 := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl <;> by_reduction

/-! The loader and the output warps take a reply apart in the same way, each in its own registers. `o` tells the output
warps from the loader. -/

/-- The line that polls for a reply, and the registers of the reply, its flag, its three coordinates, the words of the
exchange, and the outcomes of the two branches on the launch's words. -/
@[reducible] def probe : Bool → Nat | true => 1131 | false => 545
@[reducible] def raw : Bool → Nat | true => 960 | false => 452
@[reducible] def okay : Bool → Nat | true => 961 | false => 453
@[reducible] def low : Bool → Nat | true => 963 | false => 455
@[reducible] def high : Bool → Nat | true => 964 | false => 456
@[reducible] def deep : Bool → Nat | true => 965 | false => 235
@[reducible] def shape : Bool → Nat | true => 1021 | false => 512
@[reducible] def plainer : Bool → Nat | true => 951 | false => 443
@[reducible] def keeper : Bool → Nat | true => 1020 | false => 511
/-- The loop's first line, the lines before which the visit's tile and its batch stay in their registers, and the loop's last line. -/
@[reducible] def top : Bool → Nat | true => 1130 | false => 410
@[reducible] def renew : Bool → Nat | true => 1846 | false => 636
@[reducible] def spend : Bool → Nat | true => 1851 | false => 545
@[reducible] def last : Bool → Nat | true => 1852 | false => 643
/-- The role's first line and how many lines after the roles part it comes. -/
@[reducible] def first : Bool → Nat | true => 1084 | false => 373
@[reducible] def way : Bool → Nat | true => 9 | false => 1

theorem enter : ∀ o, intact (first o) (top o) [234,193,235] program.body := by intro o; cases o <;> by_reduction

trace_registers after from text in program.body at 1148 => 1154 with [963,964,965] => [963,964,965]
trace_registers afterL from text in program.body at 562 => 568 with [455,456,235] => [455,456,235]
theorem plainly' : ∀ o, program.body[probe o+23]? = some (some (plainer o,true),.bra (probe o+73)) := by intro o; cases o <;> by_reduction
trace_registers on' from text in program.body at 1204 => 1205 with [963,964,965] => [963,964,965]
trace_registers onL from text in program.body at 618 => 619 with [455,456,235] => [455,456,235]
theorem kept' : ∀ o, program.body[probe o+74]? = some (some (keeper o,true),.bra (probe o+90)) := by intro o; cases o <;> by_reduction
theorem fetch' : ∀ o, intact (probe o+75) (probe o+78) [low o,high o,deep o] program.body := by intro o; cases o <;> by_reduction
trace_registers swap' from text in program.body at 1209 => 1221 with [963,964,965,1021,1022,1023,1024,1025,1026] => [963,964,965]
trace_registers swapL from text in program.body at 623 => 635 with [455,456,235,512,513,514,515,516,517] => [455,456,235]
trace_registers next from text in program.body at 1221 => 1852 with [963,964,965,212,213] => [234,193,235]
trace_registers nextL from text in program.body at 635 => 643 with [455,456,235,212,213] => [234,193,235]
theorem final : ∀ o, intact (last o) (last o) [234,193,235] program.body := by intro o; cases o <;> by_reduction
theorem during : ∀ o, intact (top o) (renew o) [234,193] program.body := by intro o; cases o <;> by_reduction
theorem ending : ∀ o, intact (renew o) (last o) [] program.body := by intro o; cases o <;> by_reduction
theorem level : ∀ o, intact (top o) (spend o) [235] program.body ∧ intact (spend o) (last o) [] program.body := by
  intro o; cases o <;> exact ⟨by by_reduction,by by_reduction⟩

/-- The branches on the launch's words: the test, the branch, the register tested against and the word's register. -/
theorem tests :
    program.body[298]? = some (none,.alu (.setp .lt 32 true) 237 [.reg 236,.imm 1]) ∧ Interval.check ⟨299,299,[237]⟩ program.body ∧
    program.body[352]? = some (none,.alu (.setp .ne 32 false) 291 [.reg 290,.imm 1]) ∧ Interval.check ⟨353,353,[291]⟩ program.body ∧
    ∀ o, program.body[if o then 1130 else 543]? = some (none,.alu (.setp .lt 32 true) (plainer o) [.reg 236,.imm 1]) ∧
      Interval.check ⟨(if o then 1130 else 543)+1,probe o+23,[plainer o]⟩ program.body ∧
      program.body[probe o+73]? = some (none,.alu (.setp .ne 32 false) (keeper o) [.reg 290,.imm 1]) ∧
      Interval.check ⟨probe o+74,probe o+74,[keeper o]⟩ program.body := by
  refine ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,fun o => ?_⟩
  cases o <;> exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

/-- The parameter words: line, offset, registers, and the last line each register keeps its word to. -/
def words : List (Nat × Nat × List Nat × Nat) := [(297,1956,[236],1852),(351,1968,[290],1852),
  (354,1952,[292],368),(355,1936,[293,294,295,296],368),(356,1932,[297],368),
  (1206,1952,[1021],1220),(1207,1936,[1022,1023,1024,1025],1220),(1208,1932,[1026],1220),
  (620,1952,[512],634),(621,1936,[513,514,515,516],634),(622,1932,[517],634)]

noncomputable def fetched (code : List Flow.Line) (f : Nat × Nat × List Nat × Nat) : Bool :=
  code[f.1]? == some (none,.ld .weak (.sp .param) 4 f.2.2.1 (.disp 10 64 f.2.1)) &&
    Warp.slotAt 262144 program 4 f.2.2.1.length (262144+f.2.1) && Interval.check ⟨f.1+1,f.2.2.2,f.2.2.1⟩ code

theorem wordsAt : words.all (fetched program.body) = true := by by_reduction
theorem block : program.body[0]? = some (none,.alu .mov 10 [.imm 262144]) := by by_reduction
theorem blockKept : Interval.check ⟨1,1853,[10]⟩ program.body := by by_reduction

/-- The CTA's place in its cluster. -/
theorem places : program.body[271]? = some (none,.alu .mov 212 [.reg 3]) ∧ Interval.check ⟨272,1853,[212]⟩ program.body ∧
    Interval.check ⟨0,271,[3]⟩ program.body ∧ program.body[272]? = some (none,.alu .mov 213 [.reg 4]) ∧
    Interval.check ⟨273,1853,[213]⟩ program.body ∧ Interval.check ⟨0,272,[4]⟩ program.body := by
  exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem sregs : (program.sregs[2]?,program.sregs[3]?,program.sregs[4]?,program.sregs[6]?,program.sregs[7]?) =
    (some (.ctaid .x),some (.clusterCtaid .x),some (.clusterCtaid .y),some (.ctaid .y),some (.ctaid .z)) := by by_reduction

/-- The lines that take a reply apart. -/
theorem reply (o : Bool) : program.body[probe o+9]? = some (none,.clcQuery (okay o) (.reg (raw o)) 64 none) ∧
    program.body[probe o+10]? = some (none,.alu .selp (okay o+1) [.imm 1,.imm 0,.reg (okay o)]) ∧
    program.body[probe o+11]? = some (some (okay o,false),.alu .mov (low o) [.imm 0]) ∧
    program.body[probe o+12]? = some (some (okay o,false),.alu .mov (high o) [.imm 0]) ∧
    program.body[probe o+13]? = some (some (okay o,false),.alu .mov (deep o) [.imm 0]) ∧
    program.body[probe o+14]? = some (some (okay o,true),.clcQuery (low o) (.reg (raw o)) 64 (some (0,32))) ∧
    program.body[probe o+15]? = some (some (okay o,true),.clcQuery (high o) (.reg (raw o)) 64 (some (32,16))) ∧
    program.body[probe o+16]? = some (some (okay o,true),.clcQuery (deep o) (.reg (raw o)) 64 (some (48,16))) := by
  cases o <;> exact ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

end Lachesis.Gemm.Defined.Tile
