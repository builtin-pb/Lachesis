import Proofs.Snapshot.Shared.Project.Derive
import Proofs.Snapshot.Shared.Slice.Extract
import Proofs.Snapshot.Shared.Slice.Captured
import Proofs.Snapshot.Fp8Gemm.Iterations.Parameters
import Proofs.Snapshot.Fp8Gemm.Iterations.Visits
import Proofs.Snapshot.Fp8Gemm.Prologue.Path
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaScans
import Proofs.Kit.Matrix.Lane
import Proofs.Snapshot.Shared.Project.Observe

/-! # Where an epilogue lane reads the accumulators

Each visit takes the next of four accumulators and reads its four strips of 32 columns, every warp in its own lanes. -/
namespace Lachesis.Gemm.Defined.Output
open Front Project Flow Iterations Reader

set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

trace_registers enter from text in program.body at 1084 => 1130 with [14] => [941]
trace_registers turn from text in program.body at 1130 => 1852 with [941] => [941]

theorem final : intact 1852 1852 [941] program.body := by by_reduction

def loads (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (_,.tcLd _ _ _ a _ _) => [a]
  | _ => []

noncomputable def body : Slice.Fragment := by_elab Slice.extract text 1130 1852 [] loads limits

theorem checked : body.check limits program.body := by by_reduction
theorem lo : body.first = 1130 := by by_reduction
theorem hi : body.last = 1852 := by by_reduction
theorem fields : body.supplied = [] := by by_reduction

/-- The four matrix loads: the line, the register of the address and the strip. -/
def strips : List (Nat × Nat × Nat) := [(1403,1096,0),(1513,1255,1),(1624,1377,2),(1735,1499,3)]

/-- The first Tensor Memory cell the lanes of warp `w` read at strip `s` of visit `i`. -/
def place (w i s : Nat) := (w%4)*2^21 + 128*(i%4) + 32*s

theorem saved : Interval.check ⟨1110,1852,[930]⟩ program.body := by by_reduction
theorem sum : program.body[1109]? = some (none,.alu (.add 32) 930 [.reg 908,.reg 914]) := by by_reduction
theorem saved' : Interval.check ⟨1094,1109,[914]⟩ program.body := by by_reduction
theorem masked : program.body[1093]? = some (none,.alu (.and 32) 914 [.reg 913,.imm 6291456]) := by by_reduction
theorem saved'' : Interval.check ⟨1093,1093,[913]⟩ program.body := by by_reduction
theorem shifted : program.body[1092]? = some (none,.alu (.shl 32) 913 [.reg 14,.imm 16]) := by by_reduction
theorem number : Interval.check ⟨4,1853,[14]⟩ program.body := by by_reduction
theorem copied : program.body[3]? = some (none,.alu .mov 14 [.reg 0]) := by by_reduction
theorem given : Interval.check ⟨0,3,[0]⟩ program.body := by by_reduction

/-- The meetings of one visit, in order. The barrier before a row of scales is only there when there is a row. -/
def turnWord (row : Bool) : List Nat :=
  (if row then [1350] else []) ++ [1403,1491,1501,1513,1601,1612,1624,1712,1723,1735,1736,1829,1842]

trace_registers test from text in program.body at 1130 => 1336 with [31] => [1084]

theorem quiet : Trace.Score.scan 1130 1336 [] program.body := by by_reduction
theorem fork : program.body[1336]? = some (some (1084,true),.bra 1339) := by by_reduction
theorem forkQuiet : Trace.meeting program.body 1336 = false := by by_reduction
theorem scanRow : Trace.Score.scan 1339 1852 (turnWord true) program.body := by by_reduction
theorem scanOne : Trace.Score.scan 1352 1852 (turnWord false) program.body := by by_reduction
theorem keepRow : intact 1339 1852 [] program.body := by by_reduction
theorem keepOne : intact 1352 1852 [] program.body := by by_reduction
theorem single : straight program.body 1337 1 := by by_reduction
theorem past : program.body[1338]? = some (none,.bra 1352) := by by_reduction
theorem short : Trace.unmaskedFor program.body 2 1337 := by by_reduction
theorem flagAt : program.body[20]? = some (none,.ld .weak (.sp .param) 1 [31] (.imm 263448)) := by by_reduction
theorem flagField : Warp.slotAt 262144 program 1 1 (262144+1304) = true := by by_reduction
theorem flagKept : Interval.check ⟨21,1853,[31]⟩ program.body := by by_reduction
theorem started : Trace.Score.scan 1084 1130 [1086] program.body := by by_reduction
theorem again : Trace.meeting program.body 1852 = false := by by_reduction
theorem route : Trace.unmaskedFor program.body 9 372 := by by_reduction
theorem header : Interval.check ⟨0,1129,[]⟩ program.body := by by_reduction
/-- What each matrix load reads: register, strip. -/
theorem ports : ∀ b ∈ strips, ∃ ds, program.body[b.1]? = some (none,.tcLd .s32x32b false ds (.reg b.2.1) 0 0) ∧
    ds.length = 32 := by
  have test : strips.all (fun (p,r,_) => match program.body[p]? with
    | some (none,.tcLd .s32x32b false ds (.reg r') 0 0) => r' == r && ds.length == 32
    | _ => false) = true := by by_reduction
  intro b hb
  have := List.all_eq_true.mp test b hb
  dsimp only at this
  split at this <;> try contradiction
  rename_i ds r' eq
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  exact ⟨ds,by rw [eq,this.1],this.2⟩

theorem waits : program.body[1736]? = some (none,.tcWait false) := by by_reduction

variable (r t i : Nat) (pick : Bool)

def args := bindInputs r t pick fun
  | 930 => t/32%4*2^21
  | 941 => i%4
  | _ => 0

theorem init : body.regs body.first (args r t i pick) = [(930,some (t/32%4*2^21)),(941,some (i%4))] := by by_reduction

/-- The addresses of the four loads. -/
theorem aims : ∀ b ∈ strips, body.operands (args r t i pick) b.1 [.reg b.2.1] = some [place (t/32) i b.2.2] := by
  let first : Term := .binary (.add 32) (.lit (t/32%4*2^21)) (.binary (.shl 32) (.lit (i%4)) (.lit 7))
  have val : (.shl 32 : AluOp).apply [i%4,7] = 128*(i%4) := by
    have : i%4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases i%4 <;> rfl
  have start : Slice.Fragment.value first = t/32%4*2^21 + 128*(i%4) := by
    change (.add 32 : AluOp).apply [t/32%4*2^21,(.shl 32 : AluOp).apply [i%4,7]] = _
    rw [val]
    change (t/32%4*2^21+128*(i%4))%2^32 = _
    omega
  have next (n : Nat) (h : n < 4) :
      Slice.Fragment.value (.binary (.add 32) first (.lit (32*n))) = place (t/32) i n := by
    change (Slice.Fragment.value first + 32*n)%2^32 = _
    rw [start,place]; omega
  intro b hb
  simp only [strips,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact Slice.Fragment.operands_of_capture (terms := [first]) (by by_reduction) (by simp [start,place])
  · exact Slice.Fragment.operands_of_capture (terms := [.binary (.add 32) first (.lit 32)]) (by by_reduction)
      (by rw [List.map_cons,next 1 (by decide)]; rfl)
  · exact Slice.Fragment.operands_of_capture (terms := [.binary (.add 32) first (.lit 64)]) (by by_reduction)
      (by rw [List.map_cons,next 2 (by decide)]; rfl)
  · exact Slice.Fragment.operands_of_capture (terms := [.binary (.add 32) first (.lit 96)]) (by by_reduction)
      (by rw [List.map_cons,next 3 (by decide)]; rfl)

end Lachesis.Gemm.Defined.Output
