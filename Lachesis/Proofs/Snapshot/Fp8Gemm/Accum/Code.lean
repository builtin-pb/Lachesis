import Proofs.Snapshot.Fp8Gemm.Accum.Visit
import Proofs.Snapshot.Fp8Gemm.Iterations.MmaCode
import Proofs.Snapshot.Shared.Project.Rotation
import Proofs.Snapshot.Shared.Slice.Captured
import Proofs.Snapshot.Shared.Slice.Extract
import Proofs.Snapshot.Shared.Slice.Branch

/-! # The operands of the accumulator words, line by line

Four slices of the code: the epilogue from its wait for a full accumulator to its give-back; the MMA warp from the top
of a visit to its wait for an empty accumulator; its commit; and its four waits after the last visit. In each, the word
and the phase are functions of two registers, the slot and the phase bit, which both roles keep in step with the visit. -/
namespace Lachesis.Gemm.Accum
open Front Project Flow Iterations

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

def inspect (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (_,.waitLoop _ _ _ a _ q _ _ _ (some hint)) => [a,q,hint]
  | (_,.arrive _ _ _ a n k) => [a,n,k]
  | (_,.commit a (some m)) => [a,m]
  | (some (848,_),.bra 1014) => [.reg 848]
  | _ => []

noncomputable def output : Slice.Fragment := by_elab Slice.extract text 1395 1741 [] inspect limits
noncomputable def opening : Slice.Fragment := by_elab Slice.extract text 879 889 [745] inspect limits
noncomputable def closing : Slice.Fragment := by_elab Slice.extract text 1003 1014 [] inspect limits [(1006,847,.var 2)]
noncomputable def ending : Slice.Fragment := by_elab Slice.extract text 1028 1061 [] inspect limits

theorem output_ok : output.check limits program.body ∧ output.first = 1395 ∧ output.last = 1741 ∧ output.supplied = [] ∧
    intact 1395 1741 [] program.body := ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem opening_ok : opening.check limits program.body ∧ opening.first = 879 ∧ opening.last = 889 ∧ opening.supplied = [] ∧
    intact 879 889 [] program.body := ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem closing_ok : closing.check limits program.body ∧ closing.first = 1003 ∧ closing.last = 1014 ∧
    closing.supplied = [(1006,847,.var 2)] ∧ intact 1003 1014 [] program.body :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩
theorem ending_ok : ending.check limits program.body ∧ ending.first = 1028 ∧ ending.last = 1061 ∧ ending.supplied = [] ∧
    intact 1028 1061 [] program.body := ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

/-- Two registers' values at the top of a slice, beside the launch's and the election's. -/
def args (r t : Nat) (pick : Bool) (d x d' y : Nat) : Valuation :=
  bindInputs r t pick fun e => if e = d then x else if e = d' then y else 0

/-- The slot and the phase bit of a visit. -/
def slot (i : Nat) := i%4
def bit (full : Bool) (i : Nat) := Rotation.lap 4 (!full) i

theorem bit_mod (f : Bool) (i : Nat) : bit f i = bit f (i%8) := by
  unfold bit Rotation.lap Rotation.bit
  rw [show i%8/4%2 = i/4%2 by omega]

variable (tid i : Nat)

theorem output_in (r : Nat) : output.regs output.first (args r tid false 941 (slot i) 948 (bit true i)) =
    [(948,some (bit true i)),(941,some (slot i))] := by by_reduction
theorem opening_in (r : Nat) : opening.regs opening.first (args r tid false 715 (slot i) 713 (bit false i)) =
    [(713,some (bit false i)),(715,some (slot i))] := by by_reduction
theorem ending_in (r : Nat) : ending.regs ending.first (args r tid false 715 (slot i) 713 (bit false i)) =
    [(713,some (bit false i)),(715,some (slot i))] := by by_reduction

theorem closing_in (r m : Nat) (pick : Bool) :
    closing.regs closing.first (args r tid pick 745 (base r (8*slot i)) 712 m) =
      [(712,some m),(745,some (base r (8*slot i)))] := by by_reduction

/-- The address and phase registers of the four waits after the last visit. -/
def waits (n : Fin 4) : List (Src Nat) := match n.val with
  | 0 => [.disp 860 32 0,.reg 713,.reg 861] | 1 => [.disp 870 32 0,.reg 867,.reg 861]
  | 2 => [.disp 879 32 0,.reg 876,.reg 861] | _ => [.disp 888 32 0,.reg 885,.reg 861]

private theorem table : ∀ (r : Fin 4) (i : Fin 8),
    output.operands (args r 0 false 941 (slot i) 948 (bit true i)) 1401 [.disp 1132 32 0,.reg 948,.reg 1133] =
      some [base r (240+8*slot i),bit true i,10000000] ∧
    output.operands (args r 0 false 941 (slot i) 948 (bit true i)) 1740 [.disp 1533 32 0,.imm 1,.imm 0] =
      some [base (r.val/2*2) (272+8*slot i),1,0] ∧
    opening.operands (args r 0 false 715 (slot i) 713 (bit false i)) 887 [.disp 746 32 0,.reg 713,.reg 747] =
      some [base r (272+8*slot i),bit false i,10000000] ∧
    opening.regs 889 (args r 0 false 715 (slot i) 713 (bit false i)) = [(745,some (base r (8*slot i)))] ∧
    ∀ n : Fin 4, ending.operands (args r 0 false 715 (slot i) 713 (bit false i)) (1033+9*n) (waits n) =
      some [base r (272+8*slot (i+n)),bit false (i+n),10000000] := by decide +kernel

private theorem slot_mod (i n : Nat) : slot (i%8+n) = slot (i+n) := by unfold slot; omega
private theorem bit_add (i n : Nat) : bit false (i%8+n) = bit false (i+n) := by
  rw [bit_mod,show (i%8+n)%8 = (i+n)%8 by omega,← bit_mod]

theorem closing_vote (r m x : Nat) (pick : Bool) :
    closing.guardAt program.body (args r tid pick 745 x 712 m) 1012 1014 1013 pick := by cases pick <;> by_reduction

/-- From each of these lines on, a visit only moves forward. -/
theorem once : ahead 887 1024 program.body ∧ ahead 1013 1024 program.body ∧ ahead 1401 1852 program.body ∧
    ahead 1740 1852 program.body := ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

theorem sites : program.body[1401]? = some (none,.waitLoop .acquire .cta 1134 (.disp 1132 32 0) .parity (.reg 948)
      [] 1134 false (some (.reg 1133))) ∧
    program.body[887]? = some (none,.waitLoop .relaxed .cluster 748 (.disp 746 32 0) .parity (.reg 713)
      [] 748 false (some (.reg 747))) ∧
    program.body[1740]? = some (none,.arrive (.strong (.relaxed,.relaxed) .cluster) .cluster 1534 (.disp 1533 32 0)
      (.imm 1) (.imm 0)) ∧
    program.body[1013]? = some (none,.commit (.disp 849 32 0) (some (.reg 712))) :=
  ⟨by by_reduction,by by_reduction,by by_reduction,by by_reduction⟩

private theorem word : ∀ (r s : Fin 4), Slice.Fragment.value (.disp (.binary (.add 32) (.lit (base r (8*s))) (.lit 240)) 32 0) =
    base r (240+8*s) := by decide +kernel

variable {r : Nat} (hr : r < 4)
include hr

theorem output_wait : output.operands (args r tid false 941 (slot i) 948 (bit true i)) 1401
    [.disp 1132 32 0,.reg 948,.reg 1133] = some [base r (240+8*slot i),bit true i,10000000] := by
  have := (table ⟨r,hr⟩ ⟨i%8,Nat.mod_lt _ (by decide)⟩).1
  simp only [← bit_mod,show slot (i%8) = slot i from slot_mod i 0] at this
  exact Eq.trans (Slice.Fragment.agree (by by_reduction)) this

theorem output_pay : output.operands (args r tid false 941 (slot i) 948 (bit true i)) 1740
    [.disp 1533 32 0,.imm 1,.imm 0] = some [base (r/2*2) (272+8*slot i),1,0] := by
  have := (table ⟨r,hr⟩ ⟨i%8,Nat.mod_lt _ (by decide)⟩).2.1
  simp only [← bit_mod,show slot (i%8) = slot i from slot_mod i 0] at this
  exact Eq.trans (Slice.Fragment.agree (by by_reduction)) this

theorem opening_wait : opening.operands (args r tid false 715 (slot i) 713 (bit false i)) 887
    [.disp 746 32 0,.reg 713,.reg 747] = some [base r (272+8*slot i),bit false i,10000000] := by
  have := (table ⟨r,hr⟩ ⟨i%8,Nat.mod_lt _ (by decide)⟩).2.2.1
  simp only [← bit_mod,show slot (i%8) = slot i from slot_mod i 0] at this
  exact Eq.trans (Slice.Fragment.agree (by by_reduction)) this

theorem opening_out : opening.regs opening.last (args r tid false 715 (slot i) 713 (bit false i)) =
    [(745,some (base r (8*slot i)))] := by
  have := (table ⟨r,hr⟩ ⟨i%8,Nat.mod_lt _ (by decide)⟩).2.2.2.1
  simp only [← bit_mod,show slot (i%8) = slot i from slot_mod i 0] at this
  exact Eq.trans (by by_reduction) this

theorem ending_wait (n : Fin 4) : ending.operands (args r tid false 715 (slot i) 713 (bit false i)) (1033+9*n)
    (waits n) = some [base r (272+8*slot (i+n)),bit false (i+n),10000000] := by
  have := (table ⟨r,hr⟩ ⟨i%8,Nat.mod_lt _ (by decide)⟩).2.2.2.2 n
  simp only [← bit_mod,bit_add,slot_mod,show slot (i%8) = slot i from slot_mod i 0] at this
  exact Eq.trans (Slice.Fragment.agree (by fin_cases n <;> by_reduction)) this

theorem closing_pay (m : Nat) (pick : Bool) : closing.operands (args r tid pick 745 (base r (8*slot i)) 712 m) 1013
    [.disp 849 32 0,.reg 712] = some [base r (240+8*slot i),m] := by
  refine Slice.Fragment.operands_of_capture
    (terms := [.disp (.binary (.add 32) (.lit (base r (8*slot i))) (.lit 240)) 32 0,.lit m]) (by by_reduction) ?_
  exact congrArg (fun z => [z,m]) (word ⟨r,hr⟩ ⟨slot i,Nat.mod_lt _ (by decide)⟩)

end Lachesis.Gemm.Accum
