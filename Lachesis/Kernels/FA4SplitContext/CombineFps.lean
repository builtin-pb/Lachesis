import Kernels.FA4SplitContext.CScanGlobal
import Kernels.FA4SplitContext.CombineCopies

/-! # Identifying the written elements

An unset source can still leave the write in a failing record. A set
address register survives register completion, so the same footprint
calculation applies.
-/

namespace Lachesis.FA4SplitContext.Combine.Control
open Front Flow

private def checked (line : (Guard Reg × Instr Reg) × Nat) : Bool :=
  match line.1.2 with
  | .st _ (.sp .global) _ _ _ => line.2 == 322 || line.2 == 564
  | _ => true

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 12000 in
private theorem positions :
    (combine.program.body ++ ([(none,.asyncWait .start),(none,.bra 0)] : List (Guard Reg × Instr Reg))).zipIdx.all
      checked = true := by decide +kernel

theorem position {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
    (H : History c S p f a) (ht : t.1.val = 2) {pc g sem width ptr vs}
    (line : (S.prog.env t).code[pc]? = some (g,.st sem (.sp .global) width ptr vs)) :
    pc = 322 ∨ pc = 564 := by
  rw [(CScan.code H ht).1] at line
  have ok := List.all_eq_true.mp positions ((g,.st sem (.sp .global) width ptr vs),pc)
    (List.mem_zipIdx_iff_getElem?.mpr line)
  simpa [checked] using ok

variable {L : Type} {e : Env Reg L} {s z : State} {r : StepOut L}
  {d addr : Nat} {ls : List (List L)} {vs : List (Src Reg)} {b : Access L Empty .thread}

private theorem valid_fp
    (line : e.code[s.pc]? = some (none,.st .weak (.sp .global) 4 (.disp d 64 0) vs))
    (reg : s.regs d = some addr) (fit : addr < 2^64)
    (elems : e.elems (.sp .global) 4 vs.length addr = some ls)
    (step : Valid e s r z) (hit : Ev.acc b ∈ r.own.flatten) : b.fp ∈ ls := by
  obtain ⟨rows,ns,mem,_,rfl,_⟩ := valid_stv line step
  have val : s.val e (.disp d 64 0) = some addr := by
    rw [TState.val,reg]
    change some (ofInt 64 ((addr : Int)+0)) = some addr
    rw [ofInt_add (Int.add_zero _) fit]
  rw [TState.num_of_val val,elems] at mem
  cases mem
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hit
  obtain ⟨⟨row,n⟩,hr,h⟩ := List.mem_map.mp hit
  cases h
  exact (List.of_mem_zip hr).1

theorem next_fp
    (line : e.code[s.pc]? = some (none,.st .weak (.sp .global) 4 (.disp d 64 0) vs))
    (reg : s.regs d = some addr) (fit : addr < 2^64)
    (elems : e.elems (.sp .global) 4 vs.length addr = some ls)
    (step : Next e s r z) (hit : Ev.acc b ∈ r.own.flatten) : b.fp ∈ ls := by
  rcases step with h|h
  · exact valid_fp line reg fit elems h hit
  cases h with
  | error => simp [StepOut.fail] at hit
  | @unset _ _ _ _ full _ _ _ fill valid _ =>
    simp [StepOut.fail] at hit
    exact valid_fp (s:={s with regs:=full}) line (fill _ _ reg) fit elems valid (List.mem_flatten.mpr hit)

end Lachesis.FA4SplitContext.Combine.Control
