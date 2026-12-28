import Kernels.FA4SplitContext.MapSlot
import Kernels.FA4SplitContext.CorrRoute

/-! # Width and footprint of every record that can write a V map
A failed instruction can already have contributed its access. In the
unset case the operand completion preserves register 659. -/

namespace Lachesis.FA4SplitContext.Tile.MapProtect
open Front Flow
open Dispatch (Location Record)
variable {s z : State} {g : Guard Reg} {op : Instr Reg} {e : Env Reg Location}
  {r : Record} {b : Access Location Empty .thread}
  {D : Nat → Nat → List Location} {P : Nat → List Location} {addr j : Nat}

def Raw (D : Nat → Nat → List Location) (b : Access Location Empty .thread) :=
  (∃ j < 16, ∃ w < 2^64, b = ⟨D (8*j) 8,.write .weak w⟩) ∨
  (∃ w < 2^1024, ∃ v, b = ⟨D 0 128,.rmw .weak (.atom .exch [w] 128) none v⟩)

def modifies : Instr Reg → Bool
  | .st .weak (.sp .global) .. | .tmapReplace (.sp .global) .. => true
  | _ => false

def suitable : Instr Reg → Bool
  | .st .weak (.sp .global) 8 (.disp 659 64 o) xs =>
      xs.length == 4 && (List.range 4).any fun j => o == ((32*j : Nat) : Int)
  | .tmapReplace (.sp .global) (.disp 659 64 0) .. => true
  | _ => false

variable (slot : Slot e addr P (fun j => D (8*j) 8) (D 0 128))
  (ptr : s.regs 659 = some addr)
  (line : e.code[s.pc]? = some (g,op)) (ok : suitable op)
  (touch : Ev.acc b ∈ r.own.flatten)

include slot ptr line ok touch in
private theorem performed (step : Valid e s r z) : Raw D b := by
  unfold Valid at step
  rw [line] at step
  rcases post_of_step step with ⟨u,v,_,yes⟩|⟨_,rfl,_⟩
  · have room := slot.room
    unfold suitable at ok
    split at ok
    · rename_i o xs
      obtain ⟨len,off⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨j,hj,h⟩ := List.any_eq_true.mp off
      have lj := List.mem_range.mp hj
      have dest : s.val e (.disp 659 64 o) = some (addr+32*j) := by
        rw [TState.val,ptr,beq_iff_eq.mp h]
        change some (ofInt 64 ((addr : Int) + ((32*j : Nat) : Int))) = _
        rw [ofInt_add (b:=addr+32*j) (by omega) (by omega)]
      simp only [Instr.step,dest,beq_iff_eq.mp len,slot.store j lj,Option.bind_eq_bind,
        Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at yes
      obtain ⟨ns,_,rfl,_⟩ := yes
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at touch
      obtain ⟨⟨row,w⟩,hr,h⟩ := List.mem_map.mp touch
      cases h
      have pos := (List.of_mem_zip hr).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at pos
      left
      rcases pos with rfl | rfl | rfl | rfl
      · exact ⟨4*j,by omega,_,Nat.mod_lt _ (by decide),rfl⟩
      · exact ⟨4*j+1,by omega,_,Nat.mod_lt _ (by decide),rfl⟩
      · exact ⟨4*j+2,by omega,_,Nat.mod_lt _ (by decide),rfl⟩
      exact ⟨4*j+3,by omega,_,Nat.mod_lt _ (by decide),rfl⟩
    · have dest : s.val e (.disp 659 64 0) = some addr := by
        simp [TState.val,ptr,ofInt_nat (show addr < 2^64 by omega)]
      simp only [Instr.step,dest,slot.whole,slot.length,Option.bind_eq_bind,
        Option.bind_some,Option.bind_eq_some_iff,Option.guard_eq_some',Option.pure_def,
        Option.some.injEq,Prod.mk.injEq,exists_const] at yes
      obtain ⟨w,_,⟨fit,_⟩,rfl,_⟩ := yes
      simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.mem_singleton] at touch
      cases touch
      exact .inr ⟨_,fit,_,rfl⟩
    contradiction
  simp at touch

include slot ptr line ok touch in
theorem raw (step : Next e s r z) : Raw D b := by
  rcases step with h|h
  · exact performed slot ptr line ok touch h
  cases h with
  | error => simp [StepOut.fail] at touch
  | @unset _ _ _ _ full _ _ _ fill run _ =>
    simp [StepOut.fail] at touch
    exact performed (s:={s with regs:=full}) slot (fill _ _ ptr)
      line ok (List.mem_flatten.mpr touch) run

end Lachesis.FA4SplitContext.Tile.MapProtect
