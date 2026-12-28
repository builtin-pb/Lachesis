import Kernels.FA4SplitContext.FBarClear
import Kernels.FA4SplitContext.FBarRegs

/-! # Only the two setup barriers use CTA barrier zero -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {u : Told} {v : Pick}

theorem otherBar (key : BarId) {x : Nat} {b n : Src Reg} {form : BarForm Reg}
    (pos : x ≠ key.val) (small : x < 16) (addr : s.val (S.prog.env t) b = some x)
    (kind : form = .sync ∨ form = .arrive)
    (h : Instr.step (S.prog.env t) s u v (.bar b n form) = some (r,z)) : FreeAt key r := by
  have id : s.barId (S.prog.env t) b = some ⟨x,small⟩ := by
    have md : x % 2^32 = x := Nat.mod_eq_of_lt (by omega)
    simp only [TState.barId,addr,Option.bind_eq_bind,Option.bind_some,md,small,↓reduceDIte]
  have nz : (⟨x,small⟩ : BarId) ≠ key := fun h => pos (congrArg Fin.val h)
  simp only [Instr.step,id,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,rfl,_,_,_,_,h⟩ := h
  rcases kind with rfl|rfl <;>
    simp only [Option.pure_def,Option.bind_some,meetStep,Option.bind_eq_bind,
      Option.bind_eq_some_iff,Option.some.injEq] at h
  all_goals
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    split at h <;> split at h <;> cases h <;>
      simp [FreeAt,StepOut.fail,syncEvs,meetEv,Ev.fp,History.meet,barEvs,History.bar,nz,Ne.symm nz]

private def goodId (pc : Nat) (line : Guard Reg × Instr Reg) : Bool :=
  other line.2 || match line with
  | (none,.bar (.imm 0) (.imm 0) .sync) => true
  | (_,.bar b _ form) =>
    (decide (form = .sync) || decide (form = .arrive)) &&
    (List.range 16).all (fun w => (opd 0 (Live.bank syncRegs pc w) b).any
      (fun x => !Nat.beq x 0 && Nat.blt x 16))
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4500000 in
private theorem ids :
    (List.range 5309).all (fun pc => goodId pc (lineAt pc)) = true := by decide +kernel

def IsZero (t : S.Thread) (r : Record) : Prop :=
  ∃ pc m y, r = Dispatch.Bar.arrival (S.prog.env t) pc m y

theorem validId (H : History c S p f a) (ht : t.1.val = 1)
    (reg : body s.pc) (known : Live.Known syncRegs (t.2.2.val/32) s)
    (hv : Valid (S.prog.env t) s r z) :
    Free r ∨ IsZero (S:=S) t r ∧
      ∀ a : State, a.pc = s.pc → ∃ w b, Valid (S.prog.env t) a w b := by
  obtain ⟨lt,code,_⟩ := decoded_step H ht (.inl hv)
  have small : s.pc < 5309 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at reg
    omega
  have good := List.all_eq_true.mp ids s.pc (List.mem_range.mpr small)
  generalize lineAt s.pc = line at good code
  obtain ⟨g,op⟩ := line
  have v := hv
  unfold Valid at v
  rw [code] at v
  rcases post_of_step v with ⟨_,y,p,h⟩|⟨_,rfl,_⟩
  · unfold goodId at good
    rcases Bool.or_eq_true_iff.mp good with other|bar
    · exact .inl (freeStep 0 H ht hv other h).zero
    split at bar
    · rename_i heq
      cases heq
      rw [Dispatch.Bar.step] at h
      split at h
      · cases h
        refine .inr ⟨⟨_,_,_,rfl⟩,?_⟩
        intro a heq
        unfold Valid
        rw [heq,code]
        have h := Dispatch.Bar.step (S.prog.env t) a Told.all Pick.all
        split at h <;> exact ⟨_,_,Told.all,Pick.all,h⟩
      · cases h
        exact .inl (by simp [Free,Dispatch.Bar.Away,Dispatch.Bar.failed,Ev.fp,History.meet])
    · rename_i b n form _ heq
      cases heq
      have lim := (limits H ht).2
      obtain ⟨kind,vec⟩ := Bool.and_eq_true_iff.mp bar
      have ok := List.all_eq_true.mp vec (t.2.2.val/32) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true,decide_eq_true_eq] at kind
      cases arg : opd 0 (Live.bank syncRegs s.pc (t.2.2.val/32)) b with
      | none => rw [arg] at ok; contradiction
      | some x =>
        rw [arg] at ok
        change (!Nat.beq x 0 && Nat.blt x 16) = true at ok
        simp only [Bool.and_eq_true,Bool.not_eq_true,Nat.beq_eq,Nat.blt_eq] at ok
        have nz : x ≠ 0 := by rintro rfl; exact Bool.noConfusion ok.1
        exact .inl (otherBar 0 nz ok.2 (known.knows.opd (Tile.text H ht) arg) kind h).zero
    · contradiction
  · exact .inl Free.nil

end Lachesis.FA4SplitContext.Tile
