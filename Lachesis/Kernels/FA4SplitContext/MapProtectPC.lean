import Kernels.FA4SplitContext.MapProtectSimple
import Kernels.FA4SplitContext.MapProtectTensor
import Kernels.FA4SplitContext.MapProtectAsync
import Kernels.FA4SplitContext.FStep

/-! # A decoded classification covering the entire forward program -/
namespace Lachesis.FA4SplitContext.Tile.Effect
open Front Flow Exec
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {s z : State} {r : Record} {i : Instr Reg} {v : Pick} {u : Told}

def covered (op : Instr Reg) : Bool :=
  simple op || sharedSite op || rendezvous op || tensorSite op || asyncSite op

def permitted (pc : Nat) (op : Instr Reg) : Bool :=
  Nat.beq pc 547 ||
  (Nat.ble 761 pc && Nat.ble pc 1011 && MapProtect.modifies op) ||
  (Nat.ble 3321 pc && Nat.blt pc 5307 && !Corr.clean op)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6500000 in
private theorem checked : (List.range 5311).all (fun pc =>
    let op := (lineAt pc).2
    covered op && (!fresh op || Nat.blt pc 178) &&
      (!external op || permitted pc op)) = true := by decide +kernel

theorem sites {pc : Nat} (lt : pc < 5311) :
    covered (lineAt pc).2 ∧
    (fresh (lineAt pc).2 → pc < 178) ∧
    (external (lineAt pc).2 → permitted pc (lineAt pc).2) := by
  have h := List.all_eq_true.mp checked pc (List.mem_range.mpr lt)
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Nat.blt_eq] at h
  refine ⟨h.1.1,fun yes => h.1.2.resolve_left ?_,fun yes => h.2.resolve_left ?_⟩ <;>
    intro h <;> cases yes.symm.trans h

variable (H : History c S p f a) (ht : t.1.val = 1)
include H ht

theorem valid (h : Valid (S.prog.env t) s r z) :
    OK S (lineAt s.pc).2 r := by
  unfold Valid at h
  split at h
  next g op line =>
    obtain ⟨lt,eq⟩ := line_of H ht line
    have cls := (sites lt).1
    rw [eq] at cls ⊢
    rcases post_of_step h with ⟨_,_,_,did⟩|⟨_,rfl,_⟩
    · simp only [covered,Bool.or_eq_true] at cls
      rcases cls with (((hs|hl)|hm)|htc)|ha
      · exact direct hs did
      · exact localStore H ht hl did
      · exact meets hm did
      · exact tensorStep H ht htc did
      exact asyncStep H ht ha did
    exact OK.nil
  contradiction

theorem placement (h : Next (S.prog.env t) s r z) : OK S (lineAt s.pc).2 r := by
  rcases h with hv|h
  · exact valid H ht hv
  cases h with
  | error => exact OK.nil.failed
  | @unset _ _ _ _ full _ _ _ _ hv _ =>
    exact (valid (s:={s with regs:=full}) H ht hv).failed

end Lachesis.FA4SplitContext.Tile.Effect

#print axioms Lachesis.FA4SplitContext.Tile.Effect.placement
