import Kernels.FA4SplitContext.FEdge
import Kernels.FA4SplitContext.CombineProtect

/-! # Post-broadcast control under arbitrary reads -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow Combine.Control
open Dispatch (Location Record)
variable {S : Launches} {t : S.Thread} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {s z : State} {r : Record}

theorem fetchStep (step : Next (S.prog.env t) s r z) :
    ∃ g op, (S.prog.env t).code[s.pc]? = some (g,op) := by
  rcases step with h|h
  · obtain ⟨g,op,code,_⟩ := Warp.stepFacts h
    exact ⟨_,_,code⟩
  cases h with
  | error _ line | unset line => exact ⟨_,_,line⟩

theorem decoded_step (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) :
    s.pc < 5311 ∧ (S.prog.env t).code[s.pc]? = some (lineAt s.pc) ∧
    z.pc ∈ targets s.pc 5311 (lineAt s.pc).2 ∧
    ∀ d ∉ (lineAt s.pc).2.dsts, z.regs d = s.regs d := by
  obtain ⟨_,_,hc⟩ := fetchStep step
  obtain ⟨bound,eq⟩ := line_of H ht hc
  rw [eq]
  exact ⟨bound,hc,Tile.edge H ht hc step⟩

private theorem terminal (H : History c S p f a) (ht : t.1.val = 1)
    (end_ : s.pc = 5307 ∨ s.pc = 5308) (step : Next (S.prog.env t) s r z) :
    z.pc = 5311 := by
  have line : (S.prog.env t).code[s.pc]? = some (none,.exit) := by
    rcases end_ with h|h <;> rw [h] <;> exact (text H ht).code rfl
  have hv := Combine.Control.real step (by unfold Valid; rw [line]; exact ⟨_,_,Told.all,Pick.all,rfl⟩)
  obtain ⟨_,_,h⟩ := took line rfl hv
  cases h
  change (S.prog.env t).code.length = _
  rw [(code H ht).1,forward.body]
  simp

/-- Successors after PC 31 remain in the body, or end the thread. -/
def body (pc : Nat) : Bool := Nat.ble 31 pc && Nat.blt pc 5309 || Nat.beq pc 5311

set_option maxRecDepth 65536 in
set_option maxHeartbeats 5000000 in
private theorem closed :
    (List.range 5307).all (fun pc => !body pc ||
      (targets pc 5311 (lineAt pc).2).all body) = true := by decide +kernel

theorem inside (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z) (ok : body s.pc) : body z.pc := by
  obtain ⟨lt,_,target,_⟩ := decoded_step H ht step
  by_cases early : s.pc < 5307
  · have h := List.all_eq_true.mp closed s.pc (List.mem_range.mpr early)
    rw [ok,Bool.not_true,Bool.false_or] at h
    exact List.all_eq_true.mp h _ target
  have end_ : s.pc = 5307 ∨ s.pc = 5308 := by
    simp only [body,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,Bool.and_eq_true,Bool.or_eq_true] at ok
    omega
  rw [terminal H ht end_ step]
  rfl

end Lachesis.FA4SplitContext.Tile
