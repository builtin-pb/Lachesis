import Kernels.FA4SplitContext.FEdge
import Kernels.FA4SplitContext.CScanEntry

/-! # Every bulk copy is a one-box load in the loader block -/
namespace Lachesis.FA4SplitContext.Tile.Width
open Front Flow
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s : State}

private def plain : Instr Reg → Bool
  | .cpBulk .. => false
  | _ => true

private def allowed (pc : Nat) : Instr Reg → Bool
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile [_]) (some _) none false =>
    Nat.ble 744 pc && Nat.blt pc 1360
  | op => plain op

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4800000 in
private theorem outside :
    (scheduler.program.body ++ combine.program.body ++
      ([(none,.asyncWait .start),(none,.bra 0)] : List Flow.Line)).all (fun line => plain line.2) = true := by
  rw [scheduler.body,combine.body]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4900000 in
private theorem inside :
    (List.range 5311).all (fun pc => allowed pc (lineAt pc).2) = true := by decide +kernel

theorem code (H : History c S p f a) {g dw sw dst src sz mb cm group}
    (line : (S.prog.env t).code[s.pc]? = some (g,.cpBulk dw sw dst src sz mb cm group)) :
    t.1.val = 1 ∧ 744 ≤ s.pc ∧ s.pc < 1360 ∧
      ∃ b cs, dw = .sp .shared ∧ sw = .sp .global ∧ sz = .tile [cs] ∧
        mb = some b ∧ cm = none ∧ group = false := by
  have launch : t.1.val = 1 := by
    have bound := lt_of_lt_of_eq t.1.isLt (show S.launches.length = 3 by rw [H.launches]; rfl)
    have mem := List.mem_of_getElem? line
    have none := outside
    rw [List.all_append,List.all_append,Bool.and_eq_true,Bool.and_eq_true] at none
    by_contra ne
    rcases (by omega : t.1.val = 0 ∨ t.1.val = 2) with first|last
    · rw [(Prepare.launch_code H first).1] at mem
      exact Bool.false_ne_true (List.all_eq_true.mp none.1.1 _ mem)
    rw [(CScan.code H last).1] at mem
    rcases List.mem_append.mp mem with body|tail
    · exact Bool.false_ne_true (List.all_eq_true.mp none.1.2 _ body)
    exact Bool.false_ne_true (List.all_eq_true.mp none.2 _ tail)
  obtain ⟨limit,h⟩ := line_of H launch line
  have restricted := List.all_eq_true.mp inside _ (List.mem_range.mpr limit)
  rw [h] at restricted
  change allowed s.pc (.cpBulk dw sw dst src sz mb cm group) = true at restricted
  unfold allowed at restricted
  split at restricted
  · obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp restricted
    rename_i eq
    cases eq
    exact ⟨launch,Nat.ble_eq.mp lo,Nat.blt_eq.mp hi,_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  contradiction

end Lachesis.FA4SplitContext.Tile.Width
#print axioms Lachesis.FA4SplitContext.Tile.Width.code
