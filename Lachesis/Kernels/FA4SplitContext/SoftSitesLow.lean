import Kernels.FA4SplitContext.SoftControl

/-! # Which instructions can change a low shared word -/
namespace Lachesis.FA4SplitContext.Tile.Low
open Front Flow

def armed (pc : Nat) := Nat.blt 1685 pc && Nat.ble pc 2144

def corrections : List Nat := [3557,3795,4027,4035,4039,4648]

def correction (pc : Nat) := corrections.contains pc

noncomputable def classified (pc : Nat) (op : Instr Reg) : Bool :=
  independent op || match op with
  | .mbInit d _ | .waitLoop _ .cta _ d .parity .. => target true pc d
  | .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) _ d _ _ =>
    target (correction pc) pc d
  | .commit d none => target false pc d && armed pc
  | .ld .weak (.sp .shared) .. => true
  | .st .weak (.sp .shared) _ d _ | .alloc d _ => above pc d
  | .mma .f16 _ _ _ _ _ _ _ none _ => true
  | .cpBulk (.sp .shared) (.sp .global) dst _ (.tile _) (some mb) none false =>
    target false pc mb && ((fixedAt pc dst).any (Nat.ble 3456) ||
      (List.range 16).all (fun x => (ringAt pc x dst).any (Nat.ble 3456)))
  | _ => false

set_option maxHeartbeats 14500000 in
set_option maxRecDepth 65536 in
theorem all_sites :
    (List.range 5309).all (fun pc => classified pc (lineAt pc).2) = true := by
  decide +kernel

end Lachesis.FA4SplitContext.Tile.Low
#print axioms Lachesis.FA4SplitContext.Tile.Low.all_sites
