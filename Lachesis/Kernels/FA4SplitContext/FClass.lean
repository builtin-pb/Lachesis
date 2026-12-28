import Kernels.FA4SplitContext.FAddress
import Kernels.FA4SplitContext.FTraffic

/-! # Certificate for forward instructions affecting shared memory -/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow

def scheduler (pc : Nat) := Nat.ble 370 pc && Nat.blt pc 744

noncomputable def atFixed (pc : Nat) (a : Src Reg) (n : Nat) :=
  decide (fixedAt pc a = some n)

noncomputable def classified (pc : Nat) (op : Instr Reg) : Bool :=
  independent op || match op with
  | .mbInit d k =>
    clearAt pc 8 d || atFixed pc d 3392 && atFixed pc k 1 || atFixed pc d 3400 && atFixed pc k 512
  | .waitLoop _ .cta _ d .parity .. =>
    clearAt pc 8 d || atFixed pc d 3392 && decide (pc ∈ [358,735,1303,2152,3308,5299]) ||
    atFixed pc d 3400
  | .arrive (.strong (.relaxed,.release) .cta) (.sp .shared) _ d k tx =>
    clearAt pc 8 d || atFixed pc k 1 && atFixed pc tx 0 &&
    (atFixed pc d 3392 && scheduler pc ||
     atFixed pc d 3400 && decide (pc ∈ [362,739,1306,2156,3312,5303]))
  | .ld .weak (.sp .shared) k ds d =>
    clearAt pc (k*ds.length) d || decide (pc ∈ [359,736,1304,2153,3309,5300]) && (Nat.beq k 4 &&
    (atFixed pc d 3408 && Nat.beq ds.length 4 || atFixed pc d 3416 && (Nat.beq ds.length 1 || Nat.beq ds.length 2)))
  | .st .weak (.sp .shared) k d xs =>
    clearAt pc (k*xs.length) d ||
    Nat.beq k 4 && atFixed pc d 3408 && Nat.beq xs.length 4 && scheduler pc
  | .commit d none => clearAt pc 8 d
  | .alloc d _ => clearAt pc 4 d
  | .mma .f16 _ _ _ _ _ _ _ none _ => true
  | .cpBulk (.sp .shared) (.sp .global) dst _ (.tile _) (some mb) none false =>
    clearAt pc 8 mb && ((fixedAt pc dst).any (Nat.ble 3456) ||
      (List.range 16).all (fun x => (ringAt pc x dst).any (Nat.ble 3456)))
  | _ => false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8400000 in
theorem all_classified :
    (List.range 5309).all (fun pc => classified pc (lineAt pc).2) = true := by
  decide +kernel

end Lachesis.FA4SplitContext.Tile
