import Kernels.FA4SplitContext.MatrixRoomLocation

/-! # PCs with allocator effects form a suffix with one entry at the grant -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Room
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {u : Told} {v : Pick} {x i j k m n d pc : Nat}
  {r : Record} {op : Instr Reg}
open Combine.Control

def site (pc : Nat) : Instr Reg → Bool
  | .alloc .. => Nat.beq pc 1362
  | .relinquish => Nat.beq pc 2159
  | .dealloc .. => Nat.beq pc 2162
  | op => independent op

set_option maxHeartbeats 8600000 in
set_option maxRecDepth 65536 in
private theorem verified : (List.range 5311).all (fun pc =>
    site pc (lineAt pc).2 &&
      (!(Nat.ble 1362 pc && Nat.blt pc 5309) ||
       (targets pc 5311 (lineAt pc).2).all (Nat.blt 1362))) = true := by decide +kernel

theorem authorized (H : History c S p f a) (ht : t.1.val = 1) {g}
    (code : (S.prog.env t).code[s.pc]? = some (g,op)) : site s.pc op := by
  obtain ⟨small,eq⟩ := line_of H ht code
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified _ (List.mem_range.mpr small))).1
  rw [eq] at ok
  exact ok

theorem passed (H : History c S p f a) (ht : t.1.val = 1)
    (step : Next (S.prog.env t) s r z)
    (lo : 1362 ≤ s.pc) (hi : s.pc < 5309) : 1362 < z.pc := by
  obtain ⟨lt,_,mem,_⟩ := decoded_step H ht step
  have ok := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified _ (List.mem_range.mpr lt))).2
  rw [Nat.ble_eq.mpr lo,Nat.blt_eq.mpr hi] at ok
  exact Nat.blt_eq.mp (List.all_eq_true.mp (Bool.or_eq_true_iff.mp ok |>.resolve_left nofun) _ mem)

end Lachesis.FA4SplitContext.Tile.Matrix.Room
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Room.passed
