import Kernels.FA4SplitContext.MatrixGuard

/-! # The size operand and all possibly aliasing stores -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s z : State} {r : Record} {u : Told} {v : Pick}
  {i k pc x addr n al : Nat} {d : Src Reg} {op : Instr Reg} {y : Ev Location}

def width : List Live := [⟨1169,1362,1363,fun _ => 512⟩]

noncomputable def routes (pc : Nat) (op : Instr Reg) : Bool :=
  independent op || match op with
  | .mbInit d _ | .arrive _ (.sp .shared) _ d .. | .commit d none => separated pc 8 d
  | .waitLoop _ .cta _ _ .parity .. | .ld .weak (.sp .shared) .. => true
  | .st .weak (.sp .shared) k d xs => separated pc (k*xs.length) d
  | .alloc (.disp 37 32 (.ofNat 312)) (.reg 1169) => Nat.beq pc 1362
  | .mma .f16 _ _ _ _ _ _ _ none _ => true
  | .cpBulk (.sp .shared) (.sp .global) dst _ (.tile _) (some mb) none false =>
    separated pc 8 mb && ((fixedAt pc dst).any (Nat.ble 3456) ||
      (List.range 16).all (fun x => (ringAt pc x dst).any (Nat.ble 3456)))
  | _ => false

set_option maxHeartbeats 11500000 in
set_option maxRecDepth 65536 in
theorem checked :
    (List.range 5309).all (fun pc => routes pc (lineAt pc).2 && Live.check width pc (lineAt pc).2) =
        true := by decide +kernel

theorem widthClosed : Live.Closed width := fun pc hp =>
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked pc (List.mem_range.mpr hp))).2

set_option maxRecDepth 16384 in
theorem widthBirth : ∀ d ∈ width, d.hi ≤ 5309 ∧ Live.birth width 0 d := by
  intro d hd
  obtain rfl : d = ⟨1169,1362,1363,fun _ => 512⟩ := List.mem_singleton.mp hd
  exact ⟨by decide,rfl⟩

theorem widthAlong {H : History c S p f a}
    (ht : t.1.val = 1) (initial : s.pc = 31)
    (run : Corr.Route H t i s n z) : Live.Known width 0 z := by
  have init : Live.Known width 0 s := by
    intro d hd act
    obtain rfl : d = ⟨1169,1362,1363,fun _ => 512⟩ := List.mem_singleton.mp hd
    rw [initial] at act
    contradiction
  have reg : body s.pc := by rw [initial]; rfl
  clear initial
  induction run with
  | done => exact init
  | step h _ _ ih =>
    exact ih (Live.propagate H ht widthClosed widthBirth reg init h) (inside H ht h reg)

end Lachesis.FA4SplitContext.Tile.Matrix.WordGuard
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.WordGuard.checked
