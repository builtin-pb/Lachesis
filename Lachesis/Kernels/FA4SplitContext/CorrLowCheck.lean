import Kernels.FA4SplitContext.SoftControl
import Kernels.FA4SplitContext.MatrixRegions

/-! # Address tests for accesses which could name a query or final word -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Tile
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {s : State} {d : Src Reg}

def other (n : Nat) := Nat.ble (n+8) 1184 || Nat.ble 1200 n

noncomputable def separated (test : Nat → Bool) (pc : Nat) (d : Src Reg) :=
  (fixedAt pc d).any test ||
  (List.range 16).all (fun x => (ringAt pc x d).any test) ||
  (List.range 512).all fun x =>
    (opd 0 (Live.bank SoftRegs.rows pc x) d).any test

noncomputable def examine (pc : Nat) (op : Instr Reg) : Bool :=
  match op with
  | .arrive _ (.sp .shared) _ d .. => separated other pc d
  | .cpBulk (.sp .shared) (.sp .global) _ _ (.tile _) (some mb) none false =>
    separated other pc mb
  | .commit _ none | .mma .f16 _ _ _ _ _ _ _ none _ => Nat.beq (Matrix.Gate.region pc) 3
  | .ld .weak (.sp .shared) _ _ d => Low.above pc d
  | _ => true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8500000 in
theorem tested : (List.range 5309).all (fun pc => examine pc (lineAt pc).2) = true := by
  decide +kernel

theorem separated_at (H : History c S p f a) (ht : t.1.val=1) (regs : Addresses s)
    {test : Nat → Bool} (h : separated test s.pc d) : ∃ b, s.val (S.prog.env t) d = some b ∧ test b := by
  simp only [separated,Bool.or_eq_true] at h
  rcases h with (base|ring)|soft
  · cases eq : fixedAt s.pc d with
    | none => rw [eq] at base; contradiction
    | some y => rw [eq] at base; exact ⟨_,fixed_at H ht regs eq,base⟩
  · exact ring_at H ht regs ring
  obtain ⟨x,hx,kn⟩ := regs.soft
  have one := List.all_eq_true.mp soft x (List.mem_range.mpr hx)
  cases eq : opd 0 (Live.bank SoftRegs.rows s.pc x) d with
  | none => rw [eq] at one; exact False.elim (Bool.false_ne_true one)
  | some y => rw [eq] at one; exact ⟨_,kn.knows.opd (text H ht) eq,one⟩

end Lachesis.FA4SplitContext.Corr.Fix.Overlay
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.tested
