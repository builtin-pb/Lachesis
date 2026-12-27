import Kernels.GatedDelta.NumBody
import Kernels.GatedDelta.Inverse

/-! # The lines of a pair hold in the last file: what is decided -/

namespace Lachesis.GatedDelta
open Front Flow
namespace Inverse
set_option maxRecDepth 100000

/-- `settle` before a list that writes `r.2`. -/
noncomputable def settleOn (bad : List Nat) (r : Bool × Nat) : List Stretch → Bool × Nat
  | [] => r
  | s :: l =>
    let (ok,M) := settleOn bad r l
    (ok && (s.ps.all fun q => bad.contains q || !s.drop.contains q && (lineOut (line q).2 ++ lineIn (line q).2).all fun r => !bit M r) &&
      ((s.reads ++ if s.ps.isEmpty then s.outs else []).all fun r => !bit M r) && s.reads.all fun r => !s.outs.contains r, bits1 s.outs M)

noncomputable abbrev settleTo (bad : List Nat) (l : List Code) (r : Bool × Nat) : Bool × Nat := settleOn bad r (l.map Code.shape)

def base : List Nat := [559,563,567,568,579,581,987,991,995,996,1007,1009,1023,1157,1159,1992]
def step (yes : Bool) (j : Nat) : List Code := .run [598+6*j,599+6*j,600+6*j] [] :: if yes then [.op (601+6*j) (.ld 4 0 [516+4*j]),.run [602+6*j,603+6*j] []] else []
def first (yes : Bool) : List Code := if yes then [.op 592 (.ld 4 0 [510]), .run [593,594] [], .op 595 (.ld 4 0 [512]), .run [596,597] []] else []
/-- All that the steps from `j` on may write, and what follows them. -/
def ahead (j : Nat) : Nat := bits1 [386,387,388,459,460] (2^2263 - 2^(514+4*j))
def tail_ : List Code := betas 0 0 0 ++ (part2 0 0 0 ++ (kept 0 0 0 ++ weighed 0 0 0))
def all_ : Nat := 2^2263 - 1
/-- What a list writes and what follows writes. -/
noncomputable def settles (bad : List Nat) (l : List Code) (M M' : Nat) : Bool := match settleTo bad l (true,M) with | (ok,m) => ok && Nat.beq (m ||| M') M'

theorem tail_ok : settles base tail_ 0 (ahead 62) = true := by decide +kernel
theorem steps_ok : ((List.range 62).all fun j => [true,false].all fun b => settles (if b then [599+6*j] else []) (step b j) (ahead (j+1)) (ahead j)) = true := by decide +kernel
theorem first_ok : ([true,false].all fun b => settles (base ++ if b then [589,590] else []) (gates 0 0 0 ++ first b) (ahead 0) all_) = true := by decide +kernel

/-- The lines that a thread's pair has, with their meetings. -/
def marks (p : Nat) : List (Nat × Nat) := (pair p 0 0).map Code.mark
theorem up_ok : ((List.range 128).all fun p => rising (marks p)) = true := by decide +kernel

attribute [irreducible] settles ahead all_ tail_
theorem steps_settle {j : Nat} (hj : j < 62) (b : Bool) : settles (if b then [599+6*j] else []) (step b j) (ahead (j+1)) (ahead j) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp steps_ok j (List.mem_range.mpr hj)) b (by cases b <;> decide)
theorem first_settle (b : Bool) : settles (base ++ if b then [589,590] else []) (gates 0 0 0 ++ first b) (ahead 0) all_ = true :=
  List.all_eq_true.mp first_ok b (by cases b <;> decide)

end Inverse
end Lachesis.GatedDelta
