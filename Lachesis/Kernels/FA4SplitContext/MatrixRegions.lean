import Kernels.FA4SplitContext.FBranch

/-! # Dispatch and phase at named barrier two

Every entrance to the matrix, softmax and correction text selects its
warp range and phase, including the transfers between roles. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Gate
open Front Flow
open Dispatch (Record Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record} {i j k n x m : Nat}
  {y : Ev Location}

open Combine.Control

def region (pc : Nat) : Nat :=
  if Nat.blt pc 185 then 0
  else if Nat.blt pc 1360 then 1
  else if Nat.blt pc 1364 then 2
  else if Nat.blt pc 2161 then 3
  else if Nat.blt pc 2163 then 4
  else if Nat.blt pc 2165 then 5
  else if Nat.blt pc 2168 then 6
  else if Nat.blt pc 3318 then 7
  else if Nat.blt pc 3321 then 8
  else if Nat.blt pc 3324 then 9
  else if Nat.blt pc 5307 then 10
  else 11

def retired (pc : Nat) := Nat.beq pc 3317 || Nat.beq pc 5306
def syncPC (pc : Nat) := [1363,2160,2167,3323].contains pc
def opening (pc : Nat) := Nat.beq pc 1363 || Nat.beq pc 2167 || Nat.beq pc 3323
def visiting (pc : Nat) := retired pc || syncPC pc

def allowed (w : Nat) : Nat → Bool
  | 1 => !Nat.beq w 12
  | 2 | 3 | 4 => Nat.beq w 12
  | 6 | 7 => Nat.blt w 8
  | 9 | 10 => Nat.beq (w/4) 2
  | _ => true

def rank (w : Nat) : Nat → Nat
  | 3 | 7 | 10 => 1
  | 4 => 2
  | 5 => if Nat.beq w 12 then 2 else 0
  | 8 => if Nat.blt w 8 || Nat.beq w 12 then 2 else 0
  | 11 => if Nat.blt w 13 then 2 else 0
  | _ => 0

def sameOrExit (pc q : Nat) :=
  Nat.beq q 5311 || (!visiting pc && Nat.beq (region pc) (region q))

noncomputable def transition (pc : Nat) : Bool :=
  let l := lineAt pc
  (targets pc 5311 l.2).all (sameOrExit pc) ||
  (List.range 16).all (fun w => (Visit.edges w pc l).all fun q =>
    Nat.beq q 5311 || !allowed w (region pc) ||
      allowed w (region q) &&
        Nat.beq (rank w (region q)) (rank w (region pc) + if visiting pc then 1 else 0))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 11500000 in
theorem transitions : (List.range 5309).all transition = true := by decide +kernel

theorem move (H : History c S p f a) (ht : t.1.val = 1)
    (reg : Live.Known Visit.gates (t.2.2.val/32) s) (step : Next (S.prog.env t) s r z)
    (le : s.pc < 5309) (lt : z.pc < 5309)
    (ok : allowed (t.2.2.val/32) (region s.pc)) :
    allowed (t.2.2.val/32) (region z.pc) ∧
      rank (t.2.2.val/32) (region z.pc) =
        rank (t.2.2.val/32) (region s.pc) + if visiting s.pc then 1 else 0 := by
  have tr := List.all_eq_true.mp transitions _ (List.mem_range.mpr le)
  unfold transition at tr
  rcases Bool.or_eq_true_iff.mp tr with simple|test
  · have one := List.all_eq_true.mp simple _ (decoded_step H ht step).2.2.1
    simp only [sameOrExit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Nat.beq_eq] at one
    rcases one with h|⟨h,eq⟩
    · omega
    rw [h,← eq]
    exact ⟨ok,rfl⟩
  have lim := (limits H ht).2
  have gate := List.all_eq_true.mp test (t.2.2.val/32) (List.mem_range.mpr (by omega))
  have h := List.all_eq_true.mp gate _ (Visit.follow H ht reg step)
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,ok,Bool.not_true,Bool.false_eq_true,
    or_false] at h
  exact h.resolve_left (by omega)

end Lachesis.FA4SplitContext.Tile.Matrix.Gate
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Gate.move
