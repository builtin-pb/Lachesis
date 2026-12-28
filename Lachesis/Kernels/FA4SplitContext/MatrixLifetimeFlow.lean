import Kernels.FA4SplitContext.MatrixTensorRoutes
import Kernels.FA4SplitContext.SoftSitesLow

/-! # Boundaries of tensor operations in the decoded control flow

After a lane issue, any way to the closing CTA barrier crosses a wait
of the appropriate kind and then a before-fence. The same after-fence
can guard both stores of a softmax strip.
-/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
open Combine.Control

def operated (pc : Nat) :=
  Low.armed pc || running pc || (Nat.ble 2862 pc && Nat.ble pc 2884) ||
    (Nat.ble 3199 pc && Nat.ble pc 3221)

def pending (store : Bool) (pc : Nat) :=
  if store then
    (Nat.ble 2870 pc && Nat.ble pc 2871) || (Nat.ble 2883 pc && Nat.ble pc 2884) ||
    (Nat.ble 3207 pc && Nat.ble pc 3208) || (Nat.ble 3220 pc && Nat.ble pc 3221) ||
    (Nat.ble 3581 pc && Nat.ble pc 3791) || (Nat.ble 3813 pc && Nat.ble pc 4023)
  else running pc

def tail (pc : Nat) :=
  (Nat.ble 2862 pc && Nat.ble pc 2872) || Nat.beq pc 2885 ||
  (Nat.ble 3199 pc && Nat.ble pc 3209) || Nat.beq pc 3222 ||
  (Nat.ble 3791 pc && Nat.ble pc 3792) || (Nat.ble 4023 pc && Nat.ble pc 4024) ||
  Nat.beq pc 4441 || Nat.beq pc 5048

def atWait (store : Bool) : Flow.Line → Bool
  | (none,.tcWait kind) => kind == store
  | _ => false

def afterWait : Flow.Line → Bool
  | (none,.fence .tcBefore) => true
  | _ => false

def gateOpen (pc : Nat) :=
  Nat.beq (Gate.region pc) 3 || Nat.beq (Gate.region pc) 7 || Nat.beq (Gate.region pc) 10

def covered (pc : Nat) : Instr Reg → Bool
  | .tcLd .. => operated pc && pending false pc && gateOpen pc && !Nat.beq (Gate.region pc) 3
  | .tcSt .. => operated pc && pending true pc && gateOpen pc && !Nat.beq (Gate.region pc) 3
  | .mma .. => operated pc && Nat.beq (Gate.region pc) 3
  | _ => true

def nextWait (pc : Nat) (l : Flow.Line) (q : Nat) (store : Bool) :=
  !pending store pc || pending store q || (atWait store l && tail q)

def follows (pc : Nat) (l : Flow.Line) (q : Nat) :=
  Nat.beq q 5311 ||
  ((!operated q || operated pc || (start l && gateOpen pc)) &&
    (!tail pc || tail q || afterWait l) &&
    nextWait pc l q false && nextWait pc l q true)

noncomputable def checkLine (pc : Nat) :=
  let l := lineAt pc
  covered pc l.2 && (targets pc 5311 l.2).all (follows pc l)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 21000000 in
private theorem certificate : (List.range 5309).all checkLine = true := by decide +kernel

theorem flow (lt : pc < 5309) :
    covered pc (lineAt pc).2 ∧ ∀ q ∈ targets pc 5311 (lineAt pc).2, follows pc (lineAt pc) q := by
  have ok := List.all_eq_true.mp certificate pc (List.mem_range.mpr lt)
  simpa only [checkLine,Bool.and_eq_true,List.all_eq_true] using ok

theorem gateOpen.rank (h : gateOpen pc) (w : Nat) : Gate.rank w (Gate.region pc) = 1 := by
  simp only [gateOpen,Bool.or_eq_true,Nat.beq_eq] at h
  rcases h with (e|e)|e <;> rw [e] <;> rfl

theorem lane_role (h : gateOpen pc) (no : Gate.region pc ≠ 3)
    (ok : Gate.allowed (i/32) (Gate.region pc)) : i < 384 := by
  simp only [gateOpen,Bool.or_eq_true,Nat.beq_eq] at h
  rcases h with (e|e)|e
  · contradiction
  all_goals rw [e] at ok; simp only [Gate.allowed,Nat.beq_eq,Nat.blt_eq] at ok; omega

theorem starts {l : Flow.Line} (h : start l) : l = (none,.fence .tcAfter) := by
  unfold start at h
  split at h <;> first | rfl | contradiction

theorem waits {l : Flow.Line} {b : Bool} (h : atWait b l) : l = (none,.tcWait b) := by
  unfold atWait at h
  split at h
  · cases beq_iff_eq.mp h; rfl
  contradiction

theorem fences {l : Flow.Line} (h : afterWait l) : l = (none,.fence .tcBefore) := by
  unfold afterWait at h
  split at h <;> first | rfl | contradiction

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.flow
