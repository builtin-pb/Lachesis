import Kernels.FA4SplitContext.FInspect
import Kernels.FA4SplitContext.FLive
import Kernels.FA4SplitContext.FBoot

/-! # Live registers at the computed barrier instructions

The softmax warps form a signed remainder and select the upper half
when the warp number exceeds three. The correctors mask off two bits.
Every assignment below is checked for all sixteen warp numbers.
-/
namespace Lachesis.FA4SplitContext.Tile
open Front Flow
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {s z : State} {r : Record}

def syncRegs : List Live :=
  [⟨37,31,5309,fun _ => 1024⟩,⟨43,31,5309,id⟩,
   ⟨1835,2354,2357,fun w => if 3 < w then 1 else 0⟩,
   ⟨1838,2357,2363,fun w => if 3 < w then 4 else 0⟩,
   ⟨1839,2358,2359,fun _ => 0⟩,⟨1840,2359,2360,fun _ => 0⟩,
   ⟨1841,2360,2361,id⟩,⟨1842,2361,2362,fun w => 4*(w/4)⟩,
   ⟨1843,2362,2363,fun w => w%4⟩,
   ⟨1844,2363,2364,fun w => w%4 + if 3 < w then 4 else 0⟩,
   ⟨1845,2364,3315,fun w => w%4 + if 3 < w then 7 else 3⟩,
   ⟨3148,3506,3508,fun w => w%4⟩,⟨3149,3507,5306,fun w => w%4+3⟩,
   ⟨3150,3508,5306,fun w => w%4+7⟩]

set_option maxHeartbeats 5400000 in
set_option maxRecDepth 65536 in
theorem syncClosed : Live.Closed syncRegs := by
  have all : (List.range 5309).all (fun pc =>
      Live.check syncRegs pc (lineAt pc).2) = true := by decide +kernel
  exact fun pc hp => List.all_eq_true.mp all pc (List.mem_range.mpr hp)

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 65536 in
theorem syncBirth {w : Nat} (hw : w < 16) :
    ∀ d ∈ syncRegs, d.hi ≤ 5309 ∧ Live.birth syncRegs w d := by
  have all : (List.range 16).all (fun w =>
      syncRegs.all (fun d => Nat.ble d.hi 5309 && Live.birth syncRegs w d)) = true := by decide +kernel
  intro d hd
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all _ (List.mem_range.mpr hw)) _ hd
  exact ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩

theorem syncSeed {tid x : Nat} (pc : s.pc = 31) (h : Knows s (baseRegs c tid x (tid/32))) :
    Live.Known syncRegs (tid/32) s := by
  intro d hd active
  rw [pc] at active
  simp only [syncRegs,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact h (x:=37) (v:=1024) rfl
    | exact h (x:=43) (v:=tid/32) rfl
    | contradiction

theorem syncAlong {i n : Nat} (ht : t.1.val = 1)
    (init : Live.Known syncRegs (t.2.2.val/32) s) (reg : body s.pc)
    (run : Corr.Route H t i s n z) : Live.Known syncRegs (t.2.2.val/32) z ∧ body z.pc := by
  induction run with
  | done => exact ⟨init,reg⟩
  | step h _ _ ih =>
    have lim := (limits H ht).2
    exact ih (Live.propagate H ht syncClosed (syncBirth (by omega)) reg init h)
      (inside H ht h reg)

end Lachesis.FA4SplitContext.Tile
