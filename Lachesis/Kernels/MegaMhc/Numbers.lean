import Kernels.MegaMhc.Lasts
import Kernels.MegaMhc.SplitNums

/-! # Who reckons a split, and with what numbers

Split `d` of a launch is that of block `d % 148`, its `d / 148`-th. `Ways.at_` is the thread of a block by its warp and lane, and `Ways.postAt`, `coefAt` and `drainAt` are its numbers over the split. -/

namespace Lachesis.MegaMhc
open Front Flow Exec

namespace Ways
variable {S : Launches} {X : Run S} (W : Ways X) (κ : Fin S.launches.length)

open Classical in
/-- Lane `l` of warp `w` of block `c`. -/
noncomputable def at_ (c w l : Nat) : Threads S :=
  if h : c < 148 ∧ w < 24 ∧ l < 32 then (W.thread_at κ h.1 h.2.1 h.2.2).choose else (W.thread_at κ (b := 0) (w := 0) (l := 0) (by omega) (by omega) (by omega)).choose
theorem at_is {c w l : Nat} (hc : c < 148) (hw : w < 24) (hl : l < 32) : (W.at_ κ c w l).1 = κ ∧ (W.who (W.at_ κ c w l)).b = c ∧ (W.who (W.at_ κ c w l)).w = w ∧ (W.who (W.at_ κ c w l)).l = l := by
  unfold at_; rw [dite_eq_left ⟨hc, hw, hl⟩]; exact (W.thread_at κ hc hw hl).choose_spec

/-- The leg of turn `i` of a role's loop. -/
noncomputable def legOf (v : Threads S) (i : Nat) : Nat := 7 + i - (W.who v).skip
theorem legOf_tag (v : Threads S) {i : Nat} (hi : i < (W.who v).turns) : W.legOf v i + (W.who v).skip = 7 + i ∧ W.tag v (W.legOf v i) = some ((W.who v).turn i) := by
  have := W.skip_le v
  have h : W.legOf v i + (W.who v).skip = 7 + i := by unfold legOf; omega
  refine ⟨h, ?_⟩
  change (W.who v).sched (W.legOf v i + (W.who v).skip) = _
  rw [h, Who.sched_turn hi]

/-- Who is elected in warp `w` over split `d`. -/
noncomputable def elAt (d w l : Nat) : Bool := (W.who (W.at_ κ (d % 148) w l)).el
/-- A lane's numbers in the `i`-th of the `n` legs that its warp has for split `d`. -/
noncomputable def numAt (d w n i l : Nat) : Valuation := W.val (W.at_ κ (d % 148) w l) (W.legOf (W.at_ κ (d % 148) w l) (n * (d / 148) + i))
/-- The split is its block's last. -/
noncomputable def lastAt (d : Nat) : Bool := (W.who (W.at_ κ (d % 148) 3 0)).last (d / 148)

/-- Warp `p` of group `g` of Post, warp 3, and warp `12 + p`. -/
noncomputable abbrev postAt (d g p : Nat) : Nat → Nat → Valuation := W.numAt κ d (4 * g + 4 + p) 6
noncomputable abbrev coefAt (d : Nat) : Nat → Valuation := W.numAt κ d 3 1 0
noncomputable abbrev drainAt (d p : Nat) : Nat → Valuation := W.numAt κ d (12 + p) 1 0

/-- What Post stores for row `i` of the tile at position `h` of the split: `r < 4` the new residuals, 4 the X1. -/
noncomputable def halfAt (d r i h : Nat) : Nat := postOut (warpLeg (d / 148 % 4) (W.lastAt κ d) (fun g p _ => W.elAt κ d (4 * g + 4 + p)) (h / 8 % 2) (i / 16)) (W.postAt κ d (h / 8 % 2) (i / 16)) r (i % 16) h
/-- The two sums and the 24 products that are stored for row `i` of the tile. -/
noncomputable def squareAt (d i : Nat) : Nat := drainOut (drainLeg (i / 16) (d / 148 % 4) (W.lastAt κ d) (W.elAt κ d (12 + i / 16))) (W.drainAt κ d (i / 16)) (i % 16)
noncomputable def x1SquareAt (d i : Nat) : Nat := coefOut (coefLeg (d / 148 % 4) (W.lastAt κ d) (W.elAt κ d 3)) (W.coefAt κ d) i
noncomputable def productAt (d i j : Nat) : Nat := drainLoaded (drainLeg (i / 16) (d / 148 % 4) (W.lastAt κ d) (W.elAt κ d (12 + i / 16))) (W.drainAt κ d (i / 16)) (i % 16) j

/-- The new residuals and the X1 of token `r`, as its twenty splits store them. -/
noncomputable def resid (r i h : Nat) : Nat := W.halfAt κ (20 * (r / 64) + h / 256) i (r % 64) (h % 256)
end Ways
end Lachesis.MegaMhc
