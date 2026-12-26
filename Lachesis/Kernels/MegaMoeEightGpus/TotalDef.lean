import Kernels.MegaMoeEightGpus.Parts

/-! # What a kernel's threads read of the ranks' words

`Sums W` is given by `Run.Lone.total` in every run; places, tiles, tasks and that no line fails rest on it alone. `Totals W` has the counts and the row words too (`Run.Posted.count`, `Run.Posted.slot`), which are known only behind the tiles. -/

namespace Lachesis.MegaMoeEightGpus
open Front

variable {k : Job} {C : Calls}

/-- **Whoever waits for an expert's rows from all ranks reads how many they are.** -/
structure Sums (W : World k C) : Prop where
  /-- Lane `l` of warps 0 to 3 waits for the rows of expert `l`, then of expert `32 + l`; -/
  lane : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 491 → W.ρ t (i + 1) (ans 491 0) = 2 ^ 35 + rowsFor k C (ln t)
  lane2 : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 512 → W.ρ t (i + 1) (ans 512 0) = 2 ^ 35 + rowsFor k C (32 + ln t)
  /-- so do the scheduler's. -/
  sched : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 2721 → W.ρ t (i + 1) (ans 2721 0) = 2 ^ 35 + rowsFor k C (ln t)
  sched2 : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 2743 → W.ρ t (i + 1) (ans 2743 0) = 2 ^ 35 + rowsFor k C (32 + ln t)

/-- **And the ranks' own words are read as they were meant.** -/
structure Totals (W : World k C) : Prop extends Sums W where
  /-- Lane `q` waits for how many of the rows of the expert at hand rank `q` sends. -/
  count : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 588 → W.ρ t i 106400 < 48 → ln t < 8 → W.ρ t (i + 1) (ans 588 0) = 2 ^ 32 + C.sent k.j (ln t) k.r (W.ρ t i 106400)
  /-- A lane that waits for the `s`th of them reads which row and place of rank `q` it is. -/
  slot : ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 623 → ∀ {e q s : Nat}, e < 48 → q < 8 → s < C.sent k.j q k.r e →
    (W.st t i).val (env k t) (.disp 470 64 0) = some (base k.g k.r + At.slot e q s) → ∃ x ∈ C.places k.j q k.r e, W.ρ t (i + 1) (ans 623 0) = 6 * x.1 + x.2 + 1

/-- **A count that a rank has stored for another, in any call, is of rows that there may be**: each store at a word of the counts is of the whole word, and says 12,288 at most. Part told shows it of 355, 392, 429; the only other store there is 1041's, of 0. -/
def Counted {S : Launches} (X : Run S C) : Prop := ∀ {x : X.E} {d e q b : Nat}, d < 8 → e < 48 → q < 8 → b < 8 → X.H.Writes x → ¬X.H.IsInit x → X.H.In x (bufOf d (At.count e q + b)) →
  X.H.fp x = (List.range 8).map (fun b => bufOf d (At.count e q + b)) ∧ ∃ v, X.H.wv x = .num v ∧ v % 2 ^ 32 ≤ 12288
end Lachesis.MegaMoeEightGpus
