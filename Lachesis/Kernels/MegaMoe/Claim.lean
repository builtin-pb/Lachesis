import Kernels.MegaMoe.Whole
import Kernels.MegaMoe.FarewellM
import Kernels.MegaMoe.JobsN2
import Kernels.MegaMoe.JobsM
import Kernels.MegaMoe.SlicesM
import Kernels.MegaMoe.ToldM
import Kernels.MegaMoe.PlacesM
import Kernels.MegaMoe.PoolM
import Kernels.MegaMoe.MidM
import Kernels.MegaMoe.OutM
import Kernels.MegaMoe.EpiO8
import Kernels.MegaMoe.LoadM
import Kernels.MegaMoe.StageM
import Kernels.MegaMoe.CellsM
import Kernels.MegaMoe.OwnMb
import Kernels.MegaMoe.OwnLastL
import Kernels.MegaMoe.OwnFront
import Kernels.MegaMoe.Short
import Kernels.MegaMoe.NoHang

/-!
# A layer of experts in one launch is safe, and comes to its end

**The claim** is `claim`, below: on every launch that `Contract` (`Contract.lean`) admits, `kernel.ptx` is safe in the model (`Prog.Safe`: no execution goes wrong, none hangs), and one execution comes to its end. What the layer computes is `results` (`Results.lean`).

**How a thread is followed.** The text is decoded once (`Code`), and all its 5,930 lines are turned once into terms over what a thread was told (`Bank…`, `Walk`, `Say`): whatever a thread has been told, its registers are these terms' values. What holds of a thread by itself is read off tables that Lean checks line by line: which warps come to a line (`Roles`), how often (`Count`, `Loop`), between which numbers a register lies (`Ranges`, `Weak`), whom it can write to (`Tap`, `Put`). An execution, whole or stopped anywhere, is a `World`.

**No line fails, whoever is told what** (`World.no_fail`, `Ext`), but for one thing: the totals of the experts' rows must be right, since the shares of the work are reckoned from them. They are (`told_all_right`, `Places`): each block counts its rows and adds; the last to add has the sum and says so (`Told…`).

**Why memory is safe.** Each place is safe by itself (`Rooms`), and that is all that is touched (`whole`, `Whole`):
- *The grid's words.* All blocks meet twice; behind the second meeting, the farewell, every use of the buffer's words is over, and only then are they cleared for the next launch (`grid_cross`, `Farewell…`).
- *Rows into the pool.* A row's place comes from its number in its expert's list, so no two rows share a place (`place_once`). A warp copies a row to shared memory and on to the pool (`Own…`), and only then adds it to its block of 240 rows. The pair that takes the block waits until the count is full, so it has heard of every row (`rows_heard`, `Pool…`).
- *Tasks.* A pair's scheduler draws tickets from four counters, and a ticket is drawn once: so a slice of a block of rows is one pair's, once (`job_once`, `Jobs…`). It tells the task to 22 warps by a ring of two slots, and uses a slot again when all have given it back.
- *The matrix work.* Tokens and weights go through five stages, products through two halves of Tensor Memory. Each is a ring: 'full' says that what was copied is there, 'empty' that it has been used (`Stage…`, `Ring2/`). So a stage's uses are in order (`Load…`), and those of Tensor Memory's cells (`Cells…`): there the signals are relaxed, and the fences `tcgen05.fence` on both sides make the order.
- *The epilogue* stores into a buffer of two halves, meets its warp group, and copies from there (`Epi…`). The numbers between the products are each stored once; then a mark, one bit for each block and slice, says so, and whoever multiplies by the second matrix waits for the marks of all 16 slices (`slice_heard`, `Slices…`, `Mid…`).
- *The output* is stored once, from the results, behind the farewell (`Out…`).

**Why every run ends** (`World.short`, `Short`). Each loop counts up to a bound, a scheduler's by the tickets that there are, a poll's by the marks that it has seen.

**Why none hangs** (`no_hang`, `NoHang`). Take a run that stands still for good. Outside the tasks nobody waits in vain (`only_tasks`, `Others…`). Among the tasks, whoever waits lacks something that another thread of its pair has yet to do, in an earlier step or an earlier task (`Lack…`); or it is a loader that lacks a mark of a first task of the same block of rows, which another pair has. So by going back one comes to a scheduler at a gate: it holds a task of the second matrix back until enough of the first have been taken (`gates_only`, `TaskI`). But the schedulers never all stop at gates: of the lowest block of rows that one waits for, all first tasks have been taken (`no_gate`, `Gate`).

**Why one comes to its end** (`runs_of_safe`, `Ext`): what is safe has a run that goes on until all threads have left.
-/

namespace Lachesis.MegaMoe
open Front Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call}

/-- **Memory is safe, place by place.** -/
theorem rooms_safe (W : World k d C) (hx : (k.prog d).Executes W.runs W.H) : Rooms W :=
  have TN := W.told_all_right
  have results := W.safe_results TN
  have front := safe_front hx TN results
  have tensor := tensor_safe told_all_right hx
  { grid := W.safe_head TN
    taken := W.safe_taken
    last := W.safe_last
    counts := W.safe_told
    totals := W.safe_totals
    ready := W.safe_final
    filled := W.safe_counts
    idle := W.safe_idle
    halves := W.safe_halves
    stored := W.safe_stored
    cleared := W.safe_cleared
    tables := W.safe_table
    owners := W.safe_owners
    pool := W.safe_pool
    poolScales := W.safe_poolScales
    poolWeights := W.safe_poolWeights
    middle := safe_middle TN front
    middleScales := W.safe_scales TN
    results := results
    output := fun _ h => safe_output TN h
    front := front
    tokens := safe_tokens hx
    weights := safe_weights hx
    tokenScales := safe_tokenScales hx
    weightScales := safe_weightScales hx
    largest := Epi.safe_amp TN
    slots := safe_slots hx
    pulls := pull_mb TN
    stages := safe_stages hx
    copies := last_mb TN
    tasks := safe_tasks hx
    column := tensor.1
    cells := tensor.2.1
    allocator := tensor.2.2.1
    hand := tensor.2.2.2 }

/-- **The claim**: on every launch that the contract admits the kernel is safe, and some run of it comes to its end. -/
theorem claim : KernelClaim text fun k _ => ∃ C, Contract k C :=
  claim_of fun h => .of_rooms told_all_right rooms_safe (World.short h) (no_hang h)
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.claim
