import Kernels.MegaMoeEightGpus.Every
import Kernels.MegaMoeEightGpus.UseRooms
import Kernels.MegaMoeEightGpus.UseW
import Kernels.MegaMoeEightGpus.FarewellNeat
import Kernels.MegaMoeEightGpus.JobsM
import Kernels.MegaMoeEightGpus.SlicesM
import Kernels.MegaMoeEightGpus.PoolM
import Kernels.MegaMoeEightGpus.EpiY
import Kernels.MegaMoeEightGpus.OutM
import Kernels.MegaMoeEightGpus.OutTake
import Kernels.MegaMoeEightGpus.EpiZ5
import Kernels.MegaMoeEightGpus.OwnEarly
import Kernels.MegaMoeEightGpus.LoadM
import Kernels.MegaMoeEightGpus.StageM
import Kernels.MegaMoeEightGpus.LoadN
import Kernels.MegaMoeEightGpus.JobsN2
import Kernels.MegaMoeEightGpus.OwnMb
import Kernels.MegaMoeEightGpus.OwnLastL
import Kernels.MegaMoeEightGpus.CellsM
import Kernels.MegaMoeEightGpus.BetweenSafe
import Kernels.MegaMoeEightGpus.BetweenFetch
import Kernels.MegaMoeEightGpus.Ext
import Kernels.MegaMoeEightGpus.NoHang
import Kernels.MegaMoeEightGpus.Goal

/-!
# DeepGEMM's Mega MoE kernel, run by eight GPUs at once, is safe and comes to its end

**The claim** is `claim`, below: whatever the hosts give within `Contract` (`Contract.lean`), any number of calls of the layer, each of eight writers that fill the ranks' buffers and eight kernels that run at once, is safe in the model (`Prog.Safe`: no execution goes wrong, none hangs) and has a run that comes to its end. What the calls compute is `results` (`Results.lean`).

**How a thread is followed.** The text is decoded once (`Code`), and its 6,503 lines are turned once into terms over what a thread was told (`Walk`, `Say`). What holds of a thread by itself is read off tables that Lean checks line by line: which warps come to a line, how often, between which numbers a register lies, whom it can write to (`STab…`, `UTab…`, `Range…`, `Put…`). `Run` is an execution of all launches, whole or stopped anywhere; `World` is such a run seen from one kernel.

**What one rank is told by the others**, all by words in its own buffer (`Ranks`, `Run.lone`, `Told…`):
- *Counts.* Each rank's last block to count its rows adds, in the buffer of each expert's rank, how many rows it sends to the expert (`At.count`), and then, by a release behind a fence, the same to a sum with eight places for `I have` (`At.sum`). Who reads eight there, acquiring (lines 491, 512, 2721, 2743), has heard all ranks of this call: it knows the true number of rows (`all_sums`), and what their writers left in the tokens' part of their buffers comes before its copies.
- *Which rows.* Each lane that counts a row also stores its number in the expert's list (`At.slot`; 480), and a warp that wants it waits until it is not zero (623).
- *Results.* When all blocks of a rank are done with their tasks, one of its lanes tells each rank so by a release behind a fence (5799); the owner waits for it (5857), and only then copies the results that this rank has stored into its buffer.
- *Farewell.* A rank leaves a call when all eight have said that they are done with it (1072, 1082). So whatever a rank reads or writes in another's buffer during a call is over when the next call's writer begins there.

**Why each call finds its words as the one before left them.** By induction on the calls (`Run.begins`, `Run.opened`). A rank clears what it was told, each word by the threads that have read it or behind a meeting with those that have (`cleared`, `clears_all`), before it says farewell; and a peer adds to that word again only in the next call, which it starts after hearing that farewell. Two circles had to be cut. A run may be stopped anywhere, so each step speaks of what has been read so far, never of the whole run; and the words of a list are proved to be read in time only from the counts, which have been proved before (`all_counts`, then `all_slots`).

**No line fails, whatever a thread is told** (`Run.no_fail`, `Fine…`), but for one thing: the sums must be right, since the shares of the work are reckoned from them.

**Why memory is safe.** Each kernel shows for each place that its own uses are in order (`Rooms`, `Run.all_rooms`), the shared places between kernels follow from what ranks tell each other (`Between…`, `Run.right`):
- *Tokens* are written by their rank's writer alone, and read by all ranks after the counts and before the farewell (`room_tokens`).
- *Rows into the ring.* A row's place comes from its number in its expert's list, so no two rows of a call share one (`place_once`). A warp copies a row to its block's shared memory and on to the ring (`Own…`), and only then adds it to its block of 192 rows; whoever multiplies the block waits until the count is full, so it has heard of every row (`rows_heard`, `Pool…`).
- *Tasks.* A pair's scheduler draws tickets from four pairs of counters, each ticket once: so a slice of a block of rows is one pair's, once (`job_once`, `Jobs…`). It tells the task to 22 warps by a ring of two slots, and uses a slot again when all have given it back.
- *The matrix work.* Tokens and weights go through six stages of shared memory, products through two halves of Tensor Memory. Each is a ring: `full` says that what was copied is there, `empty` that it has been used (`Stage…`, `Load…`, `Cells…`).
- *Numbers between the products and results.* An epilogue stores each once, in its own slice of its own rows (`Epi…`). A mark for each slice says that the numbers between are there, and the second product waits for all marks of the block (`slice_heard`, `shared_heard`). Copy `p` of a row's result has a place of its own in the row's rank, and `Stood.one` shows that one place of the ring alone stands for it: so no two ranks store to one byte.
- *Where the results may lie.* Twelve stores of results (5341 to 5762) reach a buffer by generic addresses, and Lean must know that these mean global memory; for them alone the contract asks that no buffer begin in the last 2^33 bytes below 2^40 (`Contract.clear`), where such an address would mean a window of shared memory.
- *The output* is added up from the results by one warp for each row, and stored once (`Out…`).

**Why every run ends** (`short_all`, `Short…`). Each loop counts up to a bound, a scheduler's by the tickets that there are, a poll's by what it has seen.

**Why none hangs** (`no_hang`, `NoHang`). Take a run that stands still for good, and in it the first call in which a kernel does. Each of its kernels tells the others its counts and rows before it waits for anybody, so no rank waits for these in vain. Then nobody within a rank waits in vain (`nobody`, `Others…`): whoever waits lacks something that another thread has yet to do in an earlier step or task (`Lack…`), until one comes to a scheduler that holds back a second product until enough of the first have been taken (`no_task`, `TaskI`); but the schedulers never all stop so (`no_gate`, `Gate`). So all ranks finish their tasks and say so, then all their results are there, and all say farewell.

**Why one comes to its end** (`claim_of`, `runs_of_safe`): what is safe has a run of all launches that goes on until all threads have left.
-/

namespace Lachesis.MegaMoeEightGpus

open Front Exec

variable {S : Launches} {C : Calls} {k : Job}

namespace Run
variable (X : Run S C)

/-- **What each launch shows of memory.** -/
theorem all_rooms (W : World k C) (hx : k.prog.Executes W.X.all W.H) (ok : ¬W.H.Failed) (O : Opened W) (B : Begins W) : Rooms W :=
  have U := W.X.all_uses
  have S := all_sums W
  have N : MegaMoeEightGpus.Counted W.X := W.X.all_counted
  have V := World.counts_of W.X.all_lone W.X.all_counts
  have TN : ToldAll W := World.told_all S N
  have Kn : Experts W := World.experts U
  have F : Tails W := World.tails
  have Fe : Fetched W := fun _ re _ _ hl => Run.fetched U re hl
  have H {e : W.E} {o : Nat} (hM : W.Mine e) (hm : W.H.IsMemOp e) (ho : o < 37632) (hl : W.H.In e (buf k o)) : World.HeadUse W e k.r o := World.use_head F TN hM hm W.set.gpu ho hl
  have Br : FedNums W := brought_all W.X.each_sums N S
  have fr := (World.front TN Fe Kn (World.stage_first S TN Br hx ok)).2
  have T := World.tensor_safe hx ok S N Br
  { abroad := World.room_abroad Kn TN
    grid := World.grid_neat U H
    taken := World.neat_taken U O H
    counts := World.counts_neat U B Kn H
    filled := World.neat_filled S TN O
    idle := World.neat_idle S TN O
    halves := World.neat_halves S TN O
    stored := World.neat_stored S TN O
    slices := World.neat_slices S TN O
    owners := World.neat_owners fr S TN O
    pool := World.neat_pool fr S TN O
    poolScales := World.neat_poolScales fr S TN O
    poolWeights := World.neat_poolWeights fr S TN O
    sharedMiddle := Epi.neat_sharedMiddle fr U S TN O (World.fetches Kn) F
    middle := Epi.neat_middle fr U S TN O (World.fetches Kn) F
    middleScales := Epi.neat_middleScales fr U S TN O (World.fetches Kn) F
    rest := World.room_rest Kn TN
    tokens := World.room_tokens U B Kn S N O
    results := fun _ hq _ ho _ => Epi.neat_results U W.X.all_begins B Kn S TN O W.X.all_lone W.X.all_counts W.X.all_slots hq ho
    given := Epi.given_all U W.X.all_begins B Kn S TN O W.X.all_lone W.X.all_counts W.X.all_slots
    taken_ := World.taken_all Kn TN
    output := World.neat_output F TN
    matrices := World.room_matrices TN
    front := fr
    stageTokens := World.safe_tokens S TN Br hx ok
    stageWeights := World.safe_weights S TN Br hx ok
    stageScales := World.safe_tokenScales S TN Br hx ok
    weightScales := World.safe_weightScales S TN Br hx ok
    largest := Epi.safe_amp TN
    slots := World.safe_slots U S O TN ok hx
    pulls := World.pull_mb TN
    stages := World.safe_stages S TN B hx ok
    copies := World.last_mb TN
    tasks := World.safe_tasks U S O TN ok hx
    column := T.1
    cells := T.2.1
    allocator := T.2.2.1
    hand := T.2.2.2
    reads := World.room_reads U B Kn TN S V
    readsCounts := World.room_readsCounts U B Kn TN S V
    readsSlots := World.room_readsSlots U B Kn TN S V }

/-- **All of memory is safe in every run**, and nothing is left open at its end. -/
theorem all_right (hx : S.prog.Executes X.all X.H) : (¬X.H.Race ∧ X.H.Fed ∧ ¬X.H.Invalid ∧ ¬X.H.UnwaitedPhase) ∧ (S.prog.Complete X.all → ¬X.H.OutsideLifetime ∧ ¬X.H.Leak) :=
  have ok := X.no_fail hx
  right hx ok X.all_lone X.fenced X.all_counts X.all_slots X.each_sums X.all_counted X.all_uses fun κ h b => all_rooms (X.at (k := ⟨S, κ⟩) h) hx ok (X.all_opened κ h b) (X.all_begins κ h b)
end Run

theorem rest_of (h : Hosts C S) : Rest S C where
  fine X hx _ _ _ _ he := X.no_fail hx ⟨_, _, _, _, he⟩
  short := let ⟨n, hn⟩ := short_all; ⟨n, fun X hx => hn X hx⟩
  right X hx := (X.all_right hx).1
  closed X hx := (X.all_right hx).2
  no_hang := MegaMoeEightGpus.no_hang h

theorem claim : LaunchesClaim texts Hosted :=
  claim_of rest_of fun _ => named_maps (fun _ W => Run.all_sums W) (fun X => X.all_counted) fun X hx _ _ _ _ he => X.no_fail hx ⟨_, _, _, _, he⟩

end Lachesis.MegaMoeEightGpus
#print axioms Lachesis.MegaMoeEightGpus.claim
