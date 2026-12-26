import Kernels.FA4Causal.Right
import Kernels.FA4Causal.NoHang
import Kernels.FA4Causal.Exists

/-!
# FlashAttention-4's causal forward pass on a B300: safe, and some run comes to its end

**The kernel.** A block of threads has 16 warps, which work through tiles of 256 query rows, and in a tile through the keys, 128 at a time from the last to the first. Warp 14 has the inputs copied into shared memory: the queries into two stages, keys and values by turns into three. Warp 12 has the tensor cores multiply: scores from queries and keys, then sums from probabilities and values, all in Tensor Memory. Warps 0 to 7 turn scores into probabilities, a row to a lane, and reckon each row's running maximum, its scale and its sum. Warps 8 to 11 shrink the sums where a maximum has moved, and at a tile's end lay the output out in shared memory and store the log-sum-exp. Warp 13 has the output copied to global memory. Then warp 14 asks the scheduler for another tile, and all threads read the answer: they go on, or stop. Warp 15 only reads answers.

**What a thread does** is written down as a list, warp by warp (`Trace`), given what its block learns while it runs: the lane that each warp elects, the scheduler's answers, how votes go (`World`). `Rules*` has a rule for each kind of line of the text (`Code`), `Walk*` goes through the text by them, and so (`Follows`) a thread does what its list says as long as it is told the right things. `Acts` says what each action's record holds.

**What a thread is told** is right (`Truth`, `Clc`, `Heard`; `truth`), in whole, stopped and failing runs at once. The first wrong thing would come from others that so far were all told right. Offers in a warp's meetings are what the lists say. A parameter nobody writes. The answer is the one hard case, since after a wrong one a thread might write anything: but whatever it is told, a thread touches the answer's words only in one round of steps (`Table`, `Keep*`: true in any state of the text): warp 14 waits for all notes of the last answer, one lane asks, all wait for the answer, read it, fence, and note it. So nobody writes a later answer before all have noted this one, and what is read is this round's.

**Who waited has heard** (`Ring`, `Laws`; `heard`). 34 barriers join the warps: 26 in shared memory, eight `bar.sync`. For each, `Sync` lists which entry arrives for which phase, and which entry waits for how many. Phases come one after the other, since the threads that arrive for the next have waited for this one. So a wait for `m` phases has behind it every arrival of the phases below `m`, and what their threads did before (`Paths`; `hear`, `over`).

**Who uses which place when.** Each byte is used in turns: written in one, read in the next, and every turn is over before a later one of another kind begins (`Turn`; `Turns`).
* A stage of an input (`In`) is filled by the copies of one entry, whose signals warp 12 waits for before it multiplies; its next filling waits for warp 12's commit, which reports the products.
* The output's stage (`Out`) is laid out by warps 8 to 11, each byte once; a fence and `laid` hand it to warp 13, whose waits for its copies' reading and a fence hand it back.
* A row's scale, sum and maximum (`Scale`) go from one lane to one lane by the barrier that their warps share, and back by `heeded`.
* The answer and the handle of Tensor Memory (`Ans`); the barriers' own words (`Words`).
* A cell of Tensor Memory (`Cells*`, `Alloc`) goes round from warp 12 to a lane of the softmax and back, or to a lane of the scaling and back, by commits, `scored`, `ready`, `tail_`, `summed` and the after- and before-fences; nobody has the columns before the allocation nor after the free.
* Global memory (`Heaps`): inputs are only read. The scheduler gives no block of the grid twice, nor one that runs, so an output tile is stored by the 32 lanes of one warp from one stage: equal numbers, which do not race.

So (`Right`; `admitted`) in every admitted execution there is no race, no read of what nobody wrote, no arrival before its phase, no request after a refusal, and at the end nothing is held; and no thread comes to a line that has no step (`Whole`; `defined`).

**It does not hang** (`Hang*`, `NoHang`; `no_hang`). Give each entry a time: tile, then block of keys, then a number by warp and step (`tau`). What a wait needs has an earlier time. Of the waits that would last for ever take the first: all that it needs is done, and no later arrival is there yet, so the word answers it.

**Some run comes to its end** (`Exists`) because the kernel is safe, its launch fits the machine, and its barriers' counts are plain numbers in the text.

`Results` goes on from here: what the numbers are.
-/

namespace Lachesis.FA4Causal
open Front

/-- **Every launch that the contract admits is safe.** -/
theorem safe {k : KLaunch} {d : KDecoded} {q : Call} (h : Setup k d q) : (k.prog d).Safe :=
  Prog.safe_of (defined h) ⟨enough q + 400, fun _ hr _ _ he ha _ => admitted h hr he ha⟩ (no_hang h)

/-- **Every launch that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : KernelClaim text fun k _ => ∃ c, Contract k c := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  have dec := Decoded.of hd
  exact ⟨d, hd, dec.unfused, ⟨sample, hs, sampleCall, sample_contract⟩, fun k ha ⟨q, hc⟩ => have h : Setup k d q := ⟨hc, ha, dec⟩; ⟨safe h, realizable_of h hd (safe h)⟩⟩

#print axioms claim
end Lachesis.FA4Causal
