# Moving a proof from the version of December 22

For proofs built on `Proofs/Kit` and `Proofs/Exist` at commit `58e04fcb20`. Lean is still 4.37. Of the 375 modules in these two folders, 184 keep their names, 191 are gone, and 11 are new. The proofs of kernels in that version (`Proofs/FA4`, `FA4Clc`, `AdamW`, `Router`, `SealKV`, `Small`) have not moved: a proof that imports one stays on that commit, or copies what it needs.

## What breaks first

| December 22 | Now |
|---|---|
| `s.fault = false`, a hypothesis of most step lemmas | Drop it. A line that fails is now an event, `Ev.fail`, not a bit of the thread's state. |
| `s.elected`, `s.policies` | Fixed by the launch: `env.leader`, `env.policy`. |
| `Instr.step env s i c`, with `c : Choice i` | `Instr.step env s told pick i`: `told : Told` is what the reads return, `pick : Pick` what the text leaves open. `Valid env s r s'` is stated as before. |
| `Prog.Safe` has three parts: not `Undefined`, bounded with nothing wrong, no hang | Two, over all that the threads issue (`Prog.Issued`), a failed line included. `Prog.Safe.parts` gives the three back; `Prog.Runs`, `Prog.Stuck` and `Prog.Undefined` moved from `Model/Prog.lean` to `Proofs/Kit/Ordinary.lean`. |
| `KernelClaim text C`: safe wherever `C` holds | Safe wherever `ℓ.Admits d` and `C` hold, and no guarded `bra.uni`. `KLaunch.Admits` is a structure with named fields. It also asks that the text's target run on `arch`, that shared variables fit their CTA's window, and that allocations end strictly below 2^64 and lie off the generic windows. |
| `KLaunch` with `arch` left out | `arch` has no default and comes before `maps`; `leader` and `policy` are new, without defaults. So `⟨…⟩` no longer fits: name the fields. |
| `Loc.meet c w n`, `env.meet n`, `env.peers` | `Loc.meet c w μ n`, `env.meet μ n`, `env.peers μ`: a warp's meeting has the mask `μ` of its lanes. |
| `ReadsLeftover`: any read of contents nobody wrote faults | Only in `.local` and Tensor Memory. Elsewhere the read returns some number. |
| Lemmas on one launch's order | More of them ask for `[I.One]`, or for the new `[I.Lone l]`, so that they also serve a program of several launches (`LaunchesClaim`). `ids` takes one more argument, `host`. |
| A text decoded by `native_decide` or by hand | `decode_kernel text` proves the decoding in the kernel, without `native_decide`. This is new, and optional. |

## Modules

| December 22 | Now |
|---|---|
| `Exist/*` | All 51 stay. `Exist.Fit` is split: `Exist.Basis` holds all but `maps`, and `Fit` extends it. Lemmas that need no map are `Basis.*` (`Fit.lanes`, `Fit.ctaSize`, `Fit.alloc` and others). |
| `Kit/*.lean` | All stay but `Feedback`, `SymInfer` and `SymLater`, which are gone. |
| `Kit/Barriers/*` (137 modules) | Gone, except `Wait/Minimal`. `Prog.Scheduled.live` is in `Kit/Ordinary`. For a barrier's phases use `Kit/Phase`, `Kit/Phased` and `Kit/Round`. |
| `Kit/Protocol/*` (10) | Gone, except `Prefix`. |
| `Kit/Flow/{Private,Retire,Rewrite,Segment}` | Gone. To walk a text, use the new `Kit/Flow/{Plan,Rules,Arith}`. |
| `Kit/Matrix/{Grant,Lane,Port,Unit}`, `Kit/Staging/Copy` | Gone. |
| `Kit/Value/{Access,Ballot,Chain,ChainError,Map,Multiply,Scalar,Ship,Tile,Writer}`, `Kit/Value/Splice/Scale` | Gone. |
| `Kit/Value/Registers/{Fallthrough,Formula,Lane,Path,Route,Store,Vector}` | Gone. |
| `Kit/Value/Round/{Approx,Convert,Enclose,Flush,Step,Sum}` | Gone. |
| `Kit/Warp/{Ballot,Blocks,Cut,Dealloc,Elected,Election,Faults,NoShared,Retry,Shuffle}` | Gone. |
| none | New: `Exist/{Ended,Launches,Staged}` and `Kit/{Launches,Flat,Rename}` for several launches; `Kit/Failing` and `Kit/StepReads` for lines that fail. |

A module that is gone has no replacement of the same shape: what a proof still needs of it can be copied from `58e04fcb20` into the proof.

## Theorems whose statements changed

In the modules that stay, 1,778 theorems read as before, 440 read differently, 15 have a new name and 109 are gone. Three in five of the changes are the ones in the first table; others drop or weaken a hypothesis (`¬G.IsNc r`, `SameUnit`) or let `simp` fill a side condition. The ones that a kernel's proof ends with:

- `Prog.safe_of_waits` also asks that no line failed (`¬G.Failed`), and no longer that no event is an `ld.global.nc`; in `waits`, a finished thread has no valid next step (`∀ r s', ¬Valid (P.env t) s r s'`), where it was `Exited`; it is for one launch (`Prog.safe_of_launches` for several).
- `Exist.realizable_of_safe` and `Exist.fit_of_decoded` read as before, over the new `Fit`.

`git diff 58e04fcb20 -- Lachesis/Proofs/Kit/Facts.lean`, in a clone that has both versions, shows a module's changes.
