import Proofs.Small.MmaHandoff.Defined
import Proofs.Small.MmaHandoff.Ends
import Proofs.Kit.Realizable

/-!
# A `tcgen05.mma` into Tensor Memory, handed over through `tcgen05.commit`: safe, with its output

**What is proved** (`claim`, `stores`). Take the launch `launch fill out`: one CTA of 64 threads, the fill word `fill` as the
second argument, and as the first the base of the launch's one allocation `out`, 4-byte aligned with room for 32
words. Wherever the contract admits it (`admits`: for every fill word below 2³² and every allocation below the shared
window), the kernel is safe (`Prog.Safe`: no admitted execution races, faults or hangs, under fair scheduling,
D-FAIR). In every admitted execution
of complete runs, each lane `t` of warp 0 stores a word to the 4 bytes at `out + 4t` that is their last write and their
only one besides the initial values, and that word is `dot fill` wherever `dot fill` is a number (`dot_zero` and
`dot_one` compute it for two fills). A complete run with an admitted execution exists, and the contract admits a launch
(`claim`).

**The kernel** (`text` in `Kernel.lean`, `.target sm_103a`, the B300). Warp 0 allocates 32 columns of Tensor
Memory, fills a 128-byte shared block with the fill word and passes `fence.proxy.async.shared::cta`, and lane 0
initializes the mbarrier `full`; the CTA meets at `bar.sync 0`. Thread 32 passes `tcgen05.fence::after_thread_sync`,
issues one `tcgen05.mma` (M = 128, N = 8, K = 16, f16 inputs, f32 accumulator) that reads A and B from the block, and
commits it onto `full`. Warp 0 waits for `full`'s phase 0, passes the after-fence, loads its lane's row of D's column
0 (`tcgen05.ld`, `tcgen05.wait::ld`) and stores it; the CTA meets again, and warp 0 frees the columns.

**The limits.** The launch is fixed but for the fill word and the output allocation: an output pointer inside a larger
allocation, or a second allocation, is not covered. Every element of A and B is a half of the fill word, so the output
pins the multiply's arithmetic and the hand-off, not the operands' layout. The multiply's arithmetic is the function
of MMA-Sim (arXiv 2511.10909) for the B300, fitted to hardware measurements (D15). The proof also uses D-INIT, a
departure from PTX: the commit's arrive-on is ordered after lane 0's `mbarrier.init`, through the barrier and thread
32's after-fence, where PTX orders a completion's signal only with the asynchronous operation's own accesses
(S:7240–7244). Compiled code on the B300 backs this order (T1462, T1488), so it is provisional.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

section Launch

variable {d : KDecoded} {fill : Nat} {out : Alloc} (hd : decodeKernelText text = .ok d)
include hd

/-- **Each warp-0 lane stores `dot fill`**, for the launch `launch fill out` (one CTA of 64 threads, the fill word
`fill` as the second argument, the output pointer the base of the launch's one allocation `out`, 4-byte aligned with
room for the 32 words) wherever the contract admits it: in every admitted execution of complete runs, each warp-0 lane
`t`'s output store (record `23 + o0 t`) is the last write of the 4 bytes at `out + 4·t` and their only one besides the
initial values, and writes `dot fill` where that is a number (`output`, by `parts`). `launch`'s docstring says why the
launch is fixed. -/
theorem stores (_hℓ : (launch fill out).Admits d) (_hroom : 128 ≤ out.size) (_hal : out.base % 4 = 0) :
    ∀ runs, ((launch fill out).prog d).Complete runs →
      ∀ (E : Type) (X : Exec (ids (Th fill out) Nat Nat Loc) E), ((launch fill out).prog d).Executes runs X →
        X.Admitted → ∀ t : Th fill out, (t.2 : Nat) < 32 →
          ∃ st ls wj, ((launch fill out).env d t.1 t.2).bytes (.sp .global) 4 4 ((out.base + t.2 * 4) % 2 ^ 64) =
              some ls ∧
            X.ev st = .own t (t, 23 + o0 t.2) 0 (.acc ⟨ls, .write .weak wj⟩) ∧
            (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
            (∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧ ∀ o, dot fill = some (some o) → wj = o :=
  (parts hd).2

end Launch

/-- The fixed launch with an output allocation of at least 128 bytes, 4-byte aligned. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ fill out, ℓ = launch fill out ∧ ℓ.Admits d ∧ 128 ≤ out.size ∧ out.base % 4 = 0

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes (`decoded`, by `checkText`'s definition, stated for any
text so the text itself is never unfolded), the contract admits a launch (`admits`: the fill word 0, the output 128
bytes at 4096), and every launch it admits is safe (`Prog.Safe`: `defined`, `safe_parts`) and has a complete admitted
execution (`Realizable.of_safe`). -/
theorem claim : KernelClaim text Contract := by
  have hok : ∀ s, checkText s body [.tid .x] params = true → ∃ d, decodeKernelText s = .ok d := fun s h => by
    unfold checkText at h
    split at h
    · exact ⟨_, ‹_›⟩
    · exact absurd h Bool.false_ne_true
  obtain ⟨d, hd⟩ := hok text decoded
  refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 0, ⟨4096, 128, fun _ => none⟩, rfl,
    admits hd (by norm_num) (by rw [show sharedGeneric = 2 ^ 40 from rfl]; norm_num), le_refl _, rfl⟩, ?_⟩
  rintro _ ⟨fill, out, rfl, hℓ, hroom, hal⟩
  have hs : ((launch fill out).prog d).Safe := ⟨defined hd hℓ hroom hal, (safe_parts hd).1, (safe_parts hd).2⟩
  exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

end Lachesis.MmaHandoff

#print axioms Lachesis.MmaHandoff.claim
#print axioms Lachesis.MmaHandoff.stores
