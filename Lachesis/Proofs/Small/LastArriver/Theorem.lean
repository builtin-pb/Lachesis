import Proofs.Small.LastArriver.Exec
import Proofs.Kit.Realizable
import Proofs.Kit.Admits

/-!
# Many CTAs add to one counter, and the last to arrive sums what all wrote: safe, with its output

**What is proved** (`claim`, `sums`). Take any one-dimensional launch of `G` CTAs that the contract admits (`Contract`)
whose four pointers name their words in allocations (`Words`: `G` input words, `G` partial words, one counter word and
one output word, each 4-byte aligned), apart from each other (`Apart`), with the counter starting at zero (`Zero`) and
the input written by the host (`Filled`). The kernel is safe (`Prog.Safe`: no admitted execution races, faults or hangs,
under fair scheduling, D-FAIR). In every admitted execution of complete runs, the last arriver's store to the output
word is that word's only write besides the initial value and its last, and it stores a left fold of `add.rn.f32` from
`+0` over the `G` partials in index order (the rounded sum at each step, or any NaN where a step gives a NaN), partial
`j` being the number CTA `j` loaded from input word `j` (`Output`, `sums`). A complete run with an admitted execution
exists, so this is not vacuous, and the contract admits a launch (`claim`, in the form every kernel's claim takes,
`KernelClaim`). `input_read` shows each of those loads returns its input word's initial value.

**The kernel** (`text` in `Kernel.lean`, the arrival counter of FlashInfer's multi-CTA radix top-k kernel). Thread
0 of each CTA loads its CTA's input word and stores it to its partial word, then executes `fence.acq_rel.gpu`, a
relaxed GPU-scope `atom.add` of 1 on the counter, and `fence.acquire.gpu`. The thread whose atom returned `G − 1` sums
the `G` partials in index order with `add.rn.f32` from `+0` and stores the sum to the output word. Every other thread
exits.

**The limits.** The kernel simplifies its source: one thread per CTA does the work (the CTA-wide barrier and shared
flag around the arrival are dropped), there is no `cvta.to.global`, and the partial is the input itself.
-/

namespace Lachesis.LastArriver

open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.K1 (e stw ex word)
open Lachesis.K4 (ge off addr add ge_zero loop_lt addr_mod mem_word word_apart word_nodup)

set_option linter.unusedSectionVars false

/-- A launch whose four buffers are words inside allocations, apart, with the counter zero and the inputs written. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ G B D pin ppart pctr pout allocs, ℓ = launch G B D pin ppart pctr pout allocs ∧ ℓ.Admits d ∧
    Words allocs pin G ∧ Words allocs ppart G ∧ Words allocs pctr 1 ∧ Words allocs pout 1 ∧
    Apart G pin ppart pctr pout ∧ Zero (launch G B D pin ppart pctr pout allocs) d pctr ∧
    Filled (launch G B D pin ppart pctr pout allocs) d pin G

section Real

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d)
include hd hℓ

/-- **The last arriver stores the sum of the partials**, for every one-dimensional launch the contract admits whose
pointers name their words (`Words`), apart (`Apart`), with the counter zero (`Zero`) and the input written (`Filled`):
every admitted execution of complete runs outputs the left fold of `add.rn.f32` over the partials, partial `j` the
number CTA `j`'s load of input word `j` returned (`Output`, `output`; `input_read` shows that number is the input
word's initial value). -/
theorem sums (h0 : Words allocs pin G) (h1 : Words allocs ppart G) (h2 : Words allocs pctr 1)
    (_h3 : Words allocs pout 1) (hdis : Apart G pin ppart pctr pout)
    (hz : Zero (launch G B D pin ppart pctr pout allocs) d pctr)
    (_hin : Filled (launch G B D pin ppart pctr pout allocs) d pin G) :
    ∀ runs, ((launch G B D pin ppart pctr pout allocs).prog d).Complete runs →
      ∀ (E : Type) (X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E),
        ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X → X.Admitted →
          Output d G B D pin ppart pctr pout allocs runs X :=
  fun _ hc _ _ hx hadm => output hd hℓ h0 h1 h2 hdis hz hc hx hadm

end Real

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (two CTAs of 32 threads, the
four buffers 2, 2, 1 and 1 words of one 24-byte allocation at 4096 whose bytes start as 0), and every launch it admits
is safe (`safe`) and has a complete admitted execution (`Realizable.of_safe`). -/
theorem claim : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := names; rw [hd] at h; cases h
  | ok d =>
    have hD := KDecoded.is_of decoded hd
    have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
    refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 2, 32, 0, 4096, 4104, 4112, 4116, [⟨4096, 24, fun _ => some 0⟩], rfl, ?_,
      ⟨0, 0, _, rfl, rfl, by decide, rfl⟩, ⟨0, 8, _, rfl, rfl, by decide, rfl⟩, ⟨0, 16, _, rfl, rfl, by decide, rfl⟩,
      ⟨0, 20, _, rfl, rfl, by decide, rfl⟩, by unfold Apart; decide, fun _ _ _ h => ?_,
      fun _ _ _ h => KLaunch.init_ne_leftover d (by simp [KLaunch.line]) h⟩,
      fun _ ⟨_, _, _, _, _, _, _, _, h, hℓ, h0, h1, h2, h3, hdis, hz, hin⟩ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, KLaunch.single rfl hD.peers ?_⟩ <;>
        simp [KLaunch.line, hD.params, params, hdirs, hD.locateIn_eq, sharedGeneric]
      · rintro p n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
      · rintro (_ | k) (_ | k') <;> simp
      · intros; omega
      · decide
    · obtain ⟨k, A, hA, -, -, rfl⟩ := allocLoc_byte h
      rcases k with _ | k <;> simp [KLaunch.line] at hA
      subst hA; rfl
    · subst h
      have hs := safe hd hℓ h0 h1 h2 hdis hz hin h3
      exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

#print axioms claim

end Lachesis.LastArriver
