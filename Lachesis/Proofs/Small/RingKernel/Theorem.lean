import Proofs.Small.RingKernel.Ends
import Proofs.Kit.Realizable

/-!
# A two-slot mbarrier ring over any `.u32` number of rounds: safe, and every reader sums every round

**What is proved** (`claim`, `sums`). Take any launch of one CTA with a one-dimensional block of `B` threads, `2 ≤ B`,
that the contract admits (`Contract`), whose output pointer names `B` 4-byte-aligned words inside an allocation, and any
round count `n` (a `.u32`). The kernel is safe (`Prog.Safe`: no admitted execution races, faults or hangs, under fair
scheduling, D-FAIR). In every admitted execution of complete runs, each reader (every thread but thread 0) stores
`(0 + 1 + … + (n − 1)) mod 2³²` to its output word, and that store is the word's last write and its only one besides the
initial value (`sums`). A complete run with an admitted execution exists, so this is not vacuous, and the contract
admits a launch (`claim`, in the form every kernel's claim takes, `KernelClaim`).

**The kernel** (`text` in `Kernel.lean`). Thread 0 initializes two `full` mbarriers of count 1 and two `empty`
mbarriers of count `%ntid.x − 1`, and the CTA meets at `bar.sync 0`. Round `r < n` uses slot `r mod 2`: thread 0 waits
on `empty[r mod 2]`, stores `r` to the slot and arrives on `full[r mod 2]`; every other thread waits on
`full[r mod 2]`, adds the slot to its sum and arrives on `empty[r mod 2]`. Each wait is a `try_wait.parity` retry loop
on the parity of that slot's use. At the end each reader stores its sum to the output word at its `%tid.x`.

**The limits.** A two- or three-dimensional block is left out: every thread whose `%tid.x` is 0 would initialize the
mbarriers again (S:29153–29155). The proof uses D-FP, a departure from PTX: thread 0's first wait on each slot tests
parity 1 on a fresh mbarrier, which the model answers as complete, where PTX's parity names only the current or the
preceding phase (S:29895–29914); hardware tests back it (T1411, T772).
-/

namespace Lachesis.RingKernel

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- A launch of at least two threads whose pointer names `B` aligned words inside an allocation. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ (B p n : Nat) (allocs : List Alloc) (a off : Nat) (A' : Alloc), 2 ≤ B ∧ ℓ = launch B p n allocs ∧
    ℓ.Admits d ∧ allocs[a]? = some A' ∧ p = A'.base + off ∧ off + 4 * B ≤ A'.size ∧ p % 4 = 0

section Real

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
  (hB2 : 2 ≤ B) (hℓ : (launch B p n allocs).Admits d)
include hd hB2 hℓ

/-- **Every reader stores the sum of the rounds**, for every launch of one CTA of `B ≥ 2` threads the contract admits
whose output pointer `p` is byte `off` of an allocation, 4-byte aligned with room for the `B` words, and every number of
rounds `n`: in every admitted execution of complete runs, each thread `t` with `%tid.x ≠ 0` stores
`(0 + 1 + … + (n − 1)) mod 2³²` to word `t`, and that store is the word's last write and its only one besides the
initial value (`output`). -/
theorem sums {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A') (hp : p = A'.base + off)
    (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) :
    ∀ runs, ((launch B p n allocs).prog d).Complete runs →
      ∀ (E : Type) (X : Exec (ids (Th B p n allocs) Nat Nat Loc) E),
        ((launch B p n allocs).prog d).Executes runs X → X.Admitted → ∀ t : Th B p n allocs, (t.2 : Nat) ≠ 0 →
          ∃ st, X.Writes st ∧ ¬X.IsInit st ∧
            X.fp st = (List.range 4).map (fun j => .heap a (off + 4 * t.2 + j)) ∧
            X.wv st = .num ((List.range n).sum % 2 ^ 32) ∧
            (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
            ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st :=
  fun _ hc _ _ hx hadm t ht => output hd hℓ hB2 hc hx hadm hA hp ho hal t ht

end Real

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (one CTA of 32 threads, 4
rounds, the output the 128 bytes of an allocation at 4096), and every launch it admits is safe (`safe`) and has a
complete admitted execution (`Realizable.of_safe`). -/
theorem claim : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := decoded_ext; rw [hd] at h; cases h
  | ok d =>
    have hD := KDecoded.is_of decoded hd
    have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
    refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 32, 4096, 4, [⟨4096, 128, fun _ => none⟩], 0, 0, _, by decide, rfl, ?_, rfl, rfl, le_rfl, rfl⟩,
      fun _ ⟨_, _, _, _, _, _, _, hB2, h, hℓ, hA, hp, ho, hal⟩ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, KLaunch.single rfl hD.peers ?_⟩ <;>
        simp [KLaunch.line, hD.params, params, hdirs, hD.locateIn_eq, sharedGeneric]
      · rintro p n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
      · rintro (_ | k) (_ | k') <;> simp
      · intros; omega
      · decide
    · subst h
      have hs := safe hd hB2 hℓ hA hp ho hal
      exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

#print axioms claim

end Lachesis.RingKernel
