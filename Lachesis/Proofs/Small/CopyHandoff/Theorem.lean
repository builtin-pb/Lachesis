import Proofs.Small.CopyHandoff.Ends
import Proofs.Kit.Realizable

/-!
# A TMA bulk copy completing on an mbarrier: safe, and every thread reads the copied data

**What is proved** (`claim`, `copies`). Take any launch of one CTA with a one-dimensional block of `B` threads that the
contract admits (`Contract`), whose input pointer names 16 host-written, 16-byte-aligned bytes and whose output pointer
names `B` 4-byte-aligned words in another allocation. The kernel is safe (`Prog.Safe`: no admitted execution races,
faults or hangs, under fair scheduling, D-FAIR). In every admitted execution of complete runs, each thread `t` stores
input word `t mod 4` to output word `t`, and that store is the word's last write and its only one besides the initial
value (`copies`). A complete run with an admitted execution exists, so this is not vacuous, and the contract admits a
launch (`claim`, in the form every kernel's claim takes, `KernelClaim`).

**The kernel** (`text` in `Kernel.lean`). Thread 0 initializes a shared mbarrier `flag` with count 1, and every
thread meets at `bar.sync 0`. Thread 0 then arrives on `flag` expecting 16 transaction bytes
(`mbarrier.arrive.expect_tx`) and issues a 16-byte `cp.async.bulk` from global memory into the shared buffer `slot`,
completing on `flag`. Every thread waits for `flag`'s phase 0 in a `try_wait.parity` retry loop, loads word `t mod 4`
of `slot` and stores it to its output word. A bulk copy's completion carries an implicit generic-async proxy fence
(S:20841–20843), so the loads need no proxy fence of their own. On one B300 the text ran as written, and every checked
output word was the input's (T1505).

**The limits.** The proof rests on D-INIT, a departure from PTX: the copy's completion signal on `flag` is ordered
after thread 0's `mbarrier.init` by thread 0's program order, where PTX orders that signal only after the copy's own
accesses (S:7240–7244). Tests of compiled code on the B300 back this order (T1407, T1418, T1462, T1488), so it is
provisional. Launches of more than one CTA are outside the statement. `Kernel.lean` gives the kernel's details.
-/

namespace Lachesis.CopyHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- A launch whose source is 16 aligned, written bytes inside one allocation and whose destination is `B` aligned
words inside another. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ B src dst allocs ai ao oi oo Ai Ao, ℓ = launch B src dst allocs ∧ ℓ.Admits d ∧
    allocs[ai]? = some Ai ∧ src = Ai.base + oi ∧ oi + 16 ≤ Ai.size ∧ src % 16 = 0 ∧
    (∀ i < 16, ∃ x < 256, (launch B src dst allocs).init d (.heap ai (oi + i)) = .num x) ∧
    allocs[ao]? = some Ao ∧ dst = Ao.base + oo ∧ oo + 4 * B ≤ Ao.size ∧ dst % 4 = 0 ∧ ai ≠ ao

section Real

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
include hd

/-- **Every thread stores the copied word**, for every launch of one CTA the contract admits whose input pointer `src`
is byte `oi` of allocation `ai`, 16-byte aligned, with 16 host-written bytes, and whose output pointer `dst` is byte
`oo` of another allocation `ao`, 4-byte aligned with room for the `B` words: in every admitted execution of complete
runs, each thread `t` stores to its output word a value whose bytes are input word `t % 4`'s initial bytes, and that
store is the word's last write and its only one besides the initial value (`output`). -/
theorem copies (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ai Ao : Alloc}
    (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0)
    (hin : ∀ i < 16, ∃ x < 256, (launch B src dst allocs).init d (.heap ai (oi + i)) = .num x)
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0)
    (hne : ai ≠ ao) :
    ∀ runs, ((launch B src dst allocs).prog d).Complete runs →
      ∀ (E : Type) (X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E),
        ((launch B src dst allocs).prog d).Executes runs X → X.Admitted → ∀ t : Th B src dst allocs,
          ∃ st n, X.ev st = .own t (t, 15 + off t.2) 0
              (.acc ⟨((List.range 4).map fun j => .heap ao (oo + 4 * t.2 + j)), .write .weak n⟩) ∧
            (∀ j < 4, (launch B src dst allocs).init d (.heap ai (oi + 4 * (t.2 % 4) + j)) =
              .num (n / 256 ^ j % 256)) ∧
            (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
            ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st :=
  fun _ hc _ _ hx hadm t => output hd hℓ hAi hsrc hoi hsal hin hAo hdst hoo hdal hne hc hx hadm t

end Real

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (one CTA of 4 threads, the
input 16 zero bytes at 4096, the output 16 bytes at 8192), and every launch it admits is safe (`safe`) and has a
complete admitted execution (`Realizable.of_safe`). -/
theorem claim : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := decoded_ext; rw [hd] at h; cases h
  | ok d =>
    have hD := KDecoded.is_of decoded hd
    have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
    refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 4, 4096, 8192, [⟨4096, 16, fun _ => some 0⟩, ⟨8192, 16, fun _ => none⟩], 0, 1, 0, 0, _, _,
      rfl, ?_, rfl, rfl, le_rfl, rfl, fun _ _ => ⟨0, by norm_num, rfl⟩, rfl, rfl, le_rfl, rfl, by decide⟩,
      fun _ ⟨_, _, _, _, _, _, _, _, _, _, h, hℓ, hAi, hsrc, hoi, hsal, hin, hAo, hdst, hoo, hdal, _⟩ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, KLaunch.single rfl hD.peers ?_⟩ <;>
        simp [KLaunch.line, hD.params, params, hdirs, hD.locateIn_eq, sharedGeneric]
      · rintro p n (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
      · rintro (_ | _ | k) (_ | _ | k') <;> simp
      · constructor <;> (intros; omega)
      · decide
    · subst h
      have hs := safe hd hℓ hAi hsrc hoi hsal (fun i hi h => by obtain ⟨x, -, hx⟩ := hin i hi; rw [hx] at h; cases h)
        hAo hdst hoo hdal
      exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

#print axioms claim

end Lachesis.CopyHandoff
