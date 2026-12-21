import Proofs.Small.T04.Out
import Proofs.Kit.Realizable

/-!
# A CTA-wide tree reduction through `bar.sync` rounds: safe, with each CTA's result

**What is proved** (`claim` in `Claim.lean`, `stores_tree`). Take any one-dimensional launch of `G` CTAs of `B` threads that the contract admits,
with at least `4·B` bytes of dynamic shared memory and the buffers `Buffers` states: the input's `n` elements are
host-written 4-byte words inside an allocation, the output's `G` elements 4-byte words inside one, the two ranges
apart, and `G·B ≤ 2³¹`. The kernel is safe (`Prog.Safe`: no admitted execution races, faults or hangs, under fair
scheduling, D-FAIR). In every
admitted execution of complete runs, thread 0 of each CTA stores to the CTA's output element the value of the
kernel's tree of additions (`tree`) over the CTA's elements, wherever that value is a number (no `add.rn.f32` of the
tree gives a NaN whose bits PTX leaves open). A complete run with an admitted execution exists, so this is not vacuous.
The claim leaves unstated that this store is the element's last write, and what the tree sums.

**The kernel** (`kernels/t04-bar-tree-reduce.ptx`). Each thread stores its input element (`ld.global.nc`, 0
past the count) to its slot of the shared array `s`, and the CTA meets at `bar.sync 0`. Then for strides `B/2, B/4,
…, 1` (`%ntid.x` halved until 0), each thread below the stride adds the slot a stride above to its own (`add.rn.f32`),
and the CTA meets again. Thread 0 stores slot 0 to output element `%ctaid.x`.

**The limits.** A block of more than one row is left out: there two threads would store to one slot. The text names
`.target sm_90a`, whose code runs on `sm_90` alone (S:47985–47988); the model reads the launch's architecture only for
`mma` steps. `param_bytes` and `param_inits` here serve `Dyn.lean`.
-/

namespace Lachesis

open Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

namespace T04

section Line

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
include hd

/-- **A parameter's bytes start as its argument's**, which they hold. -/
theorem param_bytes (hℓ : (KLaunch.line G B D args allocs).Admits d) {ls : List Loc} {a : Nat}
    (hp : (ls, a) ∈ [p0, p1, p2].zip args) :
    (∀ j l, ls[j]? = some l → (KLaunch.line G B D args allocs).init d l = .num (a / 256 ^ j % 256)) ∧
      a < 256 ^ ls.length := by
  have hD := KDecoded.is_of decoded hd
  have hlen : args.length = 3 := by have := hℓ.2.2.1; rw [hD.params] at this; simpa [params, KLaunch.line] using this
  obtain ⟨a0, a1, a2, rfl⟩ : ∃ a0 a1 a2, args = [a0, a1, a2] := by
    match args, hlen with | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
  obtain ⟨q, hq, rfl, hfind⟩ : ∃ q ∈ params, ls = q.locs q.size ∧
      (d.params.zip [a0, a1, a2]).find? (·.1.name == q.name) = some (q, a) := by
    rw [hD.params]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨params[0], by simp [params], rfl, by simp [params]⟩
    · exact ⟨params[1], by simp [params], rfl, by simp [params]⟩
    · exact ⟨params[2], by simp [params], rfl, by simp [params]⟩
  refine ⟨fun j l hl => KLaunch.init_locs hfind j l hl, ?_⟩
  have := hℓ.2.2.2.1 q a (List.mem_of_find?_eq_some hfind)
  simpa [Var.locs] using this

theorem param_inits (hℓ : (KLaunch.line G B D args allocs).Admits d) {ls : List Loc} {a : Nat}
    (hp : (ls, a) ∈ [p0, p1, p2].zip args) : (KLaunch.line G B D args allocs).inits d ls = .num a :=
  KLaunch.inits_eq (param_bytes hd hℓ hp).1 (param_bytes hd hℓ hp).2

end Line

section Fact

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
include hd hℓ hdyn

/-- **Thread 0 stores its CTA's tree**, for the launches `Buffers` states with at least `4·B` bytes of dynamic shared
memory: in every admitted execution of complete runs, thread 0 of each CTA stores the CTA's tree to its output element
wherever the tree is a number (no `add.rn.f32` of it gives a NaN whose bits PTX leaves open; `output`, which leaves
unstated that the store is the element's last write, and what the tree sums). The kernel's claim is `claim`
(`Claim.lean`). -/
theorem stores_tree (hb : Buffers G B args allocs) :
    ∀ pin pout n, args = [pin, pout, n] → ∀ runs, ((KLaunch.line G B D args allocs).prog d).Complete runs →
      ∀ (E : Type) (X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E),
        ((KLaunch.line G B D args allocs).prog d).Executes runs X → X.Admitted →
        ∀ th : Th G B D args allocs, (th.2 : Nat) = 0 → ∀ r,
          tree B (first (KLaunch.line G B D args allocs) d B pin n th.1) (Nat.log2 B) 0 = some r →
          ∃ st i ls, X.ev st = .own th (th, i) 0 (.acc ⟨ls, .write .weak r⟩) ∧
            ((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4 (pout + 4 * th.1) = some ls :=
  fun _ _ _ ha _ hc _ _ hx hadm th h0 _ hr => output hd hℓ hdyn hb ha hc hx hadm th h0 hr

end Fact

#print axioms stores_tree

end T04

end Lachesis
