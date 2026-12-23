import Proofs.Snapshot.Fp4Gemm.Static.Agree
import Proofs.Snapshot.Fp8Gemm.Defined.Writes

/-! # What a call keeps of its thread's state

The usable cache policies only grow, by `createpolicy`, and the count of the cluster barrier's halves moves only at its two
instructions. -/
namespace Lachesis.Static
open Flow Warp Project
open Project.Defined (uses halves counted)

/-- Calls this module knows. -/
def plain (i : Instr Nat) : Bool := (uses i).isSome || i matches .tcCp .. | .mma .. | .createPolicy ..

variable {L : Type} {e : Env Nat L} {s z : State} {r : StepOut L} {i : Instr Nat}

theorem keeps (known : plain i) (run : Took e s i r z) :
    (∀ p ∈ s.policies, p ∈ z.policies) ∧ (z.fault = false → z.clu = s.clu + halves i) ∧
      ∀ d f, i = .createPolicy d f → ∃ n, z.regs d = some n ∧ n % 2^64 ∈ z.policies := by
  unfold plain at known
  by_cases h : (uses i).isSome
  · obtain ⟨a,b⟩ := counted h run
    exact ⟨fun p hp => a ▸ hp,b,by rintro d f rfl; cases h⟩
  rw [Bool.not_eq_true] at h
  rw [h,Bool.false_or] at known
  obtain ⟨c,run⟩ := run
  split at known <;> try cases known
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
    cases_type* And Exists
    subst_vars
    exact ⟨fun _ h => h,fun _ => rfl,fun _ _ h => by cases h⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
    cases_type* And Exists
    subst_vars
    exact ⟨fun _ h => h,fun _ => rfl,fun _ _ h => by cases h⟩
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at run
    obtain ⟨_,_,_,_,_,rfl⟩ := run
    refine ⟨fun p hp => List.mem_insert_of_mem hp,fun _ => rfl,fun d f h => ?_⟩
    cases h
    refine ⟨c % 2^64,by simp [TState.adv,TState.set],?_⟩
    rw [Nat.mod_mod]
    exact List.mem_insert_self

/-- A step that emits nothing leaves the barrier's count alone, and the policies usable. -/
theorem quiet_keeps [DecidableEq L] {g : Guard Nat} (line : e.code[s.pc]? = some (g,i)) (known : plain i) (v : Valid e s ⟨[],[]⟩ z) (ok : z.fault = false) :
    (∀ p ∈ s.policies, p ∈ z.policies) ∧ z.clu = s.clu := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,run⟩ | ⟨_,_,rfl⟩
  · obtain ⟨a,b,_⟩ := keeps known run
    refine ⟨a,(b ok).trans ?_⟩
    have mute : i.mask = none := by
      by_contra some'
      obtain ⟨n,step⟩ := run
      obtain ⟨_,_,k,j,m⟩ := (instr_facts (g := none) rfl step).fires rfl (Option.isSome_iff_ne_none.mpr some')
      simp at m
    cases i <;> first | rfl | cases mute
  · exact ⟨fun _ h => h,rfl⟩

end Lachesis.Static
