import Proofs.Kit.Sample
import Tools.Decode.Command

/-!
# The same virtual address on successive launches

A litmus file has one mapping. Here each launch takes the same pointer argument,
either to the previous allocation or to a new allocation at that address.
PTX distinguishes address and location (S:6819–6827). The host chooses which
memory backs each allocation. No allocator event is part of the program.
-/

namespace Lachesis.Tests.LaunchReuse
open Front
set_option maxHeartbeats 1500000

def text : String := ".version 8.6\n.target sm_103a\n.address_size 64\n.entry k(.param .u64 p) { .reg .b64 a; .reg .b32 r; ld.param.u64 a, [p]; ld.global.u32 r, [a]; add.u32 r, r, 1; st.global.u32 [a], r; ret; }"

decode_kernel text dependent

noncomputable def call (m : Nat) (prev : List Nat) : Launched :=
  { d := text.program, prereqs := prev, memory := fun _ => m
    ℓ := { grid := (1, 1, 1), block := (1, 1, 1), dyn := 0, args := [2 ^ 32], arch := Env.b300,
           leader := fun _ _ _ => 0, policy := fun _ => false,
           allocs := [⟨2 ^ 32, 4, fun _ => some 0⟩] } }

noncomputable def pair (m : Nat) : Launches :=
  ⟨[call 0 [], call m [0]], fun _ _ => some 0⟩

/-- Admission does not infer that the allocation survived from equality of the addresses. -/
theorem admitted (m : Nat) : (pair m).Admits [text.program] := by
  have ok : (call 0 []).ℓ.checkAdmits text.program = true := by decide +kernel
  have empty : text.program.V.vars.all (fun v => v.space != .global) := by decide +kernel
  refine ⟨by simp [pair], fun g hg => ?_, fun k g hk => ?_⟩
  · simp only [pair, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    all_goals
      refine ⟨.head _, KLaunch.admits_of_check ok, fun v hv => ?_, fun j A h => ?_,
        fun p hp => by simp [call] at hp, by simp [call]⟩
      · simpa using List.all_eq_true.mp empty v hv
      · cases j with
        | zero => cases h; rfl
        | succ => simp [call] at h
  · rcases k with _ | _ | k <;> simp [pair, call] at hk
    all_goals subst g; simp [pair, call]

/-- Both threads locate the argument through their own launch. The second
address is unchanged even when its backing byte changes from memory 0 to 1. -/
theorem backing :
    [0, 1].all fun m =>
      let s := pair m
      let address := fun k : Fin 2 =>
        let e := s.prog.env ⟨k, ⟨0, by fin_cases k <;> exact Nat.zero_lt_succ 0⟩, ⟨0, by fin_cases k <;> exact Nat.zero_lt_succ 0⟩⟩
        (e.locate (.sp .global) 4 (2 ^ 32)).bind fun l => s.host.mapped.map (· l)
      address 0 == some ((none, .heap 0 0), 2 ^ 32) &&
      address 1 == some ((none, .heap m 0), 2 ^ 32) := by decide +kernel

#print axioms text.decoded
#print axioms admitted
#print axioms backing
end Lachesis.Tests.LaunchReuse
