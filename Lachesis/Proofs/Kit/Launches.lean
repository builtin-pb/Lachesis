import Front.Kernel
import Proofs.Kit.One

/-!
# The bytes that several launches name

`Front.Launches.host` maps the allocations of each launch onto one memory, so a byte of an allocation has several names,
each at an address, and every other place has one name, itself, at address 0. A proof about `Launches.prog` reads off here
what an event touches (`Exec.fp_own`) and at which address (`Exec.address_own`).
-/

namespace Lachesis.Front.Launches

variable {S : Launches} {Th Cta : Type} [Inhabited Cta] {o : Option Nat} {κ i b : Nat} {l : Loc} {g : Launched}

/-- The identities of an execution of several launches. -/
local notation "I" => ids Th Cta (Nat × Nat) (Option Nat × Loc) S.host

/-- A byte of launch `κ`'s allocation `i` is that byte of the memory it maps. -/
theorem byte_heap (h : S.launches[κ]? = some g) : (I).byte (some κ, .heap i b) = (none, .heap (g.memory i) b) := by
  simp [Ids.byte, host, h]

/-- A launch names its allocation `i` through the allocation's address. -/
theorem address_heap (h : S.launches[κ]? = some g) (plain : g.multi = []) (fp : List (Option Nat × Loc)) :
    S.host.address ((some κ, .heap i b) :: fp) = some ((g.ℓ.allocs[i]?).elim 0 (·.base)) := by
  simp [HostProgram.address, host, h, plain]

theorem byte_own (h : ∀ i b, l ≠ .heap i b) : (I).byte (o, l) = (o, l) := by
  cases l <;> first | rfl | exact absurd rfl (h _ _)

/-- A place outside the allocations is named at address 0. -/
theorem address_own (h : ∀ i b, l ≠ .heap i b) (fp : List (Option Nat × Loc)) : S.host.address ((o, l) :: fp) = some 0 := by
  cases l <;> first | rfl | exact absurd rfl (h _ _)

/-- **A place outside the allocations has one name.** -/
theorem lone (h : ∀ i b, l ≠ .heap i b) : (I).Lone (o, l) where
  name := fun (o', l') => by
    by_cases h' : ∀ i b, l' ≠ .heap i b
    · rw [byte_own h']
    · push Not at h'
      obtain ⟨i, b, rfl⟩ := h'
      refine iff_of_false (fun e => ?_) fun e => h i b (Prod.ext_iff.1 e).2.symm
      simp only [Ids.byte, host] at e
      split at e <;> exact h _ _ (Prod.ext_iff.1 e).2.symm

instance {v p} : (I).Lone (o, .byte v p b) := lone nofun
instance {c n} : (I).Lone (o, .bar c n) := lone nofun
instance {c m} : (I).Lone (o, .cround c m) := lone nofun
instance {c w μ n} : (I).Lone (o, .meet c w μ n) := lone nofun
instance {c n} : (I).Lone (o, .alloc c n) := lone nofun
instance {c n} : (I).Lone (o, .wg c n) := lone nofun
instance {c x y} : (I).Lone (o, .cell c x y) := lone nofun
instance {c} : (I).Lone (o, .hand c) := lone nofun

/-- A launch waits for earlier launches alone. -/
theorem Admits.earlier {ds : List KDecoded} (h : S.Admits ds) : ∀ k, ∀ p ∈ S.host.prereqs k ++ S.host.inFlight k, p < k := by
  intro k p hp
  cases hg : S.launches[k]? with
  | none => simp [host, hg] at hp
  | some g => simp only [host, Option.bind_some, hg, Option.elim_some, List.mem_append] at hp
              exact hp.elim (fun hp => ((h.2.2 k g hg).1 p hp).1) fun hp => ((h.2.2 k g hg).2 p hp).1

#print axioms byte_heap
#print axioms address_heap
#print axioms lone
#print axioms Admits.earlier

end Lachesis.Front.Launches
