import Kernels.Cast.Contract

/-! # Concrete launches with and without the optional pointers -/

namespace Lachesis.Cast
open Front text

private theorem launch_buffer {ℓ : KLaunch} {d : KDecoded} (ha : ℓ.Admits d) {p : Nat × Nat} {A : Alloc}
    (hA : A ∈ ℓ.allocs) (hp : (A.base, A.size) = p) : ∀ j < p.2, (ℓ.allocLoc 1 (p.1 + j)).isSome ∧
      ((∀ b, (A.init b).isSome) → (ℓ.allocLoc 1 (p.1 + j)).any (ℓ.init d · != .leftover)) := by
  subst hp
  intro j hj
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hA
  have hl := allocLoc_eq ℓ (al := 1) (n := A.base + j) hi (by omega) (by simpa using hj) (Nat.mod_one _) (by decide)
    fun k B hb ne => ha.apart k i B A hb hi ne
  refine ⟨by simp [hl], fun hs => ?_⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs j)
  simp [hl, KLaunch.init, Loc.init, hi, hv]

/-- A float the launch passes is an allocation of its own, starting with values. -/
theorem launch_float {a x : Nat} {p : Nat × Nat} (hp : p ∈ float? a) :
    ∃ A ∈ floatAlloc a x, (A.base, A.size) = p ∧ ∀ b, (A.init b).isSome := by
  unfold float? at hp; unfold floatAlloc
  split at hp <;> simp_all

/-- Each buffer the kernel reads is one of the launch's allocations, starting with values. -/
theorem launch_read {n a o x : Nat} {p : Nat × Nat} (hp : p ∈ read (launch n a o x)) :
    ∃ A ∈ (launch n a o x).allocs, (A.base, A.size) = p ∧ ∀ b, (A.init b).isSome := by
  simp only [read, launch, KLaunch.arg, input, N, scale, noop, amax, List.getD_cons_zero, List.getD_cons_succ, List.mem_append,
    List.mem_cons] at hp ⊢
  rcases hp with ((rfl | hp) | hp) | hp
  · exact ⟨_, .inl (.inl (.inl (.inl rfl))), rfl, fun _ => rfl⟩
  · obtain ⟨A, hA, h⟩ := launch_float (x := one) hp; exact ⟨A, .inl (.inl (.inr hA)), h⟩
  · obtain ⟨A, hA, h⟩ := launch_float (x := x) hp; exact ⟨A, .inr hA, h⟩
  · obtain ⟨A, hA, h⟩ := launch_float (x := 0) hp; exact ⟨A, .inl (.inr hA), h⟩

/-- Each buffer the kernel writes is one of the launch's allocations. -/
theorem launch_written {n a o x : Nat} {p : Nat × Nat} (hp : p ∈ written (launch n a o x)) :
    ∃ A ∈ (launch n a o x).allocs, (A.base, A.size) = p := by
  simp only [written, launch, KLaunch.arg, output, N, scaleInv, amax, List.getD_cons_zero, List.getD_cons_succ, List.mem_append,
    List.mem_cons] at hp ⊢
  rcases hp with rfl | rfl | hp
  · exact ⟨_, .inl (.inl (.inl (.inr (.inl rfl)))), rfl⟩
  · exact ⟨_, .inl (.inl (.inl (.inr (.inr (.inl rfl))))), rfl⟩
  · obtain ⟨A, hA, h, _⟩ := launch_float (x := 0) hp; exact ⟨A, .inl (.inr hA), h⟩

/-- The indexed launch and the three examples in the December proof. -/
theorem examples : ∀ ℓ ∈ [sample, launch (2^26) (2^38) 0 0, launch (28672*8192) (2^38) (2^39) one, launch 16384 0 0 0],
    ℓ.Admits program ∧ Contract ℓ program := by
  intro ℓ hl
  have ha : ℓ.Admits program := by
    apply KLaunch.admits_of_check
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨ha, ?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl <;>
  · refine ⟨rfl,rfl,by decide,by decide,rfl,by decide,by decide,by decide,by decide,
      fun p hp => ?_,fun _ p hp => ?_,fun p hp => ?_,by unfold Apart Front.Apart; decide,by unfold Apart Front.Apart; decide⟩
    · obtain ⟨A,hA,h,hi⟩ := launch_read (List.mem_append_left _ (List.mem_append_right _ hp))
      exact fun j hj => (launch_buffer ha hA h j hj).2 hi
    · obtain ⟨A,hA,h,hi⟩ := launch_read hp
      exact fun j hj => (launch_buffer ha hA h j hj).2 hi
    · obtain ⟨A,hA,h⟩ := launch_written hp
      exact fun j hj => (launch_buffer ha hA h j hj).1

#print axioms examples
end Lachesis.Cast
