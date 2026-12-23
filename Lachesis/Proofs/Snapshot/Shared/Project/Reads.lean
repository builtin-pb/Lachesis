import Proofs.Snapshot.Shared.Project.Access
import Proofs.Kit.Barriers.Access.Writers

/-!
# Reads cannot supply shared bytes

The descriptor of a matrix multiply is immaterial here. In both
CTAs its only destinations are Tensor Memory cells. Similarly,
the direction of a tensor store suffices regardless of its map.
-/

namespace Lachesis.Project.Touch

open Front Flow Warp

variable {L : Type} {s z : State} {e : Env Nat L} {r : StepOut L} {l : L}

theorem load_only {o sp k ds a} (run : Took e s (.ld o sp k ds a) r z) :
    ¬Touch r l true := by
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  rintro (⟨hs,ha,_,wr⟩ | ⟨hu,_⟩)
  · cases List.mem_singleton.mp hs
    obtain ⟨⟨_,_,_⟩,_,eq⟩ := List.mem_map.mp ha
    cases eq
    cases wr
  contradiction

theorem wait_only {o sc d a ph q body p pos hint}
    (run : Took e s (.waitLoop o sc d a ph q body p pos hint) r z) :
    ¬Touch r l true := by
  obtain ⟨⟨v,w⟩,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
  rintro (⟨hs,ha,_,wr⟩ | ⟨hu,_⟩)
  · rcases List.mem_cons.mp hs with h | h
    · cases h; cases List.mem_singleton.mp ha; cases wr
    · cases List.mem_singleton.mp h; cases List.mem_singleton.mp ha; cases wr
  contradiction

variable {ℓ : KLaunch} {d : KDecoded} {t c v off : Nat} {name : String} {out : StepOut Loc}

local notation "byte" => Loc.byte name (some (v,none)) off

theorem outbound {dst src cs}
    (run : Took (ℓ.env d c t) s (.cpBulk (.sp .global) (.sp .shared) dst src (.tile [cs]) none none false) out z) :
    ¬Touch out byte true := by
  obtain ⟨_,step⟩ := run
  obtain ⟨own,unit⟩ := Barriers.Marked.store_global step
  rintro (⟨hs,ha,_,_⟩ | ⟨hu,ha,mem,wr⟩)
  · exact own _ hs _ ha
  obtain ⟨_,loc⟩ := unit _ hu _ ha wr _ mem
  exact not_shared (by decide) loc

theorem multiply {k dst o a aT b i ms sc en}
    (run : Took (ℓ.env d c t) s (.mma k dst o a aT b i ms sc en) out z) :
    ¬Touch out byte true := by
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨x,_,ss,hss,_,_,_,_,_,hu,rfl,_⟩ := step
  rintro (⟨hs,ha,_,_⟩ | ⟨mem,ha,hl,wr⟩)
  · cases List.mem_singleton.mp hs
    simp at ha
  obtain ⟨⟨_,_,_⟩,_,he⟩ := mapM_mem hu _ mem
  simp only [Option.bind_eq_some_iff,Option.guard_eq_some',Option.some.injEq] at he
  obtain ⟨_,_,side,which,_,hd,_,_,rfl⟩ := he
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp ha
    cases wr
  split at ha
  · contradiction
  obtain rfl := List.mem_singleton.mp ha
  have placed := placed_mmaCells (env := hideShared (ℓ.env d c t)) (i := .mma k dst o a aT b i ms sc en)
    (wr := true) hss (List.mem_of_getElem? which) hd _ hl
  exact unplaced (lookup := fun _ _ _ => none) (by intro _ _ _ h; cases h) true placed

end Lachesis.Project.Touch
