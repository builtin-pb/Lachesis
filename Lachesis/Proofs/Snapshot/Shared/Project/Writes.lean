import Proofs.Snapshot.Shared.Project.Reads
import Proofs.Kit.Separate

/-! # Recovering the operand responsible for a written byte -/

namespace Lachesis.Project.Touch

open Flow Front

variable {L : Type} {s z : State} {e : Env Nat L} {r : StepOut L} {l : L}
  {sp : Win} {a n : Src Nat} {v k : Nat} {fp : List L} {w : Bool}

theorem store {o xs} (hit : Touch r l w) (run : Took e s (.st o sp k a xs) r z)
    (ha : s.val e a = some v) :
    ∃ i < xs.length, ∃ j < k, e.locate sp 1 (v + i*k + j) = some l := by
  obtain ⟨⟨⟩,step⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,found,_,_,rfl,_⟩ := step
  rcases hit with ⟨hs,hb,m,_⟩ | ⟨hu,_⟩
  · cases List.mem_singleton.mp hs
    obtain ⟨⟨fp,val⟩,part,eq⟩ := List.mem_map.mp hb
    cases eq
    exact Env.elems_loc found (List.of_mem_zip part).1 m
  contradiction

theorem init (hit : Touch r l w) (run : Took e s (.mbInit a n) r z)
    (ha : s.val e a = some v) (region : e.mbar (.sp .shared) v = some fp) : l ∈ fp := by
  obtain ⟨⟨⟩,step⟩ := run
  simp only [Instr.step,ha,region,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,rfl,_⟩ := step
  rcases hit with ⟨hs,hb,m,_⟩ | ⟨hu,_⟩
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact m
  contradiction

theorem arrive {o d tx} (hit : Touch r l w) (run : Took e s (.arrive o sp d a n tx) r z)
    (ha : s.val e a = some v) (region : e.mbar sp v = some fp) : l ∈ fp := by
  obtain ⟨⟨_,_⟩,step⟩ := run
  simp only [Instr.step,ha,region,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
  rcases hit with ⟨hs,hb,m,_⟩ | ⟨hu,_⟩
  · cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp hb
    exact m
  contradiction

theorem commit {cm} (hit : Touch r l w) (run : Took e s (.commit a cm) r z)
    (ha : s.val e a = some v) :
    ∃ mask sp ad u ls, cm.mapM (s.val e) = some mask ∧ (sp,ad) ∈ e.dests .cluster mask ∧
      ad v = some u ∧ e.mbar sp u = some ls ∧ l ∈ ls := by
  obtain ⟨_,step⟩ := run
  simp only [Instr.step,ha,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
  obtain ⟨mask,hm,_,_,_,units,rfl,_⟩ := step
  rcases hit with ⟨hs,hb,_,_⟩ | ⟨hu,hb,m,_⟩
  · cases List.mem_singleton.mp hs
    simp at hb
  obtain ⟨⟨⟨sp,ad⟩,_⟩,mem,eq⟩ := mapM_mem units _ hu
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at eq
  obtain ⟨u,had,ls,found,rfl⟩ := eq
  cases List.mem_singleton.mp hb
  exact ⟨mask,sp,ad,u,ls,hm,(List.of_mem_zip mem).1,had,found,m⟩

end Lachesis.Project.Touch
