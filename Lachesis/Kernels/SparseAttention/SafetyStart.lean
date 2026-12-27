import Kernels.SparseAttention.SafetyMeet
import Kernels.SparseAttention.Prologue

/-! # Allocator and seed steps on the parameter path -/

namespace Lachesis.SparseAttention.Safety
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {pc c : Nat}

theorem Clean.handle : Clean (handle c) := by
  exact Clean.shared

private theorem rect_ne : rectangle c 0 128 512 ≠ [] := by
  intro h
  have hx : Loc.cell c 0 (0+0) ∈ rectangle c 0 128 512 :=
    mem_rectangle.mpr ⟨0,by decide,0,by decide,rfl⟩
  rw [h] at hx
  cases hx

namespace Checks

private theorem alloc (more : Checks k q) : Checks k (Tree.alloc t pc q) := by
  refine .step ?_ (fun _ _ => more)
  rintro m u v _ ⟨rfl,_⟩
  refine (Stages.meet ?_)
  unfold Tree.allocTail
  refine Stages.append ?_ (by simp [Stages])
  split
  · refine Stages.append (s := [_]) (by simp [Stages]) ?_
    refine Stages.append (s := [_]) (Stages.one Clean.rect rect_ne) ?_
    exact (Stages.one Clean.handle (by simp [handle,smBytesAt])).append (by simp [Stages])
  · simp [Stages]

private theorem pair {fp : List Loc} {a b : Op Empty .thread} (h : Clean fp) (ne : fp ≠ []) :
    Stages k [[.acc ⟨[.alloc c 1],a⟩,.acc ⟨fp,b⟩]] := by
  intro st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hx with he|he
  · cases he
    simp
  · cases List.mem_singleton.mp he
    exact ⟨fun e => (ne e).elim,fun _ _ hl hb => (h _ hl hb).elim⟩

theorem dealloc (more : Checks k q) : Checks k (Tree.dealloc t pc q) := by
  refine meeting ?_ (fun _ _ => more)
  intro u v
  split
  · exact pair (Clean.rect (c := t.1) (i := 0) (m := 128) (n := 512)) rect_ne
  · simp [Stages]

private theorem reserve (more : Checks k q) : Checks k (Tree.reserve t q) := by
  refine alloc (barWarp (read ?_ (fun _ _ => meeting ?_ (fun _ _ => more))))
  · intro fp h l hl hb
    obtain rfl := List.mem_singleton.mp h
    exact (Clean.handle _ hl hb).elim
  · intro u v
    split <;> simp [Stages]

private theorem publish {ws : List (Nat × MbCount)}
    (more : Checks k q) : Checks k (Tree.publish t pc ws q) := by
  apply elect
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih =>
      exact record (fun _ => ⟨Stages.one Clean.bank mb_ne,by simp⟩) ih
  · exact more

theorem prologue (more : Checks k q) : Checks k (Tree.prologue t q) := by
  refine shfl (shfl ?_)
  unfold Tree.prepare
  split
  · exact reserve (bar more)
  split
  · exact publish (bar more)
  split
  · exact publish (bar more)
  · exact bar more

end Checks
end Lachesis.SparseAttention.Safety
#print axioms Lachesis.SparseAttention.Safety.Checks.prologue
