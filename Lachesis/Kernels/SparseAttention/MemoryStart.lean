import Kernels.SparseAttention.MemoryMeet
import Kernels.SparseAttention.Prologue

/-! # The prologue and the allocation return

None of their unit effects touches Tensor Memory or a data buffer.
The ordinary allocation and return are checked by Lifetime. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {t : Thread k} {P : Sites} {s : Cursor} {q : Tree}
    {pc c i m n : Nat}

theorem Clean.handle : Clean (handle c) :=
  Clean.shared fun _ _ => Safe.shared (by omega)

theorem Clean.rect : Clean (rectangle c i m n) := by
  intro l hl
  obtain ⟨_,_,_,_,rfl⟩ := mem_rectangle.mp hl
  simp [Safe,sm]

namespace Checks

private theorem alloc (more : Checks P s q) : Checks P s (Tree.alloc t pc q) := by
  refine same rfl ?_ (fun _ _ => more)
  rintro m u v _ ⟨rfl,_⟩
  refine ⟨Stages.meet ?_,Cursor.meet⟩
  unfold Tree.allocTail
  refine Stages.append ?_ (by simp [Stages,Clean,Safe,sm])
  split
  · refine Stages.append (s := [_]) (by simp [Stages,Clean,Safe,sm]) ?_
    refine Stages.append (s := [_]) (Stages.one Clean.rect) ?_
    exact (Stages.one Clean.handle).append (by simp [Stages,Clean,Safe,sm])
  · simp [Stages]

private theorem pair {fp gp : List Loc} {a b : Op Empty .thread} (h : Clean fp) (g : Clean gp) :
    Stages [[.acc ⟨fp,a⟩,.acc ⟨gp,b⟩]] := by
  intro st hs x hx
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hx with he|he
  · cases he; exact h
  · cases List.mem_singleton.mp he; exact g

theorem dealloc (more : Checks P s q) : Checks P s (Tree.dealloc t pc q) := by
  refine meeting ?_ (fun _ _ => more)
  intro u v
  split
  · exact pair (by simp [Clean,Safe,sm]) (Clean.rect (c := t.1) (i := 0) (m := 128) (n := 512))
  · simp [Stages]

private theorem reserve (more : Checks P s q) : Checks P s (Tree.reserve t q) := by
  refine alloc (barWarp (read ?_ (fun _ _ => meeting ?_ (fun _ _ => more))))
  · intro fp h
    obtain rfl := List.mem_singleton.mp h
    exact Clean.handle
  · intro u v
    split <;> simp [Stages,Clean,Safe,sm]

private theorem publish {ws : List (Nat × MbCount)} (ok : ∀ w ∈ ws, 229376 ≤ w.1)
    (more : Checks P s q) : Checks P s (Tree.publish t pc ws q) := by
  apply elect
  split
  · induction ws with
    | nil => exact fence more
    | cons w ws ih =>
      refine same rfl ?_ (fun _ _ => ih fun _ h => ok _ (.tail _ h))
      rintro _ _ _ _ rfl
      exact ⟨⟨Stages.one (Clean.bank (ok w (.head _))),by simp,by simp⟩,rfl⟩
  · exact more

theorem prologue (more : Checks P s q) : Checks P s (Tree.prologue t q) := by
  refine shfl (shfl ?_)
  unfold Tree.prepare
  split
  · exact reserve (bar more)
  split
  · exact publish (by decide) (bar more)
  split
  · exact publish (by decide) (bar more)
  · exact bar more

end Checks
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Checks.prologue
