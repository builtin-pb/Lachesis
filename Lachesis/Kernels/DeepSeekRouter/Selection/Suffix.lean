import Kernels.DeepSeekRouter.Selection.Sheet
import Kernels.DeepSeekRouter.Touches

/-! # Only the offset array is touched in shared memory after the loop -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {t : S.Thread}
    {s : Sheet} {d : Contribution} {j i stage : Nat} {r : Record} {z : Suffix}
    {a : Access Location Empty .thread} {l : Location} {allow : Record → Prop}

private theorem global_store (H : History g S A B) {e : H.E} {x idx val}
    (ev : H.X.ev e = .own t (t,i) stage (.acc a))
    (hit : H.X.In e l) (occ : AllReduce.Record.Has (writeAt t A.ℓ x idx val) stage (.acc a))
    (bound : 4*idx+4 ≤ x.bytes g A.ℓ) (late : 10 < i) :
    stage = 0 ∧ Memory t A.ℓ d s j i a (H.X.space l) := by
  obtain ⟨zero,rfl⟩ := one_access occ
  rw [In,H.array_fp bound ev] at hit
  rw [Producer.global_of_mem H hit]
  exact ⟨zero,.store _ _ _ _ late⟩

theorem suffix_memory (H : History g S A B) {e : H.E} (ht : t.1.val = 1)
    (ev : H.X.ev e = .own t (t,i) stage (.acc a)) (no : a.op.obj = false)
    (hit : H.X.In e l) (occ : AllReduce.Record.Has r stage (.acc a))
    (h : (i,r) ∈ z.events t A.ℓ d s j) (good : z.Good t A.ℓ d allow) (late : 10 < i) :
    stage = 0 ∧ Memory t A.ℓ d s j i a (H.X.space l) := by
  simp only [Suffix.events,List.mem_append,readyOffsets,done,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with (((h|h)|h)|h)|h
  · obtain ⟨rfl,rfl⟩ := h
    obtain ⟨zero,rfl⟩ := one_access occ
    rw [in_shared H ev hit]
    exact ⟨zero,.offset⟩
  · unfold counters at h
    split at h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact (ballot_only no occ).elim
      split at h
      · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact global_store H ev hit occ (Nat.le_refl 4) late
      contradiction
    contradiction
  · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (barrier_only no occ).elim
    exact (wait_only no occ).elim
  · unfold routed at h
    split at h
    · rename_i active
      rcases List.mem_append.mp h with h|h
      · unfold offsetRead at h
        split at h
        · rename_i valid
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
          obtain ⟨zero,rfl⟩ := one_access occ
          rw [in_shared H ev hit]
          exact ⟨zero,.lookup _ active valid⟩
        contradiction
      rcases List.mem_append.mp h with h|h
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact global_store H ev hit occ (by change 4*slot t+4 ≤ 4*(8*rows A.ℓ);omega) late
      split at h
      · rename_i valid
        obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact tile_memory H ht ev no hit occ (good active valid).2.1 late
      contradiction
    contradiction
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact (barrier_only no occ).elim
  all_goals cases occ.singleton.2

#print axioms tile_memory
#print axioms sheet_memory
#print axioms suffix_memory
end Lachesis.Router.Cluster
