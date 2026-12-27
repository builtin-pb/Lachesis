import Kernels.SparseAttention.BankConsumer

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {x : Point} {j h : Nat}

private theorem creditAt (hw : Gatherer t) (hj : j < tiles k z.r) (hh : h < 2)
    (mem : x ∈ credit k (wp t-4) z.r j (z.I+j) h) : Pulse t z x := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact .box hw hj hh (List.mem_range.mp hv)

private theorem gathering (hw : Gatherer t) (hj : j < tiles k z.r)
    (mem : x ∈ gather k (wp t-4) z.r z.p (z.I+j) j) : Pulse t z x := by
  simp only [gather,List.mem_append,List.mem_cons] at mem
  rcases mem with (mem|rfl|h)|h
  · split at mem
    · rename_i eq
      subst j
      obtain rfl := List.mem_singleton.mp mem
      have q := Pulse.storeFree (z := z) hw
      rw [ite_eq_right (by omega)] at q
      exact q
    · split at mem
      · rename_i eq
        subst j
        obtain rfl := List.mem_singleton.mp mem
        exact .qFree hw
      · contradiction
  · exact .mainFree hw hj
  · exact creditAt hw hj (by decide : 0 < 2) h
  · exact creditAt hw hj (by decide : 1 < 2) h

theorem ofGather (lo : 4 ≤ wp t) (hi : wp t < 8) (tick : x.kind.op ≠ none)
    (mem : x ∈ gathers t z) : Pulse t z x := by
  simp only [gathers,List.mem_cons,List.mem_append] at mem
  rcases mem with (rfl|mem)|rfl|h
  · exact (tick rfl).elim
  · split at mem
    · rename_i he
      have hw : Gatherer t := ⟨lo,hi,he⟩
      simp only [electedGather,List.mem_append,List.mem_singleton] at mem
      rcases mem with (mem|mem)|rfl
      · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp mem
        exact gathering hw (List.mem_range.mp hj) hm
      · split at mem
        · rename_i eq
          obtain rfl := List.mem_singleton.mp mem
          simpa only [Job.endTile,eq,↓reduceIte] using Pulse.storeFree (z := z) hw
        · contradiction
      · exact .finish hw
    · contradiction
  · exact (tick rfl).elim
  · exact ofReply (.inl hi) (by simp [CLC.chair,hi]) h

end Lachesis.SparseAttention.Progress
