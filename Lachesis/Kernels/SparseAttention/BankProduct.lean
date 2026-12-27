import Kernels.SparseAttention.BankLoader

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {x : Point} {j h : Nat}

private theorem ofQuery (hw : Issuer t) (h : x ∈ query z.p z.I) : Pulse t z x := by
  simp only [query,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((rfl|rfl)|h)|(rfl|rfl|rfl|rfl|rfl|rfl)
  · exact .rope1 hw
  · exact .rope2 hw
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact .qLoad hw (List.mem_range.mp hj)
  · exact .ropeAnn hw
  · exact .ropeReady hw
  · exact .ropeDone hw
  · exact .qAnn hw
  · exact .qReady hw
  · exact .qDone hw

private theorem ofScore (hw : Issuer t) (hj : j < tiles k z.r)
    (h : x ∈ score z.p (z.I+j) j) : Pulse t z x := by
  simp only [score,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((rfl|rfl|rfl)|h)|(rfl|rfl|rfl|rfl|rfl)
  · exact .scoreFree hw hj
  · exact .rotaryReady hw hj
  · exact .rotaryDone hw hj
  · split at h
    · rename_i e
      subst j
      obtain rfl := List.mem_singleton.mp h
      exact .qStart hw
    · contradiction
  · exact .mainAnn hw hj (by decide : 0 < 2)
  · exact .mainReady hw hj (by decide : 0 < 2)
  · exact .mainAnn hw hj (by decide : 1 < 2)
  · exact .mainReady hw hj (by decide : 1 < 2)
  · exact .scoreFull hw hj

private theorem ofProduct (hw : Issuer t) (hj : j < tiles k z.r)
    (h : x ∈ product (z.I+j) (z.pv k j)) : Pulse t z x := by
  simp only [product,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .pReady hw hj
  · exact .pvDone hw hj

theorem ofIssuer (hw : Issuer t) (h : x ∈ issuer k z) : Pulse t z x := by
  simp only [issuer,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact ofQuery hw h
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    replace hj := List.mem_range.mp hj
    rcases List.mem_append.mp h with h|h
    · exact ofScore hw hj h
    · split at h
      · contradiction
      · rename_i ne
        refine ofProduct (j := j-1) hw (by omega) ?_
        rw [Job.pv,ite_eq_right (by omega),show z.I+(j-1)+1 = z.I+j by omega,
          show z.I+(j-1) = z.I+j-1 by omega]
        exact h
  · obtain ⟨j,hj,e,ej⟩ := tailIndex k z
    refine ofProduct hw hj ?_
    rw [Job.pv,ite_eq_left ej,← e,show z.I+j = z.endTile k-1 by omega]
    exact h
  · exact ofReply (.inr (.inl hw)) (by simp [CLC.chair,hw.1]) h

theorem ofRow (hb : wp t < 12) (tick : x.kind.op ≠ none)
    (mem : x ∈ row t z) : Pulse t z x := by
  by_cases hs : wp t < 4
  · exact ofSoft hs tick mem
  rw [row,ite_eq_right hs,other] at mem
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at mem
  split at mem
  · rename_i hi
    rcases List.mem_cons.mp mem with rfl|h
    · exact (tick rfl).elim
    · exact ofGather (by omega) hi tick h
  split at mem
  · rename_i hw
    split at mem
    · exact ofMasks hw (by assumption) mem
    split at mem
    · exact ofScheduler hw (by assumption) mem
    · contradiction
  split at mem
  · rename_i hw
    rcases List.mem_cons.mp mem with rfl|h
    · exact (tick rfl).elim
    split at h
    · exact ofIssuer ⟨hw,by assumption⟩ h
    · contradiction
  · exact ofRotary (by omega) hb mem

theorem pulse {d : KDecoded} {H : History k d} {rank : Nat} {op : MbOp}
    (h : ⟨rank,.tick op⟩ ∈ itinerary H t) :
    ∃ z ∈ work k H.runs t.1, Pulse t z ⟨rank,.tick op⟩ := by
  obtain ⟨z,hz,mem⟩ := inRow.mp h
  exact ⟨z,hz,ofRow (H.setup.warp t) (by intro e; cases e) mem⟩

end Lachesis.SparseAttention.Progress
