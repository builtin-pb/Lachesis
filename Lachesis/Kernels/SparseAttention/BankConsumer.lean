import Kernels.SparseAttention.BankRow

/-! # Decoding a consumer's waits and releases -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {x : Point} {j seat : Nat}

theorem ofReply (hr : Shield.Reader t) (e : CLC.chair t = seat)
    (h : x ∈ reply k seat z) : Pulse t z x := by
  subst seat
  simp only [reply,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .response hr
  exact .ack hr

theorem tailIndex (k : KLaunch) (z : Job) :
    ∃ j < tiles k z.r, z.endTile k = z.I+j+1 ∧ j+1 = tiles k z.r := by
  have := two_le_tiles k z.r
  unfold Job.endTile
  exact ⟨tiles k z.r-1,by omega,by omega,by omega⟩

private theorem before (hw : wp t < 4) (hj : j < tiles k z.r)
    (tick : x.kind.op ≠ none)
    (h : x ∈ beforeScale t (z.I+j) j ++ [afterScale t (z.I+j)]) : Pulse t z x := by
  rcases List.mem_append.mp h with h|h
  · rw [beforeScale] at h
    rcases List.mem_append.mp h with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact (tick rfl).elim | exact .scores hw hj | exact .mask hw hj |
          exact .scored hw hj | exact .masked hw hj
    · split at h
      · contradiction
      rename_i ne
      obtain rfl := List.mem_singleton.mp h
      have hx := Pulse.received (z := z) (j := j-1) hw (by omega)
      rw [Job.receive,ite_eq_right (by omega),show z.I+(j-1)+1 = z.I+j by omega,
         show z.I+(j-1) = z.I+j-1 by omega] at hx
      exact hx
  · obtain rfl := List.mem_singleton.mp h
    exact .pFull hw hj

theorem ofSoft (hw : wp t < 4) (tick : x.kind.op ≠ none)
    (h : x ∈ row t z) : Pulse t z x := by
  simp only [row,hw,↓reduceIte,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
  rcases h with ((rfl|h)|rfl|rfl)|h
  · exact .drain hw
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    exact before hw (List.mem_range.mp hj) tick h
  · exact .finished hw
  · obtain ⟨j,hj,he,hj'⟩ := tailIndex k z
    have hx := Pulse.received (z := z) hw hj
    rw [Job.receive,ite_eq_left hj',← he,show z.I+j = z.endTile k-1 by omega] at hx
    exact hx
  · exact ofReply (.inl (by omega)) (by rw [CLC.chair,ite_eq_left (by omega)]) h

theorem ofMasks (hw : wp t = 9) (hl : ln t < 8)
    (h : x ∈ masks k (ln t) z) : Pulse t z x := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    simp only [mask,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .maskFree hw hl (List.mem_range.mp hj)
    · exact .maskFull hw hl (List.mem_range.mp hj)
  · exact ofReply (.inr (.inr (.inl ⟨hw,hl.le⟩))) (by simp [CLC.chair,hw]) h

theorem ofScheduler (hw : wp t = 9) (hl : ln t = 8)
    (h : x ∈ scheduler k z) : Pulse t z x := by
  simp only [scheduler,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (rfl|rfl|rfl)|h
  · exact .accept hw hl
  · exact .issue hw hl
  · exact .announce hw hl
  · exact ofReply (.inr (.inr (.inl ⟨hw,hl.le⟩))) (by simp [CLC.chair,hw,hl]) h

theorem ofRotary (hw : 10 ≤ wp t) (hb : wp t < 12)
    (h : x ∈ rotaries k (t.2.val-320) z) : Pulse t z x := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
    simp only [rotary,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at h
    rcases h with (rfl|h)|rfl
    · exact .rotaryFree hw (List.mem_range.mp hj)
    · split at h
      · rename_i he
        subst j
        obtain rfl := List.mem_singleton.mp h
        exact .rotaryStart hw
      · contradiction
    · exact .rotaryFull hw (List.mem_range.mp hj)
  · exact ofReply (.inr (.inr (.inr ⟨hw,hb⟩))) (by unfold CLC.chair; split_ifs <;> omega) h

end Lachesis.SparseAttention.Progress
