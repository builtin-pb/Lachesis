import Kernels.SpeculativeTree.FineSlot

/-! # Shared scan words and exchange bytes do not overwrite the minimum -/

namespace Lachesis.SpeculativeTree.Fine.Check
open Front
variable {S : Launches} {x : Batch} {t : S.Thread} {i j c y : Nat} {r : Record}
  {d : Reduction} {v : Told}

private theorem reduction (hu : t.2.2.val < 1024) (hr : (i,r) ∈ d.events x t c j)
    (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp hr
      cases eq
      exact ballot h
    exact publish hu hr h
  cases List.mem_singleton.mp hr
  exact barrier h

private theorem vector_not (hr : (i,r) ∈ vectorEvents x t c j) (h : Check t r) : False := by
  unfold vectorEvents at hr
  dsimp only at hr
  split at hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact arguments hr h
      · cases List.mem_singleton.mp hr
        exact vector h
    split at hr
    · cases hr
    rcases List.mem_append.mp hr with hr|hr
    · exact arguments hr h
    · cases List.mem_singleton.mp hr
      exact vector h
  cases hr

private theorem front_not (hu : t.2.2.val < 1024) (hr : (i,r) ∈ frontEvents x t c y j d)
    (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · cases List.mem_singleton.mp hr
        exact read h
      exact vector_not hr h
    simp only [scalarEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> exact read h
  exact reduction hu hr h

private theorem total_not (hr : (i,r) ∈ totalEvents x t c j v) (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact gather hr h
      cases List.mem_singleton.mp hr
      have := h.shared
      omega
    cases hr
  cases List.mem_singleton.mp hr
  exact barrier h

private theorem lane_not {a : LaneScan} (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ a.events x t c j) (h : Check t r) : False := by
  simp only [LaneScan.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at hr
  rcases hr with ((hr|⟨_,rfl⟩)|hr)|(⟨_,rfl⟩|⟨_,rfl⟩)
  · exact series hr h
  · exact ballot h
  · exact series hr h
  · have := h.shared
    omega
  exact barrier h

private theorem warp_not {a : WarpScan} (hr : (i,r) ∈ a.events x t c j)
    (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at hr
      rcases hr with ((⟨_,rfl⟩|hr)|hr)|⟨_,rfl⟩
      · exact read h
      · exact series hr h
      · exact series hr h
      have := h.shared
      omega
    cases hr
  cases List.mem_singleton.mp hr
  exact barrier h

private theorem flag_not (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ flagEvents x t c j v) (h : Check t r) : False := by
  simp only [flagEvents,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
  rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩
  · have h := h rfl (by simp [Chunk.Raw.Local,Chunk.Raw.internal,flagWrite,byte,
      AllReduce.sharedBytes,Vars.spaceOf])
    obtain ⟨st,hs,a,ha,_,k,b,o,hl,_,hm⟩ := h
    cases List.mem_singleton.mp hs
    cases List.mem_singleton.mp ha
    obtain ⟨l,h1,eq⟩ := List.mem_map.mp hm
    have := List.mem_range.mp h1
    simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq] at eq
    omega
  exact barrier h

private theorem edge_not (hr : (i,r) ∈ edgeEvents x t c j v) (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · split at hr
    · cases hr
    cases List.mem_singleton.mp hr
    exact read h
  cases List.mem_singleton.mp hr
  exact barrier h

theorem beforeMin {a : Detail} {p : Plan} (hu : t.2.2.val < 1024)
    (hr : (i,r) ∈ (a.beforeMin p x t c y).events) (h : Check t r) :
    (i,r) ∈ p.events := by
  simp only [Detail.beforeMin,compared,scanned,reduced,Plan.mem_add] at hr
  rcases hr with (((((((hr|⟨_,hr,_⟩)|⟨_,hr,_⟩)|⟨_,hr,_⟩)|⟨_,hr,_⟩)|⟨_,hr,_⟩)|⟨_,hr,_⟩)|⟨_,hr,_⟩)|⟨_,hr,_⟩
  · exact hr
  · exact (front_not hu hr h).elim
  · exact (total_not hr h).elim
  · cases List.mem_singleton.mp hr
    exact (read h).elim
  · exact (lane_not hu hr h).elim
  · exact (warp_not hr h).elim
  · cases List.mem_singleton.mp hr
    exact (read h).elim
  · exact (flag_not hu hr h).elim
  exact (edge_not hr h).elim

end Lachesis.SpeculativeTree.Fine.Check
