import Kernels.MoeDispatch.Send.Visit

/-! # Every action of a dispatch path has a site -/

namespace Lachesis.Dispatch.Send.Plan
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u i : Nat} {rc : Record}
    (p : Plan P j r n z u) (hn : n ≠ 0) (hu : u < 8)

include hn in
theorem find_input
    (h : (i,rc) ∈ preload (S:=S) t.1 C (p.a.sourceAt (rowAt t.1.val n) u (C.slots j))
      j r z u p.a.inputs) :
    p.Visit i rc := by
  have hd := plane_lt u
  simp only [preload] at h
  split at h
  · contradiction
  rename_i live
  rcases List.mem_append.mp h with h|h
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .param
    · exact .param
    exact .get (k:=0) hn hd ⟨rfl,live,.inl rfl⟩
  split at h
  · contradiction
  rename_i more
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact .get (k:=1) hn hd ⟨rfl,live,.inr ⟨rfl,more⟩⟩

include hn in
theorem find_copy
    (h : (i,rc) ∈ fan (S:=S) t p.gate u p.a.inputs p.a.ptr) :
    p.Visit i rc := by
  unfold fan at h
  split at h
  · contradiction
  rename_i live
  have hd := plane_lt u
  have hv : Owns (plane u) u 0 := ⟨rfl,live,.inl rfl⟩
  obtain ⟨a,ha,h⟩ := (Loop.mem ..).mp h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .dest hn hd hv ha
  split at h
  · contradiction
  rename_i go
  rcases List.mem_append.mp h with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .put hn hd hv ha go
  split at h
  · contradiction
  rename_i more
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
  exact .put (k:=1) hn hd ⟨rfl,live,.inr ⟨rfl,more⟩⟩ ha go

include hn hu in
theorem find_cell
    (h : (i,rc) ∈ cells (S:=S) t C (p.a.lane.cellsAt (rowAt t.1.val n) u)
      j r (p.a.lane.peer u) (p.a.lane.ticket u) u) :
    p.Visit i rc := by
  have pub := fun d (hd : d < 4) => Visit.publish (p:=p) hn hu hd
  unfold cells at h
  by_cases yes : p.occupied
  · rw [ite_eq_left (show p.a.lane.ticket u % 2^32 < C.slots j from yes)] at h
    simp only [cellStep,cellValue,yes,↓reduceIte] at pub
    simp only [liveCells,cellFields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Prod.mk.injEq] at h
    rcases h with (((((((a|a)|a)|(a|a))|a)|(a|a))|a)|(a|a))|a <;>
      obtain ⟨rfl,rfl⟩ := a <;> first
        | exact .param
        | exact pub 0 (by decide)
        | exact pub 1 (by decide)
        | exact pub 2 (by decide)
        | exact pub 3 (by decide)
  · rw [ite_eq_right (show ¬p.a.lane.ticket u % 2^32 < C.slots j from yes)] at h
    simp only [cellStep,cellValue,yes,↓reduceIte] at pub
    simp only [nullCells,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a
    · exact pub 0 (by decide)
    · exact pub 1 (by decide)
    · exact pub 2 (by decide)
    · exact pub 3 (by decide)

include hn hu in
theorem find_map
    (h : (i,rc) ∈ p.a.lane.publishAt (S:=S) t C (rowAt t.1.val n) j r z u) :
    p.Visit i rc := by
  rw [Lane.publishAt,List.mem_append,List.mem_append] at h
  rcases h with (h|h)|h
  · unfold allocation at h
    split at h
    next won =>
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact .param
      · exact .add hn hu won
    next => contradiction
  · simp only [maps,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with a|a|a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a
    · exact .param
    · exact .q hn hu
    · exact .param
    · exact .y hn hu
    · exact .scratchQ hn hu
    · exact .scratchY hn hu
  exact p.find_cell hn hu h

include hn in
theorem find_row
    (h : (i,rc) ∈ p.a.lane.records (S:=S) t C (rowAt t.1.val n) j r z u) :
    p.Visit i rc := by
  unfold Lane.records at h
  split at h
  next warp =>
    rw [List.mem_append,List.mem_append] at h
    rcases h with (h|h)|h
    · unfold idRead at h
      split at h
      next small =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact .id hn small
      next => contradiction
    · simp only [ballots,sampleBit,List.mem_append,List.mem_singleton,Prod.mk.injEq] at h
      rcases h with ((a|a)|a)|a <;> obtain ⟨rfl,rfl⟩ := a
      · exact .vote (m:=0) hn warp (by decide)
      · exact .vote (m:=1) hn warp (by decide)
      · exact .vote (m:=2) hn warp (by decide)
      · exact .vote (m:=3) hn warp (by decide)
    · split at h
      next small => exact p.find_map hn small h
      next => contradiction
  next => contradiction

theorem find (h : (i,rc) ∈ p.records) : p.Visit i rc := by
  simp only [records,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · unfold admission at h
    split at h
    · contradiction
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .start
  · rcases List.mem_append.mp h with h|h
    · simp only [arguments,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with a|a|a|a|a|a|a <;> obtain ⟨rfl,rfl⟩ := a <;> exact .arg (by decide)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact .grid
  · unfold Batch.records at h
    split at h
    · contradiction
    next hn =>
      simp only [List.mem_append,List.mem_singleton,Prod.mk.injEq] at h
      rcases h with ((((h|h)|h)|⟨rfl,rfl⟩)|h)|⟨rfl,rfl⟩
      · exact p.find_row hn h
      · simp only [widthReads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact .pair
      · exact p.find_input hn h
      · exact .ready hn
      · exact p.find_copy hn h
      · exact .copied hn
  exact .finish h

end Lachesis.Dispatch.Send.Plan
#print axioms Lachesis.Dispatch.Send.Plan.find
