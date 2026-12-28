import Kernels.SpeculativeTree.FineSlot

/-! # Only the sentinel write reaches the index before the fine scan -/

namespace Lachesis.SpeculativeTree.Fine.Check
open Front CoarseStage
open FinalShared (dynName)
variable {S : Launches} {x : Batch} {t : S.Thread} {i j s : Nat} {r : Record}
  {d : CoarseStage.Trace}

private theorem setup_false (hr : (i,r) ∈ setup x t) (h : Check t r) : False := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · split at hr
        · cases hr
        cases List.mem_singleton.mp hr
        have h := h rfl (by simp [Chunk.Raw.Local,startWait])
        simp [IndexWrite,startWait] at h
      · exact arguments hr h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · have h := h rfl (by simp [Chunk.Raw.Local])
      simp [IndexWrite] at h
    all_goals exact read h
  · split at hr
    · simp only [List.mem_append,copyPair,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ((⟨_,rfl⟩ | ⟨_,rfl⟩) | (⟨_,rfl⟩ | ⟨_,rfl⟩)) | (⟨_,rfl⟩ | ⟨_,rfl⟩)
      · exact read h
      · exact plane h
      · exact read h
      · exact plane h
      · exact read h
      · exact plane h
    cases hr

private theorem total_false (fit : d.Fits x t) (ht : t.2.2.val = 0) (hr : (i,r) ∈ d.total)
    (h : Check t r) : False := by
  have hm : r ∈ d.total.map Prod.snd := List.mem_map_of_mem hr
  rw [fit.gathered ht] at hm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  exact read h

private theorem scan_false (fit : d.Fits x t) (ht : t.2.2.val = 0) (hr : (i,r) ∈ d.scan)
    (h : Check t r) : False := by
  have hm : r ∈ d.scan.map Prod.snd := List.mem_map_of_mem hr
  rw [fit.visited ht] at hm
  rcases List.mem_append.mp hm with hm|hm
  · obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact read h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  exact read h

theorem coarse (fit : d.Fits x t) (hr : (i,r) ∈ d.events x t) (h : Check t r) :
    t.2.2.val = 0 ∧ i = d.second-4 ∧
      r = writeVec (AllReduce.sharedVec t.1.val t.2.1.val dynName 2048 4 2) .weak 4
        [x.vocab,best x t.2.1.val (limit x t.2.1.val)] := by
  unfold CoarseStage.Trace.events at hr
  dsimp only at hr
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact (setup_false hr h).elim
      · cases List.mem_singleton.mp hr
        exact (barrier h).elim
    split at hr
    next ht =>
      rcases List.mem_append.mp hr with hr|hr
      · rcases List.mem_append.mp hr with hr|hr
        · rcases List.mem_append.mp hr with hr|hr
          · rcases List.mem_append.mp hr with hr|hr
            · exact (total_false fit ht hr h).elim
            · exact (arguments hr h).elim
          · cases List.mem_singleton.mp hr
            exact (read h).elim
        exact (scan_false fit ht hr h).elim
      simp only [posted,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with h0|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
      · exact ⟨ht,h0⟩
      all_goals exact (scalar h).elim
    cases hr
  cases List.mem_singleton.mp hr
  exact (barrier h).elim

end Lachesis.SpeculativeTree.Fine.Check
