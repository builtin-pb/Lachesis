import Kernels.SpeculativeTree.ChunkSlotUse

/-! # Stores before the coarse and fine searches -/
namespace Lachesis.SpeculativeTree.Fine.Sends
open Front CoarseStage
open FinalShared (dynName)
variable {S : Launches} {x : Batch} {t : S.Thread} {i j s y : Nat} {r : Record}
  {d : CoarseStage.Trace} {a : Access Location Empty .thread}

private theorem pair (fit : d.Fits x t) (hc : t.2.2.val < x.chunks)
    (hs : s < 3) (hj : j < 65) (hr : (i,r) ∈ copyPair x t s j) (h : Sends r a) :
    Stamped x t y (coarsePlan d x t) i a := by
  simp only [copyPair,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
  rcases hr with ⟨_,rfl⟩|⟨rfl,rfl⟩
  · exact h.read.elim
  exact .plain (Window.copy fit hc hj) (.copy hs hc) h.one

private theorem setup_cases (fit : d.Fits x t) (hr : (i,r) ∈ setup x t) (h : Sends r a) :
    Stamped x t y (coarsePlan d x t) i a := by
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · split at hr
        · cases hr
        cases List.mem_singleton.mp hr
        have := h.mem
        simp [startWait] at this
      · exact (arguments hr h).elim
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
    rcases hr with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · have := h.mem; simp at this
    all_goals exact h.read.elim
  split at hr
  next hc =>
    rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact pair fit hc (by decide : 0 < 3) (by decide : 57 < 65) hr h
      · exact pair fit hc (by decide : 1 < 3) (by decide : 61 < 65) hr h
    · exact pair fit hc (by decide : 2 < 3) (by decide : 64 < 65) hr h
  cases hr

private theorem seed (fit : d.Fits x t) (ht : t.2.2.val = 0)
    (hv : x.vocab ≤ 2097152)
    (h : Sends (writeVec (AllReduce.sharedVec t.1.val t.2.1.val dynName 2048 4 2) .weak 4
      [x.vocab,best x t.2.1.val (limit x t.2.1.val)]) a) :
    Stamped x t y (coarsePlan d x t) (d.second-4) a := by
  let z := best x t.2.1.val (limit x t.2.1.val)
  have hv' : x.vocab < 2^32 := by omega
  have hz : z < 2^32 := by have := best_cases x t.2.1.val (limit x t.2.1.val); unfold z; omega
  have hm : Ev.acc a ∈
      [Ev.acc ⟨FinalShared.bytes t dynName 2048,.write .weak (x.vocab%2^32)⟩,
       Ev.acc ⟨FinalShared.bytes t dynName 2052,.write .weak (z%2^32)⟩] := h.mem
  rw [Nat.mod_eq_of_lt hv',Nat.mod_eq_of_lt hz] at hm
  simp only [List.mem_cons,List.not_mem_nil,or_false,Ev.acc.injEq] at hm
  have w := Window.publish fit ht (by decide : 0 < 4)
  rcases hm with hm | hm
  · exact .plain w .init hm
  · exact .plain w .previous hm

private theorem total_false (fit : d.Fits x t) (ht : t.2.2.val = 0) (hr : (i,r) ∈ d.total)
    (h : Sends r a) : False := by
  have hm : r ∈ d.total.map Prod.snd := List.mem_map_of_mem hr
  rw [fit.gathered ht] at hm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  exact read h

private theorem scan_false (fit : d.Fits x t) (ht : t.2.2.val = 0) (hr : (i,r) ∈ d.scan)
    (h : Sends r a) : False := by
  have hm : r ∈ d.scan.map Prod.snd := List.mem_map_of_mem hr
  rw [fit.visited ht] at hm
  rcases List.mem_append.mp hm with hm|hm
  · obtain ⟨_,_,ha⟩ := List.mem_flatMap.mp hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> exact read h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  exact read h

theorem coarse (fit : d.Fits x t) (hv : x.vocab ≤ 2097152)
    (hy : t.2.2.val = 0 → d.y = y) (hr : (i,r) ∈ d.events x t) (h : Sends r a) :
    Stamped x t y (coarsePlan d x t) i a := by
  unfold CoarseStage.Trace.events at hr
  dsimp only at hr
  rcases List.mem_append.mp hr with hr|hr
  · rcases List.mem_append.mp hr with hr|hr
    · rcases List.mem_append.mp hr with hr|hr
      · exact setup_cases fit hr h
      · cases List.mem_singleton.mp hr; exact h.barrier.elim
    split at hr
    next ht =>
      rcases List.mem_append.mp hr with hr|hr
      · rcases List.mem_append.mp hr with hr|hr
        · rcases List.mem_append.mp hr with hr|hr
          · rcases List.mem_append.mp hr with hr|hr
            · exact (total_false fit ht hr h).elim
            · exact (arguments hr h).elim
          cases List.mem_singleton.mp hr
          exact h.read.elim
        exact (scan_false fit ht hr h).elim
      simp only [posted,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact seed fit ht hv h
      · rw [←hy ht]; exact .plain (Window.publish fit ht (by decide : 1 < 4)) .scaled h.one
      · exact .plain (Window.publish fit ht (by decide : 2 < 4)) .aggregate h.one
      · exact .plain (Window.publish fit ht (by decide : 3 < 4)) .selected h.one
    cases hr
  cases List.mem_singleton.mp hr
  exact h.barrier.elim

end Lachesis.SpeculativeTree.Fine.Sends
