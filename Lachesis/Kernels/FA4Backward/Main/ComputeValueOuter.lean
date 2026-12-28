import Kernels.FA4Backward.Main.ComputeValueCompute

/-! # Transfer ordinals in both epilogues -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Load Pulse

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {t : S.Thread} {i n k d pc j : Nat} {x : Grad}

namespace Skip

theorem syncs : ∀ y ∈ Final.syncActs t pc, Skip t y :=
  cons fence (one bar)

theorem issue : ∀ y ∈ Final.issue D t pc x j, Skip t y := by
  dsimp only [Final.issue]
  have off : ∀ y ∈ picked D t pc [Final.reduce D t x j], Skip t y :=
    chosen (one reduce)
  refine optional ?_
  split
  · exact append off (cons commit (one wait))
  exact off

theorem ready : ∀ y ∈ Final.ready t i, Skip t y :=
  append (cons poll (one fence)) (optional (cons poll (one fence)))

theorem writes : ∀ y ∈ Final.writes t x, Skip t y := by
  intro y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact store4

theorem strips : ∀ y ∈ Reduce.strips D t i 0 8, Skip t y := by
  intro y hy
  obtain ⟨j,_,hit⟩ := List.mem_flatMap.mp hy
  suffices ∀ b ∈ Reduce.strip D t i j, Skip t b from this y hit
  unfold Reduce.strip Reduce.writes4 Reduce.issueActs
  exact append (append (cons store4 (cons store4 (cons fence (one bar))))
      (optional (append (chosen (one reduce)) (cons commit (cons wait (one fence))))))
    (one bar)

end Skip

namespace Search

theorem burst (hw : 4 ≤ warp t ∧ warp t < 12)
    (hx : x = .k ∨ x = .v) (hj : j < 2)
    (eq : n = (statBook D t).baseAt (work D t)+Final.atBurst D t x j) :
    Search t (Location D t) n (Final.burst t pc x j) := by
  subst n
  unfold Final.burst
  exact cons (.inr (.final hw hx hj)) (cons (.inl Skip.tcWait) (plain Skip.writes))

open Skip in
theorem epilogue (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Search t (Location D t) ((statBook D t).baseAt (work D t)) (Final.program D t) := by
  unfold Final.program Final.path
  refine join ?_ (plain (one Skip.exit))
  refine join (join (join (join (join (join (join (join ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact plain (append (chosen (one Skip.signal)) ready)
  · exact burst hw (by decide) (by decide) rfl
  · exact plain (append (append syncs issue) syncs)
  · refine burst hw (by decide) (by decide) ?_
    simp [Final.atBurst,Nat.add_assoc]
  · exact plain (append (append syncs issue) (append (Skip.cons Skip.bar (Skip.one Skip.warpBarrier)) ready))
  · refine burst hw (by decide) (by decide) ?_
    simp [Final.atBurst,Nat.add_assoc]
  · exact plain (append (append syncs issue) syncs)
  · refine burst hw (by decide) (by decide) ?_
    simp [Final.atBurst,Nat.add_assoc]
  exact plain (append (append syncs issue) (append (append (Skip.cons Skip.bar (Skip.one Skip.warpBarrier)) (one fence)) (one bar)))

theorem compute (D : Setup S) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Search t (Location D t) (Load.lead D t).length (Compute.program D t) := by
  unfold Compute.program
  refine join (plain (Skip.cons Skip.bar (Skip.cons Skip.broadcast (Skip.one Skip.broadcast))))
    (join ?_ ?_)
  have page := loop (b:=statBook D t) (k:=work D t) fun _ hi => iteration hw hi
  simpa only [statBook,List.length_append,Book.page,Compute.iterations] using page
  simpa only [statBook,List.length_append,Book.baseAt,Book.page,Compute.iterations] using
    (epilogue D hw)

theorem query (hw : warp t < 4) (hi : i < work D t) :
    Search t (Location D t) ((reduceBook D t).baseAt i) (Reduce.iteration D t i) := by
  unfold Reduce.iteration Reduce.loadActs
  refine join (join ?_ ?_) (plain Skip.strips)
  · exact cons (.inl Skip.poll) (cons (.inl Skip.fence)
      (cons (.inr (.query (k:=0) hw hi (by decide)))
        (cons (.inr (.query (k:=1) hw hi (by decide))) empty)))
  exact plain (Skip.cons Skip.tcWait (Skip.cons Skip.fence (Skip.cons Skip.warpBarrier
    (Skip.cons Skip.fence (Skip.cons Skip.fence (Skip.chosen (Skip.one Skip.signal)))))))

theorem reduce (D : Setup S) (hw : warp t < 4) :
    Search t (Location D t) (Load.lead D t).length (Reduce.program D t) := by
  unfold Reduce.program
  refine join (plain (Skip.cons Skip.bar (Skip.cons Skip.broadcast (Skip.one Skip.broadcast))))
    (join ?_ (plain (Skip.append (Skip.optional (Skip.one Skip.wait))
      (Skip.cons Skip.bar (Skip.cons Skip.wait (Skip.cons Skip.bar (Skip.one Skip.exit)))))))
  have page := loop (b:=reduceBook D t) (k:=work D t) fun _ hi => query hw hi
  simpa only [reduceBook,List.length_append,Book.page,Reduce.iterations] using page

end Search
end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.Search.reduce
#print axioms Lachesis.Backward.Main.Tensor.Search.compute
