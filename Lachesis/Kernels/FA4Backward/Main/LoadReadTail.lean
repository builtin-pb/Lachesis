import Kernels.FA4Backward.Main.LoadReadOff

/-! # Other warp paths do not use the loader words -/

namespace Lachesis.Backward.Main.Off
open Front Setup

set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t : S.Thread} {ps : List Nat}
  {i j pc p : Nat} {x : Grad}

theorem relay (a : 344 ∉ ps) (b : 352 ∉ ps) (r : 104 ∉ ps) (w : 336 ∉ ps) :
    ∀ y ∈ Relay.program D t, Off ps t y := by
  intro y hy
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hy
  suffices ∀ y ∈ Relay.step D t m, Off ps t y from this y h
  unfold Relay.step Relay.notifyPeer
  exact cons (.poll a) (append (append (append (chosen (cons .fence (one (.signal b))))
    (optional (chosen (one (.signal r))))) (one (.poll w)))
    (optional (chosen (cons .fence (one (.signal r))))))

theorem reduceStrip : ∀ y ∈ Reduce.strip D t i j, Off ps t y := by
  unfold Reduce.strip Reduce.writes4 Reduce.issueActs Reduce.copy
  refine append (append ?_ ?_) (one .bar)
  · exact cons .store4 (cons .store4 (cons .fence (one .bar)))
  exact optional (append (chosen (one .reduce)) (cons .commit (cons .wait (one .fence))))

theorem reduction (a : 144 ∉ ps) (b : 152 ∉ ps) :
    ∀ y ∈ Reduce.program D t, Off ps t y := by
  unfold Reduce.program Reduce.trailer
  refine append (cons .bar (cons .broadcast (one .broadcast)))
    (append ?_ (append (optional (one .wait)) (cons .bar (cons .wait (cons .bar (one .exit))))))
  intro y hy
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hy
  suffices ∀ y ∈ Reduce.iteration D t m, Off ps t y from this y h
  unfold Reduce.iteration Reduce.loadActs Issuer.waitAt Reduce.retire Reduce.release
  refine append (append (cons (.poll a) (cons .fence (cons .tcLoad (one .tcLoad))))
    (cons .tcWait (cons .fence (cons .warpBarrier (cons .fence
      (cons .fence (chosen (one (.signal b))))))))) ?_
  intro z hz
  obtain ⟨j,_,sel⟩ := List.mem_flatMap.mp hz
  exact reduceStrip (j:=j) z sel

theorem burst : ∀ y ∈ Final.burst t pc x j, Off ps t y := by
  unfold Final.burst
  refine cons .tcLoad (cons .tcWait ?_)
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .store4

theorem issue : ∀ y ∈ Final.issue D t pc x j, Off ps t y := by
  dsimp only [Final.issue]
  have plain : ∀ a ∈ picked D t pc [Final.reduce D t x j], Off ps t a :=
    chosen (one .reduce)
  refine optional ?_
  split
  · exact append plain (cons .commit (one .wait))
  exact plain

theorem ready (sep : p ∉ ps) (free : 328 ∉ ps) : ∀ a ∈ Final.ready t p, Off ps t a :=
  append (cons (.poll sep) (one .fence)) (optional (cons (.poll free) (one .fence)))

theorem sync : ∀ a ∈ Final.syncActs t pc, Off ps t a :=
  cons .fence (one .bar)

theorem finish : ∀ a ∈ Final.finishStrip t pc, Off ps t a :=
  cons .bar (one .warpBarrier)

theorem epilogue (a : 96 ∉ ps) (b : 112 ∉ ps) (d : 120 ∉ ps) (free : 328 ∉ ps) :
    ∀ y ∈ Final.program D t, Off ps t y := by
  unfold Final.program Final.path Final.opening Final.release Final.k1
  refine append (append ?_ (append (append sync issue) (append (append finish (one .fence)) (one .bar)))) (one .exit)
  refine append (append (append ?_ burst) ?_) burst
  · refine append (append (append (append (append (chosen (one (.signal a))) (ready b free))
      burst) ?_) burst) ?_
    · exact append (append sync issue) sync
    exact append (append sync issue) (append finish (ready d free))
  exact append (append sync issue) sync

end Lachesis.Backward.Main.Off
#print axioms Lachesis.Backward.Main.Off.epilogue
#print axioms Lachesis.Backward.Main.Off.reduction
