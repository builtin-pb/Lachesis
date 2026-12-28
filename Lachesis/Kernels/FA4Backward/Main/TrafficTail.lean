import Kernels.FA4Backward.Main.TrafficAccess

/-! # The two kinds of reduction staging area -/

namespace Lachesis.Backward.Main.Traffic
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

variable {S : Launches} {D : Setup S} {t : S.Thread} {r : Record} {a : Act}
  {H : History S} {e : H.E} {l : Place} {c p n i j k m pc : Nat} {x : Grad} {u : Told}
  {pos : S.Thread → Nat → Nat} {P : Place → Prop}

open Section

inductive Query (D : Setup S) (t : S.Thread) : Act → Prop where
  | store {s z} (hs : s < 8) (hz : z < 2) :
      Query D t (.store4 t (Reduce.offset t s z))
  | copy {i s : Nat} (hs : s < 8) : Query D t (Reduce.copy D t i s)

inductive FinalOp (D : Setup S) (t : S.Thread) : Act → Prop where
  | store {p : Nat} : FinalOp D t (.store4 t p)
  | reduce {p n : Nat} {b} : FinalOp D t (.cpReduce D t p b n)

theorem relay : ∀ a ∈ Relay.program D t ++ [fixed exitRecord], Section t (fun _ => False) a := by
  refine Section.append ?_ (one .exit)
  intro y hy
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hy
  suffices ∀ y ∈ Relay.step D t m, Section t (fun _ => False) y from this y h
  unfold Relay.step Relay.notifyPeer
  exact cons (.poll (by decide)) (Section.append (Section.append (Section.append
    (chosen (cons .fence (one (.signal (by decide))))) (optional (chosen (one (.signal (by decide))))))
    (one (.poll (by decide)))) (optional (chosen (cons .fence (one (.signal (by decide)))))))

theorem strip (hj : j < 8) : ∀ y ∈ Reduce.strip D t i j, Section t (Query D t) y := by
  unfold Reduce.strip Reduce.writes4 Reduce.issueActs
  refine Section.append (Section.append ?_ ?_) (one .bar)
  · exact cons (.access (.store hj (by decide))) (cons (.access (.store hj (by decide)))
      (cons .fence (one .bar)))
  exact optional (Section.append (chosen (one (.access (.copy hj))))
    (cons .commit (cons .wait (one .fence))))

theorem queries :
    ∀ y ∈ Reduce.program D t, Section t (Query D t) y := by
  unfold Reduce.program Reduce.trailer
  refine Section.append (cons .bar (cons .broadcast (one .broadcast)))
    (Section.append ?_ (Section.append (optional (one .wait)) (cons .bar (cons .wait (cons .bar (one .exit))))))
  intro y hy
  obtain ⟨m,_,h⟩ := List.mem_flatMap.mp hy
  suffices ∀ y ∈ Reduce.iteration D t m, Section t (Query D t) y from this y h
  unfold Reduce.iteration Reduce.loadActs Issuer.waitAt Reduce.retire Reduce.release
  refine Section.append (Section.append (cons (.poll (by decide)) (cons .fence (cons .tcLoad (one .tcLoad))))
    (cons .tcWait (cons .fence (cons .warpBarrier (cons .fence
      (cons .fence (chosen (one (.signal (by decide)))))))))) ?_
  intro z hz
  obtain ⟨j,hj,sel⟩ := List.mem_flatMap.mp hz
  rw [List.mem_range'_1] at hj
  exact strip (j:=j) (by omega) z sel

theorem burst : ∀ y ∈ Final.burst t pc x j, Section t (FinalOp D t) y := by
  unfold Final.burst
  refine cons .tcLoad (cons .tcWait ?_)
  intro a ha
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
  exact .access .store

theorem finishIssue : ∀ y ∈ Final.issue D t pc x j, Section t (FinalOp D t) y := by
  dsimp only [Final.issue]
  have plain : ∀ a ∈ picked D t pc [Final.reduce D t x j], Section t (FinalOp D t) a :=
    chosen (one (.access .reduce))
  refine optional ?_
  split
  · exact Section.append plain (cons .commit (one .wait))
  exact plain

theorem ready (sep : p ∈ Init.offsets) : ∀ a ∈ Final.ready t p, Section t (FinalOp D t) a :=
  Section.append (cons (.poll sep) (one .fence)) (optional (cons (.poll (by decide)) (one .fence)))

theorem sync : ∀ a ∈ Final.syncActs t pc, Section t (FinalOp D t) a :=
  cons .fence (one .bar)

private theorem finishStrip : ∀ a ∈ Final.finishStrip t pc, Section t (FinalOp D t) a :=
  cons .bar (one .warpBarrier)

theorem epilogue :
    ∀ y ∈ Final.program D t, Section t (FinalOp D t) y := by
  unfold Final.program Final.path Final.opening Final.release Final.k1
  refine Section.append (Section.append ?_ (Section.append (Section.append sync finishIssue) (Section.append (Section.append finishStrip (one .fence)) (one .bar)))) (one .exit)
  refine Section.append (Section.append (Section.append ?_ burst) ?_) burst
  · refine Section.append (Section.append (Section.append (Section.append (Section.append (chosen (one (.signal (by decide)))) (ready (by decide)))
      burst) ?_) burst) ?_
    · exact Section.append (Section.append sync finishIssue) sync
    exact Section.append (Section.append sync finishIssue) (Section.append finishStrip (ready (by decide)))
  exact Section.append (Section.append sync finishIssue) sync

end Lachesis.Backward.Main.Traffic
#print axioms Lachesis.Backward.Main.Traffic.epilogue
