import Kernels.SpeculativeTree.FinePhaseNeed
import Kernels.SpeculativeTree.FineProposals

/-! # Shared inputs in the prefix trees and the minimum election -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {t : S.Thread} {x : Batch} {i y c : Nat}
  {a : Access Location Empty .thread} {r : Record}

theorem sumInput (hc : crossing x t.2.1.val = some c) :
    Section x t y 4 4 (sumAllow (S:=S) x t c) (totalRead x t c 0) := by
  intro i r hr a ha _
  cases List.mem_singleton.mp hr
  exact Input.single ha (by decide) ((sumOK _).mpr rfl) (.shared (.total hc))

theorem laneQuiet {l : LaneScan} (hr : (i,r) ∈ l.events x t c 0)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) : False := by
  rcases LaneScan.mem.mp hr with ⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact need.ballot ha
  · exact need.ballot ha
  · exact need.ballot ha
  · exact need.write ha
  · exact need.barrier ha

theorem warpInput {w : WarpScan} (hc : crossing x t.2.1.val = some c) :
    Section x t y 5 (warpSteps t) (warpAllow (S:=S) x t c) (w.events x t c 0) := by
  intro i r hr a ha need
  rcases WarpScan.mem.mp hr with ⟨hu,⟨rfl,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,rfl⟩⟩|⟨_,rfl⟩
  · exact Input.single ha (by rw [warpSteps,ite_eq_left hu]; decide)
      ((warpOK.load hu _).mpr rfl) (.shared (.warp hc hu))
  · exact (need.ballot ha).elim
  · exact (need.ballot ha).elim
  · exact (need.write ha).elim
  exact (need.barrier ha).elim

theorem carryInput (hc : crossing x t.2.1.val = some c) :
    Section x t y 6 2 (carryAllow (S:=S) x t c) (carryEvents x t c 0) := by
  intro i r hr a ha _
  cases List.mem_singleton.mp hr
  exact Input.single ha (by decide) ((carryOK _).mpr rfl) (.shared (.carry hc))

theorem flagQuiet {d : Told} (hr : (i,r) ∈ flagEvents x t c 0 d)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) : False := by
  rcases List.mem_cons.mp hr with h|h
  · cases h
    cases List.mem_singleton.mp ha
    exact Bool.false_ne_true need.1
  cases List.mem_singleton.mp h
  exact need.barrier ha

theorem edgeInput {d : Told} (hc : crossing x t.2.1.val = some c) :
    Section x t y 7 (edgeSteps t) (edgeAllow (S:=S) x t c) (edgeEvents x t c 0 d) := by
  intro i r hr a ha need
  rcases List.mem_append.mp hr with read|bar
  · split at read
    · cases read
    next hu =>
      cases List.mem_singleton.mp read
      exact Input.single ha (by rw [edgeSteps,ite_eq_right hu]; decide)
        ((edgeOK.prev hu _).mpr rfl) (.shared (.flag hc hu))
  cases List.mem_singleton.mp bar
  exact (need.barrier ha).elim

theorem minimumQuiet {d : Proposals} (hc : crossing x t.2.1.val = some c)
    (hu : t.2.2.val < 1024) (hr : (i,r) ∈ d.events x t c 0)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) : False := by
  rcases Proposals.cases hc hu hr with ⟨_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩
  · exact need.barrier ha
  cases List.mem_singleton.mp ha
  exact need.2.1 rfl

theorem candidateInput {d : Candidate} :
    Section x t y 9 (candidateSteps t) (candidateAllow (S:=S) x t c) (d.events x t c 0) := by
  intro i r hr a ha need
  rcases List.mem_append.mp hr with left|bar
  · rcases List.mem_append.mp left with main|pub
    · rcases List.mem_cons.mp main with e|e
      · cases e
        exact Input.single ha (by unfold candidateSteps; omega)
          ((candidateOK.idx _).mpr rfl) (.minimum (by decide) (by intros; decide))
      cases List.mem_singleton.mp e
      exact (need.ballot ha).elim
    exact (need.publish pub ha).elim
  cases List.mem_singleton.mp bar
  exact (need.barrier ha).elim

theorem hitInput {d : Told} :
    Section x t y 9 8 (candidateAllow (S:=S) x t c) (hitEvents x t 0 d) := by
  intro i r hr a ha need
  rcases List.mem_cons.mp hr with h|h
  · cases h
    exact Input.single ha (by decide) ((candidateOK.idx _).mpr rfl)
      (.minimum (by decide) (by intros; decide))
  cases List.mem_singleton.mp h
  exact (need.barrier ha).elim

end Lachesis.SpeculativeTree.Fine
