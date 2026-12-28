import Kernels.SpeculativeTree.FinePhaseNeed

/-! # Index and fallback reads after the last barrier -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {i : Nat}

def finalPhase (x : Batch) (b : Nat) :=
  if crossing x b = none then 3 else if index x b = x.vocab then 12 else 11

theorem exitInput (H : History S programs n calls) (ht : t.1.val%3 = 2)
    {r : Record} {d : Told} {a : Access Location Empty .thread} {y m : Nat}
    (hr : (i,r) ∈ exitEvents (calls (t.1.val/3)) t 0 m d)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a) :
    let x := calls (t.1.val/3)
    Input x t y (finalPhase x t.2.1.val) (exitAllow x t) r a (0 < i ∧ i < exitSteps x t) := by
  intro x
  change (i,r) ∈ exitEvents x t 0 m d at hr
  have ok := exitOK (m:=m) (x:=x) (S:=S) (t:=t)
  rcases List.mem_append.mp hr with reads|store
  · rcases List.mem_append.mp reads with pair|post
    · rcases List.mem_cons.mp pair with bar|idx
      · cases bar; exact (need.barrier ha).elim
      cases List.mem_singleton.mp idx
      refine Input.single ha ?_ ((ok.idx _).mpr rfl) (.minimum ?_ ?_)
      · unfold exitSteps storeSteps; split <;> omega
      · unfold finalPhase; split_ifs <;> decide
      · intro c h; simp [finalPhase,h]; split <;> decide
    split at post
    next miss =>
      cases List.mem_singleton.mp post
      refine Input.single ha ?_ ((ok.last miss _).mpr rfl) (.shared ?_)
      · unfold exitSteps storeSteps; split <;> omega
      cases h : crossing x t.2.1.val
      · simp [finalPhase,h]; exact .noCross h
      · simp [finalPhase,h,miss]; exact .maximum h miss
    cases post
  rcases List.mem_append.mp store with store|exit
  · split at store
    next lead =>
      rcases List.mem_append.mp store with arg|out
      · exact Input.args arg ha H ht (by decide) (by
          intros; rw [exitSteps,storeSteps,ite_eq_left lead]; omega) ok.params
      cases List.mem_singleton.mp out
      cases List.mem_singleton.mp ha
      exact (Bool.false_ne_true need.1).elim
    cases store
  cases List.mem_singleton.mp exit
  simp at ha

theorem final_count (x : Batch) (t : S.Thread) :
    let b := t.2.1.val
    let w := t.2.2.val/32
    countBars x b w (lastMeet x t)+1 = finalPhase x b ∧
      countBars x b w (lastMeet x t+1) = finalPhase x b := by
  cases hc : crossing x t.2.1.val with
  | none => simp [lastMeet,countBars,hc,finalPhase]
  | some c =>
    by_cases h : index x t.2.1.val = x.vocab <;>
      obtain ⟨_,hw,hz⟩|⟨_,hw,hz⟩ := warps_cases t <;>
      simp [lastMeet,countBars,finalPhase,hc,hw,hz,h]

theorem Follow.finalInputs (Q : Follow H t) (ht : t.1.val%3 = 2)
    (start : let x := calls (t.1.val/3)
      Indexed x t Q.d.y Q.lane.cut (H.barIndex t) (Q.d.beforeExit x t)) :
    let x := calls (t.1.val/3)
    Indexed x t Q.d.y Q.lane.cut (H.barIndex t) (Q.d.plan x t) := by
  intro x i r hr hi a ha need
  let p := Q.d.beforeExit x t
  simp only [Trace.plan,Plan.add,History.Route.extend]
  rcases Plan.mem_add.mp hr with prev|⟨j,here,rfl⟩
  · obtain ⟨lt,rst⟩ := start prev hi ha need
    rw [ite_eq_left lt]
    exact ⟨lt.trans_le (Nat.le_add_right _ _),rst⟩
  obtain ⟨⟨lo,lt⟩,rst⟩ := exitInput (y:=Q.d.y) H ht here ha need
  have time : H.barIndex t (p.count+j) = finalPhase x t.2.1.val := by
    have le := Q.afterSlot hi (show p.count < p.count+j from by omega) exitBar
    have up := Q.increasing (hi.trans Q.lane.before) le_rfl
    rw [Q.walk.here.mt] at up
    have upper := count_mono x t.2.1.val (t.2.2.val/32) up
    rw [(final_count x t).2,←Q.phase hi] at upper
    exact le_antisymm upper ((final_count x t).1.symm.trans_le le)
  rw [time,ite_eq_right (by omega)]
  exact ⟨Nat.add_lt_add_left lt _,rst⟩

end Lachesis.SpeculativeTree.Fine
