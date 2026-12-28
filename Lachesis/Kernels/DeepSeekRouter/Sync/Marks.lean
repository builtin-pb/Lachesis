import Kernels.DeepSeekRouter.Sync.Script
import Kernels.DeepSeekRouter.Timeline

/-! # Collective slots of the cluster kernel -/

namespace Lachesis.Router.Cluster
open Front Exec Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {P : Start H t} {m n : Nat} {u : Told}

def action (t : S.Thread) (m : Nat) : Tail :=
  if m < 11 then
    if m = 1 ∨ m = 10 then .cta else if m = 2 then .arrive 0 else
    if m = 3 then .wait 0 else if m = 4 then .arrive 1 else .warp
  else if m = counterMeet t ∨ m = counterMeet t + 2 then .cta else
    if m = counterMeet t + 1 then .wait 1 else .warp

theorem action_cta (t : S.Thread) (m : Nat) : action t m = .cta ↔
    m = 1 ∨ m = 10 ∨ m = counterMeet t ∨ m = counterMeet t + 2 := by
  have := counter_ge t
  unfold action
  split_ifs <;> simp_all <;> omega

namespace Survey
variable (D : Survey P)
include D

theorem early_mark (h : m < 11) : Mark P m (action t m) := by
  rcases m with _|(_|(_|(_|(_|m))))
  · apply Mark.of_path D.path.path (i:=6) _ (Named.ballot _ _ _ _ _) (Intake.initial D.reply)
    · exact ⟨_,_,_,.inl rfl⟩
    · simp [headEvents,Cluster.early]
  · apply Mark.of_path D.path.path (i:=43) _ (Named.barrier _ _ 41 D.block) (Intake.bar _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [headEvents,cleared]
  · apply Mark.of_path D.early (i:=D.d.arrived t A.ℓ) _ (release_named _ _ 782 0 D.s.arrive)
      (Intake.release _ _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [earlyEvents,Sheet.events,published]
  · apply Mark.of_path D.early (i:=D.d.arrived t A.ℓ + 1) _ (wait_named _ _ 783 0 D.s.wait)
      (Intake.wait _ _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [earlyEvents,Sheet.events,published]
  · apply Mark.of_path D.early (i:=releaseAt t A.ℓ D.d) _ (release_named _ _ 1000 1 D.s.release)
      (Intake.release _ _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [earlyEvents,Sheet.events]
  by_cases lt : m < 5
  · rw [show m+1+1+1+1+1 = 5+m by omega]
    have eq : action t (5+m) = .warp := by interval_cases m <;> rfl
    rw [eq]
    have mem : (shufflesAt t A.ℓ D.d+4*m,
          (D.s.shots m).record t m (swept (D.s.input A.ℓ) D.s.shots m)) ∈
          sweepEvents t (shufflesAt t A.ℓ D.d) (D.s.input A.ℓ) D.s.shots :=
      List.mem_map.mpr ⟨m,List.mem_range.mpr lt,rfl⟩
    apply Mark.of_path D.early (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ mem)))) (exchange_named _ _ _ _ _ _) (D.good.2.1 m lt).1
    unfold Shot.record exchange
    split
    · exact ⟨_,_,_,.inl rfl⟩
    · exact ⟨_,_,_,.inr rfl⟩
  obtain rfl : m = 5 := by omega
  apply Mark.of_path D.early (i:=vectorAt t A.ℓ D.d) _ (Named.barrier _ _ 1046 D.s.block)
    (Intake.bar _ _ _ _)
  · exact ⟨_,_,rfl⟩
  · simp [earlyEvents,Sheet.events,vectorEvents]

theorem mark (lt : m < counterMeet t+3) (enough : 11 ≤ m → D.Full) :
    Mark P m (action t m) := by
  by_cases hm : m < 11
  · exact D.early_mark hm
  obtain ⟨j,rs,z,w⟩ := enough (by omega)
  rw [action,ite_eq_right hm]
  rcases lt_trichotomy m (counterMeet t) with le|rfl|gt
  · have hw : lastWarp t := by
      by_contra no
      rw [counterMeet,ite_eq_right no] at le
      omega
    have : m = 11 := by rw [counterMeet,ite_eq_left hw] at le; omega
    subst m
    rw [ite_eq_right (by omega),ite_eq_right (by omega)]
    have nn := Named.ballot (S:=S) t 11 1571 0 z.election
    apply Mark.of_path w.path (i:=j+9+8) _ nn (Intake.later nn.first (by decide))
    · exact ⟨_,_,_,.inl rfl⟩
    · simp [Suffix.events,counters]; exact .inr (.inl hw)
  · rw [ite_eq_left (by omega)]
    apply Mark.of_path w.path (i:=readyAt t j+4) _ (Named.barrier _ _ 1585 z.block)
      (Intake.bar _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [Suffix.events,readyOffsets]
  rcases (show m = counterMeet t + 1 ∨ m = counterMeet t + 2 by omega) with rfl|rfl
  · rw [ite_eq_right (by omega),ite_eq_left rfl]
    apply Mark.of_path w.path (i:=readyAt t j+5) _ (wait_named _ _ 1586 1 z.wait)
      (Intake.wait _ _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [Suffix.events,readyOffsets]
  · rw [ite_eq_left (by omega)]
    apply Mark.of_path w.path (i:=finishAt t A.ℓ D.d j+3) _ (Named.barrier _ _ 2239 z.endGate)
      (Intake.bar _ _ _ _)
    · exact ⟨_,_,rfl⟩
    · simp [Suffix.events,done]

end Survey
end Lachesis.Router.Cluster
