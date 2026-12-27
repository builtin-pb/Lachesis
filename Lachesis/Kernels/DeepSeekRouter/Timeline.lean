import Kernels.DeepSeekRouter.Survey

/-! # The remaining cluster meetings after an arbitrary tile loop -/

namespace Lachesis.Router.Cluster
open Front Exec Lachesis.Flow Meet Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {i j m n : Nat} {P : Start H t}

theorem no_meet {e : Env Reg Location} {r : Record} {l o ins}
    (h : GlobalOrFail e r) (hit : MeetR r l o ins) : False := by
  obtain ⟨st,hs,hx⟩ := hit.mem
  rcases h with rfl|rfl|⟨a,w,n,ls,sem,xs,_,he⟩
  · cases hs
  · cases List.mem_singleton.mp hs; cases List.mem_singleton.mp hx
  rcases he with rfl|rfl <;> simp [StepOut.fail,writeVec] at hs
  · subst st; simp at hx
  rcases hs with rfl|rfl <;> simp at hx

namespace Survey
variable (D : Survey P) {z : Suffix} {rs : Actions}

/-- Each block closes with a CTA barrier on either side of its reads
of the cursor array. Between them is the second cluster wait. -/
theorem late (w : P.toTrack.Path 0 (endAt t A.ℓ D.d j)
      (rs ++ z.events t A.ℓ D.d D.s j))
    (hm : 11 ≤ m) (lt : m < counterMeet t + 3) :
    ∃ a, Meet.Found P m (site t m) a := by
  unfold site
  rw [ite_eq_right (by omega)]
  split
  · rename_i le
    have hw : lastWarp t := by
      by_contra no
      rw [counterMeet,ite_eq_right no] at le
      omega
    have : m = 11 := by rw [counterMeet,ite_eq_left hw] at le; omega
    subst m
    have nn := Named.ballot (S:=S) t 11 1548 0 z.election
    refine ⟨0,nn.found w (i:=j+8+8) ?_ (Intake.later nn.first (by decide))⟩
    simp [Suffix.events,counters]; exact .inr (.inl hw)
  split
  · subst m
    refine ⟨0,(Named.barrier (S:=S) t _ 1559 z.block).found w
      (i:=readyAt t j+1) ?_ (Intake.bar _ _ _ _)⟩
    simp [Suffix.events,readyOffsets]
  split
  · subst m
    refine ⟨0,(wait_named (S:=S) t _ 1560 1 z.wait).found w
      (i:=readyAt t j+2) ?_ (Intake.wait _ _ _ _ _)⟩
    simp [Suffix.events,readyOffsets]
  obtain rfl : m = counterMeet t+2 := by omega
  refine ⟨0,(Named.barrier (S:=S) t _ 2213 z.endGate).found w
    (i:=finishAt t A.ℓ D.d j+3) ?_ (Intake.bar _ _ _ _)⟩
  simp [Suffix.events,done]

def Full (D : Survey P) : Prop :=
  ∃ j rs, ∃ z : Suffix, P.toTrack.Walk 0 (endAt t A.ℓ D.d j) (S.prog.env t).code.length
    (counterMeet t + 3) [] (rs ++ z.events t A.ℓ D.d D.s j)

theorem dichotomy :
    D.Full ∨ ∀ i, i ≤ P.cut → ∀ l o ins, MeetR (P.recd i) l o ins →
      (P.state i).meets < 11 := by
  rcases D.loop with h|⟨j,ys,z,_,_,path,_,_,w⟩
  · right
    intro i le l o ins hit
    rcases lt_or_ge i (tileAt t A.ℓ D.d) with lt|ge
    · rw [← D.front.here.mt]
      exact strict (P:=P) hit (fun j _ hj => (D.early.at_step (Nat.zero_le _) hj).1) lt
    exact (no_meet (h i ge (Nat.lt_succ_of_le le)) hit).elim
  exact .inl ⟨j,_,z,⟨(D.early.append path).append w.path,w.here⟩⟩

include D in
theorem plan (hm : m < counterMeet t + 3) : Plan P (site t) m := by
  rcases D.dichotomy with ⟨_,_,_,w⟩|early
  · refine scheduled fun i hi => ?_
    rcases lt_or_ge i 11 with lt|ge
    · exact D.early_found lt
    · exact D.late w.path ge (hi.trans_lt hm)
  intro i hi live _ l o ins hit
  exact scheduled (P:=P) (site:=site t) (n:=10) (fun _ le => D.early_found (by omega))
    i hi live (Nat.le_of_lt_succ (early i hi _ _ _ hit)) l o ins hit

theorem all_met (F : Frame H) {Ps : ∀ u, Start H u}
    (ht : t.1.val = 1) (all : ∀ u : S.Thread, u.1.val = 1 → Survey (Ps u)) :
    (Ps t).Clear ∧ ∀ m < counterMeet t+3, Ready Ps t (site t) m := by
  have plans : ∀ u, Peers (S:=S) t u → ∀ m < counterMeet t+3, Plan (Ps u) (site t) m := by
    intro u peer i hi
    have eq : site t = site u := by funext j; unfold site; rw [same_counter peer]
    rw [eq]
    exact (all u (peer.1.trans ht)).plan (by rwa [same_counter peer])
  have past := chain (P:=Ps) (t:=t) (n:=counterMeet t + 3) F plans
    (fun m _ _ u _ => Intake.begins (Ps u) m)
    (fun m _ _ u hu _ _ o ins first _ sources _ =>
      intake_of_sources (fun v hv => (all v ((hu.trans hv).1.trans ht)).toPublisher.shuffle.found)
        first sources)
  constructor
  · intro r hr seen
    obtain ⟨_,_,_,first⟩ := Intake.begins (Ps t) _ rfl _ hr seen
    obtain ⟨_,_,hit⟩ := met_first (P := Ps t) hr first
    refine past t (Peers.refl t) ?_ r hr seen
    rcases (all t ht).dichotomy with ⟨_,_,_,w⟩|early
    · exact bounded w hit (at_cut hr).1
    exact (early _ le_rfl _ _ _ hit).trans_le ((counter_ge t).trans (Nat.le_add_right _ _))
  intro m hm
  exact ⟨fun u hu => plans u hu _ hm,fun u hu => (past u hu).earlier hm.le,
    fun u hu => (past u hu).begins hm⟩

end Survey
end Lachesis.Router.Cluster
