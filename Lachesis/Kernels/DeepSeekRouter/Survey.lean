import Kernels.DeepSeekRouter.Publication
import Kernels.DeepSeekRouter.Cluster.SurveyData

/-! # Meetings in a cluster CTA

Only the last warp of block zero elects a writer for the total.
The other warps skip that instruction. The loop with a data-dependent
number of iterations contains no meetings. -/

namespace Lachesis.Router.Cluster
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t u : S.Thread} {m i n : Nat} {P : Start H t}

theorem intake_meetings (t : S.Thread) : Meetings (S := S) t (Intake (S := S) t) := by
  refine ⟨⟨fun _ _ => Intake.bar _ _ _ _,fun _ _ _ => Intake.release _ _ _ _ _,
    fun _ _ _ => Intake.wait _ _ _ _ _⟩,?_,?_⟩
  · intro n hn x
    exact ⟨0,Intake.later (Named.ballot _ _ _ _ _).first (by omega)⟩
  · exact Intake.later (Named.ballot _ _ _ _ _).first (by decide)

structure Survey (P : Start H t) extends Publisher P where
  s : Sheet
  good : s.Good t A.ℓ (Intake (S := S) t)
  front : Segment P.toTrack (d.arrived t A.ℓ) (tileAt t A.ℓ d) 1086 11 3
    ((851,rank t)::s.regs t A.ℓ d) (s.events t A.ℓ d)
  loop : LooseLoop t P.toTrack A.ℓ d s (P.cut + 1)

def site (t : S.Thread) (m : Nat) : Nat :=
  if m < 11 then [4,41,782,783,1000,1017,1021,1025,1029,1033,1046].getD m 0
  else if m < counterMeet t then 1571
  else if m = counterMeet t then 1585
  else if m = counterMeet t + 1 then 1586 else 2239

theorem same_counter (peer : Peers (S := S) t u) : counterMeet u = counterMeet t := by
  unfold counterMeet lastWarp rank warp tid
  rw [peer.2.1,peer.2.2]

theorem counter_ge (t : S.Thread) : 11 ≤ counterMeet t := by
  unfold counterMeet; split <;> decide

namespace Survey
variable (D : Survey P)

noncomputable def earlyEvents :=
  headEvents t A.ℓ D.first D.block D.d ++ D.s.events t A.ℓ D.d

theorem early : P.toTrack.Path 0 (tileAt t A.ℓ D.d) D.earlyEvents :=
  D.path.path.append D.front.path

theorem announce : Visit P (D.d.arrived t A.ℓ) 2 782 0 D.s.arrive := by
  apply visit_of D.early _ (release_named _ _ _ 0 _) (Intake.release _ _ _ _ _)
  simp [earlyEvents,Sheet.events,published]

theorem collect : Visit P (D.d.arrived t A.ℓ + 1) 3 783 0 D.s.wait := by
  apply visit_of D.early _ (wait_named _ _ _ 0 _) (Intake.wait _ _ _ _ _)
  simp [earlyEvents,Sheet.events,published]

theorem release : Visit P (releaseAt t A.ℓ D.d) 4 1000 0 D.s.release := by
  apply visit_of D.early _ (release_named _ _ _ 1 _) (Intake.release _ _ _ _ _)
  simp [earlyEvents,Sheet.events]

theorem shuffle (hn : n < 5) : Visit P (shufflesAt t A.ℓ D.d + 4*n) (5+n) (1017+4*n)
    ((swept (D.s.input A.ℓ) D.s.shots n)%2^32) (D.s.shots n).told := by
  apply visit_of D.early _ (exchange_named _ _ _ _ (source .up (tid t) (2^n) 0) _)
    (D.good.2.1 n hn).1
  have mem : (shufflesAt t A.ℓ D.d+4*n,
        (D.s.shots n).record t n (swept (D.s.input A.ℓ) D.s.shots n)) ∈
        sweepEvents t (shufflesAt t A.ℓ D.d) (D.s.input A.ℓ) D.s.shots :=
    List.mem_map.mpr ⟨n,List.mem_range.mpr hn,rfl⟩
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ mem)))

theorem vector : Visit P (vectorAt t A.ℓ D.d) 10 1046 0 D.s.block := by
  apply visit_of D.early _ (Named.barrier _ _ _ _) (Intake.bar _ _ _ _)
  simp [earlyEvents,Sheet.events,vectorEvents]

include D in
theorem early_found (h : m < 11) : ∃ a, Meet.Found P m (site t m) a := by
  rcases m with _|(_|(_|(_|(_|m))))
  · exact ⟨_,D.toPublisher.shuffle.found⟩
  · exact ⟨_,D.cta.found⟩
  · exact ⟨_,D.announce.found⟩
  · exact ⟨_,D.collect.found⟩
  · exact ⟨_,D.release.found⟩
  by_cases lt : m < 5
  · have eq : site t (5+m) = 1017+4*m := by interval_cases m <;> rfl
    rw [show m+1+1+1+1+1 = 5+m by omega,eq]
    exact ⟨_,(D.shuffle lt).found⟩
  obtain rfl : m = 5 := by omega
  exact ⟨_,D.vector.found⟩

end Survey
end Lachesis.Router.Cluster
