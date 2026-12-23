import Proofs.Snapshot.Fp8Gemm.Reader.Journal
import Proofs.Snapshot.Fp8Gemm.Reader.Range

/-! # Accounts for all the lanes at one cut of an execution -/

namespace Lachesis.Gemm.Job
open Front Project Flow Scheduler Reader Reader.Journal

variable {ℓ : KLaunch} {a b c u i p : Nat} {rs : List (StepOut Loc)} {t : Fin ℓ.nthreads}
  (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)
  (agree : Broadcast (t := t) x)
local notation "R" => ℓ.clusters.rank u
local notation "L" => t.val%32
local notation "Z" => job (ℓ.clusters.rank u) (t.val/32)

structure Roster (i : Nat) (w : Journal) : Prop where
  chose : ∃ p, Selected x Z p i
  lane : Z ≠ idle → w.Receives x R
  scheduler : Z = .schedule →
    Schedule x i L w.last w.raw ∧ w = controller i L w.last w.raw
  work : ∀ d, Z = .work d → i ≤ rs.length → ∃ head site,
    Session d x i w.last head site ∧ w = history d x w.last site

theorem root {r w : Nat} (z : job r w = .schedule) : r = 0 ∧ w = 1 := by
  unfold job at z
  split_ifs at z; simp_all

theorem pending {e : Env Nat Loc} (y : Trace e rs) (l : Nat) (late : rs.length < i) :
    Schedule y i l 0 (fun _ => 0) := by
  refine ⟨.vacuous y late,by simp,by simp,?_,?_,?_⟩
  · intro j _
    exact .vacuous y (by unfold Scheduler.pos; omega)
  · exact .vacuous y (by unfold Scheduler.pos; omega)
  exact y.stop (by intro; simp only [Scheduler.pos] at *; omega)

include h start agree in
theorem roster : ∃ i w, Roster (t := t) (u := u) x i w := by
  obtain ⟨p,i,s⟩ := selected h x start agree
  cases eq : Z with
  | idle =>
    exact ⟨i,Journal.empty i,⟨_,s⟩,by simp [eq],by simp [eq],by simp [eq]⟩
  | schedule =>
    obtain ⟨zero,_⟩ := root eq
    have existsS : ∃ n v, Schedule x i L n v := by
      rcases le_or_gt i rs.length with hi | lt
      · have pc := s.first hi
        rw [eq] at pc
        exact Scheduler.schedule h zero x (by omega) (at_entry h x start hi pc)
      exact ⟨0,_,pending x L lt⟩
    obtain ⟨n,v,sch⟩ := existsS
    exact ⟨i,controller i L n v,⟨_,s⟩,fun _ => scheduled sch zero s.active,
      fun _ => ⟨sch,rfl⟩,by simp [eq]⟩
  | work d =>
    rcases le_or_gt i rs.length with hi | lt
    · have pc := s.first hi
      rw [eq] at pc
      obtain ⟨n,head,site,sub⟩ := session d h x start pc hi
      refine ⟨i,history d x n site,⟨_,s⟩,fun _ => sub.receives,by simp [eq],?_⟩
      intro d' h' _
      cases eq.symm.trans h'
      exact ⟨_,_,sub,rfl⟩
    exact ⟨i,Journal.empty i,⟨_,s⟩,fun _ => absent x R lt (mt s.active lt.not_ge),
      by simp [eq],fun _ _ le => (lt.not_ge le).elim⟩

end Lachesis.Gemm.Job
