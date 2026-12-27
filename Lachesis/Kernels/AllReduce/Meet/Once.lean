import Kernels.AllReduce.Meet.Stages

/-! # The arrival of a given lane at one meeting is unique

The thread's meeting number increases at that step. In the execution the arrival itself has index one of stage zero. -/

namespace Lachesis.AllReduce.Meet
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {i j m n x x' : Nat} {y y' : Told} {P : H.Prefix t}

section
variable {bound : Nat} (live : ∀ d, d < bound → ¬Exited (S.prog.env t) (P.state d))
include live

theorem number (s : Stages (S:=S) t m x y (P.recd i)) (hi : i < bound) :
    (P.state i).meets = m ∧ (P.state (i+1)).meets = m+1 := by
  obtain ⟨μ,eq,step⟩ := advance (P.next i (live _ hi)) s.at_offer
  simp only [History.meet,Prod.mk.injEq,Loc.meet.injEq] at eq
  exact ⟨by omega,by omega⟩

theorem preceding (s : Stages (S:=S) t m x y (P.recd i)) (s' : Stages (S:=S) t n x' y' (P.recd j))
    (lt : i < j) (hj : j < bound) : m < n := by
  have le : (P.state (i+1)).meets ≤ (P.state j).meets := by
    clear s'
    induction j, lt using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (mono (P.next k (live k (by omega))))
  rw [(number live s (lt.trans hj)).2,(number live s' hj).1] at le
  exact le

theorem once (s : Stages (S:=S) t m x y (P.recd i)) (s' : Stages (S:=S) t m x' y' (P.recd j))
    (hi : i < bound) (hj : j < bound) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (Nat.lt_irrefl _ (preceding live s s' lt hj)).elim
  · exact eq
  · exact (Nat.lt_irrefl _ (preceding live s' s gt hi)).elim

end

theorem same {a a' : H.E} {l : Location} {v v' : Val}
    (aligned : P.Aligned) (s : Stages (S:=S) t m x y (P.recd i))
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨[l],.rmw .weak .rendezvousArrive none v⟩))
    (ha' : H.X.ev a' = .own t (t,i) 0 (.acc ⟨[l],.rmw .weak .rendezvousArrive none v'⟩)) :
    a = a' := by
  obtain ⟨name,inj,_,valid,_⟩ := H.graph
  have one {e u} (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨[l],.rmw .weak .rendezvousArrive none u⟩)) :
      name e = .own t i 0 1 := by
    obtain ⟨n,j,eq,hname,h⟩ := Prog.own_name valid he
    obtain rfl : i = n := (Prod.mk.inj eq).2
    obtain ⟨_,st,_⟩ := s
    rw [ownAt,P.agree _ (P.seen aligned he),st,Option.bind_some] at h
    rcases j with _|_|j
    · simp [Norm.rendezvous] at h
    · exact hname
    · simp [Norm.rendezvous] at h
  exact inj ((one ha).trans (one ha').symm)

end Lachesis.AllReduce.Meet
