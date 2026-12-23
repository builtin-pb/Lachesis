import Proofs.Snapshot.Fp8Gemm.Scheduler.Paths

/-!
# A finite trace of the scheduler

A witness can end anywhere. Complete it, for the purpose of indexing,
with a failed response at the first unreached turn if necessary. Only
records actually present in the witness have facts about replies. In
particular neither termination nor agreement is a hypothesis of the
decomposition.
-/

namespace Lachesis.Gemm.Scheduler

open Front Project Flow

def pos (p l i : Nat) := p+8+i*span (duty l)

theorem pos_succ (p l i : Nat) :
    pos p l (i+1) = pos p l i + span (duty l) := by
  simp [pos,Nat.succ_mul,Nat.add_assoc]

theorem pos_inc (p l : Nat) : StrictMono (pos p l) :=
  strictMono_nat_of_lt_succ fun i => by rw [pos_succ]; unfold span; split <;> omega

variable {e : Env Nat Loc} {rs : List (StepOut Loc)} {p l n : Nat} {v : Nat → Nat}

structure Schedule (x : Trace e rs) (p l n : Nat) (v : Nat → Nat) : Prop where
  beginning : x.Replay p (opening e)
  ok : ∀ i < n, (v i).testBit 64
  failed : (v n).testBit 64 = false
  visits : ∀ i ≤ n, x.Replay (pos p l i) (round e l i (v i))
  last : x.Replay (pos p l (n+1)) (laws e (trailing (n+1)))
  exit : x.Stop (pos p l (n+1)+16)

variable {ℓ : KLaunch} {a b c u t : Nat}

theorem schedule (h : Host ℓ program a b c) (root : ℓ.clusters.rank u = 0)
    (x : Trace (ℓ.env program u t) rs) (lt : l < 32) (start : Start l (x.st p)) :
    ∃ n v, Schedule x p l n v := by
  let v (i : Nat) := if pos p l i ≤ rs.length then x.answer (pos p l i + readAt (duty l)) 647 else 0
  have done : ∃ i, (v i).testBit 64 = false := by
    refine ⟨rs.length,?_⟩
    have lo : rs.length < pos p l rs.length := by
      unfold pos span
      split <;> omega
    rw [show v rs.length = 0 from ite_eq_right lo.not_ge]
    rfl
  let n := Nat.find done
  have ok (i : Nat) (hi : i < n) : (v i).testBit 64 := by
    exact Bool.eq_true_of_not_eq_false (Nat.find_min done hi)
  have last := Nat.find_spec done
  obtain ⟨first,beg⟩ := prologue root x lt start
  have go (i : Nat) (le : pos p l i ≤ rs.length) (inv : header l i (x.st (pos p l i))) :=
    iteration h root x lt inv (show v i = _ from ite_eq_left le)
  have travel := x.traverse (rows := fun i => round (ℓ.env program u t) l i (v i))
    (pos := pos p l) (S := header l) (tail := closing l) (more := fun i => (v i).testBit 64)
    (fun i le inv => by rw [pos_succ]; exact go i le inv)
    (pos_inc p l) (by simpa [pos] using beg) ok last
  obtain ⟨arrive,stop⟩ := epilogue h root x travel.2
  exact ⟨n,v,first,ok,last,travel.1,arrive,stop⟩

namespace Schedule
variable {x : Trace e rs} (s : Schedule x p l n v)
include s

/-- Every prefix from the entry through exit is enabled or has exited.
This includes any position at which a witness of undefined behavior
would try to use the no-step alternative of `Prog.Later`. -/
theorem enabled {j : Nat} (lo : p ≤ j) (hj : j ≤ rs.length) :
    Ready e (x.st j) ∨ Exited e (x.st j) := by
  by_cases head : j < p+8
  · exact .inl (s.beginning.ready lo head hj)
  by_cases loop : j < pos p l (n+1)
  · let i := (j-(p+8)) / span (duty l)
    have b : pos p l i ≤ j ∧ j < pos p l i + span (duty l) ∧ i ≤ n := by
      dsimp only [i,pos,span]
      unfold pos span at loop
      cases hd : (duty l).leads <;> simp only [hd,Bool.false_eq_true,↓reduceIte] at loop ⊢ <;> omega
    refine .inl ((s.visits i b.2.2).ready b.1 ?_ hj)
    change j < pos p l i + (round e l i (v i)).length
    rw [length]
    exact b.2.1
  by_cases last : j < pos p l (n+1)+16
  · exact .inl (s.last.ready (by omega) last hj)
  rcases (le_of_not_gt last).eq_or_lt with atExit | after
  · exact .inl (atExit ▸ s.exit.enabled (by omega))
  have limit := s.exit.limit
  have he := (s.exit.last (by omega)).2
  rw [show j = rs.length by omega]
  exact .inr he

end Schedule

end Lachesis.Gemm.Scheduler
