import Proofs.Snapshot.Shared.Project.ScoreLoop
import Proofs.Snapshot.Shared.Project.Preserve

/-! # Extend the word from a subloop to the outer backedge -/

namespace Lachesis.Project.Trace
open Flow Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {a b c i j k n : Nat} {w v : List Nat}

theorem Score.truncate (s : x.Score i j w) (stopped : rs.length < j)
    (far : rs.length < k) (le : i ≤ k) (v : List Nat) :
    x.Score i k (w ++ v) := by
  refine ⟨le,fun l => (far.not_ge l).elim,?_⟩
  intro r lo hi live done hit
  obtain ⟨n,clock,pos⟩ := s.predict lo (by omega) live done hit
  exact ⟨n,clock,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp pos).choose,pos]⟩

/-- Relate the end of the interior loop to an independently counted
outer backedge. Only live positions on the two passes have to agree. -/
theorem Passage.cut [DecidableEq L] {keep : List Nat}
    (path : x.Passage i j a b) (le : i ≤ k)
    (back : k ≤ rs.length → (x.st k).pc = c)
    (prior : ∀ r, i ≤ r → r < k → r ≤ rs.length → (x.st r).pc < c)
    (tail : intact b c keep e.code) :
    (k ≤ rs.length → j ≤ k) ∧
    (j ≤ k → x.Passage j k b c) := by
  have bc := of_decide_eq_true (Bool.and_eq_true_iff.mp tail).1
  constructor
  · intro live
    exact le_of_not_gt fun jk => (path.inside le jk live).2.not_ge (bc.trans_eq (back live).symm)
  intro jk
  refine ⟨jk,bc,?_,back⟩
  intro r lo hi live
  refine ⟨?_,prior _ (path.le.trans lo) hi live⟩
  exact (intact.carry (x := x) tail (fun u => (path.endAt u).ge)
    (fun l z h => prior _ (path.le.trans z) (h.trans hi)) lo live).1

theorem Score.complete [DecidableEq L] {keep : List Nat}
    (s : x.Score i j w) (path : x.Passage i j a b) (le : i ≤ k)
    (back : k ≤ rs.length → (x.st k).pc = c)
    (prior : ∀ r, i ≤ r → r < k → r ≤ rs.length → (x.st r).pc < c)
    (tail : intact b c keep e.code) (rest : Score.scan b c v e.code)
    (clear : meeting e.code c = false) :
    x.Score i (k+1) (w ++ v) := by
  obtain ⟨live,cross⟩ := path.cut le back prior tail
  rcases le_or_gt j k with jk|jk
  · have bound := cross jk
    have post := (Score.of_passage bound path.endAt rest).join (Score.last bound clear)
    rw [List.append_nil] at post
    exact s.join post
  have endAt : rs.length < k := lt_of_not_ge (mt live jk.not_ge)
  exact s.truncate (by omega) (by omega) (by omega) _

end Lachesis.Project.Trace
