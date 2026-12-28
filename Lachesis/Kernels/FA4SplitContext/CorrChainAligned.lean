import Kernels.FA4SplitContext.CorrChainOrder

/-! # The common accumulation pipeline for both matrix products -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j x m n : Nat} {e r z w : H.E} {y y' : Ev Location}
  {P Q : ProductEvents H}

theorem single_issue (single : ((H.runs t)[i]?).bind (·.own[0]?) = some [y])
    (first : H.X.ev z=.own t (t,i) 0 y)
    (second : H.X.ev w=.own t (t,i) 0 y') : z=w := by
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  have uniq {q : H.E} {a} (eq : H.X.ev q=.own t (t,i) 0 a) : name q=.own t i 0 0 := by
    obtain ⟨_,j,idx,he,hj⟩ := Prog.own_name hn eq
    cases idx
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp single
    cases j
    · exact he
    simp [ownAt,hr,hs] at hj
  exact inj ((uniq first).trans (uniq second).symm)

theorem aligned
    (first : H.X.ev P.issue=.own t (t,i) 0 (.issue (.mma m (128,n) false)))
    (second : H.X.ev Q.issue=.own t (t,j) 0 (.issue (.mma m (128,n) false)))
    (single : ((H.runs t)[i]?).bind (·.own[0]?) = some [.issue (.mma m (128,n) false)])
    (pa : ProductAt H x m n P) (pb : ProductAt H x m n Q)
    (left : H.X.IssueEdge P.issue e) (right : H.X.IssueEdge Q.issue r)
    (ka : e=P.write ∨ (e=P.acc ∧ Accumulated H x m n P))
    (kb : r=Q.write ∨ (r=Q.acc ∧ Accumulated H x m n Q))
    (writes : H.X.Writes e)
    (diff : H.X.SameUnit e r → (H.X.operand? r).any (· != .acc)) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  have eq : e=P.write := by
    rcases ka with eq|⟨rfl,acc⟩
    · exact eq
    exact (acc.pure writes).elim
  subst e
  rcases lt_trichotomy i j with lt|eq|gt
  · have po := H.po first second (.inl lt)
    rcases kb with rfl|⟨rfl,acc⟩
    · exact .inl (pa.write_write pb po).reach
    exact .inl (pa.write_read pb acc po).reach
  · subst j
    have key := single_issue single first second
    have bad := diff ⟨P.issue,left.2,by rw [key];exact right.2⟩
    rcases kb with rfl|⟨rfl,acc⟩
    · simp [Exec.operand?,acc?,pb.stored,Op.operand?] at bad
    unfold Accumulated at acc
    simp [Exec.operand?,acc?,acc,Op.operand?] at bad
  have po := H.po second first (.inl gt)
  rcases kb with rfl|⟨rfl,acc⟩
  · exact .inr (pb.write_write pa po).reach
  exact .inr (pb.read_write pa acc po).reach

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.aligned
