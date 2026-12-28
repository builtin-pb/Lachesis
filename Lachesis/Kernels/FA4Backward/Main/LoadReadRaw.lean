import Kernels.FA4Backward.Main.LoadReadReceipt

/-! # Recovering a particular action's event from its name -/

namespace Lachesis.Backward.Main.AtIssue
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {H : History S} {t : S.Thread} {n : Nat}
  {e : H.E} {r : Record}

theorem raw (atEvent : AtIssue H t n e) (hr : (H.runs t)[n]? = some r) :
    (∃ (k j : Nat) (x : Ev Place), (r.own[k]?).bind (·[j]?) = some x ∧ H.X.ev e = .own t (t,n) k x) ∨
    ∃ o, ∃ (u j : Nat) (x : Ev Place) (b : Lachesis.Access Place Nat .unit) (op : Op H.E .unit),
      (r.own[0]?).bind (·[u]?) = some x ∧ H.X.ev o = .own t (t,n) 0 x ∧
      (r.unit[u]?).bind (·[j]?) = some b ∧ H.X.ev e = .unit o ⟨b.fp,op⟩ ∧
      ∃ name : H.E → Name S.Thread Place, op.mapR name = b.op.mapR (.unit t n u) := by
  obtain ⟨o,k,x,own,issued⟩ := atEvent
  obtain ⟨name,_,_,named,_⟩ := H.graph
  obtain ⟨m,u,eq,no,access⟩ := Prog.own_name named own
  obtain rfl : m = n := (Prod.mk.inj eq).2.symm
  rw [ownAt,hr] at access
  rcases issued with rfl | issue
  · exact .inl ⟨_,_,_,access,own⟩
  obtain ⟨⟨fp,op⟩,ev⟩ := Exec.unitOf_some issue
  obtain ⟨t',n',u',j,y,b,_,recEq,hit,iss,effect⟩ := Prog.unit_name named ev
  rw [no] at iss
  simp only [Name.own.injEq] at iss
  obtain ⟨eqT,eqN,rfl,eqU⟩ := iss
  subst t' n' u'
  rw [hr] at recEq
  obtain rfl := Option.some.inj recEq
  obtain ⟨rfl,map⟩ := Lachesis.Access.mk.inj effect
  exact .inr ⟨_,_,_,_,_,_,access,own,hit,ev,name,map⟩

theorem direct (atEvent : AtIssue H t n e) (hr : (H.runs t)[n]? = some r)
    (thread : r.unit = []) :
    ∃ (k j : Nat) (x : Ev Place), (r.own[k]?).bind (·[j]?) = some x ∧ H.X.ev e = .own t (t,n) k x := by
  rcases atEvent.raw hr with own | ⟨_,_,_,_,_,_,_,_,hit,_⟩
  · exact own
  simp [thread] at hit

end Lachesis.Backward.Main.AtIssue
#print axioms Lachesis.Backward.Main.AtIssue.raw
