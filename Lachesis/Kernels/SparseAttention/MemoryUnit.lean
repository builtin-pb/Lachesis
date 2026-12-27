import Kernels.SparseAttention.MemoryActual

/-! # An asynchronous access and its creator

Renaming copies changes the event name of their source. It does
not change the touched byte, the operand tag, or whether the access
is a write. These are the projections needed for interference. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i : Nat} {e u : H.E} {r : Rec} {l : Loc} {op : AsyncOp} {x : Option AsyncOperand}
    {b : Bool}

def Piece (r : Rec) (l : Loc) (x : Option AsyncOperand) (b : Bool) :=
  ∃ st ∈ r.unit, ∃ a ∈ st, l ∈ a.fp ∧ a.op.operand? = x ∧ a.op.writes = b

structure UnitOf (H : History k d) (e : H.E) (t : Thread k) (i : Nat)
    (op : AsyncOp) (x : Option AsyncOperand) (b : Bool) : Prop where
  head : ∃ u, H.X.ev u = .own t (t,i) 0 (.issue op) ∧ H.X.issueOf e = some u
  operand : H.X.operand? e = x
  writes : H.X.Writes e ↔ b = true

private theorem operand {a : Access Loc H.E .unit} {z : Access Loc Nat .unit}
    (eq : CLC.renamed (H := H) a z) : a.op.operand? = z.op.operand? := by
  obtain ⟨name,t,i,u,h⟩ := eq
  obtain ⟨_,ho⟩ := Access.mk.inj h
  cases ha : a.op <;> cases hb : z.op <;> simp only [ha,hb,Op.mapR,reduceCtorEq] at ho
  all_goals first | rfl | cases ho; first | rfl | (cases ‹Use .unit› <;> rfl)

structure Member (H : History k d) (e : H.E) (t : Thread k) (i : Nat) (r : Rec) (l : Loc)
    (x : Option AsyncOperand) (b : Bool) : Prop where
  piece : Piece r l x b
  fromIssue : ∀ {op tail}, r.own = [.issue op] :: tail → UnitOf H e t i op x b

theorem Occurs.member (event : Occurs H e t i r) (hr : (H.runs t)[i]? = some r)
    (hit : H.X.In e l) (async : H.X.issueOf e ≠ none) :
    ∃ x b, Member H e t i r l x b := by
  cases event with
  | own he _ => exact (async (by rw [Exec.issueOf,he])).elim
  | @unit issue y a u j z he ha hz eq =>
    obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hz
    have atZ : l ∈ z.fp := by rw [← eq.fp.1]; simpa [Exec.In,Exec.fp,he] using hit
    refine ⟨z.op.operand?,z.op.writes,
      ⟨_,List.mem_of_getElem? hs,_,List.mem_of_getElem? hx,atZ,rfl,rfl⟩,?_⟩
    intro op tail shape
    obtain ⟨_,p,idx,own⟩ := H.own ha
    cases idx
    rw [own_at hr,shape] at own
    have hy : y = .issue op := by cases p <;> simp at own; exact own.symm
    subst y
    refine ⟨⟨_,ha,by rw [Exec.issueOf,he]⟩,?_,?_⟩
    · rw [Exec.operand?,Exec.acc?,he]; exact operand eq
    · rw [Exec.Writes,he,Exec.acc?,he,← eq.fp.2.1]; rfl

theorem actualUnit {c a z : Nat} (clock : Bank.Clock H) (hit : H.X.In e (.cell c a z))
    (issued : H.X.issueOf e ≠ none) :
    ∃ t i r s tick, Actual H e t i r s tick := by
  cases he : H.X.ev e with
  | init | own => exact (issued (by rw [Exec.issueOf,he])).elim
  | unit issuer access =>
    obtain ⟨t,i,r,y,u,j,b,ha,hr,hz,eq⟩ := CLC.unit_at he
    have at_ : Occurs H e t i r := .unit he ha hz eq
    obtain ⟨_,script⟩ := H.scripts t
    obtain ⟨_,_,_,_,x,path,node⟩ := script.locate at_.past hr at_.nonempty
    obtain rfl := node.2.2.1.symm
    rcases classify H.setup (H.setup.tasks_jobs H.issued.2.2 t.1) path node with quiet|site
    · obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hz
      have no := (quiet.unit _ (List.mem_of_getElem? hs) _ (List.mem_of_getElem? hx)).2 c a z
      rw [← eq.fp.1] at no
      exact (no (by simpa [Exec.In,Exec.fp,he] using hit)).elim
    · exact ⟨_,_,_,_,_,hr,at_,site,fun _ tick => ⟨_,_,_,_,_,path,hr,node,tick⟩,prior clock path,entered path⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.actualUnit
