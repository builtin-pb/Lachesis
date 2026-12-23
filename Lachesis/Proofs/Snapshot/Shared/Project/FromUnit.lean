import Proofs.Snapshot.Shared.Project.Issue
import Proofs.Snapshot.Shared.Project.Interval

/-! # Recover a decoded instruction and its unit position from a read -/
namespace Lachesis.Project
open Flow

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {a f : E} {op : AsyncOp} {fp : List L} {which : AsyncOperand} {value : Val}

theorem Index.feed (m : Index P rs G name) (run : ∀ t, Trace (P.env t) (rs t))
    (actual : G.ev a = .unit f ⟨fp,.read .weak (.feed which) value⟩)
    (kind : G.asyncOp f = some op) :
    ∃ t n h j r u g i, name a = .unit t n h j ∧ (rs t)[n]? = some r ∧
      r.unit[h]? = some u ∧ u[j]? = some ⟨fp,.read .weak (.feed which) value⟩ ∧
      G.ev f = .own t (t,n) 0 (.issue op) ∧
      (P.env t).code[((run t).st n).pc]? = some (g,i) ∧ i.emits op ∧
      Took (P.env t) ((run t).st n) i r ((run t).st (n+1)) := by
  obtain ⟨t,n,h,j,r,b,stamp,row,atU,who,equal⟩ := Prog.unit_name m.atName actual
  obtain ⟨u,index,atJ⟩ := Option.bind_eq_some_iff.mp atU
  have lt := (List.getElem?_eq_some_iff.mp index).1
  obtain ⟨guard,i,site,_⟩ := ((run t).step row).frame
  have used := m.emitted (run t) stamp row site
  obtain ⟨c,next⟩ := used
  obtain ⟨issued,_,out,origin⟩ := Instr.step_emits next (List.ne_nil_of_mem (List.mem_of_getElem? index))
  have issue := m.own (v:=.issue issued) who row (by simp [out,lt])
  rw [Exec.asyncOp,issue] at kind
  cases Option.some.inj kind
  obtain ⟨ls,o⟩ := b
  refine ⟨t,n,h,j,r,u,guard,i,stamp,row,index,?_,issue,site,origin,c,next⟩
  cases o <;> simp [Op.mapR] at equal
  obtain ⟨rfl,rfl,rfl,rfl⟩ := equal
  exact atJ

end Lachesis.Project
