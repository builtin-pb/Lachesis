import Proofs.Snapshot.Shared.Project.Issue
import Proofs.Snapshot.Shared.Project.Units

/-!
# The actual accesses of one issued asynchronous unit

Carry the original indices even in a restricted execution. No other
unit of the record is required to have issued.
-/
namespace Lachesis.Project

variable {Th Cta Clu L E : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L Nat} {rs : Th → List (StepOut L)}
  {G : Exec (ids Th Cta Clu L) E} {name : E → Name Th L}
  {t : Th} {i j k : Nat} {f : E} {r : StepOut L}
  {u : List (Access L Nat .unit)} {op : AsyncOp}

def Flight (G : Exec (ids Th Cta Clu L) E) (name : E → Name Th L)
    (t : Th) (i k : Nat) (op : AsyncOp) (u : List (Access L Nat .unit)) : Prop :=
  ∃ (f : E) (ix : Nat → E), name f = .own t i 0 k ∧ G.ev f = .own t (t,i) 0 (.issue op) ∧
    ∀ j b, u[j]? = some b →
      name (ix j) = .unit t i k j ∧ G.ev (ix j) = .unit f ⟨b.fp,b.op.mapR ix⟩

theorem Index.flight (m : Index P rs G name) (all : Units rs name)
    (pos : name f = .own t i 0 k)
    (row : (rs t)[i]? = some r) (unit : r.unit[k]? = some u)
    (kind : r.own = [r.unit.map fun _ => .issue op]) : Flight G name t i k op u := by
  classical
  let ix : Nat → E := fun j => if h : ∃ e, name e = .unit t i k j then h.choose else f
  have fix (j : Nat) (e : E) (he : name e = .unit t i k j) : ix j = e := by
    have h : ∃ e, name e = .unit t i k j := ⟨e,he⟩
    simp only [ix,h,↓reduceDIte]
    exact m.inj (h.choose_spec.trans he.symm)
  have lt := (List.getElem?_eq_some_iff.mp unit).1
  refine ⟨f,ix,pos,m.own pos row (by simp [kind,lt]),?_⟩
  intro j b h
  have atJ : (r.unit[k]?).bind (·[j]?) = some b := by rw [unit]; exact h
  obtain ⟨e,he⟩ := all pos row atJ
  obtain ⟨g,y,out,fromG,eq⟩ := Prog.unit_ev m.atName he row atJ
  rw [fix j e he]
  refine ⟨he,?_⟩
  rw [out,m.inj (fromG.trans pos.symm)]
  obtain ⟨fp,act⟩ := y
  obtain ⟨fp',act'⟩ := b
  cases act' <;> cases act <;> simp [Op.mapR] at eq ⊢
  all_goals first | exact eq | exact ⟨eq.1,(fix _ _ eq.2).symm⟩

end Lachesis.Project
