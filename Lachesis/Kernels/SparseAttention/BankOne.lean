import Kernels.SparseAttention.BankPlan

/-! # A credit identifies one event even when the transfer pads its tile -/

namespace Lachesis.SparseAttention.Bank
open Front Exec CLC

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i o m s : Nat} {a b e e' : H.E} {op op' : Upd} {y : Ev Loc} {r : Rec}

private theorem Tag.stage (tag : Tag t.1 (.arrive o m s) r) :
    ∃ y, r.own[0]? = some [y] := by cases tag <;> exact ⟨_,rfl⟩

private theorem Tag.slot (tag : Tag t.1 (.arrive o m s) r) (cell : Cell o) :
    ∃ n : Nat, ∀ (u j : Nat) (z : Access Loc Nat .unit),
      (r.unit[u]?).bind (·[j]?) = some z → z.op.obj → u = 0 ∧ j = n := by
  have hi := cell.2
  cases tag with
  | request => omega
  | tile =>
    refine ⟨2,?_⟩
    rintro (_|u) (_|_|_|_|j) z h hz <;> simp [tileRec] at h
    all_goals first
      | subst z; first | cases hz | exact ⟨rfl,rfl⟩
      | split at h <;> simp at h
    all_goals first | exact ⟨rfl,rfl⟩ | subst z; cases hz | cases j <;> simp_all [Op.obj]
  | _ =>
    refine ⟨0,?_⟩
    rintro (_|u) (_|j) z h hz <;> simp [Shield.arriveRec] at h <;> exact ⟨rfl,rfl⟩

private theorem Tag.one {z z' : Access Loc H.E .unit}
    (h : H.X.ev e = .unit a z) (h' : H.X.ev e' = .unit a z')
    (ha : H.X.ev a = .own t (t,i) 0 y) (hr : (H.runs t)[i]? = some r)
    (tag : Tag t.1 (.arrive o m s) r) (cell : Cell o) (obj : z.op.obj)
    (obj' : z'.op.obj) : e = e' := by
  obtain ⟨name,hi,_,hn,_⟩ := H.graph
  obtain ⟨_,_,u,j,r₀,b,he,h1,h2,h3,h4⟩ := Prog.unit_name hn h
  obtain ⟨_,_,u',j',r',b',he',h1',h2',h3',h4'⟩ := Prog.unit_name hn h'
  obtain ⟨_,_,h0,h0',_⟩ := Prog.own_name hn ha
  cases h0
  rw [h0'] at h3 h3'
  cases h3; cases h3'
  rw [hr] at h1 h1'
  cases h1; cases h1'
  obtain ⟨n,slot⟩ := tag.slot cell
  have ez : renamed (H := H) z b := ⟨_,_,_,_,h4⟩
  have ez' : renamed (H := H) z' b' := ⟨_,_,_,_,h4'⟩
  obtain ⟨rfl,rfl⟩ := slot _ _ _ h2 (ez.fp.2.2.1.symm.trans obj)
  obtain ⟨_,rfl⟩ := slot _ _ _ h2' (ez'.fp.2.2.1.symm.trans obj')
  exact hi (he.trans he'.symm)

theorem Pays.one (C : Clock H) (site : H.AtTick t i (.arrive o m s)) (cell : Cell o)
    (h : Pays H t i o a op) (g : Pays H t i o b op') (obj : op.obj) (obj' : op'.obj) :
    a = b := by
  obtain ⟨r,hr,tag,_⟩ := C.tag site
  have single := tag.stage
  cases h with
  | own e _ =>
    cases g with
    | own f _ => exact one_own e f hr single
    | signal f _ =>
      obtain rfl := one_own e f hr single
      cases e.symm.trans f
  | signal e he =>
    cases g with
    | own f _ =>
      obtain rfl := one_own e f hr single
      cases e.symm.trans f
    | signal f hf =>
      obtain rfl := one_own e f hr single
      exact tag.one he hf e hr cell obj obj'

end Lachesis.SparseAttention.Bank
