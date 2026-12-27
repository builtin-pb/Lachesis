import Kernels.GatedDelta.Tree

/-! # Projecting all branches of the tree onto the mbarrier protocol

Even the check that stops an issued prefix is indexed in the script.
We keep the silent steps in the index to match the event graph. -/

namespace Lachesis.GatedDelta.Tree
open Front

inductive Projects : Tree → List MbOp → Prop
  | done : Projects .done []
  | ask {a : Action} {next : Told → Pick → Tree} {rest : List MbOp}
      (sub : ∀ u p, a.check u p → Projects (next u p) rest) :
      Projects (.ask a next) (a.tick.toList ++ rest)

variable {q q' : Tree} {m n : Nat} {xs : List Item} {ops : List MbOp}
  {e : Env Nat Loc} {rs : List Rec} {ts : List (Option Item)}

def mark (x : Option Item) : Option MbOp := x.bind fun it => it.act.tick

theorem Trace.project (h : Trace m q xs n q') (p : Projects q ops) :
    ∃ rest, ops = xs.filterMap (fun x => x.act.tick) ++ rest ∧ Projects q' rest := by
  induction h generalizing ops with
  | nil => exact ⟨_,rfl,p⟩
  | @cons a f x xs q n ha _ ok _ ih =>
    cases p with
    | @ask _ _ rest sub =>
      have hx : a.check x.told x.pick := ha ▸ ok.2
      obtain ⟨o,ho,hp⟩ := ih (sub x.told x.pick hx)
      exact ⟨o, by rw [ho,List.filterMap_cons,ha]; cases a.tick <;> rfl, hp⟩

theorem project (h : (plan e).Path m q rs ts n q') (p : Projects q ops) :
    ∃ rest, ops = ts.filterMap mark ++ rest ∧ Projects q' rest := by
  obtain ⟨rest,hp,hr⟩ := (trace h).project p
  rw [List.filterMap_filterMap] at hp
  exact ⟨_,hp,hr⟩

theorem stopping {r : Rec} {tg : Option Item}
    (h : (plan e).Path m q rs ts n q') (p : Projects q ops)
    (he : (plan e).stops n q' r tg) :
    (ts ++ [tg]).filterMap mark <+: ops := by
  obtain ⟨ys,rfl,pr⟩ := project h p
  obtain ⟨a, next, x, rfl, rfl, hx, _⟩ := he
  cases pr with
  | @ask _ _ rest sub =>
    refine ⟨rest, ?_⟩
    rw [List.filterMap_append,List.append_assoc]
    have eq : mark (some x) = a.tick := congrArg Action.tick hx.2.1
    rw [List.filterMap_cons,eq]
    cases a.tick <;> rfl

end Lachesis.GatedDelta.Tree
#print axioms Lachesis.GatedDelta.Tree.stopping
